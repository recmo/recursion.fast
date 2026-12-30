"""Install the private accumulator experiment in a copy of the bit fixture."""
from pathlib import Path
import shutil
import argparse

source = Path(__file__).parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('fixture', type=Path)
parser.add_argument('dest', type=Path)
parser.add_argument('--split', choices=(1841, 1600), type=int, default=1841,
                    help='mean charge bank out of 1895, default 1841')
parser.add_argument('--horizon', type=int,
                    help='search horizon in windows of 2^20 logical probes')
args = parser.parse_args()
if args.horizon is not None and not 0 <= args.horizon <= 48:
    parser.error('search horizon must be between 0 and 48')
dest = args.dest
shutil.copytree(args.fixture / 'src', dest / 'src')
root = dest / 'src/terminal'
shutil.copyfile(source / 'acc.rs', root / 'acc.rs')


def patch(name, edits):
    path = root / name
    s = path.read_text()
    for before, after in edits:
        if s.count(before) != 1:
            raise ValueError((name, before))
        s = s.replace(before, after)
    path.write_text(s)


patch('mod.rs', [
    ('mod batch;', 'mod batch;\nmod acc;'),
    ('let (matrix, witness) = placement::project(matrix, witness, &mut q);',
     '''let (mut matrix, mut witness) = placement::project(matrix, witness, &mut q);
    let point = acc::install(&mut matrix, &mut witness, &mut q, statement);
    let setup = std::env::var_os("RF_SETUP").expect("public setup");
    let circuits = acc::circuits(std::path::Path::new(&setup));'''),
    ('let (claims, row) = shared_native::reduce(&mut ps, &inputs, &q, &matrix, &witness, &low);',
     '''let (claims, row, endpoint, rho) = shared_native::reduce(&mut ps, &inputs, &q,
        &matrix, &witness, &low, &point, &circuits);'''),
    ('let target = row.private + value;', '''let extra = endpoint.bind(&circuits, rho, &mut w, statement);
    let target = row.private + value + extra;'''),
    ('143 + batch::QUERIES', '146 + batch::QUERIES'),
])
patch('wire.rs', [('HEADER: usize = 840;', 'HEADER: usize = 120;')])
patch('front.rs', [
    ('usize = 4456;', 'usize = 3864;'), ('usize = 4376;', 'usize = 3784;'),
    ('usize = 5120;', 'usize = 4552;'), ('[(0, 6); 6]', '[(0, 6); 7]'),
    ('s.extend([(4, 8); 4]);', 's.extend([(4, 8); 3]); s.extend([(1, 0), (4, 8)]);'),
    ('(9, 8), (0, 7), (0, 6)', '(9, 8), (0, 7), (0, 6), (0, 6)'),
    ('s.push((1, 0));', 's.push((8, 0));'),
    ('[(4, 8), (1, 7)]', '[(4, 8), (1, 9), (0, 7)]'),
    ('data[SIZE-4] >> 3 != 0 || data[SIZE-3..SIZE] != [0;3]', 'data[SIZE-1] != 0'),
    ('bytes[SIZE-4] &= 7;\n        bytes[SIZE-3..].fill(0);', 'bytes[SIZE-1] = 0;'),
])
front = root / 'front.rs'
front.write_text(front.read_text().replace('840','120').replace('824','104').replace('659','680'))
patch('shared_native/mod.rs', [
    ('mod arithmetic;', 'mod arithmetic;\nuse super::acc;\nuse r3typed::circuit::Circuit;'),
    ('pub gamma: F,', 'pub gamma: F,\n    pub acc: acc::Opening,\n    pub rho: F,'),
    ('    gates: Gates,', '    gates: Gates, a: &acc::Point, circuits: &[Circuit;2],'),
    ('    let mut gate =', '''    let mut mix_acc = t.draw(1)?;
    let mut fold = acc::Fold::new(circuits,a,&r[..15],None);
    let mut transcript = acc::Opening {end:Z,groups:[Z;6],r:Vec::new(),weights:[r[..15].to_vec(),vec![]]};
    let mut gate ='''),
    ('            let wires =', '''            mix_acc = t.draw(1)?;
            transcript.weights[1] = claim.point.clone();
            value += mix_acc * acc::scale(&claim.point) * fold.end();
            fold = acc::Fold::new(circuits,a,&claim.point,Some((&fold,&transcript.r)));
            let wires ='''),
    ('            if p[degree + 1..]', '''            let width = [23,21,0][stage];
            if j < width {
                for (v,c) in p.iter_mut().zip(fold.message()) { *v += mix_acc*c; }
            }
            if p[degree + 1..]'''),
    ('            point.push(u);', '''            point.push(u);
            if j < width {
                fold.bind(u);
                transcript.r.push(u);
            }'''),
    ('                value += eta * m * z;\n            }', '''                value += eta * m * z;
            }
            if j+1 == width {
                let v=fold.end();
                t.write(&[v]);
                value+=mix_acc*v;
                if stage==1 {
                    transcript.end=v;
                    transcript.groups=fold.groups(a);
                    t.write(&transcript.groups);
                }
            }'''),
    ('    Ok(Output {', '    let rho=t.draw(4)?;\n    Ok(Output { acc:transcript,rho,'),
    ('low: &[u64])','low: &[u64], a:&acc::Point, circuits:&[Circuit;2])'),
    ('-> ([Endpoint; 2], typed_sum::Claim)', '-> ([Endpoint; 2], typed_sum::Claim, acc::Opening, F)'),
    ('Gates { a,b,c }, |rx,gamma|','Gates { a,b,c }, point, circuits, |rx,gamma|'),
    ('    let [a,b,c] = abc;', '    let point=a;\n    let [a,b,c] = abc;'),
    ('plane:out.bits })','plane:out.bits },out.acc,out.rho)'),
])

# Use one otherwise zero Keccak row to absorb N || left || right.
patch('../rows.rs', [
    ('    rows.resize(2560 * 136, 0);', '''    let parent = [b"N".as_slice(), &a, &b].concat();
    assert_eq!(absorb(&mut rows, &parent), f);
    rows.resize(2560 * 136, 0);'''),
    ('assert!(rows[2501*136..].iter()', 'assert_eq!(rows[2501*136], 0x4e);\n        assert!(rows[2502*136..].iter()'),
])
patch('stack.rs', [
    ('        TRACE..2501 => q[x_cell(r - TRACE, l)],', '''        TRACE..2501 => q[x_cell(r - TRACE, l)],
        2501 => {
            let child = |i: usize| q[cell(5, i % 4, 2499 + i / 4)];
            match l {
                0 => 0x4e ^ (child(0) << 8),
                1..=7 => (child(l-1) >> 56) ^ (child(l) << 8),
                8 => (child(7) >> 56) ^ 0x100,
                16 => 1 << 63,
                _ => 0,
            }
        },'''),
    ('        (2498, vk),', '        (2498, vk), (2501, f),'),
])
patch('sponge.rs', [
    ('    seg[0] * rows[2051]', '''    let parent: E = [1,2,3,6,520,1087].into_iter().map(|j| sp.weights[j]).sum();
    seg[0] * rows[2501] * parent + seg[0] * rows[2051]'''),
    ('    for (l, bits) in weights.chunks_exact(64).enumerate() {', '''    if bottom {
        for j in 0..8 {
            let begin=8+64*j;
            let pair=encode(&weights[begin..begin+64]);
            add(emit,cell(5,j%4,2499+j/4),r[2501]*seg[0],pair);
        }
    }
    for (l, bits) in weights.chunks_exact(64).enumerate() {'''),
])
shutil.copyfile(source / "packing.rs", root / "packing.rs")
patch('mod.rs', [
    ('mod front;', 'mod front;\nmod packing;'),
    ('    (recover9::encode(transport, &trace).expect("polynomial tag"), trace)', '''    let mut encoded=recover9::encode(transport, &trace).expect("polynomial tag");
    assert_eq!(&encoded[8..40], &statement);
    assert_eq!(&encoded[40..72], &[0;32]);
    assert_eq!(&encoded[72..104], &vk);
    encoded.drain(8..104);
    packing::pack(&mut encoded);
    (encoded, trace)'''),
])
# The extractor receives the statement on its input tape. The external
# verification key enters the terminal circuit through the public K words.
patch('mod.rs', [
    ('Transcript::start(oracle, &header)', 'Transcript::start(oracle, &header[..56])'),
])

# Preserve the original staging workflow without a NumPy dependency.
if args.split != 1841 or args.horizon not in (None, 48):
    from holdout import install
    install(root, args.split, args.horizon)
