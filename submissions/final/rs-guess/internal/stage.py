"""Install the private accumulator experiment in a copy of the bit fixture."""
from pathlib import Path
import shutil
import sys

source = Path(__file__).parent
dest = Path(sys.argv[2])
shutil.copytree(Path(sys.argv[1]) / 'src', dest / 'src')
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
    let point = acc::install(&mut matrix, &mut witness, &mut q);
    let setup = std::env::var_os("RF_SETUP").expect("public setup");
    let circuits = acc::circuits(std::path::Path::new(&setup));'''),
    ('let (claims, row) = shared_native::reduce(&mut ps, &inputs, &q, &matrix, &witness, &low);',
     '''let (claims, row, endpoint, rho) = shared_native::reduce(&mut ps, &inputs, &q,
        &matrix, &witness, &low, &point, &circuits);'''),
    ('let target = row.private + value;', '''let extra = endpoint.bind(&circuits, rho, &mut w);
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
