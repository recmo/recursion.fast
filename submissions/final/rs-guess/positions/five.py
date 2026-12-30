"""Join the heterogeneous Keccak reduction to a full-domain opening.
The typed proof, accumulator and authentication are outside this fixture.
"""
import sys
import subprocess
from pathlib import Path
src=Path(__file__).resolve().parent
term=src.parents[1]/'packed674/unified/terminal'
base,out=map(Path,sys.argv[1:3])
control = '--control' in sys.argv
command = [src/'terminal.py',base,out,'14'] if control else [src/'eight.py',base,out]
subprocess.run([sys.executable,'-B',*command],check=True)

p=out/'src'
manifest=out/'Cargo.toml'
manifest.write_text(manifest.read_text().replace('bench_14' if control else 'bench_8','bench_six' if control else 'bench_five').replace('[dependencies]',f'''[dependencies]
keccak256 = {{ path = "{base}/pin/src/crates/keccak256" }}'''))
(p/'front_table.rs').write_text((src/'front_table.rs').read_text())
m=(p/'main.rs').read_text()
(p/'main.rs').write_text(m[:m.index('fn transcript(')]+(src/'joined.rs').read_text())
g=(term/'sponge_gkr.rs').read_text()
for old,new in [
    ('[Vec<State>; 4]','[Vec<State>; 5]'),('0..6 {','0..5 {'),
    ('for j in 0..4 {\n                let c:', 'let n=if m==4 {4} else {5};\n            for j in 0..n {\n                let c:'),
    ('if j < 3 {','if j+1 < n {'),('l[3 - j]','l[n-1-j]'),
    ('if j == 3','if j+1 == n'),('RC[4 * m + j]','RC[5 * m + j]'),
    ('r * (0..6)','r * (0..if step==4 {4} else {5})'),
    ('RC[4 * k + 3 - step]','RC[(5 * k + 4).min(23) - step]'),
    ('-> [Claim; 2]', '-> [Claim; 3]'),
    ('let (bottom, _) = layer::<false>(ps, 3, c, &l, vec![]);\n    [bottom, top.unwrap()]',
     '''let (mut c, _) = layer::<false>(ps, 3, c, &l, vec![]);
    // Segment four has reached its input. Separate its contribution
    // before applying another chi sumcheck to the first four segments.
    let short=super::endpoint(inputs,q,&c,2);
    ps.add_scalars(&[short]);
    c.value+=short;
    let direct=Claim {point:c.point.clone(),weights:c.weights.clone(),value:short};
    let (bottom,_)=layer::<false>(ps,4,c,&l,vec![]);
    [bottom,top.unwrap(),direct]''')]:
    assert old in g,old
    g=g.replace(old,new)
(p/'sponge_gkr.rs').write_text(g+'\n'+(src/'read_gkr.rs').read_text())
b=(base/'src/terminal/batch.rs').read_text()
(p/'batch.rs').write_text(b.replace('fn replay(','pub fn replay('))
s=(term/'sponge.rs').read_text()
s=s[:s.index('pub fn typed_padding')]+s[s.index('pub fn dot'):s.index('fn conjugate(')]+s[s.index('pub fn evaluations'):]
s=s.replace('use verifier::subdomain::{contract, expand};','use verifier::subdomain::expand;').replace('include!("tau.rs");',(base/'src/terminal/tau.rs').read_text())
for old,new in [('rows[2051]','rows[2037]'),('8 * 64]',f'{34643%17} * 64]'),
    ('bottom: bool','kind: usize'),('for m in usize::from(bottom)..6 {','''let bottom=kind!=1;
        for m in [1..4,0..5,4..5][kind].clone() {'''),
    ('if !bottom','if kind!=0'),('(1..TRACE).chain(2452..2483)','1..TRACE'),
    ('cell(5,','cell(4,'),('34875','34643'),('TRACE..2501','TRACE..2488'),
    ('[Sponge; 2]','[Sponge; 3]'),
    ('mu.square() * plane(q, ry)','mu.square() * sp[2].value')]:
    assert old in s,old
    s=s.replace(old,new)

s=s[:s.index('pub fn evaluations')]+'''fn conjugate(emit:&mut impl FnMut(usize,E),sp:&[Sponge;3],_:&[E],mu:E,k:usize,scale:E){
    let inv=(128-k)%128;
    let m=frob(mu,inv);
    for i in 0..3 {sponge(emit,&sp[i],i,scale*[E::ONE,m,m.square()][i],inv);}
}
'''+s[s.index('pub fn evaluations'):]
(p/'sponge.rs').write_text(s)

if control:
    path=p/'main.rs'
    a=path.read_text()
    for x,y in [('EXTRA:bool=true','EXTRA:bool=false'),('2496','2560'),('2038','2052'),
        ('79*4096','96*4096'),('77*4096','94*4096'),('0..4,0..5,4..5','0..6,0..6,0..0'),
        ('34643','34875'),('0;1<<19','0;1<<20'),('RC.chunks(5)','RC.chunks(4)'),
        ('trial/5/76/344','trial/6/85/444'),('69,133,261','69,229,261'),
        ('ZERO;1<<20','ZERO;1<<21'),
        ('std::fs::read(dir.join("reveal")).unwrap()','Vec::new()'),
        ('assert_eq!(reveal.len(),59);','assert!(reveal.is_empty());')]:
        assert x in a,x
        a=a.replace(x,y)
    path.write_text(a)
    for x,y in [('rows[2037]','rows[2051]'),('14 * 64]','8 * 64]'),
                ('1..4,0..5,4..5','1..6,0..6,0..0'),('cell(4,','cell(5,'),
                ('34643','34875'),('TRACE..2488','TRACE..2502')]:
        assert x in s,x
        s=s.replace(x,y)
    (p/'sponge.rs').write_text(s)
    # Keep the third batched coefficient identically zero for the control.
    zero='Claim{value:E::ZERO,point:vec![E::ZERO;15],weights:vec![E::ZERO;1600]}'
    g=(term/'sponge_gkr.rs').read_text().replace('-> [Claim; 2]', '-> [Claim; 3]').replace('[bottom, top.unwrap()]','[bottom, top.unwrap(),'+zero+']')
    reader=(src/'read_gkr.rs').read_text().replace('step in 1..=4','step in 1..=3').replace('let mut direct=None;', 'let mut direct=Some('+zero+');')
    (p/'sponge_gkr.rs').write_text(g+'\n'+reader)
