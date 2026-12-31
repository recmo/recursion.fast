"""Stage the public terminal from the 7/6 child source in ./trial."""
from pathlib import Path
import shutil

here = Path(__file__).resolve().parent
src = Path("end/src")
term = src/"terminal"
shutil.copytree("trial/src", src, dirs_exist_ok=True)
for f in ["Cargo.toml", "Cargo.lock"]:
    shutil.copyfile(Path("trial")/f, src.parent/f)
for f,dest in [("public_bridge.rs","bridge.rs"), ("public.rs","public.rs"),
               ("../internal/packing.rs","packing.rs")]:
    shutil.copyfile(here/f,term/dest)

def edit(name,*pairs):
    path = term/name
    text = path.read_text()
    for before,after in pairs:
        assert before in text, (name,before)
        text=text.replace(before,after)
    path.write_text(text)

s=(term/"typed.rs").read_text()
edit("typed.rs", ("decode_terms(bytes, 2104722)", "decode_terms(bytes, word(&bytes[8..]) as usize)"),
     (s[s.index("        assert_eq!(bits.iter()"):s.index("        let mut start = vec!")],
      '        assert!(bits.is_empty() || bits.iter().map(|b| b.len).sum::<usize>()==208353);\n'),
     ("166408","161872"))
edit("placement.rs", ('include_bytes!("keep.bin");','std::fs::read("../../public.keep").unwrap();\n    assert!(keep.len() % 4 == 0 && keep.len()/4 <= 152555);'),
     ('super::wire::FRONT, 5800', 'super::wire::FRONT, 3864'),
     ('super::wire::FIXED - super::compact_wire::SAVE, 18968', 'super::wire::FIXED - super::compact_wire::SAVE, 16552'),
     ('    super::bridge::supported();', '    assert_eq!(super::bridge::supported().iter().filter(|&&b| b).count(), 294842);'),
     ('Matrix::decode_terms(include_bytes!("reduced.bin"), 1988475)', 'Matrix::decode(&std::fs::read("../../public.bin").unwrap())'))
s=(term/"acc.rs").read_text()
a=s.index("    for term in &mut m.terms")
b=s.index("    stack::place",a)
x=s.index("        let p=get(&w.z,x)")
y=s.index("        for (o,addr)",x)
edit("acc.rs",(s[a:b],"    walk(|_,x,y,dst| {\n"+s[x:y]+"    });\n    install_matrix(m);\n"),
     ("pub fn circuits", "pub fn install_matrix(m:&mut typed::Matrix) {\n"+s[a:x]+s[y:b]+"}\n\npub fn circuits"),
     ('    assert_eq!(include_bytes!("keep.bin").len()/4,START);\n',''),
     ("245799","152555"),("247837","154593"),("247845","154601"))
if '2501' in (term/'acc.rs').read_text():
    edit('acc.rs',('2501','2487'))
edit("sponge.rs",("sp.weights[8 * 64]", "sp.weights[14 * 64]"))
edit("profile.rs",("2 * 16","4 * 16"))
edit("mod.rs",("mod batch;", "mod public;\nmod packing;\nmod batch;"),
     ("    let mut q = vec!",'''    let reveal=std::fs::read("../../reveal").unwrap();
    let mut position_calls=public::bind_child(oracle,&packet.tr,&reveal).expect("position chain");
    let mut q = vec!'''),
     ("Transcript::start(oracle, &header[..56])", "Transcript::start(oracle, &public::seed(&header,&reveal))"),
     ("    (encoded, trace)",'''    packing::pack(&mut encoded);
    encoded.extend_from_slice(&reveal);
    position_calls.extend(trace);
    assert!(position_calls.len()<=16384);
    (encoded, position_calls)'''))
s=Path("trial/driver").read_text()
s=s[:s.index('    let j = prove::prove_signed')]+'''    let j=format::from_file(&std::fs::read("child.bin").unwrap()).unwrap();
    assert!(format::sig_ok(&vk,&format::trace_digest(&j.tr),&j.sig));
'''+s[s.index('    let b = leaf_stmt'):]
s=s.replace('include_bytes!("terminal/matrix.bin")','&std::fs::read("../../raw.bin").unwrap()').replace('Ordering::Relaxed), 2','Ordering::Relaxed), 1')
(src/"main.rs").write_text(s)

for file,extra in [('shared_native/mod.rs','read_shared.rs'),('shared_native/sponge.rs','restore.rs'),
                   ('packing.rs','unpack.rs'),('mod.rs','read_terminal.rs')]:
    with (term/file).open('a') as f:
        f.write('\n'+(here/extra).read_text())
edit('batch.rs',('fn replay(', 'pub(super) fn replay('))
edit('opening.rs',('    target: E,\n) -> Option<()>', '    target: E,\n    tag:Option<Digest>,\n) -> Option<()>'),
     ('let high = (0..len)', 'let mut high = (0..len)'),
     ('if reconstructed != high { return None; }','''if tag.is_some() {
                if rd.pending.len()!=len*16 {return None;}
                high=reconstructed;
                rd.pending.clear();
                for v in &high {codec::put_e(&mut rd.pending,v.to_limbs());}
            } else if reconstructed != high { return None; }'''),
     ('        rd.pending.clear();\n        rd.group(l.query_t)?;', '''        if i==2 && tag.is_some_and(|t|t!=rd.state) {return None;}
        rd.pending.clear();
        rd.group(l.query_t)?;'''))
edit('mod.rs',('read_opening(rd, initial, &w, target)', 'read_opening(rd, initial, &w, target,None)'))
edit('../main.rs',('fn main() { unified_step() }','''fn main() {
    if std::env::args().nth(1).as_deref()!=Some("verify") { return unified_step(); }
    parallel::set_num_threads(8);
    let setup=PathBuf::from(std::env::var_os("RF_SETUP").unwrap());
    let vk=hex(&std::fs::read_to_string("vk.hex").unwrap());
    let statement=hex(&std::fs::read_to_string("statement").unwrap());
    let start=std::time::Instant::now();
    let mut packet=format::from_file(&std::fs::read("proof.bin").unwrap()).unwrap();
    if let Some(ix)=std::env::args().nth(2) {packet.pi[ix.parse::<usize>().unwrap()]^=1;}
    if terminal::verify(&packet,statement,vk,&setup).is_none() {
        eprintln!("reject");
        std::process::exit(1);
    }
    println!("accepted {} queries {:?}",packet.tr.len(),start.elapsed());
}'''))

# Build a second reader with the unmodified master circuit, bridge and wire.
src=Path('control/src')
term=src/'terminal'
shutil.copytree('base',src.parent,dirs_exist_ok=True,ignore=shutil.ignore_patterns('target'))
for name in ['shared_native/mod.rs','shared_native/sponge.rs','batch.rs','opening.rs','packing.rs']:
    shutil.copyfile(Path('end/src/terminal')/name,term/name)
s=(term/'acc.rs').read_text()
a=s.index("    for term in &mut m.terms")
b=s.index("    stack::place",a)
x=s.index("        let p=get(&w.z,x)")
y=s.index("        for (o,addr)",x)
edit('acc.rs',('pub fn circuits','pub fn install_matrix(m:&mut typed::Matrix) {\n'+s[a:x]+s[y:b]+'}\n\npub fn circuits'))
edit('mod.rs',('read_opening(rd, initial, &w, target)', 'read_opening(rd, initial, &w, target,None)'))
reader=(here/'read_terminal.rs').read_text()
reader=reader[:reader.index('    let (wire,reveal)')]+'    let wire=&packet.pi;\n'+reader[reader.index('    let mut pi=packing'): ]
reader=reader.replace('&public::seed(header,reveal)','&header[..56]').replace('typed::Matrix::decode(&std::fs::read("../../public.bin").ok()?)','typed::Matrix::decode_terms(include_bytes!("reduced.bin"),1988475)')
with (term/'mod.rs').open('a') as f:
    f.write('\n'+reader)
s=Path('end/src/main.rs').read_text()
s=s[:s.index('// The checkpoint driver')]+'fn unified_step(){panic!("use verify")}\n'
(src/'main.rs').write_text(s)
