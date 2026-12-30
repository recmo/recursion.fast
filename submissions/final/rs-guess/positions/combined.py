"""Build the signed 7/6 child and the terminal driver from a staged release."""
from pathlib import Path
import shutil
import sys
import subprocess
import re

here = Path(__file__).resolve().parent
base, dest = map(Path, sys.argv[1:3])
src = dest/'src'
if not src.exists():
    shutil.copytree(base/'src', src)
    shutil.copyfile(base/'Cargo.toml', dest/'Cargo.toml')
    shutil.copyfile(base/'Cargo.lock', dest/'Cargo.lock')
    if Path(sys.argv[3]).resolve() != (dest.parent/'lengths76').resolve():
        shutil.copyfile(sys.argv[3], dest.parent/'lengths76')
    # Use the same intermediate as the isolated benchmark.
    driver = (src/'main.rs').read_text()
    # Resolve the staged crate's dependency before copying the GFNI patch.
    import tomllib
    manifest=(dest/'Cargo.toml').read_text()
    gkr=tomllib.loads(manifest)['dependencies']['keccak_gkr']['path']
    shutil.copytree(gkr,dest/'gkr')
    manifest=manifest.replace(gkr,str((dest/'gkr').resolve()))
    (dest/'Cargo.toml').write_text(manifest)
    subprocess.run([sys.executable,'-B',here/'intermediate.py',dest,'signed'],check=True)
    master=dest.parent/'base'
    shutil.copytree(base/'src',master/'src')
    shutil.copyfile(base/'Cargo.lock',master/'Cargo.lock')
    (master/'Cargo.toml').write_text(manifest)
    terminal=master/'src/terminal'
    shutil.copyfile(here.parent/'internal/packing.rs',terminal/'packing.rs')
    mod=terminal/'mod.rs'
    assert 'let windows = 26usize' in (terminal/'tree.rs').read_text()
    baseline=mod.read_text()
    if 'mod packing;' not in baseline:
        mod.write_text(baseline.replace('mod front;', 'mod front;\nmod packing;')
                       .replace('encoded.drain(8..104);', 'encoded.drain(8..104);\n    packing::pack(&mut encoded);'))
    for name in ['rows.rs','terminal/stack.rs','terminal/sponge.rs']:
        f=src/name
        text=f.read_text()
        nums={166408:161872,1585:1624,279000:277144,34875:34643,34883:34645}
        nums.update({k:k-14 for k in [2051,2052,2451,2452,2482,2483,2498,2499,2500,2501,2502]})
        text=re.sub(r'\b\d+\b', lambda m:str(nums.get(int(m[0]),m[0])), text)
        f.write_text(text)
    (dest/'driver').write_text(driver)
driver = (dest/'driver').read_text()
driver=driver[:driver.index('    let (pi,tr) = terminal::prove')]
driver=driver.replace('mod terminal;', '')
driver += '''    std::fs::write("child.bin", format::to_file(&j)).unwrap();
    println!("signed child {}", j.pi.len());
}
'''
(src/'main.rs').write_text(driver)
