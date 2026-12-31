"""Join the two native signing steps and embed the public matrix templates."""
import argparse
import ctypes
from pathlib import Path
import shutil
from bind_seed76 import bind_seed

here = Path(__file__).resolve().parent


def replace(path, before, after):
    text = path.read_text()
    if text.count(before) != 1:
        raise ValueError(f"{path}: expected one {before!r}")
    path.write_text(text.replace(before, after))


def stage(src, fixtures, dst, library):
    dst.mkdir(parents=True)
    for name in ("Cargo.lock", "Cargo.toml"):
        shutil.copyfile(src/name, dst/name)
    shutil.copytree(src/"src", dst/"src")
    main = dst/"src/main.rs"
    replace(main, "mod terminal;", "mod terminal;\nmod embedded;")
    replace(main, 'let j=format::from_file(&std::fs::read("child.bin").unwrap()).unwrap();',
            'let j = prove::prove_signed(oracle::get(), &children, vk, &xs, &setup, |qs| signer.sign(qs));')
    replace(main, "signer.signs.load(std::sync::atomic::Ordering::Relaxed), 1",
            "signer.signs.load(std::sync::atomic::Ordering::Relaxed), 2")
    terminal = dst/"src/terminal"
    bind_seed(terminal)
    replace(terminal/"placement.rs", 'std::fs::read("../../fixture0/public.keep").unwrap()',
            'crate::embedded::asset("public.keep")')
    replace(terminal/"dynamic.rs", 'std::fs::read(format!("../../fixture0/{name}")).unwrap()',
            'crate::embedded::asset(name)')
    replace(terminal/"dynamic.rs", 'std::fs::read(format!("../../{name}.plan")).unwrap()',
            'crate::embedded::asset(&format!("{name}.plan"))')
    lib = ctypes.CDLL(str(library))
    source = (here/"embed76.rs").read_text()
    source += "\nfn block(name: &str) -> (&'static [u8], usize) { match name {\n"
    checks = []
    for name in ("public.keep", "raw.bin", "public.bin", "raw.bin.plan", "public.bin.plan"):
        path = (fixtures if name.endswith(".plan") else fixtures/"fixture0")/name
        data = path.read_bytes()
        buf = ctypes.create_string_buffer(lib.LZ4_compressBound(len(data)))
        size = lib.LZ4_compress_HC(data, buf, len(data), len(buf), 9)
        if size <= 0:
            raise ValueError(name)
        (dst/"src"/(name+".lz4")).write_bytes(buf.raw[:size])
        print(name, len(data), size, flush=True)
        source += f'    "{name}" => (include_bytes!("{name}.lz4"), {len(data)}),\n'
        checks.append(f'    assert!(asset("{name}") == std::fs::read(root.join("{path.relative_to(fixtures)}")).unwrap());')
    source += '    _ => panic!("unknown matrix asset"),\n} }\n'
    source += '#[test]\nfn roundtrip() {\n    let root = std::path::PathBuf::from(std::env::var_os("FIXTURES").unwrap());\n'
    (dst/"src/embedded.rs").write_text(source + "\n".join(checks) + "\n}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("src", "fixtures", "dst", "library"):
        parser.add_argument(key, type=Path)
    stage(**vars(parser.parse_args()))
