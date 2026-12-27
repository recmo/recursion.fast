#!/usr/bin/env bash
# Standalone experiment using a staged shared fixture and its signed input.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=$(realpath "${1:?staged shared fixture}")
packet=$(realpath "${2:?signed intermediate}")
proof=$(realpath "${3:?matching terminal proof bytes}")
out=$(realpath -m "${4:?fresh directory}")
mkdir "$out"
cp -r "$base"/{Cargo.toml,Cargo.lock,src} "$out/"
cp "$src/private_acc.rs" "$out/src/terminal/"
echo 'include!("private_acc.rs");' >> "$out/src/terminal/mod.rs"
sed -i '/^    let key = hex(args/d; /    oracle::install/,$d' "$out/src/main.rs"
cat >> "$out/src/main.rs" <<'RS'
    let acc = terminal::check_private_acc(&j, vk, stmt);
    let proof = std::fs::read(&args[3]).unwrap();
    assert_eq!(&acc, &proof[104..824]);
    std::fs::write(out.join("acc.bin"), &acc).unwrap();
    println!("matched all {} bytes of the terminal claim", acc.len());
}
RS
bash "$src/cached_fixture.sh" "${5:?cached target directory}" "$out/src/main.rs" "$out/private"
"$out/private" "$packet" "$out" "$proof"
