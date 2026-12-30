#!/usr/bin/env bash
# Run from the signed experiment directory. No keys or service needed.
set -euo pipefail
src=$(dirname "$(realpath "$0")")
dir=$PWD
mkdir -p replay/stream/{baseline,trial}
cp check reduce replay/
ps -eo pid,etime,rss,comm --sort=-rss | head || true
(cd replay; python3 -B "$src/public_matrix.py" ../stream/trial.bin --final | tee matrix.log)
if [[ -f public.bin.plan ]]; then
    python3 -B "$src/test_template.py" replay
    mkdir -p replay/fixture0
    cp fixture0/public.bin replay/fixture0/
    cp public.bin.plan replay/
else
    for file in chains reveal public.bin public.keep; do
        cmp "$file" "replay/$file"
    done
fi
for side in baseline trial; do
    work=replay/stream/$side
    cp stream/timed16/vk.hex "$work/"
    cp "stream/$side.bin" "$work/proof.bin"
    tail -c32 stream/statements | od -An -tx1 -v | tr -d ' \n' > "$work/statement"
    reader="$dir/reader-master"
    if [[ $side == trial ]]; then reader="$dir/finish"; fi
    (
        cd "$work"
        for run in 1 2 3; do "$reader" verify; done
        reject(){
            if "$reader" verify "$@" >negative.log 2>&1; then
                echo "mutation accepted" >&2
                exit 1
            fi
            grep -Fx reject negative.log
        }
        reject 200
        if [[ $side == trial ]]; then
            length=$(od -An -tu8 -N8 proof.bin)
            reject "$((length-59))"
            reject "$((length-1))"
        fi
        cp statement valid
        python3 -c 'from pathlib import Path; p=Path("statement"); p.write_text("%064x"%(int(p.read_text(),16)^1))'
        reject
        mv valid statement
    ) | tee "$work/verification.log"
done
