#!/usr/bin/env bash
# Development sources only. Keep the two prover trees out of the scored root.
set -euo pipefail
p=submissions/final/packed674
stage="$PWD/.lake/674work"
mkdir -p "$stage/inputs"
git -C "${BASE_REPO:-.lake/upstream}" archive ce3abc6515a8e818858b22dbd99c5a7c0316f843 submissions/final > "$stage/inputs/base.tar"
git archive 3d5149fbee10d5ccc9f4071c217c8fde5c576aea submissions/final/prover-src > "$stage/inputs/encoder.tar"
(cd "$stage/inputs" && sha256sum --check "$OLDPWD/$p/inputs.sha256")
tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --exclude=__pycache__ \
  -cf - "$p" -C "$stage" inputs | gzip -n > "$stage/packed674-dev.tar.gz"
sha256sum "$stage/packed674-dev.tar.gz"
