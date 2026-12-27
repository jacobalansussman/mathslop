#!/bin/sh
# Run in a fresh unpacked distribution. No network except in the full mode.
set -eu
cd "$(dirname "$0")"
case "${1:-offline}" in
  offline|views|full|integrity) ;;
  *) echo 'Usage: sh verify.sh [offline|views|full|integrity]' >&2; exit 2 ;;
esac
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
if sys.version_info < (3,10) or not __debug__:
    sys.exit('Use Python 3.10 or newer with assertions enabled.')
for manifest in [Path('SHA256SUMS'),Path('lean/ORIGINAL.sha256')]:
    entries = manifest.read_text(encoding='utf8').splitlines()
    for line in entries:
        digest,name = line.split('  ',1)
        p = manifest.parent / name
        if '..' in p.parts or p.is_absolute() or p.is_symlink() or sha256(p.read_bytes()).hexdigest()!=digest:
            sys.exit(f'Integrity check failed for {name}')
    print(f'PASS  {manifest} ({len(entries)} files)')
PY
case "${1:-offline}" in
  integrity) exit 0 ;;
  offline) sh checks/check.sh ;;
  views)
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    python3 checks/extract_views.py > "$tmp/Views.lean"
    "${LEAN:-lean}" --version
    "${LEAN:-lean}" "$tmp/Views.lean"
    echo 'PASS  Isolated view equivalence and transfer only' ;;
  full)
    sh checks/check.sh
    cd lean
    lean --version
    lake --version
    sh check.sh
    git -C .lake/packages/mathlib rev-parse HEAD
    lake env lean CompareGame.lean
    echo 'PASS  Project replay and additional neighbor-view comparison completed' ;;
esac
