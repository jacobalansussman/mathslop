#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
audit="$(mktemp)"
trap 'rm -f "$audit"' EXIT
lake env lean Audit.lean > "$audit"
cat "$audit"
if grep -Eq 'sorryAx|ofReduceBool' "$audit"; then exit 1; fi
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide)([^[:alnum:]_]|$)' Solution.lean; then exit 1; fi
lake env leanchecker Solution
if [ "${1:-}" = "--comparator" ]; then lake comparator; fi
