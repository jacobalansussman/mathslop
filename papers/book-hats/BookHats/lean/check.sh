#!/bin/sh
# Run from a machine with Elan, Git and working access to Mathlib.
set -eu
cd "$(dirname "$0")"
lake update
lake exe cache get
lake build Book
lake env lean Audit.lean
lake env lean -s 65536 --run Replay.lean
