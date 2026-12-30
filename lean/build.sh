#!/bin/sh
# Builds the Lean proof. The large data files are built one at a time to limit the memory.
set -e
cd "$(dirname "$0")"
lake exe cache get
for f in ThreeWell/Cert/Boxes*.lean; do
  m=$(basename "$f" .lean)
  echo "== $m"
  lake build "ThreeWell.Cert.$m"
done
lake build
lake env lean Check.lean
