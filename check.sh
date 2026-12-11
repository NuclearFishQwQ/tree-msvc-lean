#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN_PATH="$(mktemp -d "$PWD/.check-XXXXXXXX")"
export LEAN_PATH
lean --version
for name in Proof Branch Compose Gadget Formula Machine Primitives Time Verifier Triples Main; do
  echo "Checking $name.lean"
  lean -t 0 -DwarningAsError=true -o "$LEAN_PATH/$name.olean" "$name.lean"
done
echo "All 11 modules passed."
