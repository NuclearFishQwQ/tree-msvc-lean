#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN_PATH="$(mktemp -d "$PWD/.check-XXXXXXXX")"
export LEAN_PATH
lean --version
set -- Proof Branch Compose Gadget Formula Machine Primitives Time Verifier Triples Main \
  FiveShape FiveCenter FiveMetric FiveScan FiveTime DiameterFive FiveOrder
for name do
  echo "Checking $name.lean"
  lean -t 0 -DwarningAsError=true -o "$LEAN_PATH/$name.olean" "$name.lean"
done
echo "All $# modules passed."
