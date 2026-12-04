#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 tools/examples.py --check certificates/counts.csv
lake build
for m in A297789Words A297789Counting A297789Extension A297789Growth A297789Upper A297789Dyadic A297789 A297789Parity A297789ParityOEIS A297789Oscillation; do
  lake env leanchecker "$m"
done
lake env lean verification/Axioms.lean
