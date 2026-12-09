#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
build_dir=$(mktemp -d)
cd "$source_dir"
export LEAN_PATH="$build_dir:$LEAN_PATH"
for module in \
  OMAStatements/S_oeis_a261690 OMAStatements/S_oeis_a342842 \
  OMAReductions/R_oeis_a342842_R1 LTSReverse/IntegerPowerBounds \
  LTSReverse/Shevelev LTSReverse/ShevelevCount LTSReverse/ShevelevSieve \
  LTSReverse/ShevelevAudit LTSReverse/ShevelevFinite LTSReverse/ShevelevPeriod \
  LTSReverse/ShevelevClock LTSReverse/ShevelevLarge LTSReverse/ShevelevResults \
  LTSReverse/ShevelevRows
do
  mkdir -p "$build_dir/$(dirname "$module")"
  lean -o "$build_dir/$module.olean" "$module.lean"
done
