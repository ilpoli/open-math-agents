#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
finite=$(cd "${1:?Pass the FiniteDistortion source directory}" && pwd)
density=$(cd "${2:?Pass the pinned density library checkout}" && pwd)
cd "$density"
[[ $(git rev-parse HEAD) = c2e1f71e5ac8f54292d633cda70d23853c4e2c42 ]]
lake build CollatzPosDens.Main.EndpointNotThreeDvd
dep_path=$(lake env printenv LEAN_PATH)
compiler=$(lake env lean --print-prefix)/bin/lean
out=$(mktemp -d)
export LEAN_PATH="$out:$dep_path"
cd "$finite"
for module in PostTypes Transport PostComplete; do
  "$compiler" -o "$out/$module.olean" "$module.lean"
done
cd "$src"
for module in RootThree Harmonic Rigidity HarmonicComplete Triple Clocks Barrier Count; do
  "$compiler" -o "$out/$module.olean" "$module.lean"
done
