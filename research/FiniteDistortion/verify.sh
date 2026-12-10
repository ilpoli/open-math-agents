#!/usr/bin/env bash
set -euo pipefail

src=$(cd "$(dirname "$0")" && pwd)
density=$(cd "${1:?Pass the path to the pinned CollatzPositiveDensity checkout}" && pwd)
expected=c2e1f71e5ac8f54292d633cda70d23853c4e2c42
actual=$(git -C "$density" rev-parse HEAD)
if [[ "$expected" != "$actual" ]]; then
  echo "Expected density-library revision $expected, found $actual" >&2
  exit 1
fi

cd "$density"
lake build CollatzPosDens.Main.EndpointNotThreeDvd
dep_path=$(lake env printenv LEAN_PATH)
compiler=$(lake env lean --print-prefix)/bin/lean
out=$(mktemp -d)
export LEAN_PATH="$out:$dep_path"
cd "$src"
for module in ExactTarget Packing Finite Gain Words Endpoint Complete ShellTypes Compression Shell PostTypes Transport PostComplete ShellCount ThinShell Results; do
  "$compiler" -o "$out/$module.olean" "$module.lean"
done
