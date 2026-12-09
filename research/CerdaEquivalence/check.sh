#!/usr/bin/env bash
set -eu
src="$(cd "$(dirname "$0")" && pwd)"
fc="${1:?pass the formal-conjectures checkout path}"
cd "$fc"
base="$(lake env printenv LEAN_PATH)"
out="$(mktemp -d)"
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
export LEAN_PATH="$out:$base"
for mod in OMAStatements/S_oeis_a401314 OMAStatements/S_oeis_a324037 OMAReductions/R_oeis_a401314_R1 OMAReductions/R_oeis_a401314_R2 OMAReductions/R_oeis_a401314_R3 Cerda CerdaProgressions; do
  lake env lean --version >/dev/null
  "$(lean --print-prefix)/bin/lean" -R "$src" -o "$out/$mod.olean" "$src/$mod.lean"
done
