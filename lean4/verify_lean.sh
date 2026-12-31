#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

if ! command -v lake >/dev/null 2>&1; then
  if [ -n "${ELAN_HOME:-}" ] && [ -x "$ELAN_HOME/bin/lake" ]; then
    export PATH="$ELAN_HOME/bin:$PATH"
  elif [ -x "$HOME/.elan/bin/lake" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi

echo "=== Toolchain ==="
lean --version

echo "=== [1/4] Forbidden-construct scan ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|lcProof|sorryAx|ofReduceBool|trustCompiler|opaque|partial|set_option)\b' SantaClausGap/ SantaClausGap.lean; then
  echo "FAIL: forbidden or suspicious construct detected" >&2
  exit 1
fi
echo "OK: zero forbidden constructs"

echo "=== [2/4] Clean build of SantaClausGap ==="
rm -rf .lake/build/lib/lean/SantaClausGap* .lake/build/ir/SantaClausGap*
lake build SantaClausGap

echo "=== [3/4] Independent statement & axiom check (SantaClausGap/Verify.lean) ==="
AXIOM_OUT="$(lake env lean SantaClausGap/Verify.lean)"
echo "$AXIOM_OUT"
for thm in \
  SantaClausGap.santa_claus_clp_gap_radical \
  SantaClausGap.santa_claus_clp_gap_decimal \
  SantaClausGap.santa_claus_clp_gap_25_8 \
  SantaClausGap.santa_claus_clp_gap_319_102 \
  SantaClausGap.santa_claus_clp_gap_R_bounds; do
  if ! echo "$AXIOM_OUT" | grep -q "'${thm}' depends on axioms: \[propext, Classical.choice, Quot.sound\]"; then
    echo "FAIL: unexpected or missing axiom line for ${thm}" >&2
    exit 1
  fi
done
echo "OK: all 5 public theorems depend only on [propext, Classical.choice, Quot.sound]"

echo "=== [4/4] Independent kernel replay (leanchecker) ==="
lake env leanchecker SantaClausGap.MainTheorem
echo "PASS: all Lean 4 kernel checks succeeded."
