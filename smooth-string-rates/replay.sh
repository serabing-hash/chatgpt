#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${RATE_MATHLIB_READY:-}" ]]; then
  lake update
  lake exe cache get
  exec lake env env RATE_MATHLIB_READY=1 bash replay.sh
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
export LEAN_NUM_THREADS=2
ulimit -s 524288 || true
lean --version
mods=(Kernel104 Jump Phase Index Window Flow Uniform Sharp Physical Odd Polar Shoot4 Roots4 Rebuild Sturm4 Ranks4 Smooth4 Make4 Local4 Link4 Unit4 Lower4 Result4 Families4 ListCheck Explicit Contrast Squared)
if grep -Enw 'sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|nonrec' "${mods[@]/%/.lean}"; then exit 1;fi
checklean() {
  echo "Checking $1"
  lean -DwarningAsError=true -o "$1.olean" "$1.lean"
}
for mod in Kernel104 Jump Phase Index Window Flow Uniform Sharp Physical Odd Polar;do checklean "$mod";done
(checklean Smooth4; checklean Make4; checklean Local4) & job=$!
for mod in Shoot4 Roots4 Rebuild Sturm4 Ranks4; do checklean "$mod";done
wait "$job"
for mod in Link4 Unit4 Lower4 Result4 Families4 ListCheck Explicit Contrast Squared; do checklean "$mod";done
checklean Audit4 |tee ax.log
test "$(grep -c 'depends on axioms' ax.log)" -eq 28
if grep 'depends on axioms' ax.log |grep -vF '[propext, Classical.choice, Quot.sound]';then exit 1;fi
echo 'Clean source build and axiom audit PASS'
lean -DwarningAsError=true --run Recheck.lean "${mods[@]}"
sed 's/≤ 15\*s\^2 ∧/≤ 0*s^2 ∧/' Result4.lean > Mutation.lean
if cmp -s Mutation.lean Result4.lean; then exit 1; fi
if lean Mutation.lean >mutation.log 2>&1;then exit 1;fi
grep -m 1 -A 6 'error:' mutation.log
grep -q 'type mismatch' mutation.log
echo 'Negative control PASS (replacing 15 by 0 rejected)'
