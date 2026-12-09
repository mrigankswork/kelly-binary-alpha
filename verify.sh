#!/usr/bin/env bash
# Run every check of this folder. Tools can be overridden: CADICAL, CAKE_LPR, LRAT_CHECK. SKIP_LEAN=1 skips Lean.
set -euo pipefail
cd "$(dirname "$0")"
CAKE_LPR="${CAKE_LPR:-cake_lpr}"; LRAT_CHECK="${LRAT_CHECK:-lrat-check}"
fail() { echo "FAIL: $*"; exit 1; }

echo "== 1. shipped certificates (n = 3..10): checksums, cake_lpr, lrat-check, clause audit"
( cd certificates && for f in *.xz; do xz -dkf "$f"; done && shasum -a 256 -c SHA256SUMS >/dev/null ) || fail "checksums"
for cnf in certificates/n*_b*_k*.cnf; do
  s="${cnf%.cnf}"
  "$CAKE_LPR" "$cnf" "$s.lrat" | grep -q "s VERIFIED UNSAT" || fail "cake_lpr $s"
  "$LRAT_CHECK" "$cnf" "$s.lrat" | grep -qx "c VERIFIED" || fail "lrat-check $s"
  python3 sat/audit_cnf.py "$cnf" "$s.json" | grep -q "AUDIT PASSED" || fail "audit $s"
  echo "  $(basename "$s"): cake_lpr VERIFIED UNSAT, lrat-check VERIFIED, audit PASSED"
done

echo "== 2. the encoder reproduces the shipped CNFs exactly"
TMP="$(mktemp -d)"
for cnf in certificates/n*_b*_k*.cnf; do
  b=$(basename "$cnf" .cnf | sed -E 's/n[0-9]+_b([0-9]+)_k([0-9]+)/\1/'); k=$(basename "$cnf" .cnf | sed -E 's/n[0-9]+_b([0-9]+)_k([0-9]+)/\2/')
  pad=$(python3 -c "print(','.join(['0123','3210']*$k) or '-')")
  python3 sat/padcore.py "$b" 4 "$pad" bqr+binalpha+kellyswap --dimacs "$TMP/regen.cnf" >/dev/null
  cmp -s "$TMP/regen.cnf" "$cnf" || fail "regenerated CNF differs for $cnf"
  echo "  $(basename "$cnf"): identical"
done
rm -rf "$TMP"

echo "== 3. stabilization lemma (I_3 = I_4 up to renaming)"
python3 sat/stabilize_check.py 3 3 | tail -1
python3 sat/stabilize_check.py 4 3 | tail -1

echo "== 4. brute force, proof steps, independence"
python3 checks/check_proof_A.py | tail -3
python3 checks/witness_hnpz.py | head -3
python3 checks/check_mp_example4.py | tail -2
python3 checks/check_mp_example4.py --rule pareto | tail -3
python3 checks/check_axioms_nonvacuous.py | tail -4
python3 checks/bruteforce_f1.py 4 bqr+binalpha+kelly1 | tail -2

if [ "${SKIP_LEAN:-0}" != 1 ]; then
  echo "== 5. Lean"
  python3 -I scripts/lean_guard.py toolchain lean-toolchain
  python3 -I scripts/lean_guard.py scan lean/*.lean
  lake exe cache get >/dev/null
  # lake env lean only warns on sorry, so check the axiom report of each main theorem explicitly
  for f in KellyBinAlpha KellyBinAlphaGeneral; do
    out=$(lake env lean "lean/$f.lean")
    echo "$out"
    echo "$out" | python3 -I scripts/lean_guard.py axioms 1
  done
fi
echo "ALL CHECKS PASSED"
