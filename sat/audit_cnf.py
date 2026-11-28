"""Independent clause-by-clause audit of a CNF for Theorem A' (written separately from padcore.py / general_methods.py).

Input: a DIMACS CNF and a JSON variable map  var -> [profile, Y]  where profile is "o1/o2/.../on" (each oi a linear
order of the agenda, best first, as a digit string) and Y a digit string (a nonempty subset of the agenda).
Intended meaning:  var is true  <=>  F(profile) = Y.

For a method F on ALL n-voter profiles (any agenda S ⊆ {0..K-1}) that is anonymous, neutral and satisfies bqr, binary
alpha and Kelly-SP, the assignment "var := [F(profile) = Y]" must satisfy every clause. This script checks that every
clause is one of these VALID forms (so UNSAT of the CNF, checked separately by LRAT, proves that no such F exists):
  nonempty   (v1 ∨ ... ∨ vr), one profile M, listing every nonempty subset of X(M) invariant under M's stabilizer
             (neutrality + anonymity force F(M) to be such a subset)
  atmostone  (¬(M,Y1) ∨ ¬(M,Y2)), Y1 ≠ Y2
  bqr        (¬(M,Y)), |X(M)| = 2, nonzero margin, |Y| ≠ 1
  kelly      (¬(M1,Y1) ∨ ¬(M2,Y2)): some voter with true order A in M1 misreports B (an ADJACENT TRANSPOSITION of A
             unless --any-misreport), giving N = M1 - A + B, and some relabelling t with t(M2) = N has
             t(Y2) strictly Kelly-better than Y1 for A (z = y or z above y for all z in t(Y2), y in Y1; t(Y2) ≠ Y1);
             or the same with the roles of the two literals swapped
  binalpha   (¬(Q,Zq) ∨ ¬(D,{d}) ∨ (M,Y1) ∨ ... ∨ (M,Yr)): for some y in X(M), relabellings t1 with t1(Q) = M - y
             and t2 with t2(D) = M|{x,y}, x := t2(d), Z := t1(Zq): x in Z, and the Yi include every
             stabilizer-invariant nonempty Y ⊆ Z
Neutrality is used only through relabellings t of {0..K-1}; anonymity only through profiles being multisets.
It also checks that all profiles have the same number n of voters and that the variable map is injective, and it parses
DIMACS strictly: one clause per line ending in a single 0, no embedded 0, no empty clause, no unknown variable, and
the p-line's clause count must match (any violation aborts the audit).

usage: python3 audit_cnf.py f.cnf f.json [--any-misreport] [--K 4]
"""
import itertools, json, sys
from collections import Counter


def main():
    cnf, vm = sys.argv[1], sys.argv[2]
    anymis = "--any-misreport" in sys.argv
    K = int(sys.argv[sys.argv.index("--K") + 1]) if "--K" in sys.argv else 4
    T = list(itertools.permutations(range(K)))          # relabellings t: candidate c -> t[c]

    raw = json.load(open(vm))
    meaning = {}
    for v, (p, y) in raw.items():
        M = tuple(sorted(tuple(int(ch) for ch in o) for o in p.split("/")))
        meaning[int(v)] = (M, frozenset(int(ch) for ch in y))
    assert len(set(meaning.values())) == len(meaning), "variable map not injective"
    ns = {len(M) for M, _ in meaning.values()}
    assert len(ns) == 1, f"profiles with different numbers of voters: {ns}"
    n = ns.pop()
    for M, Y in meaning.values():
        X = set(M[0])
        assert all(sorted(o) == sorted(X) and len(o) == len(X) for o in M), "not a profile of linear orders"
        assert Y and Y <= X, "Y must be a nonempty subset of the agenda"

    def relabel(t, P):
        return tuple(sorted(tuple(t[c] for c in o) for o in P))

    def restrict(P, S):
        S = set(S)
        return tuple(sorted(tuple(c for c in o if c in S) for o in P))

    profiles = {M for M, _ in meaning.values()}
    orbit = {}                                           # image profile -> list of (M, t) with relabel(t, M) == image
    for M in profiles:
        for t in T:
            orbit.setdefault(relabel(t, M), []).append((M, t))

    inv_cache = {}
    def invariant_subsets(M):
        if M not in inv_cache:
            X = sorted(M[0]); st = [t for t in T if relabel(t, M) == M]
            inv_cache[M] = {frozenset(Y) for r in range(1, len(X) + 1) for Y in itertools.combinations(X, r)
                            if all(frozenset(t[c] for c in Y) == frozenset(Y) for t in st)}
        return inv_cache[M]

    def margin(P, a, b):
        return sum(1 if o.index(a) < o.index(b) else -1 for o in P)

    def kelly_better(Z, Y, A):
        pos = {c: i for i, c in enumerate(A)}
        return Z != Y and all(z == y or pos[z] < pos[y] for z in Z for y in Y)

    def misreports(A):
        if anymis:
            return [B for B in itertools.permutations(A) if B != A]
        return [A[:i] + (A[i + 1], A[i]) + A[i + 2:] for i in range(len(A) - 1)]

    kcache = {}
    def kelly_ok(M1, Y1, M2, Y2):
        """valid Kelly clause with sincere profile M1 (value Y1) and deviation profile ~ M2 (value Y2)."""
        key = (M1, M2)
        if key not in kcache:
            ways = []                                    # (A, t): t(M2) = M1 - A + B
            for A in set(M1):
                rest = list(M1); rest.remove(A)
                for B in misreports(A):
                    N = tuple(sorted(rest + [B]))
                    for (M, t) in orbit.get(N, []):
                        if M == M2:
                            ways.append((A, t))
            kcache[key] = ways
        return any(kelly_better(frozenset(t[c] for c in Y2), Y1, A) for A, t in kcache[key])

    def canon(P):
        return min(relabel(t, P) for t in T)

    restr_index = {}                                     # canonical form of M - y -> [(M, y)]
    for M in profiles:
        if len(M[0]) >= 3:
            for y in M[0]:
                restr_index.setdefault(canon(restrict(M, [c for c in M[0] if c != y])), []).append((M, y))

    def binalpha_ok(negs, poss):
        """with positives: they name M. Without positives: search every profile M of the map (the clause then says
        that no stabilizer-invariant Y ⊆ Z exists, so the two negated facts cannot both hold)."""
        Ms = {meaning[v][0] for v in poss}
        if len(Ms) > 1 or len(negs) != 2:
            return False
        Ys = {meaning[v][1] for v in poss}
        for (Q, Zq), (D, Dd) in itertools.permutations([meaning[v] for v in negs]):
            if len(Dd) != 1 or len(D[0]) != 2:
                continue
            cands = [(M, y) for (M, y) in restr_index.get(canon(Q), []) if not Ms or M in Ms]
            for M, y in cands:
                X = sorted(M[0])
                MY = restrict(M, [c for c in X if c != y])
                for (Mq, t1) in orbit.get(MY, []):
                    if Mq != Q:
                        continue
                    Z = frozenset(t1[c] for c in Zq)
                    for x in X:
                        if x == y or x not in Z:
                            continue
                        for (Md, t2) in orbit.get(restrict(M, [x, y]), []):
                            if Md == D and frozenset(t2[c] for c in Dd) == frozenset([x]):
                                if {Y for Y in invariant_subsets(M) if Y <= Z} <= Ys:
                                    return True
        return False

    stats, bad = Counter(), []
    header, nclauses = None, 0
    with open(cnf) as f:
        for line in f:
            toks = line.split()
            if not toks or toks[0] == "c":
                continue
            if toks[0] == "p":
                assert header is None and len(toks) == 4 and toks[1] == "cnf", f"bad header: {line!r}"
                header = (int(toks[2]), int(toks[3]))
                continue
            # strict DIMACS: exactly one clause per line, terminated by a single 0, no 0 anywhere else, no empty
            # clause, every variable known (a solver reads "-1 0 -2 0" as two clauses; reject it here)
            assert header is not None, "clause before the p-line"
            assert toks[-1] == "0" and "0" not in toks[:-1] and len(toks) >= 2, f"malformed clause line: {line!r}"
            lits = [int(x) for x in toks[:-1]]
            assert all(abs(l) in meaning for l in lits), f"unknown variable in {lits}"
            nclauses += 1
            negs = [-l for l in lits if l < 0]; poss = [l for l in lits if l > 0]
            kind = None
            if not negs:
                Ms = {meaning[v][0] for v in poss}
                if len(Ms) == 1 and invariant_subsets(next(iter(Ms))) <= {meaning[v][1] for v in poss}:
                    kind = "nonempty"
            elif not poss and len(negs) == 1:
                M, Y = meaning[negs[0]]
                if len(M[0]) == 2 and margin(M, *M[0]) != 0 and len(Y) != 1:
                    kind = "bqr"
                elif kelly_ok(M, Y, M, Y):
                    kind = "kelly"
            elif not poss and len(negs) == 2:
                (M1, Y1), (M2, Y2) = meaning[negs[0]], meaning[negs[1]]
                if M1 == M2 and Y1 != Y2:
                    kind = "atmostone"
                elif kelly_ok(M1, Y1, M2, Y2) or kelly_ok(M2, Y2, M1, Y1):
                    kind = "kelly"
            if kind is None and negs and binalpha_ok(negs, poss):
                kind = "binalpha" if poss else "binalpha(no admissible F(P))"
            if kind is None:
                bad.append(lits)
            else:
                stats[kind] += 1
    assert header is not None and header[1] == nclauses, f"p-line says {header} but the file has {nclauses} clauses"
    assert header[0] >= max(meaning), "p-line declares fewer variables than the map"
    print(f"n = {n} voters, K = {K}, {len(meaning)} variables, {len(profiles)} profiles; "
          f"misreports: {'any' if anymis else 'adjacent transpositions only'}")
    print("clauses by axiom:", dict(stats))
    if bad:
        print(f"AUDIT FAILED: {len(bad)} clauses are not valid axiom instances, e.g. {bad[:3]}")
        sys.exit(1)
    print(f"AUDIT PASSED: all {sum(stats.values())} clauses are valid instances of the axioms at n = {n}")


if __name__ == "__main__":
    main()
