"""Theorem A for majoritarian methods with a FIXED odd number n of voters: realizability of the proof's Kelly steps.

A majoritarian method with n voters is F(S, majority tournament of the profile restricted to S). The human proof of
Theorem A (WRITEUP §3.1) uses bqr, neutrality, binary alpha and these single-edge Kelly-SP steps:

  (ii-6)  agenda {0,1,2}: L = {0>1, 0>2, 1>2}, reverse 0>2 -> C3; outcome {0,1,2} vs F(L) = {2}
  (i-5)   agenda {0,1,2,3}: T*, reverse 0>1 -> T1; F(T1) in {{1}, {0,2,3}, {0,1,2,3}} vs F(T*) = {3}
  (i-6)   agenda {0,1,2,3}: T*, reverse 2>3 -> T2; F(T2) in {{2}, {0,1,3}, {0,1,2,3}} vs F(T*) = {0} (and {3}, the
          referee's shorter variant)
  (i-7)   agenda {0,1,2,3}: T*, reverse 0>2 -> T3; {0,1} vs F(T*) = {0,3}

For fixed n each step is valid only if it is REALIZABLE: there must be an n-voter profile whose majority tournament
on the agenda is T, containing a voter whose sincere ranking R puts a above b and makes Z >_Kelly Y, and a misreport
R' of that voter after which the majority tournament on the agenda is exactly T with a>b reversed. (The rule must
also be defined on every tournament the proof uses, i.e. each must be realizable with n voters; checked too.)

Method:
1. Enumerate the margin vectors reachable by n - 1 voters (sumset over the 24 rankings), keeping one witness
   multiset per vector.
2. For each instance search over R and R'.
3. Re-verify every witness profile independently from scratch: majority tournaments, flip, Kelly comparison.

usage: python3 realize_A_fixed_n.py [n ...]      (default 3 5 7 9 11)
"""
import itertools, sys

C = range(4)
PAIRS = list(itertools.combinations(C, 2))
RANKS = list(itertools.permutations(C))
POS = {r: {c: r.index(c) for c in C} for r in RANKS}


def vote(r):                              # +1 if r ranks the smaller-labelled candidate of the pair first
    return tuple(1 if POS[r][a] < POS[r][b] else -1 for a, b in PAIRS)


def reachable(m):
    """margin vector -> one multiset (tuple of rankings) of m voters realizing it."""
    cur = {(0,) * 6: ()}
    for _ in range(m):
        nxt = {}
        for v, ms in cur.items():
            for r in RANKS:                         # sums do not depend on order; one witness per vector
                w = tuple(x + y for x, y in zip(v, vote(r)))
                if w not in nxt:
                    nxt[w] = ms + (r,)
        cur = nxt
    return cur


def tour(edges):                           # set of (winner, loser) -> sign vector over PAIRS
    return {p: (1 if (p[0], p[1]) in edges else -1 if (p[1], p[0]) in edges else 0) for p in PAIRS}


def majority(profile, S):
    out = set()
    for a, b in itertools.combinations(sorted(S), 2):
        m = sum(1 if POS[r][a] < POS[r][b] else -1 for r in profile)
        if m == 0:
            return None
        out.add((a, b) if m > 0 else (b, a))
    return out


def kelly(Z, Y, r):
    return Z != Y and all(z == y or POS[r][z] < POS[r][y] for z in Z for y in Y)


TSTAR = {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)}
L = {(0, 1), (0, 2), (1, 2)}
def flip(T, a, b): return (T - {(a, b)}) | {(b, a)}
F = frozenset
INSTANCES = [   # (name, agenda, T, (a, b) edge reversed, Y = outcome at T, Z = outcome after reversal)
    ("ii-6", F({0, 1, 2}), L, (0, 2), F({2}), F({0, 1, 2})),
] + [("i-5 F(T1)=" + str(sorted(Z)), F(C), TSTAR, (0, 1), F({3}), Z) for Z in (F({1}), F({0, 2, 3}), F(C))] \
  + [("i-6 F(T2)=" + str(sorted(Z)), F(C), TSTAR, (2, 3), F({0}), Z) for Z in (F({2}), F({0, 1, 3}), F(C))] \
  + [("i-6' F(T2)=" + str(sorted(Z)) + " vs {3}", F(C), TSTAR, (2, 3), F({3}), Z) for Z in (F({2}), F({0, 1, 3}), F(C))] \
  + [("i-7", F(C), TSTAR, (0, 2), F({0, 3}), F({0, 1}))]
TOURS = {"T*": (F(C), TSTAR), "T1": (F(C), flip(TSTAR, 0, 1)), "T2": (F(C), flip(TSTAR, 2, 3)),
         "T3": (F(C), flip(TSTAR, 0, 2)), "L": (F({0, 1, 2}), L), "C3": (F({0, 1, 2}), flip(L, 0, 2))}


def find(inst, reach):
    name, S, T, (a, b), Y, Z = inst
    Tp = flip(T, a, b)
    pairs_S = [i for i, p in enumerate(PAIRS) if p[0] in S and p[1] in S]
    sT, sTp = tour(T), tour(Tp)
    for R in RANKS:
        if not (POS[R][a] < POS[R][b] and kelly(Z, Y, R)):
            continue
        for Rp in RANKS:
            if POS[Rp][a] < POS[Rp][b]:
                continue
            vR, vRp = vote(R), vote(Rp)
            for m, Q in reach.items():
                if all((m[i] + vR[i]) * sT[PAIRS[i]] > 0 and (m[i] + vRp[i]) * sTp[PAIRS[i]] > 0 for i in pairs_S):
                    return R, Rp, Q
    return None


def verify(inst, R, Rp, Q, n):
    name, S, T, (a, b), Y, Z = inst
    P, Pp = Q + (R,), Q + (Rp,)
    return (len(P) == n and majority(P, S) == T and majority(Pp, S) == flip(T, a, b)
            and POS[R][a] < POS[R][b] and kelly(Z, Y, R))


w = lambda r: "".join(map(str, r))
ns = [int(x) for x in sys.argv[1:]] or [3, 5, 7, 9, 11]
verdicts = {}
for n in ns:
    reach = reachable(n - 1)
    reach_n = {tuple(x + y for x, y in zip(m, vote(r))) for m in reach for r in RANKS}
    print(f"=== n = {n} ({len(reach)} margin vectors reachable by {n - 1} voters)")
    tours_ok = True
    for tn, (S, T) in TOURS.items():        # the rule must be defined there: tournament realizable with n voters
        idx = [i for i, p in enumerate(PAIRS) if p[0] in S and p[1] in S]
        ok_t = any(all(m[i] * tour(T)[PAIRS[i]] > 0 for i in idx) for m in reach_n)
        tours_ok &= ok_t
    print(f"  tournaments T*, T1, T2, T3, L, C3 all realizable with {n} voters: {tours_ok}")
    res = {}
    for inst in INSTANCES:
        found = find(inst, reach)
        if found is None:
            res[inst[0]] = False; print(f"  {inst[0]}: NOT realizable"); continue
        R, Rp, Q = found; res[inst[0]] = verify(inst, R, Rp, Q, n)
        print(f"  {inst[0]}: realizable; re-verified {res[inst[0]]}; manipulator {w(R)} -> {w(Rp)}; "
              f"others {' '.join(w(r) for r in Q)}")
    route_long = [k for k in res if k == "ii-6" or k.startswith("i-5") or k.startswith("i-6 ") or k == "i-7"]
    route_short = [k for k in res if k == "ii-6" or k.startswith("i-6") or k == "i-7"]
    ok_long, ok_short = tours_ok and all(res[k] for k in route_long), tours_ok and all(res[k] for k in route_short)
    verdicts[n] = ok_long or ok_short
    print(f"  => n = {n}: proof route of WRITEUP/Lean: {'complete' if ok_long else 'gap'}; "
          f"shorter route (step 6 twice): {'complete' if ok_short else 'gap'}")
print("SUMMARY: Theorem A for majoritarian methods with exactly n voters:",
      ", ".join(f"n={n}: {'HOLDS' if v else 'not shown'}" for n, v in verdicts.items()))
