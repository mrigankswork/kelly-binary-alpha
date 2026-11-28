"""Check MacIntyre-Pattanaik (1981) Example 4 in the setting of Theorem A' (strict ballots, n = 3, 4 candidates).

Rule: F(P, S) = {Condorcet winner of S} if one exists, else the Pareto-undominated alternatives of S.
MP show (for strict orderings) that this rule is strictly non-manipulable under Kelly's extension.
We check by brute force: anonymity/neutrality hold by construction; bqr; Kelly-SP against every single-voter misreport
(every agenda); and binary alpha (HNPZ). Expected: Kelly-SP holds, binary alpha fails.
With --rule pareto: the Pareto rule (Feldman 1979; Bandyopadhyay, JET 1983). Expected: Kelly-SP and binary alpha
hold, bqr fails.
"""
from itertools import permutations, combinations, product

X = range(4)
RANKS = list(permutations(X))                      # a ranking lists candidates best-first
POS = [{c: r.index(c) for c in X} for r in RANKS]
AGENDAS = [frozenset(s) for k in range(1, 5) for s in combinations(X, k)]
n = 3


import sys
RULE = sys.argv[sys.argv.index("--rule") + 1] if "--rule" in sys.argv else "mp4"


def pareto(prof, S):
    return frozenset(x for x in S if not any(all(POS[v][y] < POS[v][x] for v in prof) for y in S if y != x))


def F(prof, S):
    if RULE == "pareto":                          # Bandyopadhyay (JET 1983), Feldman (1979): the Pareto rule
        return pareto(prof, S)
    S = sorted(S)
    for x in S:
        if all(sum(POS[v][x] < POS[v][y] for v in prof) * 2 > n for y in S if y != x):
            return frozenset([x])
    return pareto(prof, S)


def kelly_better(Z, Y, pos):                      # Z >_K Y for a voter with positions pos
    return Z != Y and all(pos[z] <= pos[y] for z in Z for y in Y)


profiles = list(product(range(24), repeat=n))
table = {(p, S): F(p, S) for p in profiles for S in AGENDAS}

bqr_ok = all(len(table[(p, S)]) == 1 for p in profiles for S in AGENDAS if len(S) == 2)

kelly_viol = None
for p in profiles:
    for i in range(n):
        for lie in range(24):
            if lie == p[i]:
                continue
            q = p[:i] + (lie,) + p[i + 1:]
            for S in AGENDAS:
                if kelly_better(table[(q, S)], table[(p, S)], POS[p[i]]):
                    kelly_viol = (p, i, lie, sorted(S)); break
            if kelly_viol: break
        if kelly_viol: break
    if kelly_viol: break

alpha_viol = None
for p in profiles:
    for S in AGENDAS:
        if len(S) < 3:
            continue
        for y in S:
            T = S - {y}
            for x in table[(p, T)]:
                if table[(p, frozenset([x, y]))] == frozenset([x]) and not table[(p, S)] <= table[(p, T)]:
                    alpha_viol = ([RANKS[v] for v in p], sorted(S), y, x, sorted(table[(p, S)]), sorted(table[(p, T)]))
                    break
            if alpha_viol: break
        if alpha_viol: break
    if alpha_viol: break

print("bqr:", "PASS" if bqr_ok else "FAIL")
print("Kelly-SP (all single-voter misreports, all agendas):", "PASS" if kelly_viol is None else f"FAIL {kelly_viol}")
print("binary alpha:", "PASS" if alpha_viol is None else f"FAIL, e.g. profile {alpha_viol[0]}, S={alpha_viol[1]}, "
      f"y={alpha_viol[2]}, x={alpha_viol[3]}: F(S)={alpha_viol[4]} not within F(S-y)={alpha_viol[5]}")
