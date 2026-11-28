"""Non-vacuity check for lean/KellyBinAlphaGeneral.lean: the Lean axioms, evaluated with the SAME conventions
(ranking = position function; relabel π P i = π.symm.trans (P i); AgreeOn; kellyBetter; kellySP over all P'
differing in one voter), on all 24^3 profiles and all agendas, for three rules:
  - Pareto rule:                        expected: everything holds except bqr
  - MacIntyre-Pattanaik Ex. 4 (CW else Pareto): expected: everything holds except binAlpha
  - two-round Copeland on the majority tournament:  expected: everything holds except kellySP
So dropping any one of bqr / binAlpha / kellySP leaves a satisfiable axiom set: the Lean hypotheses are not
contradictory on their own. (anon and neutral are checked on generators of S3 and S4; restrict is checked exactly:
all profiles that agree on S, i.e. induce the same order of S for every voter, get the same output.)"""
from itertools import permutations, product, combinations
A = range(4); V = range(3)
RANKS = list(permutations(A))                       # a ranking = position tuple pos[a]
AGENDAS = [frozenset(s) for k in range(1, 5) for s in combinations(A, k)]
PROFILES = list(product(RANKS, repeat=3))
def prefers(r, a, b): return r[a] < r[b]
def relabel(pi, P):                                 # π.symm.trans r : x ↦ r(π⁻¹ x)
    inv = {pi[a]: a for a in A}; return tuple(tuple(r[inv[x]] for x in A) for r in P)
def pareto(S, P): return frozenset(x for x in S if not any(all(prefers(r, y, x) for r in P) for y in S if y != x))
def maj(S, P, a, b): return sum(1 if prefers(r, a, b) else -1 for r in P) > 0
def mp4(S, P):
    for x in sorted(S):
        if all(maj(S, P, x, y) for y in S if y != x): return frozenset([x])
    return pareto(S, P)
def copeland(S, P):
    w = {a: sum(maj(S, P, a, b) for b in S if b != a) for a in S}; t = max(w.values())
    return frozenset(a for a in S if w[a] == t)
def w2(S, P): return copeland(copeland(S, P), P)
def kelly(r, Z, Y): return Z != Y and all(z == y or r[z] < r[y] for z in Z for y in Y)
GEN_PI = [(1, 0, 2, 3), (1, 2, 3, 0)]; GEN_SIG = [(1, 0, 2), (1, 2, 0)]
def check(F):
    T = {(S, P): F(S, P) for S in AGENDAS for P in PROFILES}
    ok = {k: True for k in ("sub", "nonempty", "restrict", "anon", "neutral", "bqr", "binAlpha", "kellySP")}
    seen = {}                                       # (S, each voter's induced order of S) -> output
    for (S, P), out in T.items():
        if not out <= S: ok["sub"] = False
        if not out: ok["nonempty"] = False
        key = (S, tuple(tuple(sorted(S, key=lambda a: r[a])) for r in P))
        if seen.setdefault(key, out) != out: ok["restrict"] = False
        for s in GEN_SIG:
            if T[(S, tuple(P[s[v]] for v in V))] != out: ok["anon"] = False
        for pi in GEN_PI:
            if T[(frozenset(pi[a] for a in S), relabel(pi, P))] != frozenset(pi[a] for a in out): ok["neutral"] = False
        if len(S) == 2 and len(out) != 1: ok["bqr"] = False
        if ok["binAlpha"] and len(S) >= 2:
            for y in S:
                for x in T[(S - {y}, P)]:
                    if T[(frozenset({x, y}), P)] == frozenset({x}) and not out <= T[(S - {y}, P)]:
                        ok["binAlpha"] = False
        if ok["kellySP"]:
            for i in V:
                for r2 in RANKS:
                    P2 = tuple(r2 if v == i else P[v] for v in V)
                    if kelly(P[i], T[(S, P2)], out): ok["kellySP"] = False; break
                if not ok["kellySP"]: break
    return ok
for name, F in (("Pareto rule", pareto), ("MP Example 4", mp4), ("two-round Copeland (majority)", w2)):
    ok = check(F)
    print(f"{name}: " + ", ".join(f"{k} {'PASS' if v else 'FAIL'}" for k, v in ok.items()), flush=True)
