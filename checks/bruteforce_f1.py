"""Independent brute-force check of the F1 K=4 impossibilities (no SAT, no sclib).

Enumerates every neutral majoritarian choice function on tournaments with at most K nodes (determined by its values on
isomorphism-class representatives; neutrality forces automorphism-invariant values) and checks the axioms directly
on every labelled tournament. Canonical representatives use a different method from sclib (min adjacency bitstring).
"""
import itertools, sys

def tours(k):
    pairs = list(itertools.combinations(range(k), 2))
    for bits in range(1 << len(pairs)):
        yield frozenset((a, b) if not (bits >> i) & 1 else (b, a) for i, (a, b) in enumerate(pairs))

def key(T, order):            # adjacency bitstring of T under node order `order`
    k = len(order); pos = {v: i for i, v in enumerate(order)}
    return tuple(int((order[i], order[j]) in T) for i in range(k) for j in range(k) if i != j)

def rep_and_map(T, nodes):
    """(representative key, bijection nodes -> 0..k-1) minimising the bitstring."""
    best = None
    for perm in itertools.permutations(nodes):
        kk = key(T, perm)
        if best is None or kk < best[0]:
            best = (kk, {v: i for i, v in enumerate(perm)})
    return best

K = int(sys.argv[1]); AXIOMS = set(sys.argv[2].split("+"))
classes = {}                   # (k, repkey) -> list of allowed sets (in 0..k-1 labels of the rep ordering)
labelled = {}                  # k -> list of labelled tournaments on 0..k-1
for k in range(1, K + 1):
    labelled[k] = list(tours(k))
    for T in labelled[k]:
        rk, mp = rep_and_map(T, tuple(range(k)))
        classes.setdefault((k, rk), None)
def rep_tournament(k, rk):
    return frozenset((i, j) for idx, (i, j) in enumerate((i, j) for i in range(k) for j in range(k) if i != j) if rk[idx])
for (k, rk) in list(classes):
    Trep = rep_tournament(k, rk)
    auts = [p for p in itertools.permutations(range(k)) if frozenset((p[a], p[b]) for a, b in Trep) == Trep]
    sets = [frozenset(c) for r in range(1, k + 1) for c in itertools.combinations(range(k), r)]
    classes[(k, rk)] = [Y for Y in sets if all(frozenset(p[y] for y in Y) == Y for p in auts)]
keys = sorted(classes)

def F(assign, T, nodes):
    rk, mp = rep_and_map(T, tuple(sorted(nodes)))
    inv = {i: v for v, i in mp.items()}
    return frozenset(inv[y] for y in assign[(len(nodes), rk)])

def prefers(R, a, b): return R.index(a) < R.index(b)
def kelly_better(Yp, Y, R):   # Yp strictly Kelly-preferred to Y under linear R
    return Yp != Y and all(x == y or prefers(R, x, y) for x in Yp for y in Y)

def ok(assign):
    for k in range(2, K + 1):
        for T in labelled[k]:
            FT = F(assign, T, range(k))
            if k == 2 and "bqr" in AXIOMS and len(FT) != 1: return False
            for y in range(k):
                rest = [v for v in range(k) if v != y]
                Fm = F(assign, frozenset(e for e in T if y not in e), rest)
                for x in Fm:
                    two = F(assign, frozenset(e for e in T if set(e) == {x, y}), [x, y])
                    if two == frozenset([x]):
                        if "binalpha" in AXIOMS and not FT <= Fm: return False
                        if "gamma" in AXIOMS and x not in FT: return False
            if "kelly1" in AXIOMS and k >= 3:
                for (a, b) in T:
                    Tp = T - {(a, b)} | {(b, a)}
                    FTp = F(assign, Tp, range(k))
                    for R in itertools.permutations(range(k)):
                        if prefers(R, a, b) and kelly_better(FTp, FT, R): return False
    return True

count = 0
for vals in itertools.product(*[classes[kk] for kk in keys]):
    if ok(dict(zip(keys, vals))):
        count += 1
print(f"K={K} axioms={sorted(AXIOMS)}: {count} neutral majoritarian functions satisfy all (out of "
      f"{__import__('math').prod(len(classes[kk]) for kk in keys)} candidates)")
