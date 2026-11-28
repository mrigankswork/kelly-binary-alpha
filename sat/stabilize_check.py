"""Computational check of the stabilization lemma for reversed-pair pads.

I_k := padcore's CNF with b free voters and pad k x (0123, 3210), i.e. n = b + 2k voters. Its domain D_k consists of the
profiles P + k{s, rev s} (P any b-voter profile on agenda S, s any linear order of S).
Lemma (WRITEUP §3.5): if k > (b+1)/2, then phi(M) = M + {s, rev s} (s, rev s the unique reversed pair occurring
>= k times in M) is a bijection D_k -> D_{k+1} commuting with relabelling and restriction, preserving margins and the
single-voter misreport relation; so I_k and I_{k+1} are the same CNF up to renaming variables.

This script builds I_k and I_{k+1}, maps every variable (M, Y) of I_k to (rep(phi(M)), t(Y)) and checks that
  (1) the variable map is a bijection onto I_{k+1}'s variables, and
  (2) the image of I_k's clause multiset equals I_{k+1}'s clause multiset exactly.
usage: python3 stabilize_check.py b k
"""
import itertools, sys
from collections import Counter

import padcore


def main():
    b, k = int(sys.argv[1]), int(sys.argv[2])
    K = 4
    perms = list(itertools.permutations(range(K)))
    pad = lambda j: [(0, 1, 2, 3), (3, 2, 1, 0)] * j
    nv1, C1, var1, i1 = padcore.build(b, K, pad(k), {"bqr", "binalpha", "kellyswap"}, log=lambda s: None)
    nv2, C2, var2, i2 = padcore.build(b, K, pad(k + 1), {"bqr", "binalpha", "kellyswap"}, log=lambda s: None)

    def apply(t, P):
        return tuple(sorted(tuple(t[c] for c in o) for o in P))

    def phi(M):
        cnt = Counter(M)
        X = sorted(M[0])
        if len(X) == 1:
            return tuple(sorted(M + (M[0], M[0])))
        pairs = {frozenset([o, o[::-1]]) for o in cnt if cnt[o] >= k and cnt[o[::-1]] >= k}
        assert len(pairs) == 1, f"pad pair not unique in {M}"
        s, r = sorted(next(iter(pairs)))
        return tuple(sorted(M + (s, r)))

    vmap = {}
    for (M, Y), v in var1.items():
        N = phi(M)
        rep = min(apply(t, N) for t in perms)
        t = next(t for t in perms if apply(t, N) == rep)
        key = (rep, frozenset(t[c] for c in Y))
        assert key in var2, f"image variable missing: {key}"
        vmap[v] = var2[key]
    bij = len(set(vmap.values())) == len(vmap) == len(var2)
    img = Counter(tuple(sorted((1 if l > 0 else -1) * vmap[abs(l)] for l in c)) for c in C1)
    tgt = Counter(tuple(sorted(c)) for c in C2)
    print(f"b={b}: I_{k} (n={b + 2 * k}) {nv1} vars {len(C1)} clauses; I_{k + 1} (n={b + 2 * k + 2}) {nv2} vars {len(C2)} clauses")
    print(f"  variable map bijective: {bij}; clause multisets equal under the map: {img == tgt}")
    print("STABILIZATION " + ("CONFIRMED" if bij and img == tgt else "FAILED") + f" for b={b}, k={k} -> {k + 1}")


if __name__ == "__main__":
    main()
