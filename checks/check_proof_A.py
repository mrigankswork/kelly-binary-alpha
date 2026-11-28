"""Independent check of every step of the human proofs of candidate (A) (no sclib, no SAT).

Part 1: tournament (majoritarian) proof, steps T1-T7 of f1-binalpha-kelly/WRITEUP.md.
Part 2: brute-force data: enumerate all neutral majoritarian functions on <= 4 nodes satisfying bqr + binary alpha
        (no SP) and confirm the intermediate conclusions of the proof hold for every one of them, and that each
        survivor violates one of the four Kelly-SP instances used.
Part 3: profile-level (general method, 3 voters) proof, steps G1-G5.
"""
import itertools

ORD4 = list(itertools.permutations(range(4)))


def kelly_better(Z, Y, R):
    """Z strictly Kelly-better than Y for linear order R (tuple, best first)."""
    Z, Y = frozenset(Z), frozenset(Y)
    if Z == Y:
        return False
    pos = {c: i for i, c in enumerate(R)}
    return all(a == b or pos[a] < pos[b] for a in Z for b in Y)


def orders_of(nodes):
    return list(itertools.permutations(nodes))


def autos(T, nodes):
    return [dict(zip(nodes, p)) for p in itertools.permutations(nodes)
            if {(dict(zip(nodes, p))[a], dict(zip(nodes, p))[b]) for a, b in T} == set(T)]


def invariant_sets(T, nodes):
    A = autos(T, nodes)
    out = []
    for r in range(1, len(nodes) + 1):
        for Y in itertools.combinations(nodes, r):
            if all({s[y] for y in Y} == set(Y) for s in A):
                out.append(frozenset(Y))
    return out


def flip(T, e):
    return (set(T) - {e}) | {(e[1], e[0])}


def sub(T, keep):
    return {(a, b) for a, b in T if a in keep and b in keep}


ok_all = True
def claim(text, cond):
    global ok_all
    ok_all &= bool(cond)
    print(("PASS " if cond else "FAIL ") + text)


# ------------------------------------------------------------------ Part 1: tournament proof
Tstar = {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)}
L = {(0, 1), (0, 2), (1, 2)}
C3 = {(0, 1), (1, 2), (2, 0)}
print("== Part 1: tournament proof")
claim("T1 3-cycle: neutrality forces F(C3) = {0,1,2}", invariant_sets(C3, [0, 1, 2]) == [frozenset({0, 1, 2})])
claim("T1 T*-1 = {0,2,3} is a 3-cycle", invariant_sets(sub(Tstar, {0, 2, 3}), [0, 2, 3]) == [frozenset({0, 2, 3})])
claim("T1 T*-2 = {0,1,3} is a 3-cycle", invariant_sets(sub(Tstar, {0, 1, 3}), [0, 1, 3]) == [frozenset({0, 1, 3})])
# case (ii): minority rule on two candidates
claim("T3 L - 0 is the pair 1->2, so minority rule gives F(L-0) = {2}; 0->2 in L, so F({0,2}) = {2}",
      (1, 2) in L and (0, 2) in L)
claim("T3 reversing 0->2 in L gives the 3-cycle C3", flip(L, (0, 2)) == C3)
claim("T3 some R with 0 above 2 has {0,1,2} Kelly-better than {2}",
      any(R.index(0) < R.index(2) and kelly_better({0, 1, 2}, {2}, R) for R in orders_of([0, 1, 2])))
# case (i)
claim("T4 0->1 and 0->2 in T* (antecedents of binary alpha with x = 0, y = 1 and y = 2)", (0, 1) in Tstar and (0, 2) in Tstar)
T1p = flip(Tstar, (0, 1)); T2p = flip(Tstar, (2, 3)); T3p = flip(Tstar, (0, 2))
claim("T5 F(T* with 0->1 reversed) is in {{1},{0,2,3},{0,1,2,3}} by neutrality",
      set(invariant_sets(T1p, range(4))) == {frozenset({1}), frozenset({0, 2, 3}), frozenset({0, 1, 2, 3})})
claim("T5 each of these is Kelly-better than {3} for some R with 0 above 1",
      all(any(R.index(0) < R.index(1) and kelly_better(Z, {3}, R) for R in ORD4)
          for Z in invariant_sets(T1p, range(4))))
claim("T6 F(T* with 2->3 reversed) is in {{2},{0,1,3},{0,1,2,3}} by neutrality",
      set(invariant_sets(T2p, range(4))) == {frozenset({2}), frozenset({0, 1, 3}), frozenset({0, 1, 2, 3})})
claim("T6 each of these is Kelly-better than {0} for some R with 2 above 3",
      all(any(R.index(2) < R.index(3) and kelly_better(Z, {0}, R) for R in ORD4)
          for Z in invariant_sets(T2p, range(4))))
sigma = {0: 1, 1: 2, 2: 3, 3: 0}
claim("T7 sigma = (0->1, 1->2, 2->3, 3->0) maps T* onto T* with 0->2 reversed",
      {(sigma[a], sigma[b]) for a, b in Tstar} == T3p)
claim("T7 so F(T*) = {0,3} forces F(T3') = {1,0}; some R with 0 above 2 has {0,1} Kelly-better than {0,3}",
      {sigma[0], sigma[3]} == {0, 1} and any(R.index(0) < R.index(2) and kelly_better({0, 1}, {0, 3}, R) for R in ORD4))

# ------------------------------------------------------------------ Part 2: brute-force data
print("== Part 2: brute force over neutral majoritarian functions (bqr + binary alpha, no SP)")
def tours(k):
    pairs = list(itertools.combinations(range(k), 2))
    for bits in range(1 << len(pairs)):
        yield frozenset((a, b) if not (bits >> i) & 1 else (b, a) for i, (a, b) in enumerate(pairs))

def canon(T, nodes):
    best = None
    for p in itertools.permutations(nodes):
        mp = {v: i for i, v in enumerate(p)}
        key = tuple(sorted((mp[a], mp[b]) for a, b in T))
        if best is None or key < best[0]:
            best = (key, mp)
    return best

classes = {}
for k in range(1, 5):
    for T in tours(k):
        key, _ = canon(T, range(k))
        if (k, key) not in classes:
            Trep = set(key)
            classes[(k, key)] = invariant_sets(Trep, list(range(k)))
keys = sorted(classes)

def F(assign, T, nodes):
    nodes = sorted(nodes); key, mp = canon(T, nodes)
    inv = {i: v for v, i in mp.items()}
    return frozenset(inv[y] for y in assign[(len(nodes), key)])

def binalpha_ok(assign):
    for k in range(3, 5):
        for T in tours(k):
            FT = F(assign, T, range(k))
            for y in range(k):
                rest = [v for v in range(k) if v != y]
                Fm = F(assign, sub(T, set(rest)), rest)
                for x in Fm:
                    if F(assign, sub(T, {x, y}), [x, y]) == frozenset([x]) and not FT <= Fm:
                        return False
    return True

def kelly_instance_violated(assign, T, e, Y_needed=None):
    """single-edge Kelly manipulation at T by reversing edge e=(a,b), voter with a above b."""
    FT = F(assign, T, range(4) if len({v for ed in T for v in ed}) == 4 else sorted({v for ed in T for v in ed}))
    nodes = sorted({v for ed in T for v in ed})
    FT = F(assign, T, nodes); FTp = F(assign, flip(T, e), nodes)
    return any(R.index(e[0]) < R.index(e[1]) and kelly_better(FTp, FT, R) for R in orders_of(nodes))

survivors = 0; stats = {}
for vals in itertools.product(*[classes[kk] for kk in keys]):
    assign = dict(zip(keys, vals))
    two = F(assign, {(0, 1)}, [0, 1])
    if len(two) != 1:
        continue
    if not binalpha_ok(assign):
        continue
    survivors += 1
    case = "i (majority)" if two == frozenset([0]) else "ii (minority)"
    if case.startswith("ii"):
        fact = F(assign, L, [0, 1, 2]) == frozenset([2])
        viol = kelly_instance_violated(assign, L, (0, 2))
    else:
        fT = F(assign, Tstar, range(4))
        fact = fT <= {0, 3}
        viol = (kelly_instance_violated(assign, Tstar, (0, 1)) or kelly_instance_violated(assign, Tstar, (2, 3))
                or kelly_instance_violated(assign, Tstar, (0, 2)))
    s = stats.setdefault(case, [0, 0, 0]); s[0] += 1; s[1] += fact; s[2] += viol
print(f"   {survivors} functions satisfy bqr + binary alpha on <= 4 nodes")
for case, (cnt, fact, viol) in stats.items():
    claim(f"case {case}: {cnt} functions; intermediate fact holds for {fact}; violated by a proof SP instance: {viol}",
          cnt == fact == viol)

# ------------------------------------------------------------------ Part 3: profile-level proof (3 voters)
print("== Part 3: general-method proof, 3 voters")
def margin(P, a, b):
    return sum(1 if r.index(a) < r.index(b) else -1 for r in P)
def restrict(P, keep):
    return tuple(tuple(c for c in r if c in keep) for r in P)
def same_profile(P, Q):
    return sorted(P) == sorted(Q)
def apply(pi, P):
    return tuple(tuple(pi[c] for c in r) for r in P)
def sym_sets(P):
    X = sorted(P[0]); st = [dict(zip(X, p)) for p in itertools.permutations(X) if same_profile(apply(dict(zip(X, p)), P), P)]
    return [frozenset(Y) for r in range(1, len(X) + 1) for Y in itertools.combinations(X, r)
            if all({s[y] for y in Y} == set(Y) for s in st)]
s = lambda w: tuple(int(c) for c in w)
P1 = (s("0123"), s("1230"), s("3201")); P2 = (s("0123"), s("1230"), s("3021")); P3 = (s("0123"), s("1320"), s("3021"))
two = (s("01"), s("01"), s("10"))
claim("G1 two-candidate 2:1 profile: swapping a 0>1 vote to 1>0 gives the 0<->1 mirror image",
      same_profile(apply({0: 1, 1: 0}, two), (s("01"), s("10"), s("10"))))
claim("G1 so minority rule {1} lets a 0>1 voter get {0}: Kelly-better", kelly_better({0}, {1}, (0, 1)))
for name, P, y in (("P1", P1, 2), ("P1", P1, 3), ("P2", P2, 1), ("P3", P3, 2)):
    Q = restrict(P, [c for c in range(4) if c != y])
    X = sorted(Q[0])
    claim(f"G2 {name} - {y} is a Condorcet (rotation-symmetric) profile, so F = {X}", sym_sets(Q) == [frozenset(X)])
claim("G3 majorities: P1 has 1>2, 1>3; P2 has 0>1; P3 has 0>2 (each 2:1)",
      margin(P1, 1, 2) == 1 and margin(P1, 1, 3) == 1 and margin(P2, 0, 1) == 1 and margin(P3, 0, 2) == 1)
claim("G3 P3 is invariant under the cycle (0 1 3), so the only symmetric subset of {0,1,3} is {0,1,3}",
      [Y for Y in sym_sets(P3) if Y <= {0, 1, 3}] == [frozenset({0, 1, 3})])
claim("G4 voter 1230 in P2 swapping 2,3 gives P3; {0,1,3} Kelly-better than {0} for R = 1230",
      same_profile((P2[0], s("1320"), P2[2]), P3) and kelly_better({0, 1, 3}, {0}, s("1230")))
claim("G5 voter 3201 in P1 swapping 2,0 gives P2",
      same_profile((P1[0], P1[1], s("3021")), P2))
claim("G5 every nonempty Z ⊆ {0,2,3} other than {0} is Kelly-better than each of {0}, {1}, {0,1} for R = 3201",
      all(kelly_better(Z, Y, s("3201")) for Y in ({0}, {1}, {0, 1})
          for Z in [frozenset(c) for r in (1, 2, 3) for c in itertools.combinations((0, 2, 3), r)] if Z != {0}))
print("ALL PASS" if ok_all else "SOME CHECK FAILED")
