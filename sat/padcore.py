"""Theorem A' (general voting methods) at n voters via a frozen pad: b free voters plus a fixed pad Q of m = n - b voters.

Setting: as in general_methods.py (Holliday-Norman-Pacuit-Zahedian Sec. 2.2). A profile is a multiset of n linear orders
of its agenda X(P) ⊆ {0..K-1}; P - y is the restriction; anonymity is built in (multisets), neutrality is built in
(variables live on orbit representatives under relabelling, and F(rep) must be invariant under rep's stabilizer).

Domain D (a SUBSET of all n-voter profiles):
    D = { (P + pi(Q)) restricted to S :  S an agenda, P any b-voter profile on S, pi any relabelling of {0..K-1} }.
D is closed under relabelling, under restriction (P - y), and under any misreport by one of the b free voters.
Every clause written below is an instance, at exactly n voters, of one of the axioms
    function (F(P) is one nonempty subset of X(P), invariant under P's stabilizer), bqr, binary alpha, Kelly-SP,
where Kelly-SP clauses are added for every single-voter misreport (by ANY voter) whose result lies in D again.
So any method on all n-voter profiles satisfying the axioms restricts to a model of this CNF:
    UNSAT here  =>  no anonymous, neutral method for n voters on K candidates satisfies the axioms.
    SAT here proves nothing.
With an empty pad (m = 0) D is the full n-voter domain and the CNF equals general_methods.py's up to variable
numbering (same variable keys, same clause multiset after renaming; sanity check).

usage: python3 padcore.py b K PAD AXIOMS [--dimacs f.cnf] [--varmap f.json] [--quiet]
  PAD: comma-separated rankings of 0..K-1, best first (e.g. 0123,3210), or "-" for no pad
  AXIOMS: bqr+binalpha+kellyswap (adjacent-transposition misreports only) or bqr+binalpha+kelly (all misreports)
"""
import itertools, json, sys, time

from pysat.solvers import Solver


def kelly_pairs(X, R):
    """all (Y, Z) of nonempty subsets of X with Z strictly Kelly-better than Y for the linear order R (weak: z = y or z above y)."""
    pos = {c: i for i, c in enumerate(R)}
    subs = [frozenset(Y) for r in range(1, len(X) + 1) for Y in itertools.combinations(X, r)]
    return [(Y, Z) for Y in subs for Z in subs
            if Z != Y and all(z == y or pos[z] < pos[y] for z in Z for y in Y)]


def build(b, K, pad, AX, log=print):
    t0 = time.time()
    U = range(K)
    perms = list(itertools.permutations(U))
    n = b + len(pad)

    def apply(pi, P):
        return tuple(sorted(tuple(pi[c] for c in r) for r in P))

    def restrict(P, A):
        A = set(A)
        return tuple(sorted(tuple(c for c in r if c in A) for r in P))

    dom = set()
    for s in range(1, K + 1):
        for S in itertools.combinations(U, s):
            pads = {restrict(apply(pi, pad), S) for pi in perms}
            for P in itertools.combinations_with_replacement(list(itertools.permutations(S)), b):
                for R in pads:
                    dom.add(tuple(sorted(P + R)))
    rep_of, reps = {}, []
    for P in dom:
        if P in rep_of:
            continue
        imgs = {}
        for pi in perms:
            Q = apply(pi, P)
            if Q not in imgs:
                imgs[Q] = pi
        rep = min(imgs)
        reps.append(rep)
        piR = imgs[rep]
        for Q, piQ in imgs.items():
            assert Q in dom, "domain not closed under relabelling"
            inv = [0] * K
            for a, c in enumerate(piQ):
                inv[c] = a
            rep_of[Q] = (rep, tuple(piR[inv[c]] for c in range(K)))   # apply(this, Q) == rep
    log(f"n={n} (b={b} free + pad of {len(pad)}) K={K}: {len(dom)} profiles in D, {len(reps)} orbit representatives "
        f"({time.time() - t0:.1f}s)")

    def cands(P):
        return tuple(sorted(P[0]))

    var, allowed, aset = {}, {}, {}
    nv = [0]

    def V(rep, Y):
        key = (rep, Y)
        if key not in var:
            nv[0] += 1
            var[key] = nv[0]
        return var[key]

    clauses = []
    for rep in reps:
        X = cands(rep)
        st = [pi for pi in perms if apply(pi, rep) == rep]
        allowed[rep] = [frozenset(Y) for r in range(1, len(X) + 1) for Y in itertools.combinations(X, r)
                        if all(frozenset(pi[y] for y in Y) == frozenset(Y) for pi in st)]
        aset[rep] = set(allowed[rep])
        lits = [V(rep, Y) for Y in allowed[rep]]
        clauses.append(lits)
        for a, c in itertools.combinations(lits, 2):
            clauses.append([-a, -c])

    def lookup(P):
        rep, pi = rep_of[P]
        return rep, pi, {pi[c]: c for c in range(K)}

    def margin(P, x, y):
        return sum(1 if r.index(x) < r.index(y) else -1 for r in P)

    cnt = {"bqr": 0, "binalpha": 0, "kelly": 0, "kelly_deviations": 0, "kelly_outside_D": 0}
    if "bqr" in AX:
        for rep in reps:
            X = cands(rep)
            if len(X) == 2 and margin(rep, X[0], X[1]) != 0:
                for Y in allowed[rep]:
                    if len(Y) != 1:
                        clauses.append([-V(rep, Y)]); cnt["bqr"] += 1

    if "binalpha" in AX:
        for rep in reps:
            X = cands(rep)
            if len(X) < 3:
                continue
            for y in X:
                qrep, qpi, qinv = lookup(restrict(rep, [c for c in X if c != y]))
                for Zq in allowed[qrep]:
                    Z = frozenset(qinv[z] for z in Zq)
                    for x in Z:
                        prep, ppi, pinv = lookup(restrict(rep, [x, y]))
                        Yx = frozenset([ppi[x]])
                        if Yx not in aset[prep]:
                            continue
                        clauses.append([-V(qrep, Zq), -V(prep, Yx)] + [V(rep, Y) for Y in allowed[rep] if Y <= Z])
                        cnt["binalpha"] += 1

    if "kelly" in AX or "kellyswap" in AX:
        swap_only = "kelly" not in AX
        kp = {}
        for rep in reps:
            X = cands(rep)
            if len(X) < 2:
                continue
            for R in set(rep):
                if R not in kp:
                    kp[R] = kelly_pairs(X, R)
                rest = list(rep); rest.remove(R)
                for R2 in itertools.permutations(X):
                    if R2 == R:
                        continue
                    if swap_only:
                        d = [i for i in range(len(R)) if R[i] != R2[i]]
                        if not (len(d) == 2 and d[1] == d[0] + 1 and R[d[0]] == R2[d[1]]):
                            continue
                    P2 = tuple(sorted(rest + [R2]))
                    if P2 not in rep_of:
                        cnt["kelly_outside_D"] += 1
                        continue
                    cnt["kelly_deviations"] += 1
                    r2, pi2, inv2 = lookup(P2)
                    for Y, Z in kp[R]:
                        if Y in aset[rep]:
                            Zr = frozenset(pi2[z] for z in Z)
                            if Zr in aset[r2]:
                                clauses.append([-V(rep, Y), -V(r2, Zr)]); cnt["kelly"] += 1
    log(f"  {nv[0]} vars, {len(clauses)} clauses; {cnt} ({time.time() - t0:.1f}s)")
    return nv[0], clauses, var, {"n": n, "b": b, "m": len(pad), "profiles": len(dom), "reps": len(reps),
                                  "vars": nv[0], "clauses": len(clauses), **cnt}


def parse_pad(s, K):
    if s in ("-", ""):
        return []
    pad = [tuple(int(c) for c in r) for r in s.split(",")]
    assert all(sorted(r) == list(range(K)) for r in pad), "pad rankings must be permutations of 0..K-1"
    return pad


def write_dimacs(path, nv, clauses):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


def main():
    b, K = int(sys.argv[1]), int(sys.argv[2])
    pad = parse_pad(sys.argv[3], K)
    AX = set(sys.argv[4].split("+"))
    opt = lambda k: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else None
    nv, clauses, var, info = build(b, K, pad, AX)
    if opt("--dimacs"):
        write_dimacs(opt("--dimacs"), nv, clauses)
    if opt("--varmap"):
        with open(opt("--varmap"), "w") as f:
            json.dump({str(v): ["/".join("".join(map(str, r)) for r in rep), "".join(map(str, sorted(Y)))]
                       for (rep, Y), v in var.items()}, f)
    t0 = time.time()
    with Solver(name="cd19", bootstrap_with=clauses) as s:
        sat = s.solve()
    print(f"RESULT n={info['n']} b={b} pad={sys.argv[3]} K={K} axioms={'+'.join(sorted(AX))}: "
          f"{'SAT' if sat else 'UNSAT'} (solve {time.time() - t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
