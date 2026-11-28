"""Profile-level (general, not necessarily majoritarian) voting methods, for the majoritarian -> general lift (step 2c).

Domain: all profiles with exactly n voters and candidate set S ⊆ {0..K-1}, 1 <= |S| <= K.
Anonymity is built in (a profile is a sorted tuple of rankings = a multiset). Neutrality is built in: variables live on
canonical representatives under permutations of the universe, and F(rep) must be invariant under rep's stabilizer.
Axioms (all exactly as in Holliday-Norman-Pacuit-Zahedian Sec. 2.2, plus Kelly-strategyproofness):
  bqr       |F(P)| = 1 if |X(P)| = 2 and the margin is nonzero
  binalpha  x in F(P-y) and F(P|{x,y}) = {x}  =>  F(P) ⊆ F(P-y)
  alphares  x in F(P-y) and F(P|{x,y}) = {x}  =>  |F(P)| <= |F(P-y)|
  gamma     x in F(P-y) and F(P|{x,y}) = {x}  =>  x in F(P)
  kelly     no voter i with true ranking R and a misreport R' (same n, same S) gets F(P') >^Kelly_R F(P)
  maj       (optional) F(P) depends only on (X(P), majority relation of P)
Since no axiom relates profiles with different numbers of voters, UNSAT for one n means: no method on any domain
containing all n-voter profiles over <= K candidates satisfies the axioms.

usage: python3 general_methods.py n K axiom+axiom+... [--dimacs out.cnf]
"""
import itertools, sys, time
from pysat.solvers import Solver


def main():
    n, K = int(sys.argv[1]), int(sys.argv[2])
    AX = set(sys.argv[3].split("+"))
    dimacs = sys.argv[sys.argv.index("--dimacs") + 1] if "--dimacs" in sys.argv else None
    t0 = time.time()
    U = range(K)
    perms = list(itertools.permutations(U))

    def apply(pi, P):                       # image of a profile under candidate permutation pi
        return tuple(sorted(tuple(pi[c] for c in r) for r in P))

    rep_of = {}                             # profile -> (rep, pi) with apply(pi, P) == rep
    reps = []
    for s in range(1, K + 1):
        for S in itertools.combinations(U, s):
            orders = list(itertools.permutations(S))
            for P in itertools.combinations_with_replacement(orders, n):
                if P in rep_of:
                    continue
                imgs = {}
                for pi in perms:
                    Q = apply(pi, P)
                    if Q not in imgs:
                        imgs[Q] = pi
                rep = min(imgs)
                reps.append(rep)
                for Q in imgs:                  # map every profile in the orbit
                    # pi_Q with apply(pi_Q, Q) == rep: compose rep's pi with inverse of Q's pi
                    piQ = imgs[Q]; inv = [0] * K
                    for a, b in enumerate(piQ): inv[b] = a
                    piP = imgs[rep]             # apply(piP, P) == rep ; apply(piQ, P) == Q
                    rep_of[Q] = (rep, tuple(piP[inv[c]] for c in range(K)))
    print(f"n={n} K={K}: {len(rep_of)} profiles, {len(reps)} orbit representatives ({time.time()-t0:.1f}s)", flush=True)

    def cands(P): return tuple(sorted(P[0]))
    stab = {}
    allowed = {}
    var = {}
    nv = [0]
    def V(rep, Y):
        key = (rep, Y)
        if key not in var:
            nv[0] += 1; var[key] = nv[0]
        return var[key]
    clauses = []; tags = []
    def add(cl, tag):
        clauses.append(cl); tags.append(tag)
    for rep in reps:
        X = cands(rep)
        st = [pi for pi in perms if apply(pi, rep) == rep]
        allowed[rep] = [frozenset(Y) for r in range(1, len(X) + 1) for Y in itertools.combinations(X, r)
                        if all(frozenset(pi[y] for y in Y) == frozenset(Y) for pi in st)]
        lits = [V(rep, Y) for Y in allowed[rep]]
        add(lits, ("function", rep))
        for a, b in itertools.combinations(lits, 2):
            add([-a, -b], ("function", rep))

    def lookup(P):
        """(rep, map old->rep labels, inverse map)"""
        rep, pi = rep_of[P]
        inv = {pi[c]: c for c in range(K)}
        return rep, pi, inv

    def restrict(P, A):
        A = set(A)
        return tuple(sorted(tuple(c for c in r if c in A) for r in P))

    def margin(P, x, y):
        return sum(1 if r.index(x) < r.index(y) else -1 for r in P)

    if "bqr" in AX:
        for rep in reps:
            X = cands(rep)
            if len(X) == 2 and margin(rep, X[0], X[1]) != 0:
                for Y in allowed[rep]:
                    if len(Y) != 1:
                        add([-V(rep, Y)], ("bqr", rep))

    def singleton_lit(P2, x):
        """literal for F(P2) = {x} (P2 a two-candidate profile); None if impossible."""
        rep, pi, inv = lookup(P2)
        Y = frozenset([pi[x]])
        return V(rep, Y) if Y in allowed[rep] else None

    for ax in ("binalpha", "alphares", "gamma"):
        if ax not in AX:
            continue
        for rep in reps:
            X = cands(rep)
            if len(X) < 3:
                continue
            for y in X:
                Q = restrict(rep, [c for c in X if c != y])
                qrep, qpi, qinv = lookup(Q)
                for Zq in allowed[qrep]:
                    Z = frozenset(qinv[z] for z in Zq)
                    for x in Z:
                        L = singleton_lit(restrict(rep, [x, y]), x)
                        if L is None:
                            continue
                        if ax == "binalpha":
                            ok = [V(rep, Y) for Y in allowed[rep] if Y <= Z]
                        elif ax == "alphares":
                            ok = [V(rep, Y) for Y in allowed[rep] if len(Y) <= len(Z)]
                        else:
                            ok = [V(rep, Y) for Y in allowed[rep] if x in Y]
                        add([-V(qrep, Zq), -L] + ok, (ax, rep, y, Zq, x))

    LAZY = "--lazy" in sys.argv and "kelly" in AX
    def kelly_better(Zs, Ys, R):            # Zs strictly Kelly-better than Ys for linear R
        if Zs == Ys:
            return False
        pos = {c: i for i, c in enumerate(R)}
        return all(a == b or pos[a] < pos[b] for a in Zs for b in Ys)
    if "kelly" in AX or "kellyswap" in AX:
        def kelly_better_unused(Zs, Ys, R):            # Zs strictly Kelly-better than Ys for linear R
            if Zs == Ys:
                return False
            pos = {c: i for i, c in enumerate(R)}
            return all(a == b or pos[a] < pos[b] for a in Zs for b in Ys)
        cnt = 0
        for rep in reps:
            X = cands(rep)
            if len(X) < 2:
                continue
            orders = list(itertools.permutations(X))
            for R in set(rep):
                rest = list(rep); rest.remove(R)
                for R2 in orders:
                    if R2 == R:
                        continue
                    diff = [i for i in range(len(R)) if R[i] != R2[i]]
                    is_swap = len(diff) == 2 and diff[1] == diff[0] + 1 and R[diff[0]] == R2[diff[1]]
                    if ("kellyswap" in AX and "kelly" not in AX) or LAZY:   # eager: only adjacent transpositions
                        if not is_swap:
                            continue
                    P2 = tuple(sorted(rest + [R2]))
                    r2, pi2, inv2 = lookup(P2)
                    for Y in allowed[rep]:
                        for Zr in allowed[r2]:
                            Z = frozenset(inv2[z] for z in Zr)
                            if kelly_better(Z, Y, R):
                                add([-V(rep, Y), -V(r2, Zr)], ("kelly", rep, R, R2)); cnt += 1
        print(f"  kelly clauses: {cnt}", flush=True)

    if "maj" in AX:
        groups = {}
        for P in rep_of:
            X = cands(P)
            key = (X, frozenset((a, b) for a in X for b in X if a != b and margin(P, a, b) > 0),
                   frozenset((a, b) for a in X for b in X if a < b and margin(P, a, b) == 0))
            groups.setdefault(key, []).append(P)
        for key, Ps in groups.items():
            base = Ps[0]; b_rep, b_pi, b_inv = lookup(base)
            for P in Ps[1:]:
                r, pi, inv = lookup(P)
                for Yb in allowed[b_rep]:
                    Y = frozenset(pi[b_inv[c]] for c in Yb)     # same labelled set, in P's rep labels
                    if Y in allowed[r]:
                        add([-V(b_rep, Yb), V(r, Y)], ("maj", key))
                    else:
                        add([-V(b_rep, Yb)], ("maj", key))

    if "--rule" in sys.argv:
        rule = sys.argv[sys.argv.index("--rule") + 1]
        for rep in reps:
            X = cands(rep)
            beats = {(a, b) for a in X for b in X if a != b and margin(rep, a, b) > 0}
            if rule == "copeland":
                sc = {a: sum((a, b) in beats for b in X) - sum((b, a) in beats for b in X) for a in X}
                Y = frozenset(a for a in X if sc[a] == max(sc.values()))
            elif rule == "topcycle":           # smallest dominant set (weak majority: margin >= 0 counts)
                reach = {a: {a} for a in X}
                for _ in X:
                    for (a, b) in [(a, b) for a in X for b in X if a != b and margin(rep, a, b) >= 0]:
                        reach[a] |= reach[b]
                Y = frozenset(a for a in X if all(b in reach[a] for b in X))
            elif rule == "pareto_scoring":
                dom = {(a, b) for a in X for b in X if a != b and all(r.index(a) < r.index(b) for r in rep)}
                und = [a for a in X if not any((b, a) in dom for b in X)]
                ps = {a: sum((a, b) in dom for b in X) for a in und}
                Y = frozenset(a for a in und if ps[a] == max(ps.values()))
            elif rule == "plurality":
                tops = [r[0] for r in rep]; m = max(tops.count(a) for a in X)
                Y = frozenset(a for a in X if tops.count(a) == m)
            add([V(rep, Y)] if Y in allowed[rep] else [], ("rule", rep))
    print(f"  {nv[0]} vars, {len(clauses)} clauses ({time.time()-t0:.1f}s)", flush=True)
    if dimacs:
        with open(dimacs, "w") as f:
            f.write(f"p cnf {nv[0]} {len(clauses)}\n")
            for c in clauses:
                f.write(" ".join(map(str, c)) + " 0\n")
    with Solver(name="cd19", bootstrap_with=clauses) as s:
        sat = s.solve()
        it = 0
        while LAZY and sat:                 # lazy full Kelly-SP: add the instances the current model violates
            it += 1
            model = set(l for l in s.get_model() if l > 0)
            val = {}
            for rep in reps:
                for Y in allowed[rep]:
                    if V(rep, Y) in model:
                        val[rep] = Y
            new = 0
            for rep in reps:
                X = cands(rep)
                if len(X) < 3:
                    continue
                Y = val[rep]
                for R in set(rep):
                    rest = list(rep); rest.remove(R)
                    for R2 in itertools.permutations(X):
                        if R2 == R:
                            continue
                        r2, pi2, inv2 = lookup(tuple(sorted(rest + [R2])))
                        Z = frozenset(inv2[z] for z in val[r2])
                        if kelly_better(Z, Y, R):
                            cl = [-V(rep, Y), -V(r2, val[r2])]
                            s.add_clause(cl); add(cl, ("kelly", rep, R, R2)); new += 1
            print(f"  lazy iteration {it}: added {new} violated Kelly instances", flush=True)
            if new == 0:
                break
            sat = s.solve()
        print(f"RESULT n={n} K={K} axioms={'+'.join(sorted(AX))}: {'SAT' if sat else 'UNSAT'} ({time.time()-t0:.1f}s)",
              flush=True)
    if "--dimacs-final" in sys.argv and not sat:      # base + lazily added clauses, for an LRAT certificate
        out = sys.argv[sys.argv.index("--dimacs-final") + 1]
        with open(out, "w") as f:
            f.write(f"p cnf {nv[0]} {len(clauses)}\n")
            for c in clauses:
                f.write(" ".join(map(str, c)) + " 0\n")
    if not sat and "--mus" in sys.argv:
        gidx = {}
        for i, t in enumerate(tags):
            gidx.setdefault(t, []).append(i)
        groups = list(gidx)
        sel = {g: nv[0] + 1 + i for i, g in enumerate(groups)}
        with Solver(name="cd19") as s:
            for g in groups:
                for i in gidx[g]:
                    s.add_clause(clauses[i] + [-sel[g]])
            assert not s.solve(assumptions=[sel[g] for g in groups])
            core = set(s.get_core()); cand = [g for g in groups if sel[g] in core]
            i = 0
            while i < len(cand):
                trial = cand[:i] + cand[i + 1:]
                if not s.solve(assumptions=[sel[g] for g in trial]):
                    core = set(s.get_core()); cand = [g for g in trial if sel[g] in core]
                else:
                    i += 1
        rev = {v: k for k, v in var.items()}
        def show(l):
            r, Y = rev[abs(l)]
            return ("" if l > 0 else "NOT ") + f"F({'/'.join(''.join(map(str, o)) for o in r)})={''.join(map(str, sorted(Y)))}"
        print(f"MUS: {len(cand)} axiom instances", {a: sum(1 for g in cand if g[0] == a) for a in set(g[0] for g in cand)})
        for g in cand:
            if g[0] == "function":
                print("  function", '/'.join(''.join(map(str, o)) for o in g[1]), "allowed:",
                      [''.join(map(str, sorted(Y))) for Y in allowed[g[1]]])
            else:
                hdr = [g[0], '/'.join(''.join(map(str, o)) for o in g[1])] + [
                    (''.join(map(str, x)) if isinstance(x, tuple) else (''.join(map(str, sorted(x))) if isinstance(x, frozenset) else x)) for x in g[2:]]
                print("  ", *hdr)
                for i in gidx[g]:
                    print("      ", " OR ".join(show(l) for l in clauses[i]))


if __name__ == "__main__":
    main()
