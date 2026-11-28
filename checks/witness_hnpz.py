"""An explicit rule showing that anonymity + neutrality + bqr + binary alpha are consistent with up to 4 candidates
(about HNPZ section 2.2, which says binary alpha alone is inconsistent with these).

Rule W (majoritarian, so anonymous and neutral; for odd n the majority relation is a tournament):
  W(S) = the Copeland winners of S (most pairwise wins within S), minus every Copeland winner that loses head-to-head
         to another Copeland winner, unless that would remove all of them (then keep all Copeland winners).
On <= 4 candidates this gives:
- the Condorcet winner if there is one;
- all three candidates of a 3-cycle;
- the 3-cycle when a fourth candidate loses to all of them;
- on the strongly connected 4-tournament (0->1, 0->2, 1->2, 1->3, 2->3, 3->0), {0}: 0 and 1 have two wins each,
  and 0 beats 1.

Checked by brute force over all 2^6 labelled tournaments on {0,1,2,3} and every agenda S (|S| >= 2):
  bqr: |W({x,y})| = 1;
  binary alpha: x in W(S - y) and W({x,y}) = {x}  =>  W(S) is a subset of W(S - y).
Neutrality holds because W is defined without labels; the check also confirms it on every relabelling.
For any odd number of voters n, P -> W(majority tournament of P) is then an anonymous, neutral general method with
bqr and binary alpha: restricting P to S - y restricts the tournament.
"""
from itertools import combinations, permutations, product

X = range(4)
PAIRS = list(combinations(X, 2))


def W(S, beats):
    S = list(S)
    wins = {a: sum(beats(a, b) for b in S if b != a) for a in S}
    top = max(wins.values()); C = [a for a in S if wins[a] == top]
    keep = [a for a in C if not any(beats(b, a) for b in C if b != a)]
    return frozenset(keep if keep else C)


def copeland(S, beats):
    S = list(S); wins = {a: sum(beats(a, b) for b in S if b != a) for a in S}
    top = max(wins.values()); return frozenset(a for a in S if wins[a] == top)


def two_round_copeland(S, beats):          # Gemini's cleaner statement: Copeland winners of the Copeland winners
    return copeland(copeland(S, beats), beats)


def nonrev_violated(S, out, beats):        # non-reversibility (Batra-Pattanaik): y chosen, x beats y => x chosen
    return any(y in out and beats(x, y) and x not in out for x in S for y in S if x != y)


same_as_2rc, nr_fails = True, 0
ok = {"bqr": True, "binary alpha": True, "neutrality": True}
for bits in product((0, 1), repeat=len(PAIRS)):
    edge = {}
    for (a, b), t in zip(PAIRS, bits):
        edge[(a, b)], edge[(b, a)] = bool(t), not t
    beats = lambda a, b: edge[(a, b)]
    for k in range(2, 5):
        for S in combinations(X, k):
            S = frozenset(S); out = W(S, beats)
            same_as_2rc &= (out == two_round_copeland(S, beats))
            nr_fails += nonrev_violated(S, out, beats)
            if k == 2 and len(out) != 1:
                ok["bqr"] = False
            for pi in permutations(X):           # neutrality: relabel the tournament and the agenda
                bp = lambda a, b: edge[(pi.index(a), pi.index(b))]
                if W(frozenset(pi[s] for s in S), bp) != frozenset(pi[s] for s in out):
                    ok["neutrality"] = False
            if k >= 3:
                for y in S:
                    T = S - {y}; WT = W(T, beats)
                    for x in WT:
                        if W(frozenset({x, y}), beats) == frozenset({x}) and not out <= WT:
                            ok["binary alpha"] = False
for name, v in ok.items():
    print(f"{name}: {'PASS' if v else 'FAIL'}")
Tstar = {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)}
print("W on T* =", sorted(W(frozenset(X), lambda a, b: (a, b) in Tstar)))
print("W equals two-round Copeland on every tournament and agenda with <= 4 candidates:", same_as_2rc)
print("W violates non-reversibility (NR) on", nr_fails, "(tournament, agenda) cases, e.g. T*: 3 beats 0, W(T*) = {0}")
