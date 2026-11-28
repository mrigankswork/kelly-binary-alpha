"""Regenerate and certify Theorem A' at n = b + 2k voters (b free voters + k reversed pairs (0123, 3210)).

For each case: padcore CNF + variable map -> audit_cnf.py (independent clause audit) -> CaDiCaL LRAT ->
cake_lpr (CakeML-verified LRAT checker) and lrat-check (drat-trim). Results are appended to OUTDIR/results.jsonl.

usage: python3 sat/certify.py OUTDIR b:k [b:k ...]
  e.g. python3 sat/certify.py out 3:0 4:0 3:1 4:1 3:2 4:2 3:3 4:3     (n = 3..10, the cases the proof needs)
       python3 sat/certify.py out 3:4 4:4 ... 3:11 4:11               (n = 11..26, the second route)
Tools (override with environment variables): CADICAL (default: cadical), CAKE_LPR (cake_lpr), LRAT_CHECK (lrat-check).
"""
import json, os, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import padcore  # noqa: E402

CADICAL = os.environ.get("CADICAL", "cadical")
CAKE = os.environ.get("CAKE_LPR", "cake_lpr")
LRATCHECK = os.environ.get("LRAT_CHECK", "lrat-check")


def prove_unsat(cnf, lrat, timeout=3600):
    r = subprocess.run([CADICAL, "-q", "--lrat=true", "--binary=false", cnf, lrat], capture_output=True, text=True,
                       timeout=timeout)
    res = {"cadical_exit": r.returncode}
    if r.returncode != 20:
        return res
    c1 = subprocess.run([CAKE, cnf, lrat], capture_output=True, text=True, timeout=timeout)
    res["cake_lpr"] = (c1.stdout.strip().splitlines() or [""])[-1]
    c2 = subprocess.run([LRATCHECK, cnf, lrat], capture_output=True, text=True, timeout=timeout)
    out = (c2.stdout + c2.stderr).strip().splitlines()
    res["lrat_check"] = next((l for l in out if "VERIFIED" in l or "FAIL" in l.upper()), out[-1] if out else "")
    res["lrat_bytes"] = Path(lrat).stat().st_size
    return res


def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    for arg in sys.argv[2:]:
        b, k = map(int, arg.split(":"))
        n = b + 2 * k
        stem = out / f"n{n}_b{b}_k{k}"
        t0 = time.time()
        nv, clauses, var, info = padcore.build(b, 4, [(0, 1, 2, 3), (3, 2, 1, 0)] * k, {"bqr", "binalpha", "kellyswap"},
                                               log=lambda s: None)
        padcore.write_dimacs(f"{stem}.cnf", nv, clauses)
        with open(f"{stem}.json", "w") as f:
            json.dump({str(v): ["/".join("".join(map(str, r)) for r in rep), "".join(map(str, sorted(Y)))]
                       for (rep, Y), v in var.items()}, f)
        del clauses, var
        audit = subprocess.run([sys.executable, str(HERE / "audit_cnf.py"), f"{stem}.cnf", f"{stem}.json"],
                               capture_output=True, text=True)
        res = prove_unsat(f"{stem}.cnf", f"{stem}.lrat")
        rec = {"n": n, "b": b, "k": k, "vars": info["vars"], "clauses": info["clauses"],
               "audit": (audit.stdout.strip().splitlines() or [""])[-1], **res, "seconds": round(time.time() - t0, 1)}
        rec["certified"] = (audit.returncode == 0 and res.get("cadical_exit") == 20
                            and "VERIFIED UNSAT" in res.get("cake_lpr", "") and res.get("lrat_check", "").strip() == "c VERIFIED")
        print(json.dumps(rec), flush=True)
        with open(out / "results.jsonl", "a") as f:
            f.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
