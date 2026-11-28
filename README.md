# Binary α + Kelly-strategyproofness: an impossibility for every number of voters

**Claim.** With 4 candidates and n ≥ 3 voters, no anonymous, neutral voting method satisfies all three of:
- binary quasi-resoluteness (bqr);
- binary α (Holliday–Norman–Pacuit–Zahedian);
- strategyproofness for Kelly's set extension.

This holds even if only misreports that swap two adjacent candidates count. For n = 1, 2 such methods exist. The
statement, proofs, independence examples and related work are in **[NOTE.md](NOTE.md)**.

**Status: unrefereed.** No human expert has reviewed this yet. Comments and corrections are very welcome.

## What is checked, and how
| result | evidence in this folder |
|---|---|
| Theorem A: majoritarian rules on tournaments, 4 candidates | Lean 4 proof `lean/KellyBinAlpha.lean` (`KellyBinAlpha.no_rule`); human proof (NOTE §3.1); brute force over all 42,525 neutral rules |
| Theorem A′, n = 3 voters, general methods | Lean 4 proof `lean/KellyBinAlphaGeneral.lean` (`KellyBinAlphaGeneral.no_method`); human proof (NOTE §3.2); LRAT |
| Theorem A′, n = 4, …, 10 | LRAT certificates in `certificates/`, checked by cake_lpr (CakeML-verified) and lrat-check; each CNF independently audited clause by clause (`sat/audit_cnf.py`) |
| Theorem A′, every n ≥ 11 | stabilization lemma (NOTE §3.3, human proof), cross-checked by `sat/stabilize_check.py`. Second route: certificates for n = 11–26 (`sat/certify.py` regenerates them) plus the 24-voter padding lemma (NOTE §3.4) |
| each axiom is needed | `checks/` (Pareto rule; MacIntyre–Pattanaik Example 4; two-round Copeland) |

Both Lean files use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and
no `native_decide`. The soundness of the SAT sub-instances and the two padding lemmas are pen-and-paper arguments,
given in NOTE.md; they are not formalized.

## Layout
```
NOTE.md                     statement, proofs, independence table, related work
lean/                       KellyBinAlpha.lean (Theorem A), KellyBinAlphaGeneral.lean (Theorem A', 3 voters)
lakefile.toml, lean-toolchain, lake-manifest.json    Lean 4 v4.35.0-rc2 + Mathlib (pinned)
sat/padcore.py              CNF encoder: b free voters + k reversed pairs (n = b + 2k)
sat/audit_cnf.py            independent clause-by-clause audit of a CNF against the axioms
sat/certify.py              encoder -> audit -> CaDiCaL LRAT -> cake_lpr + lrat-check
sat/stabilize_check.py      checks that the n and n+2 instances coincide (stabilization lemma)
sat/general_methods.py      full-domain encoder (padcore with an empty pad gives the same CNFs up to variable numbering)
certificates/               n{n}_b{b}_k{k}.{cnf,lrat,json}.xz for n = 3..10, results.jsonl, SHA256SUMS
checks/                     brute force, human-proof step checks, independence witnesses
verify.sh                   runs every check below
```

## Reproducing
You need:
- Python ≥ 3.10 with `python-sat` (`pip install python-sat`);
- `xz`;
- for the certificates: CaDiCaL ≥ 1.9 (LRAT output), [cake_lpr](https://github.com/tanyongkiam/cake_lpr) and
  `lrat-check` from [drat-trim](https://github.com/marijnheule/drat-trim);
- for Lean: [elan](https://github.com/leanprover/elan).

```bash
./verify.sh                 # all checks; set CAKE_LPR, LRAT_CHECK, CADICAL if the tools are not on PATH
```

Or step by step:
```bash
# 1. Lean (downloads Mathlib's build cache, several GB). The two .lean files were built and checked against
#    Mathlib v4.35.0-rc2; this lakefile pins that version but has not itself been test-built from scratch.
lake exe cache get
lake env lean lean/KellyBinAlpha.lean          # prints: 'KellyBinAlpha.no_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
lake env lean lean/KellyBinAlphaGeneral.lean   # same for KellyBinAlphaGeneral.no_method

# 2. Shipped certificates (n = 3..10)
cd certificates && for f in *.xz; do xz -dk "$f"; done && shasum -a 256 -c SHA256SUMS && cd ..
cake_lpr certificates/n7_b3_k2.cnf certificates/n7_b3_k2.lrat       # s VERIFIED UNSAT   (likewise each n)
lrat-check certificates/n7_b3_k2.cnf certificates/n7_b3_k2.lrat     # c VERIFIED
python3 sat/audit_cnf.py certificates/n7_b3_k2.cnf certificates/n7_b3_k2.json   # AUDIT PASSED

# 3. Regenerate the CNFs from the encoder and compare with the shipped ones (deterministic)
python3 sat/certify.py out 3:0 4:0 3:1 4:1 3:2 4:2 3:3 4:3      # n = 3..10, about 6 minutes, 4 GB
python3 sat/certify.py out 3:4 4:4 3:5 4:5 3:6 4:6 3:7 4:7 3:8 4:8 3:9 4:9 3:10 4:10 3:11 4:11   # n = 11..26 (second route)

# 4. The stabilization lemma, computationally (I_3 = I_4 up to renaming, for 3 and 4 free voters)
python3 sat/stabilize_check.py 3 3
python3 sat/stabilize_check.py 4 3

# 5. Brute force, proof steps, independence
python3 checks/bruteforce_f1.py 4 bqr+binalpha+kelly1      # 0 rules on <= 4 candidates
python3 checks/check_proof_A.py                            # every step of the human proofs
python3 checks/check_mp_example4.py; python3 checks/check_mp_example4.py --rule pareto
python3 checks/witness_hnpz.py                             # two-round Copeland: bqr + binary alpha + neutrality
python3 checks/check_axioms_nonvacuous.py                  # each Lean axiom is the only one violated by one rule
python3 checks/realize_A_fixed_n.py 5 7 9                  # majoritarian form, fixed odd n
```
`certificates/results.jsonl` (and `certificates/reaudit_strict.log`, the re-audit with the strict parser) record the outcome of every case n = 3–26 as we ran it: clause counts, audit
verdict, both checker verdicts, LRAT size and time.

## How this was made (AI-use disclosure)
This work was done by Mrigank with substantial help from AI tools:
- **Claude (Anthropic)** found the SAT encodings and the human-readable proofs, wrote the Lean proofs and the
  scripts, and acted as an independent referee in separate sessions.
- **Gemini (Google)** read the proofs and the code as a second, independent referee.
- Both AI referees accepted the final version. A fresh Claude session re-ran certificates, regenerated CNFs and
  spot-checked clauses with its own code; Gemini checked the proofs and the lemmas by hand. Their findings led to
  fixes before release: stricter DIMACS parsing in the audit, a stricter checker-output test, and wording
  corrections. After the parser fix, all 24 CNFs (n = 3–26) were re-audited, and all passed.

Every claim above is backed by a machine check (Lean's kernel, or two independent LRAT checkers, one formally
verified), and by a human-readable argument for the steps no checker covers. The human proofs were checked by the
author with the scripts in `checks/`. No human expert has refereed the work yet.

## License
Code, Lean files and certificates: MIT (`LICENSE`). The text of NOTE.md and README.md: CC BY 4.0
(`LICENSE-docs.md`).
