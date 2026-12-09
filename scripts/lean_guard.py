#!/usr/bin/env python3
"""lean_guard.py: integrity checks for Lean proof repositories (stdlib only).

  python3 scripts/lean_guard.py toolchain <lean-toolchain file>
      Fails if the pinned Lean version predates the fix for kernel soundness bug #14576
      (affected: all versions up to and including v4.31.0; fixed in nightly-2026-07-29).
  python3 scripts/lean_guard.py scan <file.lean> ...
      Fails on forbidden constructs outside comments: sorry/admit, native or compiled evaluation,
      unsafe code, kernel-check skipping, user axioms, and metaprogramming that could add declarations
      behind the kernel's back (elab/macro/syntax/initialize, run_cmd/run_elab/run_meta, #eval, addDecl).
  <command printing #print axioms output> | python3 scripts/lean_guard.py axioms <expected count>
      Fails unless exactly <expected count> axiom reports appear and each uses only
      propext, Classical.choice, Quot.sound (or no axioms at all).
"""
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

WORDS = ["sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler", "unsafe", "implemented_by",
         "extern", "skipKernelTC", "run_cmd", "run_elab", "run_meta", "addDecl", "addAndCompile",
         "declare_syntax_cat", "macro_rules", "elab_rules", "builtin_initialize", "debug.skipKernelTC"]
WORD_RE = re.compile(r"(?<![\w.'])(" + "|".join(re.escape(w) for w in WORDS) + r")(?![\w'])")
CMD_RE = re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|local|scoped|noncomputable|partial)\s+)*"
                    r"(axiom|elab|macro|syntax|initialize)\b")
EVAL_RE = re.compile(r"^\s*#(eval|exit)\b")


def strip_comments(src: str) -> str:
    """Blank out Lean comments (nested /- -/ blocks, -- lines) and string contents, keeping line numbers."""
    out, i, depth, n = [], 0, 0, len(src)
    in_str = False
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str and c == '"':
            in_str = True; out.append(c); i += 1; continue
        if in_str:
            if c == "\\" and nxt:
                out.append("  "); i += 2; continue
            if c == '"':
                in_str = False; out.append(c); i += 1; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == "/" and nxt == "-":
            depth += 1; out.append("  "); i += 2; continue
        if depth > 0 and c == "-" and nxt == "/":
            depth -= 1; out.append("  "); i += 2; continue
        if depth > 0:
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == "-" and nxt == "-":
            j = src.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i)); i = j; continue
        out.append(c); i += 1
    return "".join(out)


def scan(paths):
    bad = 0
    for p in paths:
        text = strip_comments(open(p, encoding="utf-8").read())
        for k, line in enumerate(text.splitlines(), 1):
            hits = [m.group(1) for m in WORD_RE.finditer(line)]
            if CMD_RE.search(line):
                hits.append("command: " + line.strip().split()[0])
            if EVAL_RE.search(line):
                hits.append(line.strip().split()[0])
            for h in hits:
                print(f"{p}:{k}: forbidden {h}")
                bad += 1
    if bad:
        print(f"FAIL: {bad} forbidden construct(s)"); return 1
    print(f"scan ok: {len(paths)} file(s), no forbidden constructs"); return 0


def toolchain(path):
    tc = open(path, encoding="utf-8").read().strip()
    m = re.search(r":v(\d+)\.(\d+)", tc)
    if m:
        major, minor = int(m.group(1)), int(m.group(2))
        if (major, minor) <= (4, 31):
            print(f"FAIL: {tc} predates the fix for Lean kernel bug #14576 (need > v4.31.0)"); return 1
        print(f"toolchain ok: {tc}"); return 0
    m = re.search(r"nightly-(\d{4}-\d{2}-\d{2})", tc)
    if m:
        if m.group(1) < "2026-07-29":
            print(f"FAIL: {tc} predates nightly-2026-07-29 (fix for kernel bug #14576)"); return 1
        print(f"toolchain ok: {tc}"); return 0
    print(f"FAIL: cannot read a version from '{tc}'"); return 1


def axioms(expected):
    text = re.sub(r"\s+", " ", sys.stdin.read())
    if "sorryAx" in text:
        print("FAIL: sorryAx appears in the axiom report"); return 1
    reports = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
    none = len(re.findall(r"does not depend on any axioms", text))
    bad = [r for r in reports if not {a.strip() for a in r.split(",") if a.strip()} <= ALLOWED]
    for r in bad:
        print(f"FAIL: non-standard axioms [{r}]")
    total = len(reports) + none
    if total != expected:
        print(f"FAIL: expected {expected} axiom reports, found {total}"); return 1
    if bad:
        return 1
    print(f"axioms ok: {total} report(s), standard axioms only"); return 0


def main(argv):
    if len(argv) >= 3 and argv[1] == "toolchain":
        return toolchain(argv[2])
    if len(argv) >= 3 and argv[1] == "scan":
        return scan(argv[2:])
    if len(argv) == 3 and argv[1] == "axioms":
        return axioms(int(argv[2]))
    print(__doc__); return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
