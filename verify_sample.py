#!/usr/bin/env python3
"""Check all public proof declarations and reject altered review signatures."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["ReadFour", "Moment", "Initial", "Owners", "Cond"]
CHANGES = [
    ('neighbours', r'2 ≤ (f \ d)', r'1 ≤ (f \ d)'),
    ('neighbours', r'(g \ d).card ≤ 1', r'(g \ d).card ≤ 2'),
    ('neighbours', 's.card ≤ 4', 's.card ≤ 3'),
    ('expectation', 'true = r', 'false = r'),
    ('expectation', 'j ∉ js', 'j ∈ js'),
    ('expectation', 'g ∩', 'g ∪'),
    ('expectation', 'then z g else 0', 'then 0 else z g'),
    ('equation13', '0 < H', '0 ≤ H'),
    ('equation13', r'2 ≤ (a \ d)', r'1 ≤ (a \ d)'),
    ('equation13', 'z b ≤ H', 'z b ≤ H+1'),
    ('equation13', 'exp (4*v*H)', 'exp (3*v*H)'),
    ('equation13', '/(4*H)', '/(5*H)'),
    ('excess', '0 < μ', '0 ≤ μ'),
    ('excess', 'if μ+r', 'if μ-r'),
    ('excess', '16*H', '15*H'),
    ('excess', 'min r', 'max r'),
    ('rare', '7 * avg', '6 * avg'),
    ('rare', '≤ 2*M', '≤ 3*M'),
    ('rare', '4*H ≤ M', '2*H ≤ M'),
    ('rare', 'if M ≤', 'if M <'),
    ('rare', '8*H', '7*H'),
    ('rare', 'x / H', 'x / (2*H)'),
    ('classes', '0 ≤ d', '-1 ≤ d'),
    ('classes', '224*d', '222*d'),
    ('classes', '+ 64 ≤', '+ 63 ≤'),
    ('classes', 'z i ≤ 2', 'z i ≤ 3'),
    ('classes', 'A/16', 'A/15'),
    ('classes', 'A/4', 'A/5'),
    ('classes', 'self y ≤ 2', 'self y ≤ 3'),
    ('classes', 'bad y ≤ 1', 'bad y ≤ 2'),
    ('classes', '-A/128', '-A/127'),
]


def theorem_names(source):
    import re
    namespaces, names = [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end "):
            assert namespaces.pop() == line.split()[1]
        elif m := re.match(r"^(?:@\[simp\] )?theorem ([\w.']+)", line):
            names.append(".".join(namespaces+[m.group(1)]))
    assert not namespaces
    return names


def run(path, machine=False):
    cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if machine:
        cmd.append("--json")
    return subprocess.run(cmd + [str(path)], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=600)


def main():
    proof = "\n".join(Path(m + ".lean").read_text(encoding="utf-8") for m in MODULES)
    audit = Path("AuditSample.lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", proof + audit):
        raise SystemExit("inspect proof source before continuing")
    names = theorem_names(proof) + theorem_names(audit)
    if len(names) != 44 or len(set(names)) != len(names):
        raise SystemExit("public theorem inventory changed")
    good = run("AuditSample.lean")
    rows = re.findall(r"'([\w.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                      good.stdout)
    if (good.returncode or [k for k, _ in rows] != names
            or any(s and not set(s.split(", ")) <= STANDARD for _, s in rows)
            or any(set(dict(rows)[n].split(", ")) != STANDARD
                   for n in ("Sample.owner_moment", "Sample.conditional_classes"))):
        print(good.stdout)
        raise SystemExit("axiom reports or signature checks failed")
    print(good.stdout, end="")
    count = len(re.findall(r"^theorem ", audit, re.M))
    if count != 6:
        raise SystemExit("signature inventory changed")
    print(f"Checked {len(rows)} axiom reports (including audit statements) and {count} positive signatures")
    # Reuse the expanded audit theorems with their full quantifiers. Run
    # a positive twin of each statement at the same transparency as the
    # negative tests. This also avoids reducing real operations.
    body = audit[:audit.index("theorem neighbours ")].replace(
        "import Cond", "import AuditSample").replace("namespace SamplingCheck",
                                                       "namespace CheckFit")
    baseline = set()
    lines = {}
    for idx, (name, old, new) in enumerate(CHANGES):
        lo = audit.index(f"theorem {name} ")
        hi = audit.index("\n\n", lo)
        stmt, sep, term = audit[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old) != 1 or old == new or "\n" in term:
            raise SystemExit(f"ambiguous change in {name}: {old}")
        sig = stmt.removeprefix(f"theorem {name} : ∀ ")
        check = "  by with_reducible exact @SamplingCheck." + name + "\n\n"
        if name not in baseline:
            body += f"theorem same_{name} : ∀ {sig} :=\n" + check
            baseline.add(name)
        if sig.count(old) != 1:
            raise SystemExit(f"missing change in expanded statement: {name}")
        body += f"theorem wrong_{idx} : ∀ " + sig.replace(old, new) + " :=\n"
        lines[body.count("\n")+1] = (name, old, new)
        body += check
    if len(baseline) != count or len(CHANGES) != 31:
        raise SystemExit("signature control inventory changed")
    body += "end CheckFit\n"
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        path = Path(scratch, "Control.lean")
        path.write_text(body, encoding="utf-8")
        bad = run(path, True)
    errors = [json.loads(s) for s in bad.stdout.splitlines() if s.strip()]
    if (bad.returncode != 1 or len(errors) != len(CHANGES)
            or Counter(m["pos"]["line"] for m in errors) != Counter(lines.keys())
            or any(m["severity"] != "error" or "type mismatch" not in m["data"].lower()
                   for m in errors)):
        for m in errors:
            print(m['pos']['line'], lines.get(m['pos']['line']), m["data"][:90])
        raise SystemExit("unexpected negative control result")
    for item in lines.values():
        print(f"Rejected {item[0]} with {item[1]!r} changed to {item[2]!r}")
    print(f"All {len(CHANGES)} altered signatures rejected on the signature check lines")


if __name__ == "__main__":
    main()
