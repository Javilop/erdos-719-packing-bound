from pathlib import Path
import re
axioms = Path("logs/axioms.txt").read_text().splitlines()
if len(set(axioms)) != 15 or len(axioms) != 15 or any(
        not line.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]")
        for line in axioms):
    raise SystemExit("Unexpected axiom report")
messages = Path("logs/negative.txt").read_text()
where = re.findall(r"^.*?:(\d+):\d+: error: (.+)$", messages, re.M)
expected = [(str(i), "Type mismatch") for i in [10, 15, 21]]
if where != expected or messages.count("error:") != 3:
    raise SystemExit("Unexpected diagnostics")
for name in ["CappedRates.four_product", "InverseLoad.normalized_high", "PackingBudget.saving"]:
    if name not in messages:
        raise SystemExit("Missing failure for " + name)
print("All 15 reports match. Three corrupted bounds were rejected.")
