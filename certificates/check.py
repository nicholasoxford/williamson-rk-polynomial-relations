"""Cross-check Lean's finite tables and two distinct tree generators."""

from pathlib import Path
import re, json, math
from verify import trees
from fractions import Fraction as Q

root = Path(__file__).resolve().parent
data = json.loads((root / "rules.json").read_text())
ts, gamma = trees(11)
assert list(map(list, ts)) == data["children"]
assert len(ts) == 3047
lean = (root.parent / "proof" / "Williamson.lean").read_text()
F = lean.split("def F (z : Nat → R)")[1].split("def gamma")[0]
g = lean.split("def gamma : Nat → Nat")[1].split("def fork")[0]
for i, t in enumerate(ts[:37]):
    prod = " * ".join(f"z {k}" for k in t) or "1"
    assert f"  | {i} => {prod}\n" in F
    assert f"  | {i} => {gamma[i]}\n" in g
assert len(re.findall(r"\| \d+ =>", F)) == len(re.findall(r"\| \d+ =>", g)) == 37
# Reconstruct the discarded coordinates of an independent signed trace over Q.
z = [0] * len(ts)
v = z.copy()
for a, b in [(0, 2), (-1, -1), (3, 2), (0, 1), (1, -2), (-2, 3), (4, -1)]:
    v = [a * w + math.prod(z[k] for k in t) for w, t in zip(v, ts)]
    z = [u + b * w for u, w in zip(z, v)]
known = {i: z[i] for i in data["retained"]}
for j, terms in data["rules"]:
    assert j not in known
    known[j] = sum(Q(a, b) * math.prod(known[i] for i in mon) for a, b, mon in terms)
    assert z[j] == known[j]
assert len(known) == len(ts)
print("37 Lean formulas and targets match. Both tree generators agree.")
print("All 1239 rules reconstruct the signed seven-stage trace exactly.")
