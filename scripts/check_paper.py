"""Check manuscript transcriptions, frozen inputs and modular witnesses."""
from decimal import Decimal, localcontext
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json
from math import prod

base = Path(__file__).resolve().parents[1]
source = (base / "paper/Williamson.tex").read_text()
archive = base / "archive/Williamson-Research-v2.zip"


def require(cond, detail):
    if not cond:
        raise ValueError(detail)


def table(label):
    block = source.split(r"\label{tab:" + label + "}")[1]
    return [s.replace(r"\phantom{-}", "").replace("$", "").replace(" ", "")
            .replace(",", "" if label != "1" else ",").removesuffix(r"\\").split("&")
            for s in block.split(r"\midrule")[1].split(r"\bottomrule")[0].strip().splitlines()]


require(sha256(archive.read_bytes()).hexdigest() ==
        "3dba8781498e34fc8f82d21b99772ece492da16bdedf2c43d40bbfbaadc785af", "archive")
with ZipFile(archive) as z:
    for prefix, count in [("Williamson/", 61), ("Williamson/proof/", 25)]:
        records = z.read(prefix+"SHA256SUMS").decode().splitlines()
        require(len(records) == count, "manifest count")
        for line in records:
            digest, name = line.split(maxsplit=1)
            raw = z.read(prefix + name)
            require(sha256(raw).hexdigest() == digest, name)
            if name.endswith(".lean") or name.startswith("data/"):
                path = base / (prefix + name).removeprefix("Williamson/")
                require(raw == path.read_bytes(), str(path))
print("Archive, both internal manifests, original Lean files and input tables match.")
data = json.loads((base / "certificates/rules.json").read_text())
kids = data["children"]
weights, factors = [], []
for row in kids:
    weights.append(1 + sum(weights[i] for i in row))
    factors.append(weights[-1] * prod(factors[i] for i in row))
for parts in table("1"):
    # The compact table has three triples. Extract the lists with punctuation intact.
    for i, children, factorial in zip(*[iter(parts)]*3):
        require(children == "("+",".join(map(str, kids[int(i)]))+")" and
                factors[int(i)] == int(factorial), (i, children, factorial))
proof = base / "proof/data"
raw = (proof / "raw.txt").read_text().splitlines()
steps = (proof / "steps.txt").read_text().splitlines()
require((len(raw),len(steps)) == (1322,1239), "rule totals")
audit = (base / "certificates/audit-output.txt").read_text()
mins = (base / "proof/minors.txt").read_text()
require([len(table(t)) for t in ("1","2","3")] == [8,11,6], "table lengths")
for line in table("2"):
    p,new,n,m,e,discard,r,s = map(int,line)
    require((weights.count(p), sum(w<=p for w in weights),
             sum(j<n for j in data["retained"]),n-r,(r+2)//2) ==
            (new,n,r,discard,s), line)
    require(f"degree {p} trees {new} rows {m} pivots {e} cumulative dimension bound {r}" in audit, p)
for line in table("3"):
    for p,r,d in zip(*[iter(line)]*3):
        if not p:
            continue
        require(f"p {p} stages {(int(r)+2)//2} dimension {r} det mod 1000003 = {d}" in audit, p)
        require(f" r={r} residue={d}\n" in mins, p)
w18 = json.loads((base / "certificates/w18.json").read_text())
require(len(table("w18")) == 18, "W18")
with localcontext() as ctx:
    ctx.prec = 17
    for i,a,b in table("w18"):
        for key,v in (("A",a),("B",b)):
            require(+Decimal(w18[key][int(i)-1]) == Decimal(v), (i,key,v))
print("Tree labels, counts, determinant residues and all 36 W18 entries match.")
