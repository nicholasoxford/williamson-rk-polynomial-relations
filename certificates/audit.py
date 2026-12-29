"""Build triangular polynomial rules and prove independence by explicit minors."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import json, math, subprocess, tempfile, os
from flint import nmod_mat
import numpy as np
from trees import trees

if not __debug__:
    raise RuntimeError("Run without -O")
here = Path(__file__).resolve().parent
P = 1000003
assert all(P % k for k in range(2, math.isqrt(P) + 1))
ts, sizes, gamma, _ = trees(11)
degree = list(map(int, sizes))
idx = {t: i for i, t in enumerate(ts)}
assert len(ts) == len(idx) == 3047
levels = [[i for i, k in enumerate(degree) if k == d] for d in range(12)]


def graft(i, *children):
    return idx[tuple(sorted(ts[i] + children))]


def triple(a, b, c):
    row = Counter()
    for i, j, k in permutations((a, b, c)):
        sign = 1 if (i, j, k) in ((a, b, c), (b, c, a), (c, a, b)) else -1
        u = graft(j, k)
        row[tuple(sorted((i, u)))] += sign
        row[(graft(i, u),)] -= sign
    return row


def generate():
    """Use all orientations up to sign and lift every earlier raw relation."""
    rows = [[] for _ in levels]
    for d in range(6, 12):
        for i in range(len(ts)):
            if 3 * degree[i] > d:
                break
            for j in range(i + 1, len(ts)):
                if 2 * degree[j] + degree[i] > d:
                    break
                for k in levels[d - degree[i] - degree[j]]:
                    if k > j:
                        rows[d].append(triple(i, j, k))
        for h in range(6, d):
            for f in levels[d - h]:
                for old in rows[h]:
                    new = Counter()
                    for mon, v in old.items():
                        new[(graft(f, *mon),)] += v
                    rows[d].append(new)
    return rows


def eliminate(rows):
    # Solve straight-line formulas with rational coefficients. At a fixed
    # degree later pivots are evaluated first, then earlier ones.
    formulas, keep, dims = [], [], []
    for d in range(1, 12):
        basis = {}
        for source in rows[d]:
            r = {m: Q(x) for m, x in source.items() if x}
            assert all(sum(degree[i] for i in m) == d for m in r)
            for pivot, b in basis.items():
                c = r.get((pivot,), 0)
                if c:
                    for m, x in b.items():
                        r[m] = r.get(m, 0) - c * x
                        if not r[m]:
                            del r[m]
            choices = [i for (i, *rest) in r if not rest]
            if not choices:
                continue
            pref = [i for i in (30, 32) if i in choices]
            j = pref[0] if pref else min(choices, key=lambda i: (abs(r[(i,)]), i))
            basis[j] = {m: x / r[(j,)] for m, x in r.items()}
        keep.extend(i for i in levels[d] if i not in basis)
        dims.append(len(keep))
        for j in reversed(basis):
            formulas.append(
                [
                    j,
                    [
                        [(-x).numerator, x.denominator, list(m)]
                        for m, x in sorted(basis[j].items())
                        if m != (j,)
                    ],
                ]
            )
        print(
            "degree",
            d,
            "trees",
            len(levels[d]),
            "rows",
            len(rows[d]),
            "pivots",
            len(basis),
            "cumulative dimension bound",
            len(keep),
            flush=True,
        )
    return formulas, keep, dims


def evaluate(formulas, keep):
    exact = [Q(1, int(g)) for g in gamma]
    values = {i: exact[i] for i in keep}
    for j, terms in formulas:
        assert j not in values
        values[j] = sum(Q(a, b) * math.prod(values[i] for i in m) for a, b, m in terms)
        assert values[j] == exact[j]
    assert len(values) == len(ts)
    print(
        "largest rule denominator", max(b for j, terms in formulas for a, b, m in terms)
    )
    assert all(b in (1, 2, 4) for j, terms in formulas for a, b, m in terms)


def witness():
    # Short deterministic specification, consuming two terms per stage.
    x = 1

    def draw():
        nonlocal x
        x = (16807 * x) % 2147483647
        return 1 + x % 29

    pairs = [(draw(), draw()) for _ in range(905)]
    pairs[0] = (0, pairs[0][1])
    return pairs


def minor(exe, d, r, keep):
    s = (r + 2) // 2
    n = levels[d][-1] + 1
    inp = [(n, s)] + [(len(t), *t) for t in ts[:n]] + witness()[:s]
    data = "".join(" ".join(map(str, row)) + "\n" for row in inp)
    out = subprocess.check_output([exe], input=data.encode())
    J = np.frombuffer(out, dtype=np.uint64).reshape(n, 2 * s - 1)
    assert np.max(J) < P and keep[r - 1] < n
    a = nmod_mat(J[keep[:r], :r].tolist(), P)
    v = int(a.det())
    print("p", d, "stages", s, "dimension", r, "det mod", P, "=", v, flush=True)
    assert v


if __name__ == "__main__":
    rules, keep, dims = eliminate(generate())
    evaluate(rules, keep)
    assert dims == [1, 2, 4, 8, 17, 35, 76, 164, 362, 803, 1808]
    export = dict(children=ts, retained=keep, rules=rules)
    (here / "rules.json").write_text(json.dumps(export, separators=(",", ":")) + "\n")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "jacobian"
        subprocess.run(
            [
                os.getenv("CXX", "c++"),
                "-O3",
                "-std=c++17",
                here / "jacobian.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        for d, r in enumerate(dims, 1):
            minor(exe, d, r, keep)
