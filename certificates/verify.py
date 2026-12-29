"""Rigorous interval verification. Python 3.10+ and python-flint 0.9.0."""

from flint import arb, arb_mat, ctx
from pathlib import Path
import json, math

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.dps = 110


def trees(max_order):
    trees = [()]
    sizes = [1]
    factorials = [1]

    def children(n, k=0):
        if n == 0:
            yield ()
            return
        for i in range(k, len(trees)):
            if sizes[i] > n:
                break
            for tail in children(n - sizes[i], i):
                yield (i,) + tail

    for n in range(2, max_order + 1):
        for t in children(n - 1):
            trees.append(t)
            sizes.append(n)
            factorials.append(n * math.prod(factorials[i] for i in t))
    return trees, factorials


# Forward differentiation on independent interval coefficients.
def equations(p, x, active):
    t, g = trees(p)
    n = (len(x) + 1) // 2
    N = len(t)
    m = len(active)
    assert len(x) == 2 * n - 1
    y = [arb(0)] * N
    v = y.copy()
    Y = [[arb(0)] * m for _ in y]
    V = [row.copy() for row in Y]
    for i in range(n):
        a = x[n + i - 1] if i else arb(0)
        b = x[i]
        # Descending tree order reads the old values of all children.
        for k in reversed(range(N)):
            q = arb(1)
            dq = [arb(0)] * m
            for c in t[k]:
                dq = [s * y[c] + q * u for s, u in zip(dq, Y[c])]
                q = q * y[c]
            V[k] = [a * e + f for e, f in zip(V[k], dq)]
            if i and n + i - 1 in active:
                V[k][active.index(n + i - 1)] += v[k]
            v[k] = a * v[k] + q
            Y[k] = [e + b * f for e, f in zip(Y[k], V[k])]
            if i in active:
                Y[k][active.index(i)] += v[k]
            y[k] += b * v[k]
    I = [i for i in range(N) if i not in (30, 32)]
    assert len(I) == m
    F = arb_mat([[y[i] - arb(1) / g[i]] for i in I])
    J = arb_mat([Y[i] for i in I])
    return F, J


def check(path):
    data = json.loads(Path(path).read_text())
    p = data["order"]
    a = data["active"]
    r = arb(data["radius"])
    x = [arb(q) for q in data["B"] + data["A"][1:]]
    assert p in (5, 6) and data["A"][0] == "0" and len(data["B"]) == len(data["A"])
    assert len(a) == len(set(a)) and 0 <= min(a) <= max(a) < len(x) and r > 0
    m = len(a)
    f, j = equations(p, x, a)
    C = j.inv()
    z = [u + arb(0, r) if k in a else u for k, u in enumerate(x)]
    _, J = equations(p, z, a)
    I = arb_mat([[int(i == k) for i in range(m)] for k in range(m)])
    H = I - C * J
    eta = max(abs(q).upper() for q in (C * f).entries())
    rho = max(sum(abs(H[i, k]) for k in range(m)).upper() for i in range(m))
    print(Path(path).name, "step <=", eta.str(6), "contraction <=", rho.str(6))
    assert data["radius"] == "1e-42"
    assert eta < arb("1e-84") and rho < arb("1e-27")
    # The next linear-chain condition must fail for exact order p.
    v = [arb(0)] * (p + 2)
    y = [arb(1)] + v[1:]
    n = (len(z) + 1) // 2
    for i in range(n):
        u = z[n + i - 1] if i else arb(0)
        v = [u * h + j for h, j in zip(v, [arb(0)] + y[:-1])]
        y = [h + z[i] * j for h, j in zip(y, v)]
    delta = y[-1] - arb(1) / math.factorial(p + 1)
    assert not delta.contains(0)
    print(
        "Certified order",
        p,
        "stages",
        n,
        "free parameters",
        len(x) - m,
        "next chain defect",
        delta.str(8),
    )


if __name__ == "__main__":
    for p in sorted(Path(__file__).parent.glob("w*.json")):
        check(p)
