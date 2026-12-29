"""Second check at rounded centers, starting from the full Butcher tableau."""

from pathlib import Path
import json
import mpmath as mp

mp.mp.dps = 100


def check(path):
    data = json.loads(path.read_text())
    p = data["order"]
    A, B = [[mp.mpf(x) for x in data[k]] for k in ("A", "B")]
    n = len(A)
    M = mp.matrix(n + 1, n)
    for j in range(n):
        for i in range(j + 1, n + 1):
            M[i, j] = mp.fsum(B[k] * mp.fprod(A[j + 1 : k + 1]) for k in range(j, i))
    # Generate unordered trees by nondecreasing child order, then index.
    sub = []
    orders = []
    facts = []
    outputs = []

    def forests(total, start=0):
        if total == 0:
            yield ()
        for k in range(start, len(sub)):
            if orders[k] > total:
                break
            for r in forests(total - orders[k], k):
                yield (k,) + r

    for j in range(1, p + 1):
        for t in list(forests(j - 1)):
            sub.append(t)
            orders.append(j)
            facts.append(j * mp.fprod(facts[k] for k in t))
            y = mp.matrix([mp.fprod(outputs[k][i] for k in t) for i in range(n)])
            outputs.append(M * y)
    residual = max(abs(v[n] - 1 / f) for v, f in zip(outputs, facts))
    print(
        path.name, "conditions", len(sub), "max absolute residual", mp.nstr(residual, 5)
    )
    assert len(sub) == {5: 17, 6: 37}[p] and residual < mp.mpf("1e-77")


for path in sorted(Path(__file__).parent.glob("w*.json")):
    check(path)
