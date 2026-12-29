"""Independent weight counts via polynomial identities and a Jacobian minor."""

from trees import *
from itertools import permutations
from collections import Counter, defaultdict
from flint import nmod_mat
from pathlib import Path

P = 1000003
assert all(P % k for k in range(2, math.isqrt(P) + 1))
ts, p, g, s = trees(10)
ix = {x: i for i, x in enumerate(ts)}


def tree(*args):
    return ix[tuple(sorted(args))]


def triple(a, b, c):
    row = Counter()
    for i, j, k in permutations((a, b, c)):
        sign = 1 if (i, j, k) in ((a, b, c), (b, c, a), (c, a, b)) else -1
        u = tree(*ts[j], k)
        row[tuple(sorted((i, u)))] += sign
        row[(tree(*ts[i], u),)] -= sign
    return {m: v for m, v in row.items() if v}


def lower_bound_on_relations(maxp):
    relations = defaultdict(list)
    counts = [0] * 11
    for d in range(6, maxp + 1):
        for i in range(sum(p <= d // 3)):
            for j in range(i + 1, sum(p <= (d - p[i]) // 2)):
                for k in np.nonzero(p == d - p[i] - p[j])[0]:
                    if k > j:
                        relations[d].append(triple(i, j, int(k)))
        # Lift an identity after adjoining an arbitrary forest.
        for h in range(6, d):
            for j in np.nonzero(p == d - h)[0]:
                for row in relations[h]:
                    new = Counter()
                    for m, v in row.items():
                        new[(tree(*ts[j], *m),)] += v
                    relations[d].append(new)
        z = [
            [int(row.get((i,), 0)) for i in np.nonzero(p == d)[0]]
            for row in relations[d]
        ]
        counts[d] = nmod_mat(z, P).rank()
        print("degree", d, "rows", len(z), "rank", counts[d], flush=True)
    return counts


def witness(d, counts):
    N = int(sum(p <= d))
    coeffs = np.loadtxt(
        Path(__file__).with_name("witness.csv"), dtype=np.int64, delimiter=","
    ).tolist()
    assert len(coeffs) == 602 and all(0 <= a <= 29 and 0 <= b <= 29 for a, b in coeffs)
    # Columns: value, dB1, dA2, dB2, dA3, dB3, ...
    y = np.zeros((N, 1), dtype=np.int64)
    v = y.copy()
    for i, (a, b) in enumerate(coeffs):
        if i == 0:
            a = 0
        q = np.zeros_like(y)
        q[:, 0] = 1
        for j, tt in enumerate(ts[:N]):
            for k in tt:
                w = q[j, 0] * y[k] + y[k, 0] * q[j]
                w[0] = y[k, 0] * q[j, 0]
                q[j] = w % P
        u = v[:, 0].copy()
        v = (a * v + q) % P
        y = (y + b * v) % P
        if i > 0:
            v = np.column_stack((v, u))
            y = np.column_stack((y, b * u % P))
        v = np.column_stack((v, np.zeros(N, dtype=np.int64)))
        y = np.column_stack((y, v[:, 0]))
    for k in range(1, d + 1):
        t = int(sum(p <= k))
        r = nmod_mat(y[:t, 1:].tolist(), P).rank()
        print(
            "order",
            k,
            "total",
            t,
            "Jacobian rank",
            r,
            "eliminations",
            t - r,
            flush=True,
        )
        assert t - r == sum(counts[: k + 1])


if __name__ == "__main__":
    import sys

    d = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    assert 1 <= d <= 10
    witness(d, lower_bound_on_relations(d))
