"""Regenerate witness polynomials for the two short-method proofs.
The preconditioned equation in normalized coordinates is u - T(u) = 0.
Expand each order residual as a polynomial combination of these equations.
Lean checks the identities, contraction bounds and actual shear recurrence.
"""
import argparse
import runpy
from math import prod
from itertools import product
from pathlib import Path

from flint import fmpq as Q, fmpq_mat

base = Path(__file__).resolve().parents[1]


def encode(poly):
    terms = []
    for m, c in sorted(poly.to_dict().items()):
        js = [i for i, e in enumerate(m) for _ in range(e)]
        terms.append(' '.join(map(str, [c.numer(), c.denom(), *js])))
    return ';'.join(terms) or '0 1'


def make(s, out):
    data = runpy.run_path(str(base / 'scripts' / ('averaged13.py' if s == 13 else 'shorter.py')))
    X = data['variables' if s == 13 else 'X']
    d = len(X)
    F = data['F']
    center = data['center']
    eps = data['radius' if s == 13 else 'eps']
    x = [t + eps * v for t, v in zip(center, X)]
    C = data['C']
    Ci = C.inv()
    taylor = [p.compose(*x) for p in F]
    W = [sum(C[i, k] * taylor[k] for k in range(d)) / eps for i in range(d)]
    T = [X[i] - W[i] for i in range(d)]
    for p in T:
        q = sum((sum(m) + 1) * abs(c) for m, c in p.to_dict().items())
        assert q < Q(1, 2)
    ds = [p.compose(*x) for p in data['d']]
    mon = [m for m in product(range(7), repeat=d) if sum(m) <= 6]
    terms = [
        (k, prod((v**e for v, e in zip(X, m)), start=data['one']))
        for k, p in enumerate(F)
        for m in mon if sum(m) + p.total_degree() <= 6
    ]
    residuals = data['residuals']
    A = [F[i] * q for i, q in terms]
    mat = fmpq_mat([[vs.get(m, 0) for m in mon]
                    for vs in (p.to_dict() for p in A + residuals)])
    B, rk = mat.transpose().rref()
    assert rk == (129 if s == 13 else 28)
    piv = [next(j for j in range(len(A)) if B[i, j]) for i in range(rk)]
    assert len(set(piv)) == rk
    rows = ds + T
    for j, resid in enumerate(residuals):
        R = [0 * X[0] for _ in range(d)]
        for i, k in enumerate(piv):
            t, p = terms[k]
            R[t] += B[i, len(A) + j] * p
        assert sum(p * q for p, q in zip(R, F)) == resid
        # Substitute F(center+eps*u) = eps * C^{-1} W(u).
        Qs = [eps * sum(Ci[k, i] * R[k] for k in range(d)).compose(*x) for i in range(d)]
        assert sum(p * q for p, q in zip(Qs, W)) == resid.compose(*x)
        rows.extend(Qs)
    dest = out / f'short{s}.txt'
    dest.write_text(''.join(encode(p) + '\n' for p in rows))
    print(s, len(rows), sum(len(p.to_dict()) for p in rows), dest.stat().st_size)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="Existing destination directory")
    args = parser.parse_args()
    for count in (13, 14):
        make(count, args.out)
