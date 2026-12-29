#!/usr/bin/env python3
"""Independent root and stability checker. Python 3.10+, standard library only.

Run from a release root with the certificates directory as the argument.
Inputs are the five w*.json files. No transformation scripts, modular witnesses,
precomputed inverse matrices, or interval libraries enter the certificates.
"""

import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
from typing import NamedTuple

D = 10**130
R = Q("1e-42")


class Claim(NamedTuple):
    order: int
    eta: str
    rho: str
    defect: str
    real: str
    imag: str
    imag_pieces: int


CASES = {
    9: Claim(5, "5.0e-86", "7.2e-33", "7.460e-4", "3.2", "1.70", 1),
    10: Claim(5, "2.7e-86", "1.6e-34", "6.645e-5", "4.1", "1.78", 1),
    18: Claim(6, "4.9e-86", "9.8e-29", "4.127e-6", "6.0", "4.50", 1),
    19: Claim(6, "4.3e-86", "2.2e-29", "7.185e-7", "7.5", "9.00", 4),
    20: Claim(6, "4.7e-86", "3.1e-29", "1.581e-7", "8.1", "4.60", 1),
}


def require(test, message):
    if not test:
        raise ValueError(message)


def interval(x):
    """Outward conversion of a rational to an interval in units of 1/D."""
    v = Q(x) * D
    return Bounds(v.numerator // v.denominator, -(-v.numerator // v.denominator))


class Bounds(NamedTuple):
    lo: int
    hi: int

    def __neg__(self):
        return Bounds(-self.hi, -self.lo)

    def __add__(self, other):
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    def __mul__(self, other):
        if self == ZERO or other == ZERO:
            return ZERO
        if self == ONE:
            return other
        if other == ONE:
            return self
        a, b = self
        c, d = other
        v = (a * c, a * d, b * c, b * d)
        return Bounds(min(v) // D, -(-max(v) // D))

    def magnitude(self):
        return max(-self.lo, self.hi)


ZERO = Bounds(0, 0)
ONE = Bounds(D, D)


class Jet(NamedTuple):
    center: Bounds
    value: Bounds
    partials: tuple

    @staticmethod
    def tight(center, value, grad):
        # For every coefficient x in the box, the segment from x0 to x
        # remains inside the box. The mean value theorem bounds any node
        # by its center enclosure plus radius times the gradient 1-norm.
        rad = -(-R.numerator * sum(t.magnitude() for t in grad) // R.denominator)
        lo = max(center.lo - rad, value.lo)
        hi = min(center.hi + rad, value.hi)
        require(lo <= hi, "inconsistent mean value enclosure")
        return Jet(center, Bounds(lo, hi), grad)

    def __add__(self, other):
        grad = tuple(a + b for a, b in zip(self.partials, other.partials, strict=True))
        return Jet.tight(self.center + other.center, self.value + other.value, grad)

    def __mul__(self, other):
        grad = tuple(a * other.value + self.value * b
                     for a, b in zip(self.partials, other.partials, strict=True))
        return Jet.tight(self.center * other.center, self.value * other.value, grad)


def rooted_trees(p):
    """Enumerate parent maps with parent < vertex, quotient by child multisets.

    Every rooted tree admits a labelling that puts parents first. Sorting the
    child indices at each vertex forgets sibling order and gives the same code
    precisely for isomorphic rooted trees.
    """
    index, gamma = {}, []
    for n in range(1, p + 1):
        level = set()
        for parents in product(*(range(i) for i in range(1, n))):
            children = [[] for _ in range(n)]
            for i in reversed(range(1, n)):
                code = tuple(sorted(children[i]))
                children[parents[i - 1]].append(index[code])
            level.add(tuple(sorted(children[0])))
        for code in sorted(level):
            index[code] = len(index)
            gamma.append(n * prod(gamma[i] for i in code))
    require(len(index) == {5: 17, 6: 37}[p], "tree census")
    if p == 6:
        require(index[(index[(0, 2)],)] == 30 and index[(index[(1, 1)],)] == 32,
                "tree labels for order-six reduction")
    return list(index), gamma


def tableau(x):
    """Rows of the full explicit tableau for stages 2,...,s and the output.

    M[i,j] = B[j] + A[j+1] M[i,j+1] for j<i, with diagonal B[i].
    Here the row number is the last included stage, starting at zero.
    """
    s = (len(x) + 1) // 2
    rows = []
    for i in range(s):
        rev = [x[i]]
        for j in range(i - 1, -1, -1):
            rev.append(x[j] + x[s + j] * rev[-1])
        rows.append(rev[::-1])
    return rows


def dot(row, vector, zero):
    # A truncated row omits trailing zeros.
    return sum((a * vector[j] for j, a in enumerate(row)), zero)


def evaluate(center, active, trees, gamma, radius):
    """Evaluate weights tree by tree, using explicit tableau sums."""
    require(0 <= radius <= R, "radius exceeds the mean value bound")
    m = len(active)
    none = (ZERO,) * m
    zero, one = Jet(ZERO, ZERO, none), Jet(ONE, ONE, none)
    xs = []
    for k, coeff in enumerate(center):
        width = radius if k in active else 0
        v = Bounds(interval(coeff - width).lo, interval(coeff + width).hi)
        grad = tuple(ONE if j == k else ZERO for j in active)
        xs.append(Jet(interval(coeff), v, grad))
    rows = tableau(xs)
    columns, f, jac = [], [], []
    for children, g in zip(trees, gamma, strict=True):
        forcing = [prod((columns[k][j] for k in children), start=one)
                   for j in range(len(rows))]
        column = [zero] + [dot(row, forcing, zero) for row in rows]
        columns.append(column)
        f.append(column[-1].value + interval(Q(-1, g)))
        jac.append(column[-1].partials)
    return f, jac


def inverse_hint(matrix):
    """Gauss–Jordan gives an untrusted approximate inverse, then quantize it."""
    n = len(matrix)
    with localcontext() as ctx:
        ctx.prec = 112
        rows = [[Decimal(t.lo + t.hi) / (2 * D) for t in row]
                + [Decimal(int(i == j)) for j in range(n)] for i, row in enumerate(matrix)]
        for k in range(n):
            b = max(range(k, n), key=lambda i: abs(rows[i][k]))
            rows[k], rows[b] = rows[b], rows[k]
            pivot = rows[k][k]
            rows[k] = [u / pivot for u in rows[k]]
            for i, row in enumerate(rows):
                if i != k:
                    rows[i] = [a - row[k] * b for a, b in zip(row, rows[k], strict=True)]
        return [[interval(Q(t)) for t in row[n:]] for row in rows]


def inverse_error(c, jac):
    """Upper bound for the infinity norm of I - C J."""
    cols = list(zip(*jac, strict=True))
    return Q(max(sum((dot(row, col, ZERO) + (-ONE if i == j else ZERO)).magnitude()
                     for j, col in enumerate(cols)) for i, row in enumerate(c)), D)


def contraction(center, active, claim):
    trees, gamma = rooted_trees(claim.order)
    f, jac = evaluate(center, active, trees, gamma, 0)
    _, box_jac = evaluate(center, active, trees, gamma, R)
    require(max(t.magnitude() for t in f) < D * Q("1.4e-86"), "all center residuals")
    keep = [i for i in range(len(trees)) if i not in (30, 32)]
    require(len(keep) == len(active), "square active system")
    jac = [jac[i] for i in keep]
    c = inverse_hint(jac)
    # δ = ||I - C J0|| < 1 certifies both C and J0 are invertible.
    # For the paper's exact preconditioner J0^-1 = (C J0)^-1 C the
    # bounds below follow by a Neumann series and the triangle inequality.
    delta = inverse_error(c, jac)
    require(delta < 1, "invertible center Jacobian")
    rhs = [f[i] for i in keep]
    eta = Q(max(dot(row, rhs, ZERO).magnitude() for row in c), D) / (1 - delta)
    rho = (inverse_error(c, [box_jac[i] for i in keep]) + delta) / (1 - delta)
    require(rho < 1 and eta + rho * R < R, "strict contraction on the active box")
    require(eta < Q(claim.eta), "published step bound")
    require(rho < Q(claim.rho), "published contraction bound")
    return eta, rho


def negative(upper, left, right, depth=0):
    """Certify negativity on [left,right] using exact rational arithmetic.

    The input consists of upper coefficient bounds in ascending powers of u.
    For u>=0 this upper polynomial is a pointwise bound. Substitute
    u=(left + right*t)/(1+t), and multiply by (1+t)^d. Strict negativity
    of all power coefficients proves negativity including at the endpoints.
    These are the Bernstein coefficients multiplied by positive binomials.
    Recompute on each half from the original polynomial if needed.
    """
    d = len(upper) - 1
    values = [Q(0)] * (d + 1)
    for j, c in enumerate(upper):
        for k in range(j + 1):
            term = c * comb(j, k) * left ** (j - k) * right**k
            for r in range(d - j + 1):
                values[k + r] += term * comb(d - j, r)
    if max(values) < 0:
        return 1
    require(depth < 12, "axis sign inconclusive")
    mid = (left + right) / 2
    return negative(upper, left, mid, depth + 1) + negative(upper, mid, right, depth + 1)


def stability(center, claim):
    # Deliberately widen every free entry, including the inactive ones.
    rows = tableau([Bounds(interval(x - R).lo, interval(x + R).hi) for x in center])
    # c_k = b^T A^(k-1) 1 for the explicit Butcher tableau (A,b).
    col = [ONE] * len(rows)
    coeff = [ONE]
    for _ in rows:
        coeff.append(dot(rows[-1], col, ZERO))
        col = [ZERO] + [dot(row, col, ZERO) for row in rows[:-1]]
    p = claim.order
    defect = coeff[p + 1] + interval(Q(-1, factorial(p + 1)))
    require(defect.lo > 0, "positive next-order chain defect")
    expected = Q(claim.defect)
    half_unit = Q(10) ** Decimal(claim.defect).as_tuple().exponent / 2
    require((expected - half_unit) * D < defect.lo <= defect.hi < (expected + half_unit) * D,
            "rounded defect")
    real, imag = [], []
    for k in range(1, 2 * len(rows) + 1):
        terms = [(j, coeff[j] * coeff[k - j]) for j in range(len(coeff))
                 if 0 <= k - j < len(coeff)]
        u = sum((t for _, t in terms), ZERO)
        real.append((-u if k % 2 else u).hi)
        # The coefficients of |P(i sqrt u)|^2 - 1 through floor(p/2)
        # vanish at the exact order-p root. This need not hold at the center.
        if k % 2 == 0 and k > p:
            v = sum((-t if (j + k // 2) % 2 else t for j, t in terms), ZERO)
            imag.append(v.hi)
    re = negative(real, Q(0), Q(claim.real))
    im = negative(imag, Q(0), Q(claim.imag) ** 2)
    require((re, im) == (1, claim.imag_pieces), "published subdivision counts")
    return defect, re, im


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, default=Path("certificates"))
    directory = parser.parse_args().directory
    for s, claim in CASES.items():
        data = json.loads((directory / f"w{s:02}.json").read_text())
        a, b, active = data["A"], data["B"], data["active"]
        require(len(a) == len(b) == s and a[0] == "0", "stage data")
        require(data["order"] == claim.order and Q(data["radius"]) == R, "order or radius")
        require(all(type(j) is int and 0 <= j < 2 * s - 1 for j in active)
                and len(active) == len(set(active)), "active coordinates")
        center = list(map(Q, b + a[1:]))
        eta, rho = contraction(center, active, claim)
        defect, re, im = stability(center, claim)
        # Only diagnostics use binary floating point.
        print(f"W{s:02} p={claim.order} dim={len(center) - len(active)} "
              f"eta~{float(eta):.7e} rho~{float(rho):.7e} "
              f"defect~{defect.lo/D:.7e} real={claim.real} imag={claim.imag} "
              f"pieces={re}/{im}", flush=True)
    print("All five active boxes, center residuals, chain defects and axis checks passed.")


if __name__ == "__main__":
    main()
