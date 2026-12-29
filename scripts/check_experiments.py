#!/usr/bin/env python3
"""Independent convergence experiments at 75 digits, for rounded coefficients.

Use the explicit tableau instead of the two-register implementation. For the
rotation, use unit quaternions instead of rotation matrices. This is a numerical
cross-check, separate from the rigorous root and axis certificates.
"""

import argparse
import json
import re
from pathlib import Path

from mpmath import mp

mp.dps = 75
BUDGETS = (360, 720, 1440, 2880)
STEPS = (4, 8, 16, 32, 64)

# Values printed in the comparison table.
COMPARISONS = {
    "RK4":    ("1.45e-6", "9.06e-8",  "5.66e-9",  "3.54e-10", "4.00"),
    "YRK135": ("7.05e-7", "1.79e-8",  "5.29e-10", "1.57e-11", "5.04"),
    "W09":    ("5.14e-7", "1.50e-8",  "4.52e-10", "1.39e-11", "5.03"),
    "W10":    ("6.73e-8", "1.77e-9",  "5.04e-11", "1.50e-12", "5.07"),
    "W18":    ("2.72e-7", "4.00e-9",  "6.01e-11", "9.19e-13", "6.03"),
    "W19":    ("1.78e-8", "2.52e-10", "3.73e-12", "5.67e-14", "5.98"),
    "W20":    ("1.67e-8", "2.72e-10", "4.33e-12", "6.83e-14", "5.99"),
}


def expect(x, rounded):
    if mp.mpf(mp.nstr(x, 3)) != mp.mpf(rounded):
        raise ValueError(f"expected {rounded}, got {mp.nstr(x, 8)}")


def tableau(a, b):
    """Rows of the stage matrix, followed by the output weights."""
    rows = [[]]
    for i, bi in enumerate(b):
        row = [bi]
        for j in range(i - 1, -1, -1):
            row.append(b[j] + a[j + 1] * row[-1])
        rows.append(row[::-1])
    return rows


def oscillator(rows, n):
    h = 2 * mp.pi / n
    x, y = mp.mpf(1), mp.mpf(0)
    for _ in range(n):
        dx, dy = [], []
        for row in rows[:-1]:
            a, b = x + mp.fdot(row, dx), y + mp.fdot(row, dy)
            f = 1 - a * a - b * b
            dx.append(h * (f * a - b))
            dy.append(h * (a + f * b))
        x += mp.fdot(rows[-1], dx)
        y += mp.fdot(rows[-1], dy)
    return mp.hypot(x - 1, y)


def riccati(rows, n):
    h = mp.mpf(1) / (2 * n)
    y = mp.mpf(1)
    for _ in range(n):
        dy = []
        for row in rows[:-1]:
            dy.append(h * (y + mp.fdot(row, dy)) ** 2)
        y += mp.fdot(rows[-1], dy)
    return abs(y - 2)


def compose(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (a * e - b * f - c * g - d * h,
            a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f,
            a * h + b * g - c * f + d * e)


def quaternion(x, y, z):
    theta = mp.sqrt(x * x + y * y + z * z)
    k = mp.sinc(theta / 2) / 2
    return mp.cos(theta / 2), k * x, k * y, k * z


def rotation(rows, n):
    h = mp.mpf(1) / n
    q = (1, 0, 0, 0)
    for i in range(n):
        wx, wy, wz = [], [], []
        for j, row in enumerate(rows[1:]):
            t = h * (i + mp.fsum(rows[j]))
            wx.append(h * t * mp.cos(t))
            wy.append(h * t * mp.sin(t))
            wz.append(h)
            # Consecutive tableau rows differ by the weights for the
            # current left-multiplying exponential.
            change = [v - w for v, w in zip(row, rows[j] + [0], strict=True)]
            step = quaternion(*(mp.fdot(change, w) for w in (wx, wy, wz)))
            q = compose(step, q)
    inv = compose(quaternion(mp.mpf("-0.5"), 0, 0), quaternion(0, 0, -1))
    relative = compose(inv, q)
    return mp.sqrt(8 * mp.fdot(relative[1:], relative[1:]))


def tables(directory):
    yield "RK4", [[], [0.5], [0, 0.5], [0, 0, 1], [mp.mpf(i) / 6 for i in (1, 2, 2, 1)]]
    # Read the transcribed decimal strings from the supplement as data.
    yan = (directory / "yan.py").read_text()
    ab = [list(map(mp.mpf, re.search(rf'\b{letter}\s*=\s*"""([^"]+)"""', yan)[1].split()))
          for letter in ("A", "B")]
    yield "YRK135", tableau(*ab)
    for name in list(COMPARISONS)[2:]:
        data = json.loads((directory / (name.lower() + ".json")).read_text())
        yield name, tableau(*(list(map(mp.mpf, data[key])) for key in ("A", "B")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, default=Path("certificates"))
    directory = parser.parse_args().directory
    for name, rows in tables(directory):
        s = len(rows) - 1
        ns = [budget // s for budget in BUDGETS]
        errs = [oscillator(rows, n) for n in ns]
        slope = mp.log(errs[-2] / errs[-1]) / mp.log(mp.mpf(ns[-1]) / ns[-2])
        for x, expected in zip(errs + [slope], COMPARISONS[name], strict=True):
            expect(x, expected)
        print(name, "calls", [n * s for n in ns], "oscillator",
              *(mp.nstr(x, 8) for x in errs), "slope", mp.nstr(slope, 6), flush=True)
        if name.startswith("W"):
            for n in STEPS:
                y, u = riccati(rows, n), rotation(rows, n)
                if name == "W18" and n in (32, 64):
                    expect(y, "1.60e-13" if n == 32 else "2.58e-15")
                    expect(u, "3.72e-15" if n == 32 else "5.80e-17")
                print(name, n, "Riccati", mp.nstr(y, 8), "rotation", mp.nstr(u, 8))
    print("All printed oscillator, slope, Riccati and rotation values reproduced.")


if __name__ == "__main__":
    main()
