"""Cost comparison on a nonlinear oscillator, with a classical RK4 baseline."""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def rhs(z):
    return (1j + 1 - abs(z) ** 2) * z


def integrate(n, AB):
    h = 2 * mp.pi / n
    z = mp.mpc(1)
    for _ in range(n):
        if AB:
            v = 0
            for a, b in AB:
                v = a * v + h * rhs(z)
                z += b * v
        else:
            a = h * rhs(z)
            b = h * rhs(z + a / 2)
            c = h * rhs(z + b / 2)
            d = h * rhs(z + c)
            z += (a + 2 * b + 2 * c + d) / 6
    return abs(z - 1)


if __name__ == "__main__":
    tables = {"RK4": None}
    import yan
    tables["YRK135"] = yan.coefficients()
    for f in sorted(Path(__file__).parent.glob("w*.json")):
        t = json.loads(f.read_text())
        tables[f.stem.upper()] = list(zip(map(mp.mpf, t["A"]), map(mp.mpf, t["B"])))
    print("method budget calls steps error slope")
    for name, ab in tables.items():
        s = len(ab) if ab else 4
        prev = None
        for budget in (360, 720, 1440, 2880):
            n = budget // s
            err = integrate(n, ab)
            slope = mp.log(prev / err) / mp.log(n / old) if prev else mp.nan
            print(name, budget, n * s, n, mp.nstr(err, 7), mp.nstr(slope, 5))
            prev, old = err, n
