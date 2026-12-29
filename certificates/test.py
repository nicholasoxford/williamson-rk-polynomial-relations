"""Independent numerical examples using the decimal tables. Needs mpmath."""

from pathlib import Path
import json
import mpmath as mp

mp.mp.dps = 50


def rotate(w):
    x, y, z = w
    M = mp.matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    a = mp.norm(w)
    if not a:
        return mp.eye(3)
    return mp.eye(3) + mp.sin(a) / a * M + 2 * (mp.sin(a / 2) / a) ** 2 * (M * M)


def examples(table, count):
    A, B = [[mp.mpf(x) for x in table[ray]] for ray in ["A", "B"]]
    u = mp.mpf(1)
    h = mp.mpf(".5") / count
    for _ in range(count):
        v = mp.mpf(0)
        for a, b in zip(A, B):
            v = a * v + h * u * u
            u += b * v
    h = mp.mpf(1) / count
    R = mp.eye(3)
    for i in range(count):
        t = i * h
        v = mp.matrix(3, 1)
        clock = mp.mpf(0)
        for a, b in zip(A, B):
            v = a * v + h * mp.matrix([t * mp.cos(t), t * mp.sin(t), 1])
            clock = a * clock + h
            t += b * clock
            R = rotate(b * v) * R
    exact = rotate(mp.matrix([0, 0, 1])) * rotate(mp.matrix([mp.mpf(".5"), 0, 0]))
    return abs(u - 2), mp.norm(R - exact)


if __name__ == "__main__":
    for path in sorted(Path(__file__).parent.glob("w*.json")):
        d = json.loads(path.read_text())
        print(path.name, "steps, Riccati error, rotation error, observed orders")
        last = None
        for n in [4, 8, 16, 32, 64]:
            cur = examples(d, n)
            orders = (
                []
                if last is None
                else [float(mp.log(y / x, 2)) for x, y in zip(cur, last)]
            )
            print(
                n, *["%.5g" % x for x in cur], *["%.4f" % y for y in orders], flush=True
            )
            last = cur
