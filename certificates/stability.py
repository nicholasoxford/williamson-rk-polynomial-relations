"""Rigorous lower bounds on axis intervals using Arb and Bernstein coefficients."""

from verify import *
from math import comb


def negative(poly, end):
    d = len(poly) - 1
    scaled = [x * end**i for i, x in enumerate(poly)]
    v = [
        sum(scaled[i] * comb(k, i) / comb(d, i) for i in range(k + 1))
        for k in range(d + 1)
    ]

    def go(v, depth):
        if all(x < 0 for x in v):
            return 1
        assert depth < 28
        left = [v[0]]
        right = [v[-1]]
        while len(v) > 1:
            v = [(a + b) / 2 for a, b in zip(v, v[1:])]
            left.append(v[0])
            right.append(v[-1])
        return go(left, depth + 1) + go(right[::-1], depth + 1)

    return go(v, 0)


def stability(path, real, imag):
    data = json.loads(Path(path).read_text())
    p = data["order"]
    n = len(data["B"])
    check(path)
    x = [arb(u, arb(data["radius"])) for u in data["B"] + data["A"][1:]]
    v = [arb(0)] * (n + 1)
    z = [arb(1)] + v[1:]
    for i in range(n):
        a = x[n + i - 1] if i else arb(0)
        v = [a * r + t for r, t in zip(v, [arb(0)] + z[:-1])]
        z = [r + x[i] * t for r, t in zip(z, v)]
    q = [arb(0)] * (2 * n + 1)
    w = [arb(0)] * (n + 1)
    for i, v in enumerate(z):
        for j, y in enumerate(z):
            q[i + j] += (-1) ** (i + j) * v * y
            if (i + j) % 2 == 0:
                w[(i + j) // 2] += (-1) ** ((i + j) // 2 + j) * v * y
    # The lower imaginary terms vanish by certified exact order.
    print("stable real to -" + real, "pieces", negative(q[1:], arb(real)))
    print(
        "stable imaginary through",
        imag,
        "pieces",
        negative(w[p // 2 + 1 :], arb(imag) ** 2),
    )


if __name__ == "__main__":
    root = Path(__file__).parent
    stability(root / "w09.json", "3.2", "1.7")
    stability(root / "w18.json", "6.0", "4.5")
    stability(root / "w19.json", "7.5", "9.0")
    stability(root / "w10.json", "4.1", "1.78")
    stability(root / "w20.json", "8.1", "4.6")
