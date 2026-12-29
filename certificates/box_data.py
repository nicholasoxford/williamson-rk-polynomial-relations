"""Convert decimal centers losslessly. Supply rounded preconditioners as hints.
Their accuracy is checked by the Lean interval program, never assumed."""

from verify import *
from fractions import Fraction

here = Path(__file__).parent
D = 10**120


def integer(x):
    y = Fraction(x) * D
    assert y.denominator == 1
    return y.numerator


def hints(name, real, imag):
    d = json.loads((here / (name + ".json")).read_text())
    seq = d["B"] + d["A"][1:]
    _, J = equations(d["order"], [arb(x) for x in seq], d["active"])
    C = J.inv()
    assert d["radius"] == "1e-42"
    rows = [[d["order"], real, imag], d["active"], list(map(integer, seq))]
    for i in range(len(d["active"])):
        rows.append(
            [
                integer(C[i, j].mid().str(98, radius=False))
                for j in range(len(d["active"]))
            ]
        )
    return "\n".join(" ".join(map(str, l)) for l in rows)


if __name__ == "__main__":
    args = [
        ("w09", 320, 170),
        ("w10", 410, 178),
        ("w18", 600, 450),
        ("w19", 750, 900),
        ("w20", 810, 460),
    ]
    path = here.parent / "proof" / "data" / "boxes.txt"
    path.write_text("\n\n".join(hints(*a) for a in args) + "\n")
