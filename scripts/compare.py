"""Separate the recorded parameter boxes from alternating D-splitting.
This tests a necessary condition in the displayed stage order only.
"""
import json
from fractions import Fraction as Q
from pathlib import Path

for s in (9,10,18,19,20):
    data = json.loads((Path(__file__).resolve().parents[1] /
                       f"certificates/w{s:02}.json").read_text())
    a, b, c, r = map(Q, (data["A"][1], data["B"][0], data["B"][1], data["radius"]))
    # A_2 B_2 + B_1 over the larger closed cube, including inactive variables
    delta = abs(a*c+b) - r*(1+abs(a)+abs(c)+r)
    if not (len(data['B']) == s and r == Q(1,10**42) and delta > Q(4,1000)):
        raise ValueError(f"W{s:02} failed separation")
    print(f"W{s:02}  |B1 + A2 B2| >= {int(delta * 10**8)}/10^8 > 0.004")
