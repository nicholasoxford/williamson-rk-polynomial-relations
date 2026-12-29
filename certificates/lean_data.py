"""Construct hints for proof replay. Neither the row selections nor the sparse
elimination performed here are assumed correct by the Lean soundness proof."""

from audit import *

keep = set(json.loads((here / "rules.json").read_text())["retained"])


def solve(rows):
    src = [
        ({m: Q(x) for m, x in row.items() if x}, {i: Q(1)})
        for i, row in enumerate(rows)
    ]
    ans = []
    while True:
        cnt = Counter(
            m[0] for r, w in src for m in r if len(m) == 1 and m[0] not in keep
        )
        if not cnt:
            break
        _, u, j = min(
            ((cnt[m[0]] - 1) * (len(r) - 1), u, m[0])
            for u, (r, w) in enumerate(src)
            for m in r
            if len(m) == 1 and m[0] not in keep
        )
        r, w = src.pop(u)
        m = (j,)
        for a, b in src:
            if m in a:
                ratio = a[m] / r[m]
                for dst, s in [(a, r), (b, w)]:
                    for k, y in s.items():
                        dst[k] = dst.get(k, 0) - ratio * y
                        if not dst[k]:
                            del dst[k]
        ans.append((j, r, w))
    return ans[::-1]


def hints():
    tr = [[] for _ in levels]
    for d in range(6, 12):
        for a in range(len(ts)):
            if 3 * degree[a] > d:
                break
            for b in range(a + 1, len(ts)):
                if 2 * degree[b] + degree[a] > d:
                    break
                for c in levels[d - degree[a] - degree[b]]:
                    if c <= b:
                        continue
                    u = [
                        graft(i, j)
                        for i, j in [(b, c), (c, b), (c, a), (a, c), (a, b), (b, a)]
                    ]
                    w = [graft(i, j) for i, j in zip((a, a, b, b, c, c), u)]
                    tr[d].append(
                        (
                            [[a, b, c] + u + w],
                            [
                                (a, u[0]),
                                (a, u[1]),
                                (b, u[2]),
                                (b, u[3]),
                                (c, u[4]),
                                (c, u[5]),
                            ]
                            + [(i,) for i in w],
                        )
                    )
        for h in range(6, d):
            for f in levels[d - h]:
                for steps, terms in tr[h]:
                    ids = [graft(f, *m) for m in terms]
                    tr[d].append((steps + [[f] + ids], [(i,) for i in ids]))
    return tr


out = here.parent / "proof" / "data"


def fmt(row):
    return " ".join(map(str, row))


def write(name, lines):
    (out / name).write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    write("children.txt", (fmt([i, *cs]) for i, cs in enumerate(ts)))
    write("keep.txt", [fmt(sorted(keep))])
    ans = []
    raw = []
    for rows, origin in zip(generate(), hints(), strict=True):
        if not rows:
            continue
        assert len(origin) == len(rows)
        for j, r, w in solve(rows):
            scale = math.lcm(*(x.denominator for x in w.values()))
            line = [j, int(scale * r[(j,)])]
            for i, c in sorted(w.items()):
                line.extend((int(scale * c), i + len(raw)))
            ans.append(fmt(line))
        for steps, _ in origin:
            raw.append(";".join(fmt(s) for s in steps))
    write("steps.txt", ans)
    write("raw.txt", raw)
    print(len(raw), "raw rows,", len(ans), "solved pivots")
