import numpy as np, math


def trees(P):
    ts = [()]
    order = [1]
    gamma = [1]
    sym = [1]

    def add(n, m, t):
        if n == 0:
            yield t
        else:
            for i in range(m, len(ts)):
                if order[i] > n:
                    break
                yield from add(n - order[i], i, t + (i,))

    for j in range(2, P + 1):
        for t in add(j - 1, 0, ()):
            ts.append(t)
            order.append(j)
            gamma.append(j * math.prod(gamma[i] for i in t))
            sym.append(
                math.prod(sym[i] for i in t)
                * math.prod(math.factorial(t.count(q)) for q in set(t))
            )
    return ts, np.array(order), np.array(gamma), np.array(sym)
