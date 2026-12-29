"""Independent check of Yoshida's composition after conversion to Williamson form.

Requires python-flint 0.9.0.  The analytic lower bound uses Yoshida (1990),
equations (4.12)-(4.14). The enclosures below verify numerical agreement at
every classical tree through order twelve. Zero containment alone cannot
prove exact equality. The next chain is rigorously separated from its target.
"""
from itertools import combinations_with_replacement, groupby, product
from math import prod
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Assertions required")
ctx.prec = 1536
zero = arb(0)
one = arb(1)

# Compose x, y, x copies of the previous symmetric method at each level.
alpha = [one]
for p in range(2, 12, 2):
    r = arb(2).root(p+1)
    x = one/(2-r)
    y = -r*x
    assert 1 < r < 2 and (2*x+y).contains(1)
    assert (2*x**(p+1)+y**(p+1)).contains(0)
    alpha = [s*t for s in (x,y,x) for t in alpha]
assert len(alpha) == 243 and sum(alpha).contains(1)

# Compose Strang shears, merging adjacent actions on the same component.
shears = ((k,u) for t in alpha for k,u in ((1,t/2),(0,t),(1,t/2)))
merged = [(k,sum(u for _,u in group)) for k,group in groupby(shears,lambda m:m[0])]
assert len(merged) == 487 and all(k == (1-i%2) for i,(k,d) in enumerate(merged))
d = [b for k,b in merged[:-1]]  # Last shear only changes component 1.
assert len(d) == 486 and sum(d[1::2]).contains(1)
assert all(abs(b)>arb("0.066") and abs(b)<4 for b in d)
coef = [(zero,d[0])] + [(-u/v,v) for u,v in zip(d,d[1:])]
print("precision in bits",ctx.prec,"Strang factors",len(alpha),"merged",len(merged),"retained",len(d))
print("min |B|",min(abs(b).lower() for b in d).str(12),"max |B|",max(abs(b).upper() for b in d).str(12))

# Generate trees by partitions of n-1 and multisets within each child size.
def partitions(n,least=1):
    if n == 0:
        yield ()
    for j in range(least,n+1):
        for tail in partitions(n-j,j):
            yield (j,) + tail
def forests(n):
    for part in partitions(n):
        choices = [combinations_with_replacement(ids[k],len(list(group)))
                   for k,group in groupby(part)]
        for group in product(*choices):
            yield tuple(j for block in group for j in block)
ids = {}
children, gamma = [], []
for n in range(1,13):
    start = len(children)
    for u in forests(n-1):
        children.append(u)
        gamma.append(n*prod(gamma[j] for j in u))
    ids[n] = range(start,len(children))
assert len(children) == len(set(children)) == 7813
assert list(map(len,ids.values())) == [1,1,2,4,9,20,48,115,286,719,1842,4766]
chain = ()
for n in range(1,13):
    chain = (children.index(chain),)
children.append(chain)
gamma.append(13*gamma[chain[0]])
assert gamma[-1] == 6227020800

# Direct Williamson stages, avoiding in-place reuse of a child's new weight.
z = [zero]*len(children)
w = [zero]*len(children)
for a,b in coef:
    for j in reversed(range(len(children))):
        f = one
        for i in children[j]:
            f = f*z[i]
        w[j] = a*w[j] + f
        z[j] = z[j] + b*w[j]
res = [value-one/g for value,g in zip(z,gamma)]
print("size   count  bound on max absolute residual")
for n,group in ids.items():
    assert all(res[j].contains(0) for j in group)
    bound = max(abs(res[j]).upper() for j in group)
    print(f"{n:4d}  {len(group):6d}  {bound.str(7)}")
    assert bound < arb("3.49e-418")
assert arb("0.09195") < res[-1] < arb("0.09196")
print("degree-thirteen chain residual",res[-1].str(25))
