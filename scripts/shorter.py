"""Independent check of the 14-stage example in the paper, section on shorter methods.
Run using python-flint 0.9.0. All tests are over the rationals.
Blanes and Escorihuela-Tomas, arXiv:2604.03457v2, Sec. 3.1.
Blanes, Casas and Thalhammer, Appl. Numer. Math. 146 (2019), pp. 403, 405.
"""
from math import factorial, prod
from itertools import product
from flint import fmpq as Q, fmpq_mat, fmpq_mpoly_ctx
if not __debug__:
    raise RuntimeError("Assertions required")
X = a,b,c = fmpq_mpoly_ctx.get(["a","b","c"]).gens()
one = 1 + 0*a
alpha = [a,b,c,1-2*(a+b+c),c,b,a]
assert sum(alpha) == 1
F = [sum(t**3 for t in alpha), sum(t**5 for t in alpha),
     sum(t**3*sum(alpha[:i])*sum(alpha[:i+1]) for i,t in enumerate(alpha))]
center = [Q(x,10**20) for x in (78451361047755726382,23557321335935813369,-117767998417887100695)]
eps = Q(1,10**16)
def majorant(p):
    """Absolute monomial bound after exact translation by the center."""
    q = p.compose(*[x+t for x,t in zip(X,center)])
    return sum((abs(v)*eps**sum(m) for m,v in q.to_dict().items()), Q(0))
J = [[f.derivative(j) for j in range(3)] for f in F]
C = fmpq_mat([[p(*center) for p in row] for row in J]).inv()
eta = max(abs(sum(C[i,k]*F[k](*center) for k in range(3))) for i in range(3))
rho = max(sum(majorant(int(i==j)-sum(C[i,k]*J[k][j] for k in range(3)))
              for j in range(3)) for i in range(3))
assert eta < Q(1,10**18) and rho < Q(1,10**10)
assert 0 <= rho < 1 and eta + eps*rho < eps
print("Contraction verified: radius 1e-16, eta < 1e-18, rho < 1e-10.")
d = []
for i,t in enumerate(alpha):
    d.extend([(t+(alpha[i-1] if i else 0))*Q(1,2),t])
assert len(d)==14
assert all(abs(t(*center))-majorant(t-t(*center)) > Q(1,100) for t in d)
print("All 14 shear lengths have absolute value > 1/100 on the whole box.")
# Eliminating velocity gives z_i = z_(i-2) + d_i F_tree(z_(i-1)).
sizes, kids, gamma = [], [], []
def forests(n, first=0):
    if not n:
        yield ()
        return
    for i in range(first,len(sizes)):
        if sizes[i] > n:
            break
        for tail in forests(n-sizes[i],i):
            yield (i,)+tail
for n in range(1,7):
    for u in list(forests(n-1)):
        sizes.append(n)
        kids.append(u)
        gamma.append(n*prod(gamma[k] for k in u))
assert [sizes.count(n) for n in range(1,7)] == [1,1,2,4,9,20]
zprev = z = [0*one]*37
for t in d:
    zprev,z = z,[w+t*prod(z[k] for k in u) for w,u in zip(zprev,kids)]
residuals = [v-Q(1,g) for v,g in zip(z,gamma)]
# Membership in the ideal by exact linear algebra on coefficients.
mon = [m for m in product(range(7),repeat=3) if sum(m)<=6]
multiples = [f*a**i*b**j*c**k for f in F for i,j,k in mon
             if i+j+k+f.total_degree()<=6]
def rank(ps):
    assert all(p.total_degree()<=6 for p in ps)
    return fmpq_mat([[v.get(m,0) for m in mon] for v in (p.to_dict() for p in ps)]).rank()
r = rank(multiples)
assert rank(multiples+residuals) == r
print("Rational span rank",r,"unchanged by all 37 order residuals.")
p0 = p1 = [one]+[0*one]*7
for t in d:
    p0,p1 = p1,[one]+[p0[i]+t*p1[i-1] for i in range(1,8)]
fail = p1[7]-Q(1,factorial(7))
v = fail(*center)
assert abs(v)-majorant(fail-v)>Q(1,10**6)
print("Order-seven chain defect has magnitude > 1e-6 throughout the box.")
print("An exact order-six Williamson method with 14 stages exists.")
