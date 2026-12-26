"""Proposition 8 of PROOF.md: for 7 <= n <= 25 the set {1, 4, n-2, n-1} is the label of a factor of some chain of length n.

The curve is lambda = 1/(z^2-1), w^2 = T(z)/(z^2-1)^2 with T = (z-q1)(z-q4)(z-q')(z-q''), for rational q with
q1+q4+q'+q'' = 0 and q1+4q4+(n-2)q'+(n-1)q'' = 0.  The unknowns are a_2, a_3, a_n, c_{n-1}.  All other a_i, c_k follow one after
the other, and four equations remain.  The Krawczyk test in ball arithmetic proves that they have a solution near the start point of
longer_chains.json, and the same balls show that the a_i are distinct and the c_k are not zero.

Usage: python longer_chains.py [n ...]        (needs python-flint; all lengths take less than two minutes)
"""
import json, os, sys
from fractions import Fraction
from flint import acb, acb_mat, arb, ctx, fmpq

ctx.prec = 400


def ball(x):
    return acb(arb(fmpq(x.numerator, x.denominator)))


class Jet:
    """A ball together with the balls of its four partial derivatives."""
    __slots__ = ("v", "d")

    def __init__(self, v, d=None):
        self.v, self.d = v, d or [acb(0)] * 4

    @staticmethod
    def of(x):
        return x if isinstance(x, Jet) else Jet(ball(Fraction(x)))

    def __add__(self, o):
        o = Jet.of(o)
        return Jet(self.v + o.v, [x + y for x, y in zip(self.d, o.d)])

    def __neg__(self):
        return Jet(-self.v, [-x for x in self.d])

    def __sub__(self, o):
        return self + (-Jet.of(o))

    def __mul__(self, o):
        o = Jet.of(o)
        return Jet(self.v * o.v, [x * o.v + self.v * y for x, y in zip(self.d, o.d)])

    def __truediv__(self, o):
        o = Jet.of(o)
        q = self.v / o.v
        return Jet(q, [(x - q * y) / o.v for x, y in zip(self.d, o.d)])

    __radd__, __rmul__ = __add__, __mul__

    def __rsub__(self, o):
        return Jet.of(o) - self


# Polynomials in z are lists of coefficients, constant term first.
def mul(p, q):
    r = [Jet.of(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] = r[i + j] + x * y
    return r


def combine(p, c, q):
    """p - c q"""
    zero = Jet.of(0)
    size = max(len(p), len(q))
    p, q = p + [zero] * (size - len(p)), q + [zero] * (size - len(q))
    return [x - c * y for x, y in zip(p, q)]


def at(p, x):
    s = Jet.of(0)
    for c in reversed(p):
        s = s * x + c
    return s


def divide(p, x):
    """The quotient of p by z - x.  The remainder is zero by the choice of a and c."""
    q, s = [None] * (len(p) - 1), Jet.of(0)
    for i in range(len(p) - 1, 0, -1):
        s = s * x + p[i]
        q[i - 1] = s
    return q


def line(x):
    return [-Jet.of(x), Jet.of(1)]


def site(a):
    """(z^2 - 1)(lambda + a)"""
    return [1 - Jet.of(a), Jet.of(0), Jet.of(a)]


def one_condition(U, V, x):
    """c and (U - c V)/(z - x)"""
    c = at(U, x) / at(V, x)
    return c, divide(combine(U, c, V), x)


def two_conditions(e, V, x, y):
    """a, c and (site(a) e - c V)/((z - x)(z - y))"""
    ex, ey, vx, vy = at(e, x), at(e, y), at(V, x), at(V, y)
    mx, my = ex * (x * x - 1), ey * (y * y - 1)
    det = my * vx - mx * vy
    a, c = (ex * vy - ey * vx) / det, (my * ex - mx * ey) / det
    return a, c, divide(divide(combine(mul(site(a), e), c, V), x), y)


def solve_chain(n, q, X, m):
    """The numbers a_i, c_k (k != m), the left polynomials e_0..e_m and the right polynomials f_0..f_{n-m}."""
    q1, q4, qp, qq = q
    a, c = {2: X[0], 3: X[1], n: X[2]}, {n - 1: X[3]}
    for s, x in zip((1, 4, n - 2, n - 1), q):
        a[s] = Jet.of(-1 / (x * x - 1))
    left, right = mul(line(q1), line(q4)), mul(line(qp), line(qq))
    e = {0: [Jet.of(1)], 1: mul([a[1]], [Jet.of(q1), Jet.of(1)])}
    for k in (1, 2):
        c[k], e[k + 1] = one_condition(mul(site(a[k + 1]), e[k]), mul(mul(line(q4), right), e[k - 1]), q1)
    c[3], e[4] = one_condition(mul(mul([a[4]], [Jet.of(q4), Jet.of(1)]), e[3]), mul(right, e[2]), q1)
    for k in range(4, m):
        a[k + 1], c[k], e[k + 1] = two_conditions(e[k], mul(right, e[k - 1]), q1, q4)
    f = {0: [Jet.of(1)], 1: site(a[n])}
    f[2] = combine(mul(mul([a[n - 1]], [Jet.of(qq), Jet.of(1)]), f[1]), c[n - 1], mul(left, line(qp)))
    c[n - 2], f[3] = one_condition(mul(mul([a[n - 2]], [Jet.of(qp), Jet.of(1)]), f[2]), mul(left, f[1]), qq)
    for r in range(4, n - m + 1):
        a[n - r + 1], c[n - r + 1], f[r] = two_conditions(f[r - 1], mul(left, f[r - 2]), qp, qq)
    return a, c, e, f


def equations(n, q, X, m):
    a, c, e, f = solve_chain(n, q, X, m)
    pairs = (e[m], f[n - m - 1]), (e[m - 1], f[n - m])
    return [u[0] * v[i] - u[i] * v[0] for u, v in pairs for i in (1, 3)], a, c, pairs


def certify(n, q, start, m):
    """Returns the enclosures of (a_1..a_n) and (c_1..c_{n-1}), or a string that says which check failed."""
    sites = (1, 4, n - 2, n - 1)
    if sum(q) != 0 or sum(s * x for s, x in zip(sites, q)) != 0:
        return "the curve does not satisfy the two linear conditions"
    if not (n >= 7 and 4 <= m <= n - 3):
        return "bad m"
    unit = [[acb(int(i == j)) for j in range(4)] for i in range(4)]

    def system(X):
        R, a, c, pairs = equations(n, q, [Jet(x, unit[i]) for i, x in enumerate(X)], m)
        return acb_mat(4, 1, [r.v for r in R]), acb_mat(4, 4, [y for r in R for y in r.d]), a, c, pairs

    X = [acb(*x) for x in start]
    for _ in range(12):                                          # Newton's method, not rigorous
        R, J, *_rest = system(X)
        try:
            step = J.solve(R)
        except ZeroDivisionError:
            return "singular system"
        X = [(X[i] - step[i, 0]).mid() for i in range(4)]
    R, J, *_rest = system(X)
    Y = acb_mat(4, 4, [y.mid() for y in J.inv().entries()])
    r = arb(0, arb(2) ** -200)
    box = [x + acb(r, r) for x in X]
    _, JB, a, c, pairs = system(box)
    K = acb_mat(4, 1, X) - Y * R + (acb_mat(4, 4, [y for row in unit for y in row]) - Y * JB) * acb_mat(4, 1, [acb(r, r)] * 4)
    if not all(b.real.contains_interior(K[i, 0].real) and b.imag.contains_interior(K[i, 0].imag) for i, b in enumerate(box)):
        return "no contraction"
    (e1, f1), (e0, f0) = pairs
    if any(p[0].v.contains(0) for p in (e1, f1, e0, f0)):
        return "a constant term may vanish"
    c[m] = (e1[0] / f1[0]) * (f0[0] / e0[0])
    A, C = [a[i].v for i in range(1, n + 1)], [c[k].v for k in range(1, n)]
    if any((A[i] - A[j]).contains(0) for i in range(n) for j in range(i)):
        return "two a_i may be equal"
    if any(x.contains(0) for x in C):
        return "a c_k may vanish"
    for z in (Fraction(2, 7), Fraction(-9, 5), Fraction(13, 4)):  # a test of the program, not needed for the proof
        T = (z - q[0]) * (z - q[1]) * (z - q[2]) * (z - q[3])
        lam, t = ball(1 / (z * z - 1)), ball(T / (z * z - 1) ** 2)
        P0, P1 = acb(0), acb(1)
        for k in range(n):
            P0, P1 = P1, (lam + A[k]) * P1 - (t * C[k - 1] * P0 if k else 0)
        if not P1.contains(0) or not abs(P1) < arb(10) ** -20:
            return "chi_n does not vanish on the curve"
    return A, C


def curve(n, q1, q4):
    return q1, q4, -(n - 2) * q1 - (n - 5) * q4, (n - 3) * q1 + (n - 6) * q4


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "longer_chains.json")) as file:
        data = {w["n"]: w for w in json.load(file)}
    failed = False
    for n in map(int, sys.argv[1:] or data):
        w = data[n]
        result = certify(n, curve(n, Fraction(w["q1"]), Fraction(w["q4"])), w["start"], w["m"])
        if isinstance(result, str):
            failed = True
            print("n = %d: FAILED, %s" % (n, result), flush=True)
            continue
        A, C = result
        gap = min(float(abs(A[i] - A[j]).lower()) for i in range(n) for j in range(i))
        print("n = %d: {1, 4, %d, %d} is a label;  |a_i - a_j| > %.1e,  |c_k| > %.1e"
              % (n, n - 2, n - 1, gap, min(float(abs(x).lower()) for x in C)), flush=True)
    sys.exit(failed)
