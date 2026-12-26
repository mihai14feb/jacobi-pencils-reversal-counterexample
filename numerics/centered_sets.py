"""
For n <= 8 every centered set S of sites is the label of a factor of a real Jacobi chain with all c_k > 0.

Usage:  python centered_sets.py            verify the stored chains (centered_sets.json) with ball arithmetic
        python centered_sets.py --search   look for new chains and store them

The unknowns are a_1..a_n, c_1..c_{n-1} and the coefficients of the two factors F and G (w^2 is written y). The
equations say that all coefficients of chi_n - F G vanish. For every S the file stores rational values of all unknowns.
Some unknowns are kept fixed; for the others the Krawczyk test proves that there is an exact solution within 2^-60 of
the refined point. The test also proves a_i != a_j and c_k > 0. The complement of S is the label of the other factor.
Needs python-flint; the search also needs NumPy and SciPy.
"""
import itertools, json, os, sys, time
from fractions import Fraction
from flint import arb, arb_mat, ctx, fmpq

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "centered_sets.json")

def centered_sets(n):
    """Centered sets up to complements, without the empty set and the full set."""
    out = []
    for d in range(1, n // 2 + 1):
        for S in itertools.combinations(range(1, n + 1), d):
            T = tuple(i for i in range(1, n + 1) if i not in S)
            if 2 * sum(S) == d * (n + 1) and (2 * d < n or S < T):
                out.append(S)
    return out

def monomials(n, S):
    """Exponents (j, k) of y^j lam^k: unknown coefficients of F and G, and the equations."""
    J = range(1, n // 2 + 1)
    f = lambda d: [(j, k) for j in J for k in range(d - 2 * j + 1)]
    return f(len(S)), f(n - len(S)), f(n)

def mul(A, B):
    R = {}
    for (i, j), v in A.items():
        for (k, l), w in B.items():
            R[i + k, j + l] = R[i + k, j + l] + v * w if (i + k, j + l) in R else v * w
    return R

def add(A, B, s=1):
    R = dict(A)
    for k, v in B.items():
        R[k] = R[k] + s * v if k in R else s * v
    return R

def system(n, S, z):
    """All coefficients of chi_n - F G and their derivatives, for a list z of balls."""
    mF, mG, eqs = monomials(n, S)
    T = [i for i in range(1, n + 1) if i not in S]
    a, c = [None] + z[:n], [None] + z[n:2 * n - 1]
    u, v = z[2 * n - 1:2 * n - 1 + len(mF)], z[2 * n - 1 + len(mF):]
    one, y = {(0, 0): arb(1)}, {(1, 0): arb(1)}
    lam = [None] + [{(0, 1): arb(1), (0, 0): a[i]} for i in range(1, n + 1)]
    L = {-1: {}, 0: one}
    for k in range(1, n + 1):
        L[k] = mul(lam[k], L[k - 1])
        if k > 1:
            L[k] = add(L[k], mul({(1, 0): c[k - 1]}, L[k - 2]), -1)
    R = {n + 2: {}, n + 1: one}
    for k in range(n, 0, -1):
        R[k] = mul(lam[k], R[k + 1])
        if k < n:
            R[k] = add(R[k], mul({(1, 0): c[k]}, R[k + 2]), -1)
    def product(I):
        p = one
        for i in I:
            p = mul(p, lam[i])
        return p
    F = add(product(S), dict(zip(mF, u)))
    G = add(product(T), dict(zip(mG, v)))
    res = add(L[n], mul(F, G), -1)
    cols = []
    for i in range(1, n + 1):
        I, other = (S, G) if i in S else (T, F)
        cols.append(add(mul(L[i - 1], R[i + 1]), mul(product([j for j in I if j != i]), other), -1))
    for k in range(1, n):
        cols.append(mul({(1, 0): arb(-1)}, mul(L[k - 1], R[k + 2])))
    cols += [mul({m: arb(-1)}, G) for m in mF] + [mul({m: arb(-1)}, F) for m in mG]
    assert set(k for k in res if k[0] > 0) <= set(eqs)
    return [res.get(m, arb(0)) for m in eqs], [[col.get(m, arb(0)) for col in cols] for m in eqs]

def certify(n, S, point, dep):
    """point: rational values of all unknowns; dep: positions of the unknowns that are solved for."""
    ctx.prec = 300
    m = len(dep)
    x = [arb(fmpq(q.numerator, q.denominator)) for q in point]
    def jac(z):
        r, J = system(n, S, z)
        return r, arb_mat([[J[p][q] for q in dep] for p in range(m)])
    mid = lambda A: arb_mat([[A[i, j].mid() for j in range(A.ncols())] for i in range(A.nrows())])
    for _ in range(8):
        r, J = jac(x)
        d = mid(J).solve(arb_mat([[t.mid()] for t in r]))
        for k, q in enumerate(dep):
            x[q] = (x[q] - d[k, 0]).mid()
    rad = arb(2) ** -60
    X = list(x)
    for q in dep:
        X[q] = x[q] + arb(0, 1) * rad
    r, J = jac(x)
    Y = mid(mid(J).inv())
    E = arb_mat(m, m, [int(i == j) for i in range(m) for j in range(m)]) - Y * jac(X)[1]
    K = E * arb_mat([[arb(0, 1) * rad]] * m) - Y * arb_mat([[t] for t in r])
    ok = all(abs(K[i, 0]) < rad for i in range(m))
    ok = ok and all(not (X[i] - X[j]).contains(0) for i in range(n) for j in range(i))
    return ok and all(X[n + k] > 0 for k in range(n - 1)), X

def main():
    if "--search" in sys.argv:
        import centered_sets_search as cs
        cs.run(DATA)
    data = json.load(open(DATA))
    t = time.time()
    total = 0
    for n in range(3, 9):
        for S in centered_sets(n):
            e = data["%d:%s" % (n, "".join(map(str, S)))]
            ok, X = certify(n, S, [Fraction(s) for s in e["point"]], e["dep"])
            assert ok, (n, S)
            total += 1
            f = lambda v: "(" + ", ".join("%.5f" % float(b.mid()) for b in v) + ")"
            print("n =", n, " S =", set(S), " a =", f(X[:n]), " c =", f(X[n:2 * n - 1]))
    print("certified:", total, "sets, all with real a_i, distinct, and all c_k > 0;  %.0f s" % (time.time() - t))

if __name__ == "__main__":
    main()
