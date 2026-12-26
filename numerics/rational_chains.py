"""Chains with rational entries and the label {1, (n+3)/2, n-1} for n = 9, 11, 13, checked in exact arithmetic.

With S = {1, j, k} and a_1 = 0 the factor is F = lambda (lambda + a_j)(lambda + a_k) + w^2 (p lambda + q).  The script divides chi_n by
F with fractions and checks that the remainder is zero, that the a_i are distinct and that the c_k are not zero.  Some c_k are negative.

Usage: python rational_chains.py        (standard library only)
"""
import json, os
from fractions import Fraction


def add(p, q):
    r = dict(p)
    for key, y in q.items():
        r[key] = r.get(key, 0) + y
    return {key: x for key, x in r.items() if x != 0}


def mul(p, q):
    r = {}
    for (i, j), x in p.items():
        for (k, l), y in q.items():
            r[i + k, j + l] = r.get((i + k, j + l), 0) + x * y
    return r


def check(n, S, p, q, a, c):
    """Polynomials are dictionaries {(i, j): coefficient of lambda^i w^(2j)}."""
    assert len(a) == n == len(set(a)) and len(c) == n - 1 and 0 not in c and a[0] == 0
    P0, P1 = {}, {(0, 0): Fraction(1)}
    for k in range(n):
        P0, P1 = P1, add(mul({(1, 0): 1, (0, 0): a[k]}, P1), mul({(0, 1): -c[k - 1]}, P0) if k else {})
    F = {(0, 0): Fraction(1)}
    for s in S:
        F = mul(F, {(1, 0): Fraction(1), (0, 0): a[s - 1]})
    F = add(F, {(1, 1): p, (0, 1): q})
    for d in range(n, 2, -1):
        P1 = add(P1, mul({(i - 3, j): -x for (i, j), x in P1.items() if i == d}, F))
    return not P1


if __name__ == "__main__":
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rational_chains.json")) as file:
        for w in json.load(file):
            a, c = [Fraction(x) for x in w["a"]], [Fraction(x) for x in w["c"]]
            assert check(w["n"], w["S"], Fraction(w["p"]), Fraction(w["q"]), a, c)
            wrong = c[:-1] + [c[-1] + 1]
            assert not check(w["n"], w["S"], Fraction(w["p"]), Fraction(w["q"]), a, wrong)
            print("n = %d: %s is the label of a cubic factor" % (w["n"], set(w["S"])))
