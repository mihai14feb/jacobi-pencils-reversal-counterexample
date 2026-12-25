# A counterexample to reversal invariance for finite Jacobi pencils

An answer to Conjecture 7.3 of Boris Shapiro, *Reducibility of spectral curves of finite Jacobi pencils*
([arXiv 2605.14817v2](https://arxiv.org/abs/2605.14817v2)). The conjecture is true for chains of length at most 6 and false for
length 7.

**Proof:** [PROOF.md](PROOF.md).

**Status (2026-12-26).** This is a first version with the written proof only. The counterexample has been checked with exact
arithmetic and in Lean 4. The Lean files are not in this repository yet: they will be added when Theorem 1 is formalized too. Until
then Theorem 1 and the case n ≤ 6 rest on the written proof. No human expert has reviewed it. A search of arXiv, Zenodo, GitHub and
the web on 2026-12-26 found no earlier answer to the conjecture.

## The question

Let A be a diagonal matrix with distinct entries a_1, …, a_n, and let B be a symmetric tridiagonal matrix with zero diagonal and
nonzero entries b_1, …, b_{n−1} next to the diagonal. Let

    chi_n(lambda, w) = det(lambda I + A + w B).

If F is a factor of chi_n, monic in lambda, then F(lambda, 0) is the product of (lambda + a_i) over i in some set S of positions in the
chain. The conjecture says that S is symmetric: i is in S if and only if n + 1 − i is in S.

## The answer

**Theorem 1.** The sum of the elements of S is always |S|(n + 1)/2. In other words, the average of S is the middle of the chain.

**Corollary 2.** The conjecture is true if |S| ≤ 2 or |S| ≥ n − 2, and it is true for all n ≤ 6.

**Theorem 3.** The conjecture is false for n = 7. With c_k = b_k², take

    a = (0, −12, 30, 5, −15, 10, −20),    c = (12, 66, 15, 40, 5, 30).

Then chi_7 has the factor

    F = lambda (lambda − 15)(lambda + 10) − 15 w² (3 lambda + 10),

and S = {1, 5, 6}. All a_i are real and all c_k are positive, so this is an ordinary real Jacobi matrix for every w > 0.

## Check it yourself

The counterexample can be checked in a second with SymPy:

```python
from sympy import symbols, expand, factor_list

x, w = symbols("lambda w")
a = [0, -12, 30, 5, -15, 10, -20]
c = [12, 66, 15, 40, 5, 30]

p, q = 1, x + a[0]                      # determinants of the first 0 and 1 sites
for k in range(1, 7):
    p, q = q, expand((x + a[k]) * q - w**2 * c[k - 1] * p)

print(factor_list(q))                   # a cubic factor and a quartic factor
print(factor_list(q.subs(w, 0)))        # the seven factors lambda + a_i
```

## The idea

1. Let R_2 and L_{n−1} be the determinants of the chain without its first site and without its last site. On the curve F = 0 their
   product is a constant times w^{2(n−1)}. So the resultants of F with R_2 and with L_{n−1} are both monomials in w.
2. The growth for w → ∞ bounds the two degrees, and the zeros at w = 0 are at least 2(i − 1) and 2(n − i) for each i in S. The bounds
   fit only if the average of S is the middle of the chain.
3. For n = 7 the set {1, 5, 6} has the right average, 4. A factor of degree 3 is linear in w², so its curve has a rational
   parametrization. On it the conditions on the chain can be solved one after the other, and each step is linear. This gives a family of
   counterexamples with rational entries.

## What is left open

- For n = 7 every set with average 4 occurs. We do not know if every centred set occurs for larger n. The first open case is n = 8 and
  S = {1, 4, 6, 7}.
- We do not show that the conjecture fails for every n ≥ 7.

## How it was made

The mathematics and the text were developed with AI assistance. Corrections are welcome as issues.
