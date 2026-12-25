# Labels of factors of finite Jacobi pencils

An answer to Conjecture 7.3 of Boris Shapiro, *Reducibility of spectral curves of finite Jacobi pencils*
([arXiv 2605.14817v2](https://arxiv.org/abs/2605.14817v2)), verified in Lean 4. The conjecture is true for chains of length at most 6
and false for length 7. In its place there is a theorem for chains of every length.

**Paper:** [Labels of factors of finite Jacobi pencils](paper/jacobi-pencils-reversal-counterexample.pdf) (6 pages, Typst source in
`paper/src/`). The same proof in Markdown, with the names of the Lean theorems: [PROOF.md](PROOF.md).
**Lean 4:** the statements and the final theorems are in [Main.lean](lean/JacobiPencils/Main.lean).

**Status (2026-12-26).** All numbered results are formalized in Lean 4 without `sorry`, except one part of Corollary 2 that is marked
below. The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. They were also accepted by `nanoda`, a
type checker written independently of Lean (55667 declarations, including the parts of Mathlib that are used). No human expert has
reviewed them. A search of arXiv, Zenodo, GitHub and the web on 2026-12-26 found no earlier answer to the conjecture.

## The question

Let A be a diagonal matrix with distinct entries a_1, …, a_n, and let B be a symmetric tridiagonal matrix with zero diagonal and
nonzero entries b_1, …, b_{n−1} next to the diagonal. Let

    chi_n(lambda, w) = det(lambda I + A + w B).

If F is a factor of chi_n, monic in lambda, then F(lambda, 0) is the product of (lambda + a_i) over i in some set S of positions in the
chain. We call S the label of F. The conjecture says that S is symmetric: i is in S if and only if n + 1 − i is in S.

## The answer

**Theorem 1 (centring theorem).** The sum of the elements of S is always |S|(n + 1)/2. In other words, the average of a label is the
middle of the chain.

**Corollary 2.** The conjecture is true if |S| ≤ 2 or |S| ≥ n − 2, and it is true for all n ≤ 6. (The case |S| ≥ n − 2 for general n is
proved only in the text.)

**Theorem 3.** The conjecture is false for n = 7. With c_k = b_k², take

    a = (0, −12, 30, 5, −15, 10, −20),    c = (12, 66, 15, 40, 5, 30).

Then chi_7 has the factor

    F = lambda (lambda − 15)(lambda + 10) − 15 w² (3 lambda + 10),

and S = {1, 5, 6}. All a_i are real and all c_k are positive, so this is an ordinary real Jacobi matrix for every w > 0.

```lean
def Conjecture73 (n : ℕ) : Prop :=
  ∀ (a b : ℕ → ℂ) (F : ℂ[X][X]) (S : Finset ℕ), IsLabelledFactor a b n F S →
    ∀ i ∈ Finset.Icc 1 n, (i ∈ S ↔ n + 1 - i ∈ S)

theorem centred (h : IsLabelledFactor a b n F S) : 2 * ∑ i ∈ S, i = S.card * (n + 1)
theorem conjecture73_of_le_six (hn : n ≤ 6) : Conjecture73 n
theorem not_conjecture73_seven : ¬ Conjecture73 7
```

## Energy levels

Read A + wB as the Hamiltonian of a chain of n sites with the coupling w. When w moves along a closed loop in the complex plane, the
energy levels can be permuted.

- **Corollary 4.** A set of sites is closed under all these permutations if and only if it is the label of a factor. So every nonempty
  closed set is centred.
- **Proposition 5.** For the eigenvectors v of a closed group, the product of the ratios v_n / v_1 does not depend on w. One state can
  sit almost completely at one end of the chain, but the states of a closed group balance each other exactly.

![Energy levels and end-to-end amplitude ratios for the chain of length 7](paper/src/levels_en.png)

## Check the counterexample yourself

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
   product is a constant times w^{2(n−1)}. So the resultants of F with R_2 and with L_{n−1} are not zero.
2. The growth for w → ∞ bounds the degrees of the two resultants. At w = 0 their orders are at least the sums of 2(i − 1) and of
   2(n − i) over i in S. The bounds fit only if the average of S is the middle of the chain.
3. For n = 7 the set {1, 5, 6} has the right average, 4. A factor of degree 3 is linear in w², so its curve has a rational
   parametrization. On it the conditions on the chain can be solved one after the other, and each step is linear.

| Statement | Lean 4 |
| --- | --- |
| Theorem 1 | `centred` |
| Corollary 2 | `reversal_of_card_le_two`, `conjecture73_of_le_six` |
| Theorem 3 | `isLabelledFactor_seven`, `not_conjecture73_seven` |
| chi_n is the determinant | `chi_eq_det` |
| Corollary 4 | `closedGroup_iff`, `closedGroup_centred`, `closedGroup_seven` |
| Proposition 5 | `conserved_product`, `exists_eigenvector`, `eigenvector_unique` |

## What is left open

- For n = 7 every set with average 4 is a label. We do not know if every centred set is a label for larger n. The first open case is
  n = 8 and S = {1, 4, 6, 7}.
- We do not show that the conjecture fails for every n ≥ 7.

## Building

```
cd lean
lake exe cache get
lake build
```

This needs [elan](https://github.com/leanprover/elan); the versions are Lean 4.35.0 and Mathlib v4.35.0. To see the axioms, add
`#print axioms JacobiPencil.centred` to a file that imports `JacobiPencils`. The scripts in `numerics/` need NumPy, SymPy, mpmath and
Matplotlib. They are not part of the proof.

The mathematics and the code were developed with AI assistance. The repository is licensed under the [Apache License 2.0](LICENSE).
Corrections are welcome as issues.
