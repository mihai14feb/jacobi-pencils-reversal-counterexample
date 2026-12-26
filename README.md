# Labels of factors of finite Jacobi pencils: centered, but not always symmetric

An answer to Conjecture 7.3 of Boris Shapiro, *Reducibility of spectral curves of finite Jacobi pencils*
([arXiv 2605.14817v2](https://arxiv.org/abs/2605.14817v2)). The conjecture is true for chains of length at most 6
and false for every length from 7 to 25. Lengths 7 and 8 are settled in Lean, lengths 9 to 25 by a computation with rigorous error
bounds. In place of the conjecture there is a theorem for chains of every length.

**Paper:** [Labels of factors of finite Jacobi pencils: centered, but not always symmetric](paper/jacobi-pencils-reversal-counterexample.pdf) (9 pages, Typst source in
`paper/src/`). The same proof in Markdown, with the names of the Lean theorems: [PROOF.md](PROOF.md).
**Lean 4:** the statements and the final theorems are in [Main.lean](lean/JacobiPencils/Main.lean),
[Factors.lean](lean/JacobiPencils/Factors.lean) and [Eight.lean](lean/JacobiPencils/Eight.lean).

**Status (2026-12-26).** Theorems 1, 3 and 6, Corollaries 2 and 4 and Proposition 5 are formalized in Lean 4 without `sorry`. The
proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All 493 definitions, theorems and auxiliary lemmas
of the project were also accepted by `nanoda`, a type checker written independently of Lean (55948 declarations with the parts of
Mathlib that are used). Propositions 7 and 8 are proved by computations with ball arithmetic outside Lean. No human expert has reviewed the
proofs. A search of arXiv, Zenodo, GitHub and the web on 2026-12-26 found no earlier answer to the conjecture.

## The question

Let A be a diagonal matrix with distinct entries a_1, …, a_n, and let B be a symmetric tridiagonal matrix with zero diagonal and
nonzero entries b_1, …, b_{n−1} next to the diagonal. Let

    chi_n(lambda, w) = det(lambda I + A + w B).

If F is a factor of chi_n, monic in lambda, then F(lambda, 0) is the product of (lambda + a_i) over i in some set S of positions in the
chain. We call S the label of F. The conjecture says that S is symmetric: i is in S if and only if n + 1 − i is in S.

## The answer

**Theorem 1 (centering theorem).** The sum of the elements of S is always |S|(n + 1)/2. In other words, the average of a label is the
middle of the chain.

**Corollary 2.** The conjecture is true if |S| ≤ 2 or |S| ≥ n − 2, and it is true for all n ≤ 6.

**Theorem 3.** The conjecture is false for n = 7. With c_k = b_k², take

    a = (0, −12, 30, 5, −15, 10, −20),    c = (12, 66, 15, 40, 5, 30).

Then chi_7 has the factor

    F = lambda (lambda − 15)(lambda + 10) − 15 w² (3 lambda + 10),

and S = {1, 5, 6}. All a_i are real and all c_k are positive, so this is an ordinary real Jacobi matrix for every w > 0.
Both factors of chi_7 are irreducible.

**Theorem 6.** The conjecture is false for n = 8. There is a chain with an irreducible factor whose label is {1, 4, 6, 7}. Its entries
are integral polynomials in a root of t⁸ − 3t⁷ + 4t⁶ − t⁵ − 2t⁴ + 2t³ + t² − t + 1.

**Proposition 7 (computer-assisted, not in Lean).** For n ≤ 8 a nonempty set S is the label of a factor of some real chain with all
c_k > 0 if and only if its average is (n + 1)/2.

**Proposition 8 (computer-assisted, not in Lean).** The conjecture is false for every n from 7 to 25. For each of these n there is a chain
with a factor whose label is {1, 4, n − 2, n − 1}. These chains have complex entries in general. For n = 9, 11, 13 there are also
chains with rational a_i and c_k, checked in exact arithmetic, but some of their c_k are negative.

```lean
def Conjecture73 (n : ℕ) : Prop :=
  ∀ (a b : ℕ → ℂ) (F : ℂ[X][X]) (S : Finset ℕ), IsLabeledFactor a b n F S →
    ∀ i ∈ Finset.Icc 1 n, (i ∈ S ↔ n + 1 - i ∈ S)

theorem centered (h : IsLabeledFactor a b n F S) : 2 * ∑ i ∈ S, i = S.card * (n + 1)
theorem conjecture73_of_le_six (hn : n ≤ 6) : Conjecture73 n
theorem not_conjecture73_seven : ¬ Conjecture73 7
theorem not_conjecture73_eight : ¬ Conjecture73 8
```

## Energy levels

Read A + wB as the Hamiltonian of a chain of n sites with the coupling w. When w moves along a closed loop in the complex plane, the
energy levels can be permuted.

- **Corollary 4.** A set of sites is closed under all these permutations if and only if it is the label of a factor. So every nonempty
  closed set is centered.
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
4. For n = 8 the complement of {1, 4, 6, 7} is its mirror image. So one looks for a chain with a_{9−i} = −a_i and c_{8−k} = c_k, and for
   a factorization chi_8 = F(lambda, w) F(−lambda, w).
5. For {1, 4, n − 2, n − 1} we fix a rational curve with this label. Then the conditions on the chain become four equations with four
   unknowns, for every n.

| Statement | Lean 4 |
| --- | --- |
| Theorem 1 | `centered` |
| Corollary 2 | `reversal_of_card_le_two`, `reversal_of_card_ge`, `conjecture73_of_le_six` |
| Theorem 3 | `isLabeledFactor_seven`, `not_conjecture73_seven`, `F7_irreducible`, `G7_irreducible` |
| Theorem 6 | `exists_label_eight`, `exists_irreducible_eight`, `not_conjecture73_eight` |
| chi_n is the determinant | `chi_eq_det` |
| Corollary 4 | `closedGroup_iff`, `closedGroup_centered`, `closedGroup_seven` |
| Proposition 5 | `conserved_product`, `exists_eigenvector`, `eigenvector_unique` |

## What is left open

- For n ≤ 8 every centered set is a label. We do not know if this is true for n ≥ 9.
- We do not show that the conjecture fails for every n ≥ 26. The four equations have the same form for every n, but we have no proof
  that they always have a suitable solution.

## Building

```
cd lean
lake exe cache get
lake build
```

This needs [elan](https://github.com/leanprover/elan); the versions are Lean 4.35.0 and Mathlib v4.35.0. To see the axioms, add
`#print axioms JacobiPencil.centered` to a file that imports `JacobiPencils`. `python numerics/centered_sets.py` checks
Proposition 7 and `python numerics/longer_chains.py` checks Proposition 8. Both need python-flint. `python numerics/rational_chains.py`
checks the chains with rational entries and needs only Python. The other scripts in `numerics/` need NumPy, SciPy, SymPy, mpmath and Matplotlib and are not part
of any proof.

The mathematics and the code were developed with AI assistance. The repository is licensed under the [Apache License 2.0](LICENSE).
Corrections are welcome as issues.
