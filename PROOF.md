# Reversal invariance for finite Jacobi pencils: the proof

This is an answer to Conjecture 7.3 of B. Shapiro, *Reducibility of spectral curves of finite Jacobi pencils*, [arXiv 2605.14817v2](https://arxiv.org/abs/2605.14817v2). The conjecture is true for chains of length at most 6 and false for every length from 7 to 25.

26 December 2026. Verified in Lean 4, except Propositions 7 and 8, which use a computation with ball arithmetic. Not refereed. The Lean proof is in [lean/JacobiPencils](lean/JacobiPencils), and the names of the Lean theorems are given below.

## 1. The question

Let $`n \ge 1`$, let $`a_1, \dots, a_n`$ be pairwise distinct complex numbers and let $`b_1, \dots, b_{n-1}`$ be nonzero complex numbers. Put $`c_k = b_k^2`$. Let $`A = \mathrm{diag}(a_1, \dots, a_n)`$, and let $`B`$ be the symmetric tridiagonal matrix with zero diagonal and entries $`b_1, \dots, b_{n-1}`$ next to the diagonal. The spectral polynomial is

```math
\chi_n(\lambda, w) = \det(\lambda I + A + wB).
```

Suppose $`F`$ is a factor of $`\chi_n`$ that is monic in $`\lambda`$. At $`w = 0`$ the polynomial $`\chi_n`$ is $`\prod_i (\lambda + a_i)`$, so there is exactly one set $`S \subseteq \{1, \dots, n\}`$ with

```math
F(\lambda, 0) = \prod_{i \in S} (\lambda + a_i).
```

We say that $`F`$ is **labeled** by $`S`$. The other factor is labeled by the complement of $`S`$.

> **Conjecture 7.3 (Shapiro).** The set $`S`$ is invariant under $`i \mapsto n + 1 - i`$.

Shapiro proved this for $`n \le 4`$ and for factors of degree one.

## 2. Results

> **Theorem 1 (centering theorem).** Let $`F`$ be a factor of $`\chi_n`$, monic in $`\lambda`$ and labeled by $`S`$. Then
>
> ```math
> \sum_{i \in S} i = \frac{|S|\,(n+1)}{2}.
> ```

Lean: `centered`. So the average of $`S`$ is always the middle of the chain. For small sets this is the same as symmetry.

> **Corollary 2.** Conjecture 7.3 is true if $`|S| \le 2`$ or $`|S| \ge n - 2`$, and it is true for all $`n \le 6`$.

Lean: `reversal_of_card_le_two`, `conjecture73_of_le_six`. For $`|S| \ge n - 2`$: `reversal_of_card_ge`.

> **Theorem 3 (counterexample).** Conjecture 7.3 is false for $`n = 7`$. Take
>
> ```math
> a = (0, -12, 30, 5, -15, 10, -20), \qquad c = (12, 66, 15, 40, 5, 30).
> ```
>
> Then $`\chi_7 = F\,G`$ with
>
> ```math
> F = \lambda(\lambda - 15)(\lambda + 10) - 15\,w^2(3\lambda + 10),
> ```
>
> ```math
> G = (\lambda - 12)(\lambda + 30)(\lambda + 5)(\lambda - 20) - w^2(123\lambda^2 - 850\lambda - 22200) + 2220\,w^4,
> ```
>
> and $`F`$ is labeled by $`S = \{1, 5, 6\}`$, which is not symmetric.

Lean: `isLabeledFactor_seven`, `not_conjecture73_seven`, `F7_irreducible`, `G7_irreducible`. Here all $`a_i`$ are real and all $`c_k`$ are positive, so $`A + wB`$ with $`w > 0`$ is an ordinary real Jacobi matrix. The conjecture therefore fails on the real Jacobi locus too, not only over the complex numbers.

Together, $`n = 7`$ is the first length at which the conjecture fails. Section 8 shows that it fails for $`n = 8`$ too, and Section 9 treats the lengths up to 25.

## 3. Proof of Theorem 1

The case $`n = 1`$ is clear, so let $`n \ge 2`$. Let $`d = |S|`$, which is the degree of $`F`$ in $`\lambda`$, and let $`C = c_1 c_2 \cdots c_{n-1} \ne 0`$.

**Notation.** Let $`L_k`$ be the determinant of the block of $`\lambda I + A + wB`$ on the sites $`1, \dots, k`$, and let $`R_k`$ be the determinant of the block on the sites $`k, \dots, n`$. Put $`L_0 = R_{n+1} = 1`$. So $`L_n = R_1 = \chi_n`$. We use two standard identities for tridiagonal matrices. For $`1 \le k \le n-1`$,

```math
\chi_n = L_k R_{k+1} - w^2 c_k\, L_{k-1} R_{k+2}, \qquad (1)
```

and, with $`D`$ the determinant of the block on the sites $`2, \dots, n-1`$ (with $`D = 1`$ for $`n = 2`$),

```math
L_{n-1} R_2 = C\, w^{2(n-1)} + \chi_n D. \qquad (2)
```

The second one is the Desnanot–Jacobi identity: the two mixed minors are triangular with diagonal $`wb_1, \dots, wb_{n-1}`$.

**Two resultants.** Consider the polynomials in $`w`$

```math
r = \mathrm{Res}_\lambda(F, R_2), \qquad l = \mathrm{Res}_\lambda(F, L_{n-1}).
```

Since $`F`$ is monic, $`\mathrm{Res}_\lambda(F, H)`$ is the product of the values of $`H`$ at the $`d`$ roots of $`F`$. So it is multiplicative in $`H`$ and depends only on $`H`$ modulo $`F`$. As $`F`$ divides $`\chi_n`$, identity (2) gives

```math
r\, l = \left(C\, w^{2(n-1)}\right)^d. \qquad (3)
```

In particular $`r`$ and $`l`$ are not zero, and each of them is a constant times a power of $`w`$.

**Step 1: the degrees.** Let $`w \to \infty`$. Every root $`\mu`$ of $`F(\cdot, w)`$ is a root of $`\chi_n(\cdot, w)`$, so $`-\mu`$ is an eigenvalue of $`A + wB`$ and $`\mu = O(|w|)`$. The entries of the matrix $`\mu I + A + wB`$ are then $`O(|w|)`$. Hence $`R_2`$ and $`L_{n-1}`$, which are determinants of size $`n-1`$, have the value $`O(|w|^{n-1})`$ at $`\lambda = \mu`$. Taking the product over the $`d`$ roots,

```math
\deg r \le d(n-1), \qquad \deg l \le d(n-1).
```

By (3) the two degrees add up to $`2d(n-1)`$, so both are equal to $`d(n-1)`$. Since $`r`$ and $`l`$ are monomials, $`r = \rho\, w^{d(n-1)}`$ and $`l = \rho'\, w^{d(n-1)}`$ with nonzero constants.

**Step 2: the orders at zero.** The roots $`-a_i`$, $`i \in S`$, of $`F(\lambda, 0)`$ are simple. By Hensel's lemma

```math
F = \prod_{i \in S} (\lambda - \mu_i), \qquad \mu_i \in ℂ[[w]], \quad \mu_i(0) = -a_i.
```

Fix $`i \in S`$ and write $`L_k(\mu_i)`$, $`R_k(\mu_i)`$ for the power series obtained by setting $`\lambda = \mu_i`$. If $`k \le i - 1`$, the constant term of $`L_k(\mu_i)`$ is $`\prod_{j \le k}(a_j - a_i) \ne 0`$, so $`L_k(\mu_i)`$ is invertible in $`ℂ[[w]]`$. Since $`\chi_n(\mu_i) = 0`$, identity (1) gives

```math
R_{k+1}(\mu_i) = w^2\, \frac{c_k L_{k-1}(\mu_i)}{L_k(\mu_i)}\, R_{k+2}(\mu_i) \qquad (1 \le k \le i - 1).
```

So every step from $`R_{i+1}`$ down to $`R_2`$ contributes a factor $`w^2`$, and $`w^{2(i-1)}`$ divides $`R_2(\mu_i)`$. In the same way, going from the left end to the right end, $`w^{2(n-i)}`$ divides $`L_{n-1}(\mu_i)`$. Taking the product over $`i \in S`$,

```math
w^{2\sum_{i \in S}(i-1)} \ \text{divides}\ r, \qquad w^{2\sum_{i \in S}(n-i)} \ \text{divides}\ l.
```

**Conclusion.** By Step 1,

```math
2\sum_{i \in S}(i-1) \le d(n-1), \qquad 2\sum_{i \in S}(n-i) \le d(n-1).
```

The two left sides add up to $`2d(n-1)`$, so both are equalities. The first one says $`\sum_{i \in S} i = d + d(n-1)/2 = d(n+1)/2`$. $`\blacksquare`$

## 4. Proof of Corollary 2

If $`|S| = 1`$, Theorem 1 says that $`S`$ is the middle site. If $`S = \{i, j\}`$, it says $`i + j = n + 1`$. So $`S`$ is symmetric if $`|S| \le 2`$. The complement of $`S`$ labels the other factor $`\chi_n / F`$, and a set is symmetric if and only if its complement is. This gives the case $`|S| \ge n - 2`$.

Let $`n \le 6`$. The only case left is $`n = 6`$, $`|S| = 3`$. It does not occur, because $`|S|(n+1)/2 = 21/2`$ is not an integer. $`\blacksquare`$

Theorem 1 also contains two results of Shapiro's paper: a factor of degree one belongs to the middle site (part of Theorem 5.3), and for even $`n`$ every factor has even degree in $`\lambda`$ (Proposition 2.3), because $`|S|(n+1)/2`$ must be an integer.

## 5. Proof of Theorem 3

The numbers $`a_i`$ are distinct, the $`c_k`$ are nonzero, and

```math
F(\lambda, 0) = \lambda(\lambda - 15)(\lambda + 10) = (\lambda + a_1)(\lambda + a_5)(\lambda + a_6).
```

It remains to check $`\chi_7 = FG`$. This is a finite computation with integers. The polynomial $`\chi_7 = P_7`$ is given by the recurrence

```math
P_0 = 1, \quad P_1 = \lambda + a_1, \quad P_k = (\lambda + a_k) P_{k-1} - w^2 c_{k-1} P_{k-2},
```

and both sides are equal to

```math
\begin{aligned}
&\lambda^7 - 2\lambda^6 - 895\lambda^5 + 6800\lambda^4 + 127500\lambda^3 - 720000\lambda^2 - 5400000\lambda \\
&\quad + w^2\,(-168\lambda^5 + 1180\lambda^4 + 68800\lambda^3 - 291000\lambda^2 - 5490000\lambda - 5400000) \\
&\quad + w^4\,(7755\lambda^3 - 30900\lambda^2 - 1459500\lambda - 3330000) + w^6\,(-99900\lambda - 333000).
\end{aligned}
```

$`\blacksquare`$

**The factors are irreducible.** Both factors are irreducible over $`\mathbb{C}`$. A monic factor of $`F`$ or $`G`$ also has a label, and by Theorem 1 this label is centered. No proper nonempty subset of $`\{1,5,6\}`$ has average 4, so $`F`$ is irreducible. The only such subsets of $`\{2,3,4,7\}`$ are $`\{4\}`$ and its complement $`\{2,3,7\}`$, so a proper factorization of $`G`$ would contain a factor $`\lambda + p(w)`$ with $`p(0) = 5`$. Then $`G(-p(w), w) = 0`$. If $`p`$ had degree $`m \ge 2`$, the term $`p^4`$ of degree $`4m`$ could not cancel. If $`p = uw + 5`$, the coefficient of $`w`$ gives $`u = 0`$, but $`G(-5, w) = 14875\,w^2 + 2220\,w^4 \ne 0`$.

**Consistency with Theorem 1 and with the real case.** We have $`1 + 5 + 6 = 12 = 3 \cdot 8/2`$. On the real Jacobi locus, Proposition 6.7 of the paper says that the ranks of the $`a_i`$, $`i \in S`$, in decreasing order are symmetric. Here the ranks of $`a_1, a_5, a_6`$ are $`4, 6, 2`$. So this condition holds, and the positions are still not symmetric.

## 6. The family that contains the example

This section is not needed for the results above and is not part of the Lean proof. It shows where the example comes from and that there are infinitely many others.

A factor of degree 3 is linear in $`t = w^2`$. Let $`a_1 = 0`$ and let $`F`$ be labeled by $`\{1, 5, 6\}`$. Write

```math
B = \lambda + a_5, \quad C = \lambda + a_6, \quad X_k = \lambda + a_k, \quad D = p\lambda + q, \quad F = \lambda B C + t D.
```

So $`F = 0`$ is the curve $`t = -\lambda B C / D`$, and on it every $`R_k`$ is a rational function of $`\lambda`$.

**The construction.** Choose $`a_5, a_6, a_7, c_6, p, q`$ and define, one after the other:

1. $`r_6 = X_7 D + c_6 \lambda B`$, and $`c_5 = \dfrac{r_6(-a_6)}{a_6(a_7 - a_6)}`$. Then $`C`$ divides $`r_6 + c_5 \lambda X_7`$. Let $`r_5`$ be the quotient, of degree at most 1.
2. $`(a_4, c_4)`$ such that $`BC`$ divides $`X_4\, r_5 D + c_4 \lambda\, r_6`$. Let $`r_4`$ be the quotient, of degree at most 1.
3. $`(a_3, c_3)`$ such that $`BC`$ divides $`X_3\, r_4 + c_3 \lambda\, r_5`$. Let $`r_3`$ be the quotient, a constant.
4. $`(a_2, c_2)`$ such that $`BC`$ divides $`X_2\, r_3 D + c_2 \lambda\, r_4`$. Let $`r_2`$ be the quotient, a constant.
5. $`c_1 = -r_2 / r_3`$.

**The linear systems.** Each of the steps 2, 3, 4 has the form: find $`(a, c)`$ such that $`(\lambda + a)P + c\lambda Q`$ vanishes at $`z_1 = -a_5`$ and $`z_2 = -a_6`$. The pairs $`(P, Q)`$ are $`(r_5 D, r_6)`$, $`(r_4, r_5)`$ and $`(r_3 D, r_4)`$. This is the system

```math
a\,P(z_i) + c\,z_i Q(z_i) = -z_i P(z_i) \quad (i = 1, 2), \qquad \Delta = P(z_1)\, z_2 Q(z_2) - P(z_2)\, z_1 Q(z_1).
```

It has exactly one solution if $`\Delta \ne 0`$.

**Why this gives a factor.** The recurrence $`R_k = X_k R_{k+1} - t c_k R_{k+2}`$ with $`R_8 = 1`$ gives on the curve

```math
R_7 = X_7, \quad R_6 = \frac{C r_6}{D}, \quad R_5 = \frac{B C^2 r_5}{D}, \quad R_4 = \frac{B^2 C^3 r_4}{D^2}, \quad R_3 = \frac{B^3 C^4 r_3}{D^2}, \quad R_2 = \frac{B^4 C^5 r_2}{D^3},
```

```math
\chi_7 = R_1 = \frac{\lambda B^4 C^5 (r_2 + c_1 r_3)}{D^3} = 0.
```

For example $`R_5 = B R_6 - t c_5 R_7 = BC(r_6 + c_5 \lambda X_7)/D`$, and the other steps are the same. So $`\chi_7`$ vanishes on the curve. If $`D`$ has no common root with $`\lambda B C`$, then $`F`$ is irreducible, because it is linear in $`t`$. Hence $`F`$ divides $`\chi_7`$.

**The systems are invertible for generic parameters.** All quantities above are rational functions of $`(a_5, a_6, a_7, c_6, p, q)`$. A rational function that is defined and not zero at one point is not zero on a dense open set. So it is enough to look at one point. Take

```math
(a_5, a_6, a_7, c_6, p, q) = (-15, 10, -20, 30, -45, -150).
```

| step | result | determinant $`\Delta`$ |
| --- | --- | --- |
| 1 | $`r_6 = -15\lambda^2 + 300\lambda + 3000`$, $`\ c_5 = 5`$, $`\ r_5 = -10\lambda + 300`$ | |
| 2 | $`a_4 = 5`$, $`\ c_4 = 40`$, $`\ r_4 = -150\lambda + 1500`$ | $`-9281250000`$ |
| 3 | $`a_3 = 30`$, $`\ c_3 = 15`$, $`\ r_3 = -300`$ | $`-3750000`$ |
| 4 | $`a_2 = -12`$, $`\ c_2 = 66`$, $`\ r_2 = 3600`$ | $`-8437500000`$ |
| 5 | $`c_1 = 12`$ | |

This is the example of Theorem 3. The three determinants are not zero, the $`a_i`$ are distinct, the $`c_k`$ are not zero, and $`D = -15(3\lambda + 10)`$ has no common root with $`\lambda B C`$. So all these conditions hold for generic parameters.

**The number of parameters.** The label $`\{1,5,6\}`$ determines the factor $`F`$, so $`p`$ and $`q`$ can be recovered from $`(a, c)`$, and different parameters give different chains. With a shift of all $`a_i`$ by a constant this is a family of dimension 7 in the space of all $`(a, c)`$, which has dimension 13. The codimension is $`6 = \lceil 3 \cdot 4 / 2 \rceil`$, the number predicted by Conjecture 8.1 of the paper. Near the example of Theorem 3 all $`a_i`$ stay real and all $`c_k`$ stay positive if the parameters are real, so there are infinitely many real counterexamples.

For $`n = 7`$ the only centered sets that are not symmetric are $`\{1,5,6\}`$, its mirror image $`\{2,3,7\}`$, and their complements. All of them occur, by Theorem 3 and by reversing the chain. The symmetric sets occur too, at the spin point of the paper (Corollary 6.6). So for $`n = 7`$ a set $`S`$ is the label of a factor if and only if its average is 4.

## 7. Energy levels: closed groups are balanced

Read $`H(w) = A + wB`$ as the Hamiltonian of a chain of $`n`$ sites with energies $`a_i`$ and couplings $`wb_k`$. For small $`w`$ there is one level $`E_i(w)`$ near each $`a_i`$. If $`w`$ moves along a closed loop in the complex plane around branch points of the levels, the levels can be permuted. Call a set $`S`$ of sites **closed** if no loop takes a level $`E_i`$, $`i \in S`$, to a level outside $`S`$.

> **Corollary 4.** A set of sites is closed if and only if it is the label of a factor of $`\chi_n`$. So the average of every nonempty closed set is $`(n+1)/2`$.

*Proof.* Let $`S`$ be closed. Consider the product $`\prod_{i \in S}(\lambda + E_i(w))`$. Its coefficients can be continued along all paths that avoid the finitely many exceptional values of $`w`$ where two levels meet. As $`S`$ is closed, the result does not depend on the path. So the coefficients are holomorphic functions of $`w`$ outside finitely many points. They are bounded near these points, and they grow at most like a power of $`|w|`$, because the levels are $`O(|w|)`$. Hence they are polynomials in $`w`$. The product divides $`\chi_n`$ and has the label $`S`$, and Theorem 1 applies. Conversely, let $`S`$ be the label of $`F`$ and $`\chi_n = FG`$. Along a path without exceptional values $`F`$ and $`G`$ have no common root, so a level cannot pass from the roots of $`F`$ to the roots of $`G`$. $`\blacksquare`$

Lean: `closedGroup_iff`, `closedGroup_centered`. There a closed set is defined by continuous loops of $`w`$ and continuous paths of eigenvalues.

The balance can also be seen in the eigenvectors, and there it holds for every value of $`w`$. If $`v`$ is an eigenvector of $`H(w)`$ and $`w \ne 0`$, then $`v_1 \ne 0`$, because $`v_1 = 0`$ would give $`v = 0`$ by the three-term recurrence. The number $`v_n / v_1`$ compares the two ends of the chain.

> **Proposition 5 (conserved product).** Let $`F`$ be a factor of $`\chi_n`$ with the label $`S`$. For $`w \ne 0`$ take the product of $`v_n / v_1`$ over the $`|S|`$ levels that belong to $`F`$, with multiplicity. It does not depend on $`w`$ and is equal to
>
> ```math
> K_S = \prod_{i \in S} \left( \prod_{k \ge i} b_k \prod_{k < i} \frac{1}{b_k} \prod_{k < i} (a_i - a_k) \prod_{k > i} \frac{1}{a_i - a_k} \right).
> ```

*Proof.* Let $`\mu`$ be a root of $`F(\cdot, w)`$, so $`Hv = -\mu v`$. The recurrence gives

```math
\frac{v_n}{v_1} = \frac{(-1)^{n-1} L_{n-1}(\mu, w)}{w^{n-1}\, b_1 \cdots b_{n-1}}.
```

The product over the roots of $`F`$ is a constant times $`l(w) / w^{d(n-1)}`$. By Step 1 of Section 3 this is constant. To find it, take the power series $`\mu_i`$ of Step 2. Identity (1) for $`k = i, \dots, n-1`$ gives

```math
L_{n-1}(\mu_i)\, R_{i+1}(\mu_i) = w^{2(n-i)}\, c_i c_{i+1} \cdots c_{n-1}\, L_{i-1}(\mu_i).
```

Multiply over $`i \in S`$, divide by $`w^{d(n-1)}`$, which is the total power of $`w`$ by Theorem 1, and set $`w = 0`$. The constant terms of $`L_{i-1}(\mu_i)`$ and $`R_{i+1}(\mu_i)`$ are $`\prod_{k < i}(a_k - a_i)`$ and $`\prod_{k > i}(a_k - a_i)`$. $`\blacksquare`$

Lean: `conserved_product`.

So one state alone can be concentrated near one end as strongly as we like, with a ratio of order $`w^{n+1-2i}`$, but the states of a closed group compensate each other exactly. Theorem 1 is the statement that the exponents add up to zero. If $`S`$ contains all sites, then $`K_S = \pm\prod_k b_k^{2k-n}`$. This case holds for every chain and follows from classical formulas for Jacobi matrices.

**The example.** For the chain of Theorem 3 the sites form two closed groups, $`\{1,5,6\}`$ and $`\{2,3,4,7\}`$. The product of $`|v_7/v_1|`$ is $`0.58630\ldots`$ for the first group and $`0.57392\ldots`$ for the second one, for every $`w \ne 0`$. A numerical continuation gives the following picture. There are nine branch points $`w^2`$. Loops around them exchange the sites $`1 \leftrightarrow 5`$, $`1 \leftrightarrow 6`$, $`2 \leftrightarrow 4`$, $`2 \leftrightarrow 7`$, $`3 \leftrightarrow 4`$ and $`3 \leftrightarrow 7`$, and never sites of different groups. At six more values of $`w^2`$ a level of one group meets a level of the other one. There the two eigenvectors coincide too, so $`H(w)`$ is not diagonalizable, but a small loop exchanges nothing. That $`\{1,5,6\}`$ is a closed group and that eigenvectors for the same eigenvalue are proportional is proved in Lean (`closedGroup_seven`, `eigenvector_unique`). The list of exchanges is numerical.

The loops need complex $`w`$, that is, a chain with gain and loss. For real $`w`$ the levels never meet.

## 8. Chains of length 8

For $`n = 8`$ the set $`\{1,4,6,7\}`$ has the right average and is not symmetric. If the chain is reversed, its complement $`\{2,3,5,8\}`$ becomes the same set. This suggests a chain with $`a_{9-i} = -a_i`$ and $`c_{8-k} = c_k`$. For such a chain $`\chi_8(-\lambda, w) = \chi_8(\lambda, w)`$, and if $`F(\lambda, w)`$ has the label $`\{1,4,6,7\}`$, then $`F(-\lambda, w)`$ has the label $`\{2,3,5,8\}`$.

> **Theorem 6.** Conjecture 7.3 is false for $`n = 8`$. Let $`t`$ be a root of $`t^8 - 3t^7 + 4t^6 - t^5 - 2t^4 + 2t^3 + t^2 - t + 1`$ and put
>
> ```math
> \beta = t^7 - 2t^6 + t^5 + 3t^4 - 3t^3 + 2t + 1, \qquad \gamma = \beta + t - 1,
> ```
>
> ```math
> c_1 = -3t^7 + 4t^6 - 5t^4 - 5t^3 + 7t^2 - 2t - 3, \quad c_2 = 8(t^3 - t^2 + 1), \quad c_3 = c_1 + 8t^3 - 8t^2.
> ```
>
> The chain
>
> ```math
> a = (1,\, t,\, \beta,\, \gamma,\, -\gamma,\, -\beta,\, -t,\, -1), \qquad c = (c_1, c_2, c_3, 32, c_3, c_2, c_1)
> ```
>
> has distinct $`a_i`$ and nonzero $`c_k`$, and $`\chi_8(\lambda, w) = F(\lambda, w)\,F(-\lambda, w)`$ with
>
> ```math
> F = (\lambda + 1)(\lambda + \gamma)(\lambda - \beta)(\lambda - t) + w^2(p\lambda^2 + q\lambda + r) + s\,w^4,
> ```
>
> ```math
> \begin{aligned}
> p &= 2(3t^7 - 4t^6 + 5t^4 - 3t^3 + t^2 + 2t - 9), \\
> q &= 8(3t^7 - 8t^6 + 9t^5 + 2t^4 - 10t^3 + 6t^2 + 8t - 6), \\
> r &= 2(5t^7 - 12t^6 + 8t^5 + 15t^4 - 17t^3 - t^2 + 18t - 3), \\
> s &= 9t^7 - 44t^6 + 48t^5 + 7t^4 - 17t^3 - 21t^2 + 6t + 1.
> \end{aligned}
> ```
>
> The labels of $`F(\lambda, w)`$ and $`F(-\lambda, w)`$ are $`\{1,4,6,7\}`$ and $`\{2,3,5,8\}`$. Both factors are irreducible.

*Proof.* The recurrence for $`P_k`$ gives $`\chi_8`$ as a polynomial in $`\lambda`$, $`w^2`$ and $`t`$. The difference $`\chi_8(\lambda, w) - F(\lambda, w)F(-\lambda, w)`$ is a multiple of the polynomial of $`t`$. The differences $`a_i - a_j`$ and the numbers $`c_k`$ are not zero, because these polynomials in $`t`$ have no common root with the polynomial of $`t`$. For $`w = 0`$ we get $`F(\lambda, 0) = (\lambda + a_1)(\lambda + a_4)(\lambda + a_6)(\lambda + a_7)`$. The factors are irreducible, because $`\{1,4,6,7\}`$ and $`\{2,3,5,8\}`$ have no proper nonempty subset with average $`9/2`$. $`\blacksquare`$

Lean: `exists_label_eight`, `exists_irreducible_eight`, `not_conjecture73_eight`.

The polynomial of $`t`$ has no real root, so this chain is not real. Up to complements $`\{1,4,6,7\}`$ is the only centered set for $`n = 8`$ that is not symmetric, and all symmetric sets are labels by Corollary 6.6 of the paper. So for $`n = 8`$, as for $`n = 7`$, every centered set is a label. With positive $`c_k`$ this can be checked by computer.

> **Proposition 7 (computer-assisted).** Let $`n \le 8`$. A set $`S`$ of sites is the label of a factor for some real chain with all $`c_k > 0`$ if and only if $`S`$ is empty or its average is $`(n+1)/2`$.

*Proof.* One direction is Theorem 1. For the other one, the empty set and the whole chain are the labels of 1 and of $`\chi_n`$. Of the other sets it is enough to treat one of each complementary pair, which leaves 25 sets. For each of them we fix some of the numbers $`a_i`$, $`c_k`$ and of the coefficients of the two factors at rational values. The equations $`\chi_n = FG`$ are then a square system for the other numbers. The Krawczyk test in ball arithmetic proves that it has a solution near a given point, and that at this solution the $`a_i`$ are distinct and all $`c_k`$ are positive. The script is [numerics/centered_sets.py](numerics/centered_sets.py). $`\blacksquare`$

This proposition is not part of the Lean proof. For example, for $`\{1,4,6,7\}`$ there is such a chain with $`a_1 = 18`$, $`a_4 = -14`$, $`a_5 = -8`$, $`c_1 = 340`$, $`c_3 = 270`$, $`c_5 = 180`$, $`c_6 = 135`$ and

```math
\begin{aligned}
&a_2 \approx 5.349271, \quad a_3 \approx -3.662850, \quad a_6 \approx 8.908353, \quad a_7 \approx -10.556874, \quad a_8 \approx 3.126038, \\
&c_2 \approx 329.919045, \quad c_4 \approx 23.337286, \quad c_7 \approx 102.794447.
\end{aligned}
```

The test also shows that the system is nonsingular at the solution. So near this chain the real chains with the label $`\{1,4,6,7\}`$ form a family of dimension 7 in the space of dimension 15. Its codimension is $`8 = 4 \cdot 4/2`$, the number predicted by Conjecture 8.1 of the paper.

## 9. Longer chains

Let $`n \ge 7`$. The set $`S = \{1, 4, n-2, n-1\}`$ has the average $`(n+1)/2`$, and it is not symmetric, because its mirror image is $`\{2, 3, n-3, n\}`$.

> **Proposition 8 (computer-assisted).** Conjecture 7.3 is false for every $`n`$ with $`7 \le n \le 25`$. For each of these $`n`$ there is a chain, in general with complex entries, that has a factor with the label $`\{1, 4, n-2, n-1\}`$. For $`n \ge 8`$ this factor is irreducible.

*Proof: the curve.* Choose rational numbers $`q_1, q_4, q', q''`$, none of them $`\pm 1`$, with

```math
q_1 + q_4 + q' + q'' = 0, \qquad q_1 + 4q_4 + (n-2)q' + (n-1)q'' = 0,
```

put $`T(z) = (z-q_1)(z-q_4)(z-q')(z-q'')`$ and consider the curve

```math
\lambda = \frac{1}{z^2-1}, \qquad w^2 = \frac{T(z)}{(z^2-1)^2}.
```

Let $`a_1, a_4, a_{n-2}, a_{n-1}`$ be the numbers $`-1/(q^2-1)`$ for $`q = q_1, q_4, q', q''`$, and suppose that they are distinct. Write $`T(z) = z^4 + s_2 z^2 - s_3 z + s_4`$. Since $`z^2 = 1 + 1/\lambda`$ on the curve,

```math
\left(w^2 - (\lambda+1)^2 - s_2\lambda(\lambda+1) - s_4\lambda^2\right)^2 = s_3^2\,\lambda^3(\lambda+1).
```

The difference of the two sides has degree 4 in $`\lambda`$ with the leading coefficient $`T(1)\,T(-1) \ne 0`$. Let $`F`$ be its monic multiple. For $`w = 0`$ its roots are the values of $`\lambda`$ at the four zeros of $`T`$, so $`F(\lambda, 0) = \prod_{i \in S}(\lambda + a_i)`$. If $`s_3`$ were zero, $`T`$ would be even and two of the four numbers $`a_i`$ would be equal. So $`s_3 \ne 0`$, and $`F`$ is irreducible as a polynomial in $`\lambda`$ and $`w^2`$, because it is quadratic in $`w^2`$ and $`\lambda^3(\lambda+1)`$ is not a square. Hence $`F`$ divides $`\chi_n`$ as soon as $`\chi_n`$ vanishes on the curve.

**The four equations.** The polynomials $`(z^2-1)^k L_k`$ have degree at most $`2k`$ in $`z`$ and no term $`z^{2k-1}`$, because the recurrence only uses $`(z^2-1)(\lambda+a_k)`$ and $`T`$. The same is true for the determinants from the right end. We look for a chain with

```math
\begin{aligned}
(z^2-1)^k L_k &= (z-q_1)^k (z-q_4)^{k-3}\, e_k(z) \qquad (k \ge 3), \\
(z^2-1)^j R_{n-j+1} &= (z-q'')^{j-1} (z-q')^{j-2} f_j(z) \qquad (j \ge 2),
\end{aligned}
```

where $`e_k`$ and $`f_j`$ have degree at most 3. Fix $`a_2, a_3, a_n, c_{n-1}`$ and an $`m`$ with $`4 \le m \le n-3`$. Going from the left end to site $`m`$, each of $`c_1, c_2, c_3`$ is determined by one linear equation, and then each pair $`(a_{k+1}, c_k)`$ by two linear equations. Going from the right end to site $`m+1`$, the number $`c_{n-2}`$ and then the pairs $`(a_k, c_k)`$ are determined in the same way. By identity (1) with $`k = m`$, the polynomial $`\chi_n`$ vanishes on the curve if and only if $`e_m f_{n-m} = c_m\, e_{m-1} f_{n-m-1}`$. This holds for a suitable $`c_m`$ if $`e_m`$ is proportional to $`f_{n-m-1}`$ and $`e_{m-1}`$ to $`f_{n-m}`$. Since the term $`z^{2k-1}`$ is missing, the coefficient of $`z^2`$ in $`e_k`$ is $`kq_1 + (k-3)q_4`$ times the coefficient of $`z^3`$. For $`f_j`$ the same holds with the number $`(j-1)q'' + (j-2)q'`$. By the two conditions on the $`q`$'s these numbers are equal for both pairs. So, if the constant terms are not zero, each proportionality amounts to two equations. Together these are four equations for the four numbers $`a_2, a_3, a_n, c_{n-1}`$.

**The computation.** For each $`n`$ from 7 to 25 we fix $`q_1`$ and $`q_4`$. The Krawczyk test in ball arithmetic proves that the four equations have a solution near a given point. The same computation shows that at this solution all divisions are allowed, the constant terms are not zero, the $`a_i`$ are distinct and the $`c_k`$ are not zero. The script is [numerics/longer_chains.py](numerics/longer_chains.py). For $`n \ge 8`$ no proper nonempty subset of $`S`$ has the average $`(n+1)/2`$, so $`F`$ is irreducible by Theorem 1. $`\blacksquare`$

The method of Section 6 gives other examples for odd $`n`$, with the label $`\{1, (n+3)/2, n-1\}`$ and with rational entries. For $`n = 9`$ one can take

```math
\begin{aligned}
a &= \left(0,\ -\tfrac{2637}{2000},\ -\tfrac{97929}{339334},\ \tfrac{90}{263},\ -\tfrac{279}{119},\ -9,\ -5,\ -3,\ 1\right), \\
c &= \left(\tfrac{293}{2000},\ -\tfrac{1011933}{67866800},\ -\tfrac{4464943}{89244842},\ \tfrac{1758}{4471},\ -\tfrac{143}{119},\ -\tfrac{5}{6},\ -\tfrac{1}{2},\ 1\right).
\end{aligned}
```

Then $`\chi_9`$ has the factor $`\lambda(\lambda-9)(\lambda-3) + w^2(2\lambda+3)`$ with the label $`\{1, 6, 8\}`$. Here some $`c_k`$ are negative, so $`B`$ is not real. The script [numerics/rational_chains.py](numerics/rational_chains.py) checks this example, and similar ones for $`n = 11`$ and $`n = 13`$, in exact arithmetic. For $`n \ge 9`$ we have no certified example with all $`c_k > 0`$.

This section is not part of the Lean proof.

## 10. What is left open

- **Is every centered set a label?** For $`n \le 8`$ the answer is yes. We do not know the answer for $`n \ge 9`$. For larger $`n`$ a count of parameters suggests that the answer is no, but this is not a proof.
- **Does the conjecture fail for every $`n \ge 7`$?** We know this only for $`n \le 25`$. The four equations of Section 9 have the same form for every $`n`$, but we have no proof that they always have a suitable solution.
- Conjectures 7.6, 8.1 and 8.2 of the paper are not treated here.
