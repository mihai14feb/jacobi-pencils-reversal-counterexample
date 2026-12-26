// Formulas are in LaTeX notation (package mitex).
#import "@preview/mitex:0.2.7": mi, mitex
#set document(title: "Labels of factors of finite Jacobi pencils: centered, but not always symmetric", author: "Constantin Mihai-Valentin", keywords: ("Jacobi matrices", "matrix pencils", "spectral curves", "reducibility", "resultants", "formal verification in Lean 4"))
#set page(paper: "a4", margin: (x: 2.3cm, y: 1.9cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading: set text(size: 12pt)
#show link: set text(fill: rgb("#1f4e8c"))
#set math.equation(numbering: none)
#let eq(tag, body) = grid(columns: (1fr, auto, 1fr), align: (left, center + horizon, right + horizon), [], body, [(#tag)])
#let stmt(name, body) = block(width: 100%, above: 1.1em, below: 1.1em)[*#name.* #emph(body)]
#let proof(head, body) = block(above: 1.1em, below: 1.1em)[_#head._ #body #h(1fr) $square$]

#align(center)[
  #text(size: 15.5pt, weight: "bold")[Labels of factors of finite Jacobi pencils:#linebreak()centered, but not always symmetric]
  #v(0.3em)
  Conjecture 7.3 of Shapiro, arXiv:2605.14817, holds for #mi(`n \le 6`) and fails for every #mi(`n`) from 7 to 25
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 26 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/jacobi-pencils-reversal-counterexample")[github.com/mihai14feb/jacobi-pencils-reversal-counterexample]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* Let #mi(`A`) be a diagonal matrix with distinct entries and #mi(`B`) a tridiagonal matrix with zero diagonal and nonzero entries next to it. A factor of #mi(`\det(\lambda I + A + wB)`) selects at #mi(`w = 0`) a set #mi(`S`) of positions in the chain #mi(`1, \dots, n`). Shapiro conjectured that #mi(`S`) is always invariant under the reversal #mi(`i \mapsto n + 1 - i`). We show that the average of #mi(`S`) is always #mi(`(n+1)/2`). This proves the conjecture for sets with at most two elements and for all #mi(`n \le 6`). For #mi(`n = 7`) the conjecture is false. We give a real counterexample with small integer entries, for which #mi(`S = \{1, 5, 6\}`). For #mi(`n = 8`) it is false too, with #mi(`S = \{1, 4, 6, 7\}`), and a computation with ball arithmetic shows that it is false for every #mi(`n`) from 7 to 25. For #mi(`n \le 8`) every nonempty set with the average #mi(`(n+1)/2`) occurs. For the energy levels of the chain the theorem means that every group of levels that is closed under analytic continuation in #mi(`w`) is centered. The product of the end-to-end amplitude ratios of its eigenvectors does not depend on #mi(`w`). The results are verified in Lean 4, except the statements about all sets for #mi(`n \le 8`) and about #mi(`9 \le n \le 25`), which use computations with ball arithmetic.

  *Keywords.* Jacobi matrices, matrix pencils, spectral curves, reducibility, resultants, formal verification in Lean 4.
]

= The result

Let #mi(`a_1, \dots, a_n`) be pairwise distinct complex numbers and let #mi(`b_1, \dots, b_{n-1}`) be nonzero complex numbers. Put #mi(`c_k = b_k^2`) and #mi(`A = \mathrm{diag}(a_1, \dots, a_n)`), and let #mi(`B`) be the symmetric tridiagonal matrix with zero diagonal and entries #mi(`b_1, \dots, b_{n-1}`) next to the diagonal. The spectral polynomial of the Jacobi pencil #mi(`A + wB`) is
#mitex(`\chi_n(\lambda, w) = \det(\lambda I + A + wB).`)
B. Shapiro @shapiro studies when #mi(`\chi_n`) is reducible. Suppose #mi(`F`) is a factor of #mi(`\chi_n`) that is monic in #mi(`\lambda`). Since #mi(`\chi_n(\lambda, 0) = \prod_i (\lambda + a_i)`), there is exactly one set #mi(`S \subseteq \{1, \dots, n\}`) with
#mitex(`F(\lambda, 0) = \prod_{i \in S} (\lambda + a_i).`)
We say that #mi(`S`) is the _label_ of #mi(`F`). The complement of #mi(`S`) is the label of #mi(`\chi_n / F`). Conjecture 7.3 of @shapiro says that a label is always invariant under #mi(`i \mapsto n + 1 - i`). It is proved there for #mi(`n \le 4`) and for factors of degree one.

#stmt("Theorem 1 (centering theorem)")[Let #mi(`S`) be the label of a factor of #mi(`\chi_n`). Then #mi(`\sum_{i \in S} i = \lvert S \rvert \,(n+1)/2`).]

So the average of a label is the middle of the chain. For small sets this is the same as symmetry.

#stmt("Corollary 2")[Conjecture 7.3 is true if #mi(`\lvert S \rvert  \le 2`) or #mi(`\lvert S \rvert  \ge n - 2`), and it is true for all #mi(`n \le 6`).]

#stmt("Theorem 3")[Conjecture 7.3 is false for #mi(`n = 7`). For
#mitex(`a = (0, -12, 30, 5, -15, 10, -20), \qquad c = (12, 66, 15, 40, 5, 30)`)
one has #mi(`\chi_7 = F\,G`) with
#mitex(`F = \lambda(\lambda - 15)(\lambda + 10) - 15\,w^2(3\lambda + 10),`)
#mitex(`G = (\lambda - 12)(\lambda + 30)(\lambda + 5)(\lambda - 20) - w^2(123\lambda^2 - 850\lambda - 22200) + 2220\,w^4,`)
and the label of #mi(`F`) is #mi(`\{1, 5, 6\}`).]

Here all #mi(`a_i`) are real and all #mi(`c_k`) are positive. So #mi(`A + wB`) is an ordinary real Jacobi matrix for #mi(`w > 0`), and the conjecture fails for real Jacobi matrices too.

= Proof of Theorem 1

The case #mi(`n = 1`) is clear, so let #mi(`n \ge 2`). Let #mi(`d = \lvert S \rvert `), which is the degree of #mi(`F`) in #mi(`\lambda`), and let #mi(`C = c_1 c_2 \cdots c_{n-1} \ne 0`).

Let #mi(`L_k`) be the determinant of the block of #mi(`\lambda I + A + wB`) on the sites #mi(`1, \dots, k`), and let #mi(`R_k`) be the determinant of the block on the sites #mi(`k, \dots, n`). Put #mi(`L_0 = R_{n+1} = 1`), so that #mi(`L_n = R_1 = \chi_n`). For #mi(`1 \le k \le n - 1`) we have
#eq(1, mitex(`\chi_n = L_k R_{k+1} - w^2 c_k\, L_{k-1} R_{k+2}.`))
Let #mi(`D`) be the determinant of the block on the sites #mi(`2, \dots, n - 1`), with #mi(`D = 1`) for #mi(`n = 2`). The Desnanot–Jacobi identity gives
#eq(2, mitex(`L_{n-1} R_2 = C\, w^{2(n-1)} + \chi_n D,`))
because the two mixed minors are triangular with diagonal #mi(`wb_1, \dots, wb_{n-1}`).

*Two resultants.* Consider the polynomials #mi(`r = \mathrm{Res}_\lambda(F, R_2)`) and #mi(`l = \mathrm{Res}_\lambda(F, L_{n-1})`) in #mi(`w`). Since #mi(`F`) is monic, #mi(`\mathrm{Res}_\lambda(F, H)`) is the product of the values of #mi(`H`) at the #mi(`d`) roots of #mi(`F`). So it is multiplicative in #mi(`H`) and depends only on #mi(`H`) modulo #mi(`F`). As #mi(`F`) divides #mi(`\chi_n`), identity (2) gives
#eq(3, mitex(`r\, l = \left(C\, w^{2(n-1)}\right)^d.`))
In particular #mi(`r`) and #mi(`l`) are not zero.

*Step 1: the degrees.* Let #mi(`w \to \infty`). Every root #mi(`\mu`) of #mi(`F(\cdot, w)`) is a root of #mi(`\chi_n(\cdot, w)`), so #mi(`-\mu`) is an eigenvalue of #mi(`A + wB`), and #mi(`\mu = O(w)`). Then #mi(`R_2`) and #mi(`L_{n-1}`), which are determinants of size #mi(`n - 1`) with entries of order #mi(`O(w)`), have values of order #mi(`O(w^{n-1})`) at #mi(`\lambda = \mu`). The product over the #mi(`d`) roots gives
#eq(4, mitex(`\deg r \le d(n-1), \qquad \deg l \le d(n-1).`))

*Step 2: the orders at zero.* The roots #mi(`-a_i`), #mi(`i \in S`), of #mi(`F(\lambda, 0)`) are simple. By Hensel's lemma #mi(`F = \prod_{i \in S}(\lambda - \mu_i)`) with power series #mi(`\mu_i`) in #mi(`w`) and #mi(`\mu_i(0) = -a_i`). Fix #mi(`i \in S`) and set #mi(`\lambda = \mu_i`). For #mi(`k \le i - 1`) the constant term of #mi(`L_k(\mu_i)`) is #mi(`\prod_{j \le k}(a_j - a_i) \ne 0`), so #mi(`L_k(\mu_i)`) is an invertible power series. Since #mi(`\chi_n(\mu_i) = 0`), identity (1) gives
#mitex(`R_{k+1}(\mu_i) = w^2\, \frac{c_k L_{k-1}(\mu_i)}{L_k(\mu_i)}\, R_{k+2}(\mu_i) \qquad (1 \le k \le i - 1).`)
Each step from #mi(`R_{i+1}`) down to #mi(`R_2`) contributes a factor #mi(`w^2`). So #mi(`w^{2(i-1)}`) divides #mi(`R_2(\mu_i)`). In the same way #mi(`w^{2(n-i)}`) divides #mi(`L_{n-1}(\mu_i)`). Taking products over #mi(`i \in S`), we see that #mi(`r`) is divisible by #mi(`w^{2\sum_{i \in S}(i-1)}`) and #mi(`l`) is divisible by #mi(`w^{2\sum_{i \in S}(n-i)}`).

*Conclusion.* Since #mi(`r`) and #mi(`l`) are not zero, (4) gives
#mitex(`2\sum_{i \in S}(i-1) \le d(n-1), \qquad 2\sum_{i \in S}(n-i) \le d(n-1).`)
The two left sides add up to #mi(`2d(n-1)`). So both are equalities, and the first one says that #mi(`\sum_{i \in S} i = d + d(n-1)/2 = d(n+1)/2`). #h(1fr) $square$

= Small sets and short chains

#proof("Proof of Corollary 2")[If #mi(`\lvert S \rvert  = 1`), Theorem 1 says that #mi(`S`) is the middle site. If #mi(`S = \{i, j\}`), it says that #mi(`i + j = n + 1`). So #mi(`S`) is symmetric if #mi(`\lvert S \rvert  \le 2`). A set is symmetric if and only if its complement is, and the complement is a label too. This gives the case #mi(`\lvert S \rvert  \ge n - 2`). For #mi(`n \le 6`) the only case left is #mi(`n = 6`), #mi(`\lvert S \rvert  = 3`). It does not occur, because #mi(`\lvert S \rvert (n+1)/2 = 21/2`) is not an integer.]

Shapiro asks first for the case of degree two (@shapiro[Section 8]), and Corollary 2 settles it for all #mi(`n`). Theorem 1 also contains two results of @shapiro: a factor of degree one belongs to the middle site (part of Theorem 5.3 there), and for even #mi(`n`) every factor has even degree in #mi(`\lambda`) (Proposition 2.3 there).

= The counterexample

#proof("Proof of Theorem 3")[The #mi(`a_i`) are distinct, the #mi(`c_k`) are nonzero, and #mi(`F(\lambda, 0) = \lambda(\lambda - 15)(\lambda + 10) = (\lambda + a_1)(\lambda + a_5)(\lambda + a_6)`). The polynomial #mi(`\chi_7 = P_7`) is given by
#mitex(`P_0 = 1, \quad P_1 = \lambda + a_1, \quad P_k = (\lambda + a_k)P_{k-1} - w^2 c_{k-1} P_{k-2}.`)
Both #mi(`P_7`) and #mi(`FG`) are equal to
#mitex(`\begin{aligned}
&\lambda^7 - 2\lambda^6 - 895\lambda^5 + 6800\lambda^4 + 127500\lambda^3 - 720000\lambda^2 - 5400000\lambda \\
&\quad + w^2\,(-168\lambda^5 + 1180\lambda^4 + 68800\lambda^3 - 291000\lambda^2 - 5490000\lambda - 5400000) \\
&\quad + w^4\,(7755\lambda^3 - 30900\lambda^2 - 1459500\lambda - 3330000) + w^6\,(-99900\lambda - 333000).
\end{aligned}`)]

Both factors are irreducible over #mi(`\mathbb{C}`). A monic factor of #mi(`F`) or #mi(`G`) also has a label, and by Theorem 1 this label is centered. No proper nonempty subset of #mi(`\{1,5,6\}`) has average 4, so #mi(`F`) is irreducible. The only such subsets of #mi(`\{2,3,4,7\}`) are #mi(`\{4\}`) and its complement #mi(`\{2,3,7\}`), so a proper factorization of #mi(`G`) would contain a factor #mi(`\lambda + p(w)`) with #mi(`p(0) = 5`). Then #mi(`G(-p(w), w) = 0`). If #mi(`p`) had degree #mi(`m \ge 2`), the term #mi(`p^4`) of degree #mi(`4m`) could not cancel. If #mi(`p = uw + 5`), the coefficient of #mi(`w`) gives #mi(`u = 0`), but #mi(`G(-5, w) = 14875\,w^2 + 2220\,w^4 \ne 0`).

The example agrees with Theorem 1, since #mi(`1 + 5 + 6 = 12 = 3 \cdot 8/2`). For real Jacobi matrices, Proposition 6.7 of @shapiro says that the ranks of the numbers #mi(`a_i`), #mi(`i \in S`), in decreasing order form a symmetric set. Here the ranks of #mi(`a_1, a_5, a_6`) are #mi(`4, 6, 2`). So the ranks are symmetric and the positions are not.

For #mi(`n = 7`) the only sets with average 4 that are not symmetric are #mi(`\{1, 5, 6\}`), its mirror image #mi(`\{2, 3, 7\}`), and their complements. All of them are labels, by Theorem 3 and by reversing the chain. All symmetric sets are labels too, by @shapiro[Corollary 6.6]. So for #mi(`n = 7`) a set is a label if and only if it is empty or its average is 4.

= The family that contains the example

This section is not needed for the results above and is not part of the formal proof. It shows where the example comes from and that there are infinitely many others.

A factor of degree 3 is linear in #mi(`t = w^2`). Let #mi(`a_1 = 0`) and let #mi(`F`) be labeled by #mi(`\{1, 5, 6\}`). Write

#mitex(`B = \lambda + a_5, \quad C = \lambda + a_6, \quad X_k = \lambda + a_k, \quad D = p\lambda + q, \quad F = \lambda B C + t D.`)

So #mi(`F = 0`) is the curve #mi(`t = -\lambda B C / D`), and on it every #mi(`R_k`) is a rational function of #mi(`\lambda`).

*The construction.* Choose #mi(`a_5, a_6, a_7, c_6, p, q`) and define, one after the other:

+ #mi(`r_6 = X_7 D + c_6 \lambda B`), and #mi(`c_5 = \frac{r_6(-a_6)}{a_6(a_7 - a_6)}`). Then #mi(`C`) divides #mi(`r_6 + c_5 \lambda X_7`). Let #mi(`r_5`) be the quotient, of degree at most 1.
+ #mi(`(a_4, c_4)`) such that #mi(`BC`) divides #mi(`X_4\, r_5 D + c_4 \lambda\, r_6`). Let #mi(`r_4`) be the quotient, of degree at most 1.
+ #mi(`(a_3, c_3)`) such that #mi(`BC`) divides #mi(`X_3\, r_4 + c_3 \lambda\, r_5`). Let #mi(`r_3`) be the quotient, a constant.
+ #mi(`(a_2, c_2)`) such that #mi(`BC`) divides #mi(`X_2\, r_3 D + c_2 \lambda\, r_4`). Let #mi(`r_2`) be the quotient, a constant.
+ #mi(`c_1 = -r_2 / r_3`).

*The linear systems.* Each of the steps 2, 3, 4 has the form: find #mi(`(a, c)`) such that #mi(`(\lambda + a)P + c\lambda Q`) vanishes at #mi(`z_1 = -a_5`) and #mi(`z_2 = -a_6`). The pairs #mi(`(P, Q)`) are #mi(`(r_5 D, r_6)`), #mi(`(r_4, r_5)`) and #mi(`(r_3 D, r_4)`). This is the system

#mitex(`a\,P(z_i) + c\,z_i Q(z_i) = -z_i P(z_i) \quad (i = 1, 2), \qquad \Delta = P(z_1)\, z_2 Q(z_2) - P(z_2)\, z_1 Q(z_1).`)

It has exactly one solution if #mi(`\Delta \ne 0`).

*Why this gives a factor.* The recurrence #mi(`R_k = X_k R_{k+1} - t c_k R_{k+2}`) with #mi(`R_8 = 1`) gives on the curve

#mitex(`R_7 = X_7, \quad R_6 = \frac{C r_6}{D}, \quad R_5 = \frac{B C^2 r_5}{D}, \quad R_4 = \frac{B^2 C^3 r_4}{D^2}, \quad R_3 = \frac{B^3 C^4 r_3}{D^2}, \quad R_2 = \frac{B^4 C^5 r_2}{D^3},`)

#mitex(`\chi_7 = R_1 = \frac{\lambda B^4 C^5 (r_2 + c_1 r_3)}{D^3} = 0.`)

For example #mi(`R_5 = B R_6 - t c_5 R_7 = BC(r_6 + c_5 \lambda X_7)/D`), and the other steps are the same. So #mi(`\chi_7`) vanishes on the curve. If #mi(`D`) has no common root with #mi(`\lambda B C`), then #mi(`F`) is irreducible, because it is linear in #mi(`t`). Hence #mi(`F`) divides #mi(`\chi_7`).

*The systems are invertible for generic parameters.* All quantities above are rational functions of #mi(`(a_5, a_6, a_7, c_6, p, q)`). A rational function that is defined and not zero at one point is not zero on a dense open set. So it is enough to look at one point. Take

#mitex(`(a_5, a_6, a_7, c_6, p, q) = (-15, 10, -20, 30, -45, -150).`)

#align(center, table(columns: 3, align: (center, left, right), stroke: none, inset: (x: 8pt, y: 3.4pt),
  table.hline(stroke: 0.7pt), [step], [result], [#mi(`\Delta`)], table.hline(stroke: 0.4pt),
  [1], [#mi(`r_6 = -15\lambda^2 + 300\lambda + 3000, \; c_5 = 5, \; r_5 = -10\lambda + 300`)], [],
  [2], [#mi(`a_4 = 5, \; c_4 = 40, \; r_4 = -150\lambda + 1500`)], [#mi(`-9281250000`)],
  [3], [#mi(`a_3 = 30, \; c_3 = 15, \; r_3 = -300`)], [#mi(`-3750000`)],
  [4], [#mi(`a_2 = -12, \; c_2 = 66, \; r_2 = 3600`)], [#mi(`-8437500000`)],
  [5], [#mi(`c_1 = 12`)], [], table.hline(stroke: 0.7pt)))

This is the example of Theorem 3. The three determinants are not zero, the #mi(`a_i`) are distinct, the #mi(`c_k`) are not zero, and #mi(`D = -15(3\lambda + 10)`) has no common root with #mi(`\lambda B C`). So all these conditions hold for generic parameters.

*The number of parameters.* The label #mi(`\{1,5,6\}`) determines the factor #mi(`F`), so #mi(`p`) and #mi(`q`) can be recovered from #mi(`(a, c)`), and different parameters give different chains. With a shift of all #mi(`a_i`) by a constant this is a family of dimension 7 in the space of all #mi(`(a, c)`), which has dimension 13. The codimension is #mi(`6 = \lceil 3 \cdot 4 / 2 \rceil`), the number predicted by Conjecture 8.1 of @shapiro. Near the example of Theorem 3 all #mi(`a_i`) stay real and all #mi(`c_k`) stay positive if the parameters are real, so there are infinitely many real counterexamples.

= Energy levels: closed groups are balanced

Read #mi(`H(w) = A + wB`) as the Hamiltonian of a chain of #mi(`n`) sites with energies #mi(`a_i`) and couplings #mi(`wb_k`). For small #mi(`w`) there is one level #mi(`E_i(w)`) near each #mi(`a_i`). If #mi(`w`) moves along a closed loop in the complex plane around branch points of the levels, the levels can be permuted. Call a set #mi(`S`) of sites *closed* if no loop takes a level #mi(`E_i`), #mi(`i \in S`), to a level outside #mi(`S`).


#stmt("Corollary 4")[A set of sites is closed if and only if it is the label of a factor of #mi(`\chi_n`). So the average of every nonempty closed set is #mi(`(n+1)/2`).]

#proof("Proof")[Let #mi(`S`) be closed. Consider the product #mi(`\prod_{i \in S}(\lambda + E_i(w))`). Its coefficients can be continued along all paths that avoid the finitely many exceptional values of #mi(`w`) where two levels meet. As #mi(`S`) is closed, the result does not depend on the path. So the coefficients are holomorphic functions of #mi(`w`) outside finitely many points. They are bounded near these points, and they grow at most like a power of #mi(`\lvert w \rvert `), because the levels are #mi(`O(\lvert w \rvert )`). Hence they are polynomials in #mi(`w`). The product divides #mi(`\chi_n`) and has the label #mi(`S`), and Theorem 1 applies. Conversely, let #mi(`S`) be the label of #mi(`F`) and #mi(`\chi_n = FG`). Along a path without exceptional values #mi(`F`) and #mi(`G`) have no common root, so a level cannot pass from the roots of #mi(`F`) to the roots of #mi(`G`).]

The balance can also be seen in the eigenvectors, and there it holds for every value of #mi(`w`). If #mi(`v`) is an eigenvector of #mi(`H(w)`) and #mi(`w \ne 0`), then #mi(`v_1 \ne 0`), because #mi(`v_1 = 0`) would give #mi(`v = 0`) by the three-term recurrence. The number #mi(`v_n / v_1`) compares the two ends of the chain.


#stmt("Proposition 5 (conserved product)")[Let #mi(`F`) be a factor of #mi(`\chi_n`) with the label #mi(`S`). For #mi(`w \ne 0`) take the product of #mi(`v_n / v_1`) over the #mi(`\lvert S \rvert `) levels that belong to #mi(`F`), with multiplicity. It does not depend on #mi(`w`) and is equal to

#mitex(`K_S = \prod_{i \in S} \left( \prod_{k \ge i} b_k \prod_{k < i} \frac{1}{b_k} \prod_{k < i} (a_i - a_k) \prod_{k > i} \frac{1}{a_i - a_k} \right).`)]

#proof("Proof")[Let #mi(`\mu`) be a root of #mi(`F(\cdot, w)`), so #mi(`Hv = -\mu v`). The recurrence gives

#mitex(`\frac{v_n}{v_1} = \frac{(-1)^{n-1} L_{n-1}(\mu, w)}{w^{n-1}\, b_1 \cdots b_{n-1}}.`)

The product over the roots of #mi(`F`) is a constant times #mi(`l(w) / w^{d(n-1)}`). By Step 1 of Section 2 this is constant. To find it, take the power series #mi(`\mu_i`) of Step 2. Identity (1) for #mi(`k = i, \dots, n-1`) gives

#mitex(`L_{n-1}(\mu_i)\, R_{i+1}(\mu_i) = w^{2(n-i)}\, c_i c_{i+1} \cdots c_{n-1}\, L_{i-1}(\mu_i).`)

Multiply over #mi(`i \in S`), divide by #mi(`w^{d(n-1)}`), which is the total power of #mi(`w`) by Theorem 1, and set #mi(`w = 0`). The constant terms of #mi(`L_{i-1}(\mu_i)`) and #mi(`R_{i+1}(\mu_i)`) are #mi(`\prod_{k < i}(a_k - a_i)`) and #mi(`\prod_{k > i}(a_k - a_i)`).]

So one state alone can be concentrated near one end as strongly as we like, with a ratio of order #mi(`w^{n+1-2i}`), but the states of a closed group compensate each other exactly. Theorem 1 is the statement that the exponents add up to zero. If #mi(`S`) contains all sites, then #mi(`K_S = \pm\prod_k b_k^{2k-n}`). This case holds for every chain and follows from classical formulas for Jacobi matrices.

*The example.* For the chain of Theorem 3 the sites form two closed groups, #mi(`\{1,5,6\}`) and #mi(`\{2,3,4,7\}`). The product of #mi(`\lvert v_7/v_1 \rvert `) is #mi(`0.58630\ldots`) for the first group and #mi(`0.57392\ldots`) for the second one, for every #mi(`w \ne 0`). A numerical continuation gives the following picture. There are nine branch points #mi(`w^2`). Loops around them exchange the sites #mi(`1 \leftrightarrow 5`), #mi(`1 \leftrightarrow 6`), #mi(`2 \leftrightarrow 4`), #mi(`2 \leftrightarrow 7`), #mi(`3 \leftrightarrow 4`) and #mi(`3 \leftrightarrow 7`), and never sites of different groups. At six more values of #mi(`w^2`) a level of one group meets a level of the other one. There the two eigenvectors coincide too, so #mi(`H(w)`) is not diagonalizable, but a small loop exchanges nothing. The list of exchanges is numerical. That #mi(`\{1,5,6\}`) is a closed group follows from Corollary 4.

The loops need complex #mi(`w`), that is, a chain with gain and loss. For real #mi(`w`) the levels never meet.

#figure(image("levels_en.png", width: 62%), caption: [The chain of Theorem 3 for real #mi(`w`). Top: the levels, numbered by the site they start from. Bottom: the ratio #mi(`\lvert v_7/v_1 \rvert`) for each state (thin lines) and its product over each closed group (thick lines).])

= Chains of length 8

For #mi(`n = 8`) the set #mi(`\{1,4,6,7\}`) has the right average and is not symmetric. If the chain is reversed, its complement #mi(`\{2,3,5,8\}`) becomes the same set. This suggests a chain with #mi(`a_{9-i} = -a_i`) and #mi(`c_{8-k} = c_k`). For such a chain #mi(`\chi_8(-\lambda, w) = \chi_8(\lambda, w)`), and if #mi(`F(\lambda, w)`) has the label #mi(`\{1,4,6,7\}`), then #mi(`F(-\lambda, w)`) has the label #mi(`\{2,3,5,8\}`).

#stmt("Theorem 6")[Conjecture 7.3 is false for #mi(`n = 8`). Let #mi(`t`) be a root of #mi(`t^8 - 3t^7 + 4t^6 - t^5 - 2t^4 + 2t^3 + t^2 - t + 1`) and put
#mitex(`\beta = t^7 - 2t^6 + t^5 + 3t^4 - 3t^3 + 2t + 1, \qquad \gamma = \beta + t - 1,`)
#mitex(`c_1 = -3t^7 + 4t^6 - 5t^4 - 5t^3 + 7t^2 - 2t - 3, \quad c_2 = 8(t^3 - t^2 + 1), \quad c_3 = c_1 + 8t^3 - 8t^2.`)
The chain
#mitex(`a = (1,\, t,\, \beta,\, \gamma,\, -\gamma,\, -\beta,\, -t,\, -1), \qquad c = (c_1, c_2, c_3, 32, c_3, c_2, c_1)`)
has distinct #mi(`a_i`) and nonzero #mi(`c_k`), and #mi(`\chi_8(\lambda, w) = F(\lambda, w)\,F(-\lambda, w)`) with
#mitex(`F = (\lambda + 1)(\lambda + \gamma)(\lambda - \beta)(\lambda - t) + w^2(p\lambda^2 + q\lambda + r) + s\,w^4,`)
#mitex(`\begin{aligned}
p &= 2(3t^7 - 4t^6 + 5t^4 - 3t^3 + t^2 + 2t - 9), \\
q &= 8(3t^7 - 8t^6 + 9t^5 + 2t^4 - 10t^3 + 6t^2 + 8t - 6), \\
r &= 2(5t^7 - 12t^6 + 8t^5 + 15t^4 - 17t^3 - t^2 + 18t - 3), \\
s &= 9t^7 - 44t^6 + 48t^5 + 7t^4 - 17t^3 - 21t^2 + 6t + 1.
\end{aligned}`)
The labels of #mi(`F(\lambda, w)`) and #mi(`F(-\lambda, w)`) are #mi(`\{1,4,6,7\}`) and #mi(`\{2,3,5,8\}`). Both factors are irreducible.]

#proof("Proof")[The recurrence for #mi(`P_k`) gives #mi(`\chi_8`) as a polynomial in #mi(`\lambda`), #mi(`w^2`) and #mi(`t`). The difference #mi(`\chi_8(\lambda, w) - F(\lambda, w)F(-\lambda, w)`) is a multiple of the polynomial of #mi(`t`). The differences #mi(`a_i - a_j`) and the numbers #mi(`c_k`) are not zero, because these polynomials in #mi(`t`) have no common root with the polynomial of #mi(`t`). For #mi(`w = 0`) we get #mi(`F(\lambda, 0) = (\lambda + a_1)(\lambda + a_4)(\lambda + a_6)(\lambda + a_7)`). The factors are irreducible, because #mi(`\{1,4,6,7\}`) and #mi(`\{2,3,5,8\}`) have no proper nonempty subset with average #mi(`9/2`).]

The polynomial of #mi(`t`) has no real root, so this chain is not real. Up to complements #mi(`\{1,4,6,7\}`) is the only centered set for #mi(`n = 8`) that is not symmetric, and all symmetric sets are labels by @shapiro[Corollary 6.6]. So for #mi(`n = 8`), as for #mi(`n = 7`), every centered set is a label. With positive #mi(`c_k`) this can be checked by computer.

#stmt("Proposition 7 (computer-assisted)")[Let #mi(`n \le 8`). A set #mi(`S`) of sites is the label of a factor for some real chain with all #mi(`c_k > 0`) if and only if #mi(`S`) is empty or its average is #mi(`(n+1)/2`).]

#proof("Proof")[One direction is Theorem 1. For the other one, the empty set and the whole chain are the labels of 1 and of #mi(`\chi_n`). Of the other sets it is enough to treat one of each complementary pair, which leaves 25 sets. For each of them we fix some of the numbers #mi(`a_i`), #mi(`c_k`) and of the coefficients of the two factors at rational values. The equations #mi(`\chi_n = FG`) are then a square system for the other numbers. The Krawczyk test in ball arithmetic proves that it has a solution near a given point, and that at this solution the #mi(`a_i`) are distinct and all #mi(`c_k`) are positive. The script is `numerics/centered_sets.py` in the repository.]

For example, for #mi(`\{1,4,6,7\}`) there is such a chain with #mi(`a_1 = 18`), #mi(`a_4 = -14`), #mi(`a_5 = -8`), #mi(`c_1 = 340`), #mi(`c_3 = 270`), #mi(`c_5 = 180`), #mi(`c_6 = 135`) and
#mitex(`\begin{aligned}
&a_2 \approx 5.349271, \quad a_3 \approx -3.662850, \quad a_6 \approx 8.908353, \quad a_7 \approx -10.556874, \quad a_8 \approx 3.126038, \\
&c_2 \approx 329.919045, \quad c_4 \approx 23.337286, \quad c_7 \approx 102.794447.
\end{aligned}`)
The test also shows that the system is nonsingular at the solution. So near this chain the real chains with the label #mi(`\{1,4,6,7\}`) form a family of dimension 7 in the space of dimension 15. Its codimension is #mi(`8 = 4 \cdot 4/2`), the number predicted by Conjecture 8.1 of @shapiro.

= Longer chains

Let #mi(`n \ge 7`). The set #mi(`S = \{1, 4, n-2, n-1\}`) has the average #mi(`(n+1)/2`), and it is not symmetric, because its mirror image is #mi(`\{2, 3, n-3, n\}`).

#stmt("Proposition 8 (computer-assisted)")[Conjecture 7.3 is false for every #mi(`n`) with #mi(`7 \le n \le 25`). For each of these #mi(`n`) there is a chain, in general with complex entries, that has a factor with the label #mi(`\{1, 4, n-2, n-1\}`). For #mi(`n \ge 8`) this factor is irreducible.]

_Proof: the curve._ Choose rational numbers #mi(`q_1, q_4, q', q''`), none of them #mi(`\pm 1`), with
#mitex(`q_1 + q_4 + q' + q'' = 0, \qquad q_1 + 4q_4 + (n-2)q' + (n-1)q'' = 0,`)
put #mi(`T(z) = (z-q_1)(z-q_4)(z-q')(z-q'')`) and consider the curve
#mitex(`\lambda = \frac{1}{z^2-1}, \qquad w^2 = \frac{T(z)}{(z^2-1)^2}.`)
Let #mi(`a_1, a_4, a_{n-2}, a_{n-1}`) be the numbers #mi(`-1/(q^2-1)`) for #mi(`q = q_1, q_4, q', q''`), and suppose that they are distinct. Write #mi(`T(z) = z^4 + s_2 z^2 - s_3 z + s_4`). Since #mi(`z^2 = 1 + 1/\lambda`) on the curve,
#mitex(`\left(w^2 - (\lambda+1)^2 - s_2\lambda(\lambda+1) - s_4\lambda^2\right)^2 = s_3^2\,\lambda^3(\lambda+1).`)
The difference of the two sides has degree 4 in #mi(`\lambda`) with the leading coefficient #mi(`T(1)\,T(-1) \ne 0`). Let #mi(`F`) be its monic multiple. For #mi(`w = 0`) its roots are the values of #mi(`\lambda`) at the four zeros of #mi(`T`), so #mi(`F(\lambda, 0) = \prod_{i \in S}(\lambda + a_i)`). If #mi(`s_3`) were zero, #mi(`T`) would be even and two of the four numbers #mi(`a_i`) would be equal. So #mi(`s_3 \ne 0`), and #mi(`F`) is irreducible as a polynomial in #mi(`\lambda`) and #mi(`w^2`), because it is quadratic in #mi(`w^2`) and #mi(`\lambda^3(\lambda+1)`) is not a square. Hence #mi(`F`) divides #mi(`\chi_n`) as soon as #mi(`\chi_n`) vanishes on the curve.

*The four equations.* The polynomials #mi(`(z^2-1)^k L_k`) have degree at most #mi(`2k`) in #mi(`z`) and no term #mi(`z^{2k-1}`), because the recurrence only uses #mi(`(z^2-1)(\lambda+a_k)`) and #mi(`T`). The same is true for the determinants from the right end. We look for a chain with
#mitex(`\begin{aligned}
(z^2-1)^k L_k &= (z-q_1)^k (z-q_4)^{k-3}\, e_k(z) \qquad (k \ge 3), \\
(z^2-1)^j R_{n-j+1} &= (z-q'')^{j-1} (z-q')^{j-2} f_j(z) \qquad (j \ge 2),
\end{aligned}`)
where #mi(`e_k`) and #mi(`f_j`) have degree at most 3. Fix #mi(`a_2, a_3, a_n, c_{n-1}`) and an #mi(`m`) with #mi(`4 \le m \le n-3`). Going from the left end to site #mi(`m`), each of #mi(`c_1, c_2, c_3`) is determined by one linear equation, and then each pair #mi(`(a_{k+1}, c_k)`) by two linear equations. Going from the right end to site #mi(`m+1`), the number #mi(`c_{n-2}`) and then the pairs #mi(`(a_k, c_k)`) are determined in the same way. By identity (1) with #mi(`k = m`), the polynomial #mi(`\chi_n`) vanishes on the curve if and only if #mi(`e_m f_{n-m} = c_m\, e_{m-1} f_{n-m-1}`). This holds for a suitable #mi(`c_m`) if #mi(`e_m`) is proportional to #mi(`f_{n-m-1}`) and #mi(`e_{m-1}`) to #mi(`f_{n-m}`). Since the term #mi(`z^{2k-1}`) is missing, the coefficient of #mi(`z^2`) in #mi(`e_k`) is #mi(`kq_1 + (k-3)q_4`) times the coefficient of #mi(`z^3`). For #mi(`f_j`) the same holds with the number #mi(`(j-1)q'' + (j-2)q'`). By the two conditions on the #mi(`q`)'s these numbers are equal for both pairs. So, if the constant terms are not zero, each proportionality amounts to two equations. Together these are four equations for the four numbers #mi(`a_2, a_3, a_n, c_{n-1}`).

*The computation.* For each #mi(`n`) from 7 to 25 we fix #mi(`q_1`) and #mi(`q_4`). The Krawczyk test in ball arithmetic proves that the four equations have a solution near a given point. The same computation shows that at this solution all divisions are allowed, the constant terms are not zero, the #mi(`a_i`) are distinct and the #mi(`c_k`) are not zero. The script is `numerics/longer_chains.py`. For #mi(`n \ge 8`) no proper nonempty subset of #mi(`S`) has the average #mi(`(n+1)/2`), so #mi(`F`) is irreducible by Theorem 1. #h(1fr) $square$

The method of Section 5 gives other examples for odd #mi(`n`), with the label #mi(`\{1, (n+3)/2, n-1\}`) and with rational entries. For #mi(`n = 9`) one can take
#mitex(`\begin{aligned}
a &= \left(0,\ -\tfrac{2637}{2000},\ -\tfrac{97929}{339334},\ \tfrac{90}{263},\ -\tfrac{279}{119},\ -9,\ -5,\ -3,\ 1\right), \\
c &= \left(\tfrac{293}{2000},\ -\tfrac{1011933}{67866800},\ -\tfrac{4464943}{89244842},\ \tfrac{1758}{4471},\ -\tfrac{143}{119},\ -\tfrac{5}{6},\ -\tfrac{1}{2},\ 1\right).
\end{aligned}`)
Then #mi(`\chi_9`) has the factor #mi(`\lambda(\lambda-9)(\lambda-3) + w^2(2\lambda+3)`) with the label #mi(`\{1, 6, 8\}`). Here some #mi(`c_k`) are negative, so #mi(`B`) is not real. The script `numerics/rational_chains.py` checks this example, and similar ones for #mi(`n = 11`) and #mi(`n = 13`), in exact arithmetic. For #mi(`n \ge 9`) we have no certified example with all #mi(`c_k > 0`).

= Formal verification

The results, except Propositions 7 and 8, are verified in Lean 4 with Mathlib, both v4.35.0. The main statements are:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.4pt)
  #set par(justify: false)
```lean
structure IsLabeledFactor (a b : ℕ → ℂ) (n : ℕ) (F : ℂ[X][X]) (S : Finset ℕ) : Prop where
  distinct : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, a i = a j → i = j
  coupled : ∀ k ∈ Finset.Icc 1 (n - 1), b k ≠ 0
  monic : F.Monic
  dvd : F ∣ chi a b n
  subset : S ⊆ Finset.Icc 1 n
  label : F.map (evalRingHom 0) = ∏ i ∈ S, (X + C (a i))

def Conjecture73 (n : ℕ) : Prop :=
  ∀ (a b : ℕ → ℂ) (F : ℂ[X][X]) (S : Finset ℕ), IsLabeledFactor a b n F S →
    ∀ i ∈ Finset.Icc 1 n, (i ∈ S ↔ n + 1 - i ∈ S)

theorem centered (h : IsLabeledFactor a b n F S) : 2 * ∑ i ∈ S, i = S.card * (n + 1)
theorem conjecture73_of_le_six (hn : n ≤ 6) : Conjecture73 n
theorem not_conjecture73_seven : ¬ Conjecture73 7
theorem not_conjecture73_eight : ¬ Conjecture73 8
```
]

In `ℂ[X][X]` the outer variable is #mi(`\lambda`) and the inner one is #mi(`w`). The polynomial `chi a b n` is defined by the recurrence, and `chi_eq_det` shows that it is the determinant #mi(`\chi_n`). The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All 493 definitions, theorems and auxiliary lemmas of the project were also accepted by `nanoda`, a type checker that is independent of Lean.

#block(width: 100%)[#set par(justify: false)
#set text(size: 9.4pt)
#align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3.1pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespace `JacobiPencil`)],
  table.hline(stroke: 0.4pt),
  [Theorem 1], [`centered`],
  [Corollary 2], [`reversal_of_card_le_two`, `reversal_of_card_ge`, `conjecture73_of_le_six`],
  [Theorem 3], [`not_conjecture73_seven`, `F7_irreducible`, `G7_irreducible`],
  [Identities (1), (2), (4), Step 2], [`K_split`, `K_mul_K`, `natDegree_resultant_le`, `resultants_at_zero`],
  [Corollary 4], [`closedGroup_iff`, `closedGroup_centered`, `closedGroup_seven`],
  [Proposition 5], [`conserved_product`, `exists_eigenvector`, `eigenvector_unique`],
  [Theorem 6], [`exists_irreducible_eight`, `not_conjecture73_eight`],
  table.hline(stroke: 0.7pt)))]

The formal proof of (4) replaces the growth for #mi(`w \to \infty`) by an algebraic argument with #mi(`1/w`). Not formalized are the family in Section 5, the list of exchanges in Section 6, Proposition 7 and Section 8.


= Remarks

+ We do not know if every set with the average #mi(`(n+1)/2`) is a label when #mi(`n \ge 9`). For larger #mi(`n`) a count of parameters suggests that the answer is no, but this is not a proof.
+ We do not show that the conjecture fails for every #mi(`n \ge 26`). The four equations of Section 8 have the same form for every #mi(`n`), but we have no proof that they always have a suitable solution. Conjectures 7.6, 8.1 and 8.2 of @shapiro are not treated here.
+ M. Faust @faust proves another conjecture from the first version of @shapiro: for #mi(`n \ge 4`) the reducible locus has codimension at least two.
+ On 26 December 2026 we searched arXiv, Zenodo, GitHub and the web for an earlier answer and found none. We may have missed one.
+ The mathematics and the code were developed with AI assistance.

#set text(size: 9.2pt)
#bibliography("refs.yml", title: "References", style: "ieee")
