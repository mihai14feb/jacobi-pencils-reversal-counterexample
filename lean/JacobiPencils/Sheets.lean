/-
Local holomorphic sheets for the roots of a monic polynomial that depends polynomially on a parameter `w`.
-/
import JacobiPencils.Entire
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Convex

namespace JacobiPencil

open Polynomial Filter Topology Set Function

/-- The polynomial `Q` (in `lam`, with coefficients in `ℂ[w]`) at a value of `w`. -/
noncomputable def fib (Q : ℂ[X][X]) (w : ℂ) : ℂ[X] := Q.map (evalRingHom w)

theorem fib_monic {Q : ℂ[X][X]} (hQ : Q.Monic) (w : ℂ) : (fib Q w).Monic := hQ.map _

theorem natDegree_fib {Q : ℂ[X][X]} (hQ : Q.Monic) (w : ℂ) : (fib Q w).natDegree = Q.natDegree := hQ.natDegree_map _

theorem contDiff_eval_poly (c : ℂ[X]) : ContDiff ℂ 1 fun w : ℂ => c.eval w := by
  simp only [eval_eq_sum_range]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

theorem contDiff_fib (Q : ℂ[X][X]) : ContDiff ℂ 1 fun p : ℂ × ℂ => (fib Q p.1).eval p.2 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simpa [fib] using hP.add hQ
  | monomial n c =>
    have h : ContDiff ℂ 1 fun p : ℂ × ℂ => c.eval p.1 * p.2 ^ n :=
      ((contDiff_eval_poly c).comp contDiff_fst).mul (contDiff_snd.pow n)
    simpa [fib] using h

/-- A simple root extends to a holomorphic root near the parameter. -/
theorem exists_root_function (Q : ℂ[X][X]) {w₀ r : ℂ} (h : (fib Q w₀).eval r = 0)
    (h' : (derivative (fib Q w₀)).eval r ≠ 0) :
    ∃ ρ : ℂ → ℂ, ρ w₀ = r ∧ ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ ρ w ∧ (fib Q w).eval (ρ w) = 0 := by
  have hf : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (fib Q p.1).eval p.2) (w₀, r) := (contDiff_fib Q).contDiffAt
  have hinv : (fderiv ℂ (fun p : ℂ × ℂ => (fib Q p.1).eval p.2) (w₀, r) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h'), ?_⟩
    ext
    have h0 : HasDerivAt (fun t : ℂ => (w₀, t)) ((0 : ℂ), (1 : ℂ)) r :=
      (hasDerivAt_const r w₀).prodMk (hasDerivAt_id r)
    have h1 := HasFDerivAt.comp_hasDerivAt r (hf.differentiableAt one_ne_zero).hasFDerivAt h0
    have h2 := h1.unique ((fib Q w₀).hasDerivAt r)
    simpa using h2.symm
  refine ⟨hf.implicitFunction one_ne_zero hinv, hf.implicitFunction_apply_self one_ne_zero hinv, ?_⟩
  have hc := hf.contDiffAt_implicitFunction one_ne_zero hinv
  filter_upwards [hc.eventually (by simp), hf.eventually_apply_implicitFunction one_ne_zero hinv] with w h1 h2
  exact ⟨h1.differentiableAt one_ne_zero, h2.trans h⟩

theorem fib_eq_prod {p : ℂ[X]} (hp : p.Monic) (hs : p.Separable) : p = ∏ l ∈ p.roots.toFinset, (X - C l) := by
  have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  conv_lhs => rw [← h1]
  rw [Finset.prod, Multiset.toFinset_val, (nodup_roots hs).dedup]

/-- Near a parameter with simple roots, all roots are given by holomorphic functions with different values. -/
theorem exists_sheets {Q : ℂ[X][X]} (hQ : Q.Monic) {w₀ : ℂ} (hs : (fib Q w₀).Separable) :
    ∃ ε > 0, ∃ ρ : ℂ → ℂ → ℂ, (∀ j ∈ (fib Q w₀).roots.toFinset, ρ j w₀ = j ∧
        DifferentiableOn ℂ (ρ j) (Metric.ball w₀ ε)) ∧
      ∀ w ∈ Metric.ball w₀ ε, Set.InjOn (fun j => ρ j w) ↑(fib Q w₀).roots.toFinset ∧
        fib Q w = ∏ j ∈ (fib Q w₀).roots.toFinset, (X - C (ρ j w)) := by
  classical
  set J := (fib Q w₀).roots.toFinset with hJ
  have hroot : ∀ j ∈ J, (fib Q w₀).eval j = 0 := fun j hj => by
    have := Multiset.mem_toFinset.1 hj
    exact (mem_roots'.1 this).2
  have hsimple : ∀ j ∈ J, (derivative (fib Q w₀)).eval j ≠ 0 := fun j hj => by
    have := hs.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := j) (by simpa [eval₂_id] using hroot j hj)
    simpa [eval₂_id] using this
  have hex : ∀ j : ℂ, ∃ ρ : ℂ → ℂ, j ∈ J →
      ρ w₀ = j ∧ ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ ρ w ∧ (fib Q w).eval (ρ w) = 0 := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨ρ, h⟩ := exists_root_function Q (hroot j hj) (hsimple j hj)
      exact ⟨ρ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose ρ hρ using hex
  have h1 : ∀ᶠ w in 𝓝 w₀, ∀ j ∈ J, DifferentiableAt ℂ (ρ j) w ∧ (fib Q w).eval (ρ j w) = 0 :=
    (Finset.eventually_all J).2 fun j hj => (hρ j hj).2
  have h2 : ∀ᶠ w in 𝓝 w₀, ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ρ j w ≠ ρ k w := by
    refine (Finset.eventually_all J).2 fun j hj => (Finset.eventually_all J).2 fun k hk => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ h => absurd hjk h
    · have cj := (hρ j hj).2.self_of_nhds.1.continuousAt
      have ck := (hρ k hk).2.self_of_nhds.1.continuousAt
      have : ρ j w₀ ≠ ρ k w₀ := by rwa [(hρ j hj).1, (hρ k hk).1]
      filter_upwards [(cj.sub ck).eventually_ne (sub_ne_zero.2 this)] with w hw _ using sub_ne_zero.1 hw
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨ε, hε, ρ, fun j hj => ⟨(hρ j hj).1, fun w hw => ((hball w hw).1 j hj).1.differentiableWithinAt⟩,
    fun w hw => ?_⟩
  obtain ⟨g1, g2⟩ := hball w hw
  have hinj : Set.InjOn (fun j => ρ j w) ↑J := fun j hj k hk h => by
    by_contra hne; exact g2 j hj k hk hne h
  refine ⟨hinj, ?_⟩
  have hcard : J.card = Q.natDegree := by
    rw [← natDegree_fib hQ w₀, hJ, (IsAlgClosed.splits (fib Q w₀)).natDegree_eq_card_roots,
      Multiset.toFinset_card_of_nodup (nodup_roots hs)]
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic J (fun j => X - C (ρ j w)) fun j _ => monic_X_sub_C _)
    (fib_monic hQ w) ?_ ?_
  · refine Finset.prod_dvd_of_coprime (fun j hj k hk hne => ?_) fun j hj => dvd_iff_isRoot.2 (g1 j hj).2
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (g2 j hj k hk hne)).isUnit
  · rw [natDegree_fib hQ, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp [hcard]

/-- The set of parameters with a multiple root is finite if there is one parameter without multiple roots. -/
theorem finite_not_separable {Q : ℂ[X][X]} (hQ : Q.Monic) {w₀ : ℂ} (hs : (fib Q w₀).Separable) :
    {w | ¬ (fib Q w).Separable}.Finite := by
  have key : ∀ w, (fib Q w).Separable ↔ (resultant Q (derivative Q)).eval w ≠ 0 := fun w => by
    have h1 : resultant (fib Q w) (derivative (fib Q w)) = (resultant Q (derivative Q)).eval w := by
      have h := resultant_map_map Q (derivative Q) Q.natDegree (derivative Q).natDegree (evalRingHom w)
      rw [← derivative_map] at h
      have h2 : (derivative (fib Q w)).natDegree = (derivative Q).natDegree := by
        rw [natDegree_derivative, natDegree_derivative, natDegree_fib hQ]
      rw [h2, natDegree_fib hQ]
      exact h
    rw [Separable, ← isUnit_resultant_iff_isCoprime (fib_monic hQ w), h1, isUnit_iff_ne_zero]
  have hne : resultant Q (derivative Q) ≠ 0 := by
    intro h; have := (key w₀).1 hs; rw [h] at this; simp at this
  refine ((resultant Q (derivative Q)).roots.toFinset.finite_toSet).subset fun w hw => ?_
  have h : ¬ (resultant Q (derivative Q)).eval w ≠ 0 := fun h => hw ((key w).2 h)
  rw [not_not] at h
  exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hne).2 h))

theorem eval_growth (p : ℂ[X]) : ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ w, ‖p.eval w‖ ≤ C * (1 + ‖w‖) ^ N := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ + 1, by
    have : 0 ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith, p.natDegree, fun w => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i * w ^ i‖ ≤
      (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * (1 + ‖w‖) ^ p.natDegree := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow]
    gcongr
    calc ‖w‖ ^ i ≤ (1 + ‖w‖) ^ i := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ h1 (by simpa [Nat.lt_succ_iff] using hi)
  refine h2.trans ?_
  gcongr
  linarith

/-- The roots grow at most polynomially in the parameter. -/
theorem root_growth {Q : ℂ[X][X]} (hQ : Q.Monic) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ w l, (fib Q w).eval l = 0 → ‖l‖ ≤ C * (1 + ‖w‖) ^ N := by
  choose C hC N hN using fun i => eval_growth (Q.coeff i)
  set s := Finset.range Q.natDegree
  have hC0 : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ => by linarith [hC i]
  refine ⟨∑ i ∈ s, C i + 1, by linarith, ∑ i ∈ s, N i, fun w l hl => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h := IsRoot.norm_lt_cauchyBound (fib_monic hQ w).ne_zero hl
  have h' : ‖l‖ ≤ (cauchyBound (fib Q w) : ℝ) := by exact_mod_cast h.le
  refine h'.trans ?_
  have h2 : (cauchyBound (fib Q w) : ℝ) ≤ ∑ i ∈ s, ‖(fib Q w).coeff i‖ + 1 := by
    rw [cauchyBound, (fib_monic hQ w).leadingCoeff, natDegree_fib hQ]
    have h3 : s.sup (fun i => ‖(fib Q w).coeff i‖₊) ≤ ∑ i ∈ s, ‖(fib Q w).coeff i‖₊ :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖(fib Q w).coeff i‖₊) (fun _ _ => zero_le) hi
    have h4 : ((s.sup (fun i => ‖(fib Q w).coeff i‖₊) : NNReal) : ℝ) ≤ ∑ i ∈ s, ‖(fib Q w).coeff i‖ := by
      have h5 := NNReal.coe_le_coe.2 h3
      rw [NNReal.coe_sum] at h5
      simpa only [coe_nnnorm] using h5
    simpa using h4
  refine h2.trans ?_
  have h5 : ∑ i ∈ s, ‖(fib Q w).coeff i‖ ≤ (∑ i ∈ s, C i) * (1 + ‖w‖) ^ ∑ i ∈ s, N i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h6 : (fib Q w).coeff i = (Q.coeff i).eval w := by simp [fib]
    rw [h6]
    refine (hN i w).trans ?_
    have := hC i
    gcongr
    exact Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hi
  have h7 : (1 : ℝ) ≤ (1 + ‖w‖) ^ ∑ i ∈ s, N i := one_le_pow₀ h1
  linarith

end JacobiPencil
