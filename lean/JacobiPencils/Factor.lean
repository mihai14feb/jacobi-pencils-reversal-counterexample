/-
A set of roots that is locally constant along the sheets over the parameters without multiple roots belongs to a
polynomial factor.
-/
import JacobiPencils.Sheets

namespace JacobiPencil

open Polynomial Filter Topology Set Function

theorem differentiableOn_coeff_prod {s : Set ℂ} (ρ : ℂ → ℂ → ℂ) (J : Finset ℂ)
    (h : ∀ j ∈ J, DifferentiableOn ℂ (ρ j) s) :
    ∀ m, DifferentiableOn ℂ (fun w => (∏ j ∈ J, (X - C (ρ j w))).coeff m) s := by
  classical
  induction J using Finset.induction_on with
  | empty => intro m; simp only [Finset.prod_empty]; exact differentiableOn_const _
  | insert j J hj ih =>
    have ih' := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have hj' := h j (Finset.mem_insert_self _ _)
    intro m
    simp only [Finset.prod_insert hj, sub_mul, coeff_sub, coeff_C_mul]
    match m with
    | 0 =>
      simp only [mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub]
      exact (hj'.mul (ih' 0)).neg
    | m + 1 => simp only [coeff_X_mul]; exact (ih' m).sub (hj'.mul (ih' (m + 1)))

open Classical in
/-- The roots of `Q` at `w` that satisfy the condition `T`. -/
noncomputable def sel (Q : ℂ[X][X]) (T : ℂ → ℂ → Prop) (w : ℂ) : Finset ℂ := (fib Q w).roots.toFinset.filter (T w)

/-- `T` does not change along a continuous root over a ball of parameters without multiple roots. -/
def LocallyConstant (Q : ℂ[X][X]) (T : ℂ → ℂ → Prop) : Prop :=
  ∀ (w₀ : ℂ) (ε : ℝ) (ρ : ℂ → ℂ), ContinuousOn ρ (Metric.ball w₀ ε) →
    (∀ w ∈ Metric.ball w₀ ε, (fib Q w).Separable ∧ (fib Q w).eval (ρ w) = 0) →
    ∀ w ∈ Metric.ball w₀ ε, ∀ w' ∈ Metric.ball w₀ ε, T w (ρ w) → T w' (ρ w')

theorem sel_sheets {Q : ℂ[X][X]} (hQ : Q.Monic) {T : ℂ → ℂ → Prop} (hT : LocallyConstant Q T) {w₀ : ℂ}
    (hs : (fib Q w₀).Separable) (m : ℕ) :
    DifferentiableAt ℂ (fun w => (∏ l ∈ sel Q T w, (X - C l)).coeff m) w₀ := by
  classical
  obtain ⟨ε, hε, ρ, h1, h2⟩ := exists_sheets hQ hs
  set J := (fib Q w₀).roots.toFinset
  have hsep : ∀ w ∈ Metric.ball w₀ ε, (fib Q w).Separable := fun w hw => by
    rw [(h2 w hw).2]
    exact separable_prod_X_sub_C_iff'.2 fun j hj k hk h => (h2 w hw).1 hj hk h
  have hzero : ∀ w ∈ Metric.ball w₀ ε, ∀ j ∈ J, (fib Q w).eval (ρ j w) = 0 := fun w hw j hj => by
    rw [(h2 w hw).2, eval_prod]
    exact Finset.prod_eq_zero hj (by simp)
  have hw₀ : w₀ ∈ Metric.ball w₀ ε := Metric.mem_ball_self hε
  have hsel : ∀ w ∈ Metric.ball w₀ ε, sel Q T w = (J.filter (T w₀)).image fun j => ρ j w := fun w hw => by
    have hr : (fib Q w).roots.toFinset = J.image fun j => ρ j w := by
      ext l
      rw [Multiset.mem_toFinset, mem_roots (fib_monic hQ w).ne_zero, Finset.mem_image, IsRoot, (h2 w hw).2, eval_prod,
        Finset.prod_eq_zero_iff]
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩
    have hiff : ∀ j ∈ J, (T w (ρ j w) ↔ T w₀ j) := fun j hj => by
      have hc := (h1 j hj).2.continuousOn
      have hz : ∀ v ∈ Metric.ball w₀ ε, (fib Q v).Separable ∧ (fib Q v).eval (ρ j v) = 0 :=
        fun v hv => ⟨hsep v hv, hzero v hv j hj⟩
      have a := hT w₀ ε (ρ j) hc hz w hw w₀ hw₀
      have b := hT w₀ ε (ρ j) hc hz w₀ hw₀ w hw
      rw [(h1 j hj).1] at a b
      exact ⟨a, b⟩
    rw [sel, hr]
    ext l
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨j, ⟨hj, (hiff j hj).1 h⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, (hiff j hj).2 h⟩
  have hd := differentiableOn_coeff_prod ρ (J.filter (T w₀))
    (fun j hj => (h1 j (Finset.mem_filter.1 hj).1).2) m
  refine (hd.differentiableAt (Metric.ball_mem_nhds w₀ hε)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds w₀ hε] with w hw
  rw [hsel w hw, Finset.prod_image fun j hj k hk h => (h2 w hw).1
    (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hk).1 h]

theorem exists_factor {Q : ℂ[X][X]} (hQ : Q.Monic) (h0 : (fib Q 0).Separable) {T : ℂ → ℂ → Prop}
    (hT : LocallyConstant Q T) : ∃ F : ℂ[X][X], F.Monic ∧ F ∣ Q ∧
      ∀ w, (fib Q w).Separable → fib F w = ∏ l ∈ sel Q T w, (X - C l) := by
  classical
  have hfin := finite_not_separable hQ h0
  set Z : Finset ℂ := hfin.toFinset with hZ
  have hmem : ∀ w, w ∉ Z ↔ (fib Q w).Separable := fun w => by rw [hZ, Set.Finite.mem_toFinset]; simp
  have hinf : ∀ p : ℂ[X], (∀ w ∉ Z, p.eval w = 0) → p = 0 := fun p hp =>
    eq_zero_of_infinite_isRoot p ((Z.finite_toSet.infinite_compl).mono fun w hw => hp w (by simpa using hw))
  let P : ℂ → ℂ[X] := fun w => ∏ l ∈ sel Q T w, (X - C l)
  have hPm : ∀ w, (P w).Monic := fun w => monic_prod_of_monic _ _ fun l _ => monic_X_sub_C l
  have hPdvd : ∀ w ∉ Z, P w ∣ fib Q w := fun w hw => by
    conv_rhs => rw [fib_eq_prod (fib_monic hQ w) ((hmem w).1 hw)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hPdeg : ∀ w ∉ Z, (P w).natDegree ≤ Q.natDegree := fun w hw => by
    rw [← natDegree_fib hQ w]; exact natDegree_le_of_dvd (hPdvd w hw) (fib_monic hQ w).ne_zero
  obtain ⟨B, hB, N, hgr⟩ := root_growth hQ
  have hcoef : ∀ m, ∃ p : ℂ[X], ∀ w ∉ Z, (P w).coeff m = p.eval w := fun m => by
    refine exists_poly_of_growth_off_finite (N * Q.natDegree) Z (fun w => (P w).coeff m)
      (fun w hw => (sel_sheets hQ hT ((hmem w).1 (by simpa using hw)) m).differentiableWithinAt)
      ⟨B ^ Q.natDegree * Q.natDegree.choose (Q.natDegree / 2), fun w hw => ?_⟩
    have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg w])
    have h2 : (1 : ℝ) ≤ B * (1 + ‖w‖) ^ N := by nlinarith
    have h := coeff_bdd_of_roots_le (B := B * (1 + ‖w‖) ^ N) (d := Q.natDegree) (RingHom.id ℂ) (hPm w)
      (IsAlgClosed.splits _) (hPdeg w hw) (fun z hz => by
        rw [Polynomial.map_id, mem_roots (hPm w).ne_zero, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
        obtain ⟨l, hl, hzl⟩ := hz
        have hzl' : z = l := by simpa [sub_eq_zero] using hzl
        subst hzl'
        have := (Finset.mem_filter.1 hl).1
        rw [Multiset.mem_toFinset, mem_roots (fib_monic hQ w).ne_zero] at this
        exact hgr w z this) m
    rw [Polynomial.map_id, max_eq_left h2, mul_pow, ← pow_mul] at h
    refine h.trans (le_of_eq (by ring))
  choose p hp using hcoef
  let F : ℂ[X][X] := ∑ m ∈ Finset.range (Q.natDegree + 1), C (p m) * X ^ m
  have hF : ∀ w ∉ Z, fib F w = P w := fun w hw => by
    conv_rhs => rw [(P w).as_sum_range' _ (Nat.lt_succ_of_le (hPdeg w hw))]
    simp only [F, fib, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, coe_evalRingHom]
    exact Finset.sum_congr rfl fun m _ => by rw [hp m w hw, C_mul_X_pow_eq_monomial]
  have h0Z : (0 : ℂ) ∉ Z := (hmem 0).2 h0
  have hFne : F ≠ 0 := by
    intro h; have h1 := hF 0 h0Z; rw [h] at h1
    exact (hPm 0).ne_zero (h1.symm.trans (by simp [fib]))
  have hFm : F.Monic := by
    have h1 : F.leadingCoeff * (F.leadingCoeff - 1) = 0 := hinf _ fun w hw => by
      by_cases h : F.leadingCoeff.eval w = 0
      · simp [h]
      · have h2 : (fib F w).natDegree = F.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ h
        have h3 : (fib F w).coeff F.natDegree = 1 := by
          have := hPm w; rw [← hF w hw] at this
          rw [← h2]; exact this
        have h4 : F.leadingCoeff.eval w = 1 := by simpa [fib] using h3
        simp [h4]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (leadingCoeff_ne_zero.2 hFne))
  refine ⟨F, hFm, ?_, fun w hw => hF w ((hmem w).2 hw)⟩
  rw [← modByMonic_eq_zero_iff_dvd hFm]
  ext1 m
  rw [coeff_zero]
  refine hinf _ fun w hw => ?_
  have h1 : fib (Q %ₘ F) w = 0 := by
    rw [fib, map_modByMonic _ hFm]
    change fib Q w %ₘ fib F w = 0
    rw [hF w hw, modByMonic_eq_zero_iff_dvd (hPm w)]
    exact hPdvd w hw
  have h2 := congrArg (fun q => q.coeff m) h1
  simpa [fib] using h2

end JacobiPencil
