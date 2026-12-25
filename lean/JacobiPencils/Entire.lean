/-
A holomorphic function off a finite set, of polynomial growth, is a polynomial.
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville

namespace JacobiPencil

open Polynomial Filter Topology Set Function

theorem exists_poly_of_growth : ∀ (N : ℕ) (g : ℂ → ℂ), Differentiable ℂ g →
    (∃ C : ℝ, ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ N) → ∃ p : ℂ[X], ∀ w, g w = p.eval w := by
  intro N
  induction N with
  | zero =>
    rintro g hg ⟨C, hC⟩
    obtain ⟨c, hc⟩ := hg.exists_const_forall_eq_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨w, rfl⟩; simpa using hC w⟩)
    exact ⟨Polynomial.C c, fun w => by simp [hc w]⟩
  | succ N ih =>
    rintro g hg ⟨C, hC⟩
    have hk : Differentiable ℂ (dslope g 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hg.differentiableOn)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hk.continuous.continuousOn
    obtain ⟨p, hp⟩ := ih (dslope g 0) hk ⟨2 * (|C| + ‖g 0‖) + |M|, fun w => by
      have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg w])
      rcases le_or_gt ‖w‖ 1 with hw | hw
      · have h2 := hM w (by simpa using hw)
        have h3 : 0 ≤ 2 * (|C| + ‖g 0‖) := by positivity
        calc ‖dslope g 0 w‖ ≤ |M| := h2.trans (le_abs_self M)
          _ ≤ (2 * (|C| + ‖g 0‖) + |M|) * 1 := by linarith
          _ ≤ _ := by gcongr
      · have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
        have hpos : 0 < ‖w‖ := by linarith
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, norm_div, div_le_iff₀ hpos]
        have h2 : ‖g w - g 0‖ ≤ |C| * (1 + ‖w‖) ^ (N + 1) + ‖g 0‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((hC w).trans ?_) le_rfl)
          gcongr; exact le_abs_self C
        refine h2.trans ?_
        rw [pow_succ]
        set q := (1 + ‖w‖) ^ N
        have e1 : |C| * (q * (1 + ‖w‖)) ≤ |C| * (q * (2 * ‖w‖)) := by gcongr; linarith
        have e2 : ‖g 0‖ ≤ ‖g 0‖ * (q * (2 * ‖w‖)) :=
          le_mul_of_one_le_right (norm_nonneg _) (by nlinarith)
        have e3 : 0 ≤ |M| * q * ‖w‖ := by positivity
        nlinarith⟩
    refine ⟨Polynomial.C (g 0) + X * p, fun w => ?_⟩
    have h := sub_smul_dslope g 0 w
    rw [sub_zero, smul_eq_mul, hp w] at h
    simp only [eval_add, eval_C, eval_mul, eval_X, h]
    ring

theorem exists_poly_of_growth_off_finite (N : ℕ) (Z : Finset ℂ) : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (↑Z)ᶜ →
    (∃ C : ℝ, ∀ w ∉ Z, ‖g w‖ ≤ C * (1 + ‖w‖) ^ N) → ∃ p : ℂ[X], ∀ w ∉ Z, g w = p.eval w := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    rintro g hg ⟨C, hC⟩
    obtain ⟨p, hp⟩ := exists_poly_of_growth N g (differentiableOn_univ.1 (by simpa using hg))
      ⟨C, fun w => hC w (by simp)⟩
    exact ⟨p, fun w _ => hp w⟩
  | insert z Z hz ih =>
    rintro g hg ⟨C, hC⟩
    have hopen : IsOpen ((↑Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
    have hs : (↑Z : Set ℂ)ᶜ ∩ Metric.ball z 1 ∈ 𝓝 z :=
      inter_mem (hopen.mem_nhds (by simpa using hz)) (Metric.ball_mem_nhds z one_pos)
    have hsub : ((↑Z : Set ℂ)ᶜ ∩ Metric.ball z 1) \ {z} ⊆ (↑(insert z Z) : Set ℂ)ᶜ := by
      rintro w ⟨⟨h1, _⟩, h2⟩ h3
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 h3) with h | h
      · exact h2 h
      · exact h1 h
    have hb : BddAbove (norm ∘ g '' (((↑Z : Set ℂ)ᶜ ∩ Metric.ball z 1) \ {z})) := by
      refine ⟨|C| * (1 + (‖z‖ + 1)) ^ N, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have h1 := hC w (fun h => hsub hw (Finset.mem_coe.2 h))
      have h2 : ‖w‖ ≤ ‖z‖ + 1 := by
        have h3 : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using hw.1.2
        linarith [norm_le_norm_add_norm_sub' w z]
      refine h1.trans ?_
      calc C * (1 + ‖w‖) ^ N ≤ |C| * (1 + ‖w‖) ^ N := by gcongr; exact le_abs_self C
        _ ≤ _ := by gcongr
    have hd := Complex.differentiableOn_update_limUnder_of_bddAbove hs (hg.mono hsub) hb
    set l := limUnder (𝓝[≠] z) g
    obtain ⟨p, hp⟩ := ih (update g z l) (fun w hw => by
        by_cases h : w = z
        · subst h; exact (hd.differentiableAt hs).differentiableWithinAt
        · have h1 : w ∉ (↑(insert z Z) : Set ℂ) := by
            intro h2
            rcases Finset.mem_insert.1 (Finset.mem_coe.1 h2) with h3 | h3
            · exact h h3
            · exact hw h3
          have h2 : DifferentiableAt ℂ g w :=
            hg.differentiableAt ((insert z Z).finite_toSet.isClosed.isOpen_compl.mem_nhds h1)
          refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
          filter_upwards [isOpen_ne.mem_nhds h] with v hv
          exact update_of_ne hv _ _)
      ⟨|C| + ‖l‖, fun w hw => by
        have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg w])
        by_cases h : w = z
        · subst h
          rw [update_self]
          calc ‖l‖ ≤ (|C| + ‖l‖) * 1 := by linarith [abs_nonneg C]
            _ ≤ _ := by gcongr
        · rw [update_of_ne h]
          refine (hC w (by simp [h, hw])).trans ?_
          gcongr
          linarith [le_abs_self C, norm_nonneg l]⟩
    refine ⟨p, fun w hw => ?_⟩
    rw [Finset.mem_insert, not_or] at hw
    rw [← hp w hw.2, update_of_ne hw.1]

end JacobiPencil
