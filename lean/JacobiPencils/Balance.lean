/-
A conserved quantity: for a closed group of levels of `A + w B`, the product of the ratios (last component) / (first
component) of the eigenvectors does not depend on the coupling `w`.
-/
import JacobiPencils.Main
import JacobiPencils.Det
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace JacobiPencil

open Polynomial Matrix

section Continuants
variable {A : Type*} [CommRing A] (x y : ℕ → A)

/-- The chain without its last site, times the part to the right of the site `p + 1`. -/
theorem K_tail (p m : ℕ) : K x y 1 (p + m + 1) * K x y (p + 2) (m + 1) =
    (∏ k ∈ Finset.range (m + 1), y (p + 1 + k)) * K x y 1 p + K x y 1 (p + m + 2) * K x y (p + 2) m := by
  induction m with
  | zero =>
    have h := K_add_two x y 1 p
    rw [show 1 + p + 1 = p + 2 by omega, show 1 + p = p + 1 by omega] at h
    simp only [add_zero, zero_add, K_one, K_zero, Finset.prod_range_one, mul_one]
    linear_combination -h
  | succ m ih =>
    have h := K_add_two x y 1 (p + m + 1)
    have h' := K_add_two x y (p + 2) m
    rw [show 1 + (p + m + 1) + 1 = p + m + 3 by omega, show 1 + (p + m + 1) = p + m + 2 by omega] at h
    rw [show p + 2 + m + 1 = p + m + 3 by omega, show p + 2 + m = p + m + 2 by omega] at h'
    rw [Finset.prod_range_succ, show p + (m + 1) + 1 = p + m + 2 by omega, show p + (m + 1) + 2 = p + m + 1 + 2 by omega,
      show m + 1 + 1 = m + 2 by omega, h, h', show p + 1 + (m + 1) = p + m + 2 by omega]
    linear_combination y (p + m + 2) * ih

/-- The same identity on the curve `K x y 1 (m + 1) = 0`, for a site `i` of the chain `1, …, m + 1`. -/
theorem K_tail_of_zero {m i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1) (h0 : K x y 1 (m + 1) = 0) :
    K x y 1 m * K x y (i + 1) (m + 1 - i) = (∏ k ∈ Finset.Ico i (m + 1), y k) * K x y 1 (i - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  rcases Nat.lt_or_ge p m with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, m = p + q + 1 := ⟨m - p - 1, by omega⟩
    have := K_tail x y p q
    rw [show p + q + 2 = p + q + 1 + 1 by omega, h0, zero_mul, add_zero] at this
    rw [show p + q + 1 + 1 - (p + 1) = q + 1 by omega, show p + 1 + 1 = p + 2 by omega, this, Finset.prod_Ico_eq_prod_range]
    simp [show p + q + 1 + 1 - (p + 1) = q + 1 by omega]
  · obtain rfl : p = m := by omega
    simp

end Continuants

/-- The value of the conserved product for the label `S`. -/
noncomputable def balance (a b : ℕ → ℂ) (n : ℕ) (S : Finset ℕ) : ℂ :=
  ∏ i ∈ S, (∏ k ∈ Finset.Ico i n, b k) * (∏ k ∈ Finset.Ico 1 i, (b k)⁻¹) * (∏ k ∈ Finset.Ico 1 i, (a i - a k)) *
    ∏ k ∈ Finset.Ioc i n, (a i - a k)⁻¹

/-- The resultant of `F` with the determinant of the chain without its last site is a monomial, with a known constant. -/
theorem resultant_eq_monomial {a b : ℕ → ℂ} {m : ℕ} {F : ℂ[X][X]} {S : Finset ℕ} (h : IsLabelledFactor a b (m + 1) F S) :
    ∃ ρ : ℂ, resultant F (K (dg a) (od b) 1 m) = C ρ * X ^ (S.card * m) ∧ F.natDegree = S.card ∧
      ρ * ∏ i ∈ S, ∏ k ∈ Finset.Ioc i (m + 1), (a k - a i) =
        ∏ i ∈ S, (∏ k ∈ Finset.Ico i (m + 1), b k ^ 2) * ∏ k ∈ Finset.Ico 1 i, (a k - a i) := by
  have hcen := centred h
  obtain ⟨ha, hb, hF, hdvd, hS, h0⟩ := h
  have hcc : (F.map ps).map PowerSeries.constantCoeff = ∏ i ∈ S, (X + C (a i)) := by
    rw [Polynomial.map_map, ← h0]
    congr 1
    ext <;> simp
  obtain ⟨μ, hμ, hprod⟩ := exists_roots (F.map ps) (hF.map _) S a (fun i hi j hj => ha i (hS hi) j (hS hj)) hcc
  have hdeg : F.natDegree = S.card := by
    rw [← hF.natDegree_map ps, hprod, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hres : ps (resultant F (K (dg a) (od b) 1 m)) = ∏ i ∈ S, ((K (dg a) (od b) 1 m).map ps).eval (μ i) := by
    rw [← resultant_map_map, hprod, hdeg]
    exact resultant_prod_X_sub_C S μ _ _ natDegree_map_le
  have hroot : ∀ i ∈ S, K (fun k => μ i + PowerSeries.C (a k))
      (fun k => (PowerSeries.X * PowerSeries.C (b k)) ^ 2) 1 (m + 1) = 0 := by
    intro i hi
    rw [← eval_K_ps]
    obtain ⟨G, hG⟩ := hdvd
    rw [chi] at hG
    rw [hG, Polynomial.map_mul, eval_mul, hprod, eval_prod, Finset.prod_eq_zero hi (by simp), zero_mul]
  -- constant terms
  have hconst : ∀ i ∈ S, ∀ j l, PowerSeries.constantCoeff (K (fun k => μ i + PowerSeries.C (a k))
      (fun k => (PowerSeries.X * PowerSeries.C (b k)) ^ 2) j l) = ∏ q ∈ Finset.range l, (a (j + q) - a i) := by
    intro i hi j l
    rw [map_K, K_of_y_zero _ _ (fun k => by simp)]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [map_add, hμ i hi, PowerSeries.constantCoeff_C]; ring
  set R : PowerSeries ℂ := ∏ i ∈ S, K (fun k => μ i + PowerSeries.C (a k))
      (fun k => (PowerSeries.X * PowerSeries.C (b k)) ^ 2) (i + 1) (m + 1 - i) with hR
  set Q : PowerSeries ℂ := ∏ i ∈ S, PowerSeries.C (∏ k ∈ Finset.Ico i (m + 1), b k ^ 2) *
      K (fun k => μ i + PowerSeries.C (a k)) (fun k => (PowerSeries.X * PowerSeries.C (b k)) ^ 2) 1 (i - 1) with hQ
  have hexp : ∑ i ∈ S, 2 * (m + 1 - i) = S.card * m := by
    have h2 : ∑ i ∈ S, (m + 1 - i) + ∑ i ∈ S, i = S.card * (m + 1) := by
      rw [← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by have := Finset.mem_Icc.1 (hS hi); omega
    rw [← Finset.mul_sum]
    have e1 : S.card * (m + 1) = S.card * m + S.card := by ring
    have e2 : S.card * (m + 1 + 1) = S.card * m + 2 * S.card := by ring
    omega
  have key : ps (resultant F (K (dg a) (od b) 1 m)) * R = PowerSeries.X ^ (S.card * m) * Q := by
    rw [hres, hR, hQ, ← Finset.prod_mul_distrib, ← hexp, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.1 (hS hi)
    rw [eval_K_ps, K_tail_of_zero _ _ hi'.1 hi'.2 (hroot i hi), ← mul_assoc]
    congr 1
    simp only [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← pow_mul, map_prod]
    simp
  have hRc : PowerSeries.constantCoeff R = ∏ i ∈ S, ∏ k ∈ Finset.Ioc i (m + 1), (a k - a i) := by
    rw [hR, map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hconst i hi, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.prod_Ico_eq_prod_range]
    rw [show m + 1 + 1 - (i + 1) = m + 1 - i by omega]
  have hQc : PowerSeries.constantCoeff Q =
      ∏ i ∈ S, (∏ k ∈ Finset.Ico i (m + 1), b k ^ 2) * ∏ k ∈ Finset.Ico 1 i, (a k - a i) := by
    rw [hQ, map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [map_mul, hconst i hi, PowerSeries.constantCoeff_C, Finset.prod_Ico_eq_prod_range _ 1 i]
  have hunit : IsUnit R := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hRc, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.prod_ne_zero_iff]
    intro k hk hz
    have hi' := Finset.mem_Icc.1 (hS hi)
    rw [Finset.mem_Ioc] at hk
    have := ha k (Finset.mem_Icc.2 ⟨by omega, hk.2⟩) i (hS hi) (sub_eq_zero.1 hz)
    omega
  have hXd : (X : ℂ[X]) ^ (S.card * m) ∣ resultant F (K (dg a) (od b) 1 m) := by
    have h1 : (PowerSeries.X : PowerSeries ℂ) ^ (S.card * m) ∣ ps (resultant F (K (dg a) (od b) 1 m)) := by
      rw [← hunit.dvd_mul_right, key]; exact dvd_mul_right _ _
    rw [PowerSeries.X_pow_dvd_iff] at h1
    rw [X_pow_dvd_iff]
    intro d hd
    simpa using h1 d hd
  obtain ⟨g, hg⟩ := hXd
  have hgdeg : g.natDegree = 0 := by
    have hle := natDegree_resultant_le a b (m + 1) F hF hdvd 1 m
    rw [hg, hdeg] at hle
    by_cases h : g = 0
    · simp [h]
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h, natDegree_X_pow] at hle; omega
  rw [natDegree_eq_zero] at hgdeg
  obtain ⟨ρ, rfl⟩ := hgdeg
  refine ⟨ρ, by rw [hg, mul_comm], hdeg, ?_⟩
  have h3 : PowerSeries.C ρ * R = Q := by
    have hX : (PowerSeries.X : PowerSeries ℂ) ^ (S.card * m) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    apply mul_left_cancel₀ hX
    rw [← key, hg, map_mul, map_pow]
    simp [mul_assoc]
  have h4 := congrArg PowerSeries.constantCoeff h3
  rwa [map_mul, PowerSeries.constantCoeff_C, hRc, hQc] at h4

end JacobiPencil
