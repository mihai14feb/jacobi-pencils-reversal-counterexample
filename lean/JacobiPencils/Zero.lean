/-
The spectral polynomial of a finite Jacobi pencil, and the behaviour of the two resultants at `w = 0`.
-/
import JacobiPencils.Continuant
import JacobiPencils.Hensel
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Basic.Complex.Basic

namespace JacobiPencil

open Polynomial

/-- The diagonal entries `lam + a k` as polynomials in `lam` (outer variable) over the polynomials in `w`. -/
noncomputable def dg (a : ℕ → ℂ) (k : ℕ) : ℂ[X][X] := X + C (C (a k))
/-- The products `(w b k) ^ 2` of the two entries next to the diagonal. -/
noncomputable def od (b : ℕ → ℂ) (k : ℕ) : ℂ[X][X] := C ((X * C (b k)) ^ 2)

/-- The spectral polynomial `det (lam I + A + w B)` of the chain with the sites `1, …, n`. -/
noncomputable def chi (a b : ℕ → ℂ) (n : ℕ) : ℂ[X][X] := K (dg a) (od b) 1 n

theorem resultant_prod_X_sub_C {R : Type*} [CommRing R] [IsDomain R] (S : Finset ℕ) (μ : ℕ → R) (H : R[X]) (n : ℕ)
    (hn : H.natDegree ≤ n) :
    resultant (∏ i ∈ S, (X - C (μ i))) H S.card n = ∏ i ∈ S, H.eval (μ i) := by
  have e : ∏ i ∈ S, (X - C (μ i)) = ((S.val.map μ).map fun r => X - C r).prod := by
    rw [Multiset.map_map]; rfl
  have hd : (∏ i ∈ S, (X - C (μ i))).natDegree = S.card := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hm : (∏ i ∈ S, (X - C (μ i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hs : (∏ i ∈ S, (X - C (μ i))).Splits := Splits.prod fun i _ => Splits.X_sub_C _
  have h := resultant_eq_prod_eval _ H n hn hs
  rw [hd, hm.leadingCoeff, one_pow, one_mul] at h
  rw [h, e, roots_multiset_prod_X_sub_C, Multiset.map_map]
  rfl

/-- The inclusion of the polynomials in `w` into the power series. -/
noncomputable abbrev ps : ℂ[X] →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom

theorem ps_injective : Function.Injective ps := Polynomial.coe_injective ℂ

theorem eval_K_ps (a b : ℕ → ℂ) (μ : PowerSeries ℂ) (j m : ℕ) :
    ((K (dg a) (od b) j m).map ps).eval μ =
      K (fun k => μ + PowerSeries.C (a k)) (fun k => (PowerSeries.X * PowerSeries.C (b k)) ^ 2) j m := by
  have h := map_K (dg a) (od b) ((evalRingHom μ).comp (mapRingHom ps)) j m
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom] at h
  rw [h]
  refine K_congr (fun k => ?_) (fun k => ?_) _ _
  · simp [dg]
  · simp only [od, Polynomial.map_C, eval_C]; simp; ring

/-- The two resultants at `w = 0`. -/
theorem resultants_at_zero (a b : ℕ → ℂ) (m : ℕ) (F : ℂ[X][X]) (hF : F.Monic) (hdvd : F ∣ chi a b (m + 2))
    (ha : ∀ i ∈ Finset.Icc 1 (m + 2), ∀ j ∈ Finset.Icc 1 (m + 2), a i = a j → i = j)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (m + 2))
    (h0 : F.map (evalRingHom 0) = ∏ i ∈ S, (X + C (a i))) :
    F.natDegree = S.card ∧
    resultant F (K (dg a) (od b) 1 (m + 1)) * resultant F (K (dg a) (od b) 2 (m + 1)) =
      (∏ k ∈ Finset.range (m + 1), (X * C (b (1 + k))) ^ 2) ^ S.card ∧
    (X ^ 2) ^ (∑ i ∈ S, (i - 1)) ∣ resultant F (K (dg a) (od b) 2 (m + 1)) ∧
    (X ^ 2) ^ (∑ i ∈ S, (m + 2 - i)) ∣ resultant F (K (dg a) (od b) 1 (m + 1)) := by
  have hcc : (F.map ps).map PowerSeries.constantCoeff = ∏ i ∈ S, (X + C (a i)) := by
    rw [Polynomial.map_map, ← h0]
    congr 1
    ext <;> simp
  obtain ⟨μ, hμ, hprod⟩ := exists_roots (F.map ps) (hF.map _) S a (fun i hi j hj => ha i (hS hi) j (hS hj)) hcc
  have hdeg : F.natDegree = S.card := by
    rw [← hF.natDegree_map ps, hprod, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  have hres : ∀ H : ℂ[X][X], ps (resultant F H) = ∏ i ∈ S, (H.map ps).eval (μ i) := by
    intro H
    rw [← resultant_map_map, hprod, hdeg]
    exact resultant_prod_X_sub_C S μ _ _ natDegree_map_le
  have hroot : ∀ i ∈ S, K (fun k => μ i + PowerSeries.C (a k))
      (fun k => (PowerSeries.X * PowerSeries.C (b k)) ^ 2) 1 (m + 2) = 0 := by
    intro i hi
    rw [← eval_K_ps]
    obtain ⟨G, hG⟩ := hdvd
    rw [chi] at hG
    rw [hG, Polynomial.map_mul, eval_mul, hprod, eval_prod, Finset.prod_eq_zero hi (by simp), zero_mul]
  have hW : ∀ k, (PowerSeries.X : PowerSeries ℂ) ^ 2 ∣ (PowerSeries.X * PowerSeries.C (b k)) ^ 2 := fun k => by
    rw [mul_pow]; exact dvd_mul_right _ _
  have hunit : ∀ i ∈ S, ∀ j l, (∀ q < l, j + q ∈ Finset.Icc 1 (m + 2) ∧ j + q ≠ i) →
      IsUnit (K (fun k => μ i + PowerSeries.C (a k)) (fun k => (PowerSeries.X * PowerSeries.C (b k)) ^ 2) j l) := by
    intro i hi j l hl
    rw [PowerSeries.isUnit_iff_constantCoeff, map_K, K_of_y_zero _ _ (fun k => by simp), isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro q hq hz
    obtain ⟨h1, h2⟩ := hl q (Finset.mem_range.1 hq)
    rw [map_add, hμ i hi, PowerSeries.constantCoeff_C] at hz
    exact h2 (ha _ h1 _ (hS hi) (by linear_combination hz))
  have hback : ∀ (N : ℕ) (r : ℂ[X]), (PowerSeries.X ^ 2 : PowerSeries ℂ) ^ N ∣ ps r → (X ^ 2) ^ N ∣ r := by
    intro N r h
    rw [← pow_mul] at h ⊢
    rw [PowerSeries.X_pow_dvd_iff] at h
    rw [X_pow_dvd_iff]
    intro d hd
    have := h d hd
    simpa using this
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · apply ps_injective
    rw [map_mul, hres, hres, ← Finset.prod_mul_distrib, map_pow, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [eval_K_ps, eval_K_ps, K_mul_K, hroot i hi, zero_mul, add_zero, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp; ring
  · refine hback _ _ ?_
    rw [hres, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    have hi' := Finset.mem_Icc.1 (hS hi)
    rw [eval_K_ps]
    have := dvd_right hW (n := m + 2) (i := i) hi'.2 (hroot i hi) (fun k hk => hunit i hi 1 k fun q hq => by
      rw [Finset.mem_Icc]; omega) (i - 1) (by omega)
    rwa [show i - (i - 1) + 1 = 2 by omega, show m + 2 - (i - (i - 1)) = m + 1 by omega] at this
  · refine hback _ _ ?_
    rw [hres, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    have hi' := Finset.mem_Icc.1 (hS hi)
    rw [eval_K_ps]
    have := dvd_left hW (n := m + 2) (i := i) hi'.1 (hroot i hi) (fun k hk hk' => hunit i hi (k + 1) (m + 2 - k)
      fun q hq => by rw [Finset.mem_Icc]; omega) (m + 2 - i) (by omega)
    rwa [show i - 1 + (m + 2 - i) = m + 1 by omega] at this

end JacobiPencil
