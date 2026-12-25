/-
The behaviour of the resultants for `w → ∞`: with `s = 1 / w` everything becomes integral over the polynomials in `s`,
and this bounds the degree of the resultants in `w`.
-/
import JacobiPencils.Zero
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace JacobiPencil

open Polynomial

/-- An algebraic closure of the field of rational functions in `s`. -/
abbrev Om := AlgebraicClosure (FractionRing ℂ[X])

theorem iota_injective : Function.Injective (algebraMap ℂ[X] Om) := by
  rw [IsScalarTower.algebraMap_eq ℂ[X] (FractionRing ℂ[X]) Om]
  exact (algebraMap (FractionRing ℂ[X]) Om).injective.comp (IsFractionRing.injective _ _)

theorem dvd_of_integral {u v : ℂ[X]} (hv : v ≠ 0) {z : Om} (hz : IsIntegral ℂ[X] z)
    (h : algebraMap ℂ[X] Om v * z = algebraMap ℂ[X] Om u) : v ∣ u := by
  have hv1 : algebraMap ℂ[X] (FractionRing ℂ[X]) v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hv
  have hv2 : algebraMap ℂ[X] Om v ≠ 0 := (map_ne_zero_iff _ iota_injective).2 hv
  set z' : FractionRing ℂ[X] := algebraMap _ _ u / algebraMap _ _ v with hz'
  have e : algebraMap (FractionRing ℂ[X]) Om z' = z := by
    rw [hz', map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, div_eq_iff hv2, ← h,
      mul_comm]
  rw [← e, isIntegral_algebraMap_iff] at hz
  obtain ⟨ρ, hρ⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  refine ⟨ρ, IsFractionRing.injective ℂ[X] (FractionRing ℂ[X]) ?_⟩
  rw [map_mul, hρ, hz', mul_div_cancel₀ _ hv1]

theorem K_monic {R : Type*} [CommRing R] [Nontrivial R] (u v : ℕ → R) (j m : ℕ) :
    (K (fun k => X + C (u k)) (fun k => C (v k)) j m).Monic ∧
      (K (fun k => X + C (u k)) (fun k => C (v k)) j m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => exact ⟨monic_X_add_C _, natDegree_X_add_C _⟩
    | m + 2 =>
      obtain ⟨h1, d1⟩ := ih (m + 1) (by omega)
      obtain ⟨h0, d0⟩ := ih m (by omega)
      rw [K_add_two]
      set P := K (fun k => X + C (u k)) (fun k => C (v k)) j (m + 1)
      set Q := K (fun k => X + C (u k)) (fun k => C (v k)) j m
      have hm : ((X + C (u (j + m + 1))) * P).Monic := (monic_X_add_C _).mul h1
      have hd : ((X + C (u (j + m + 1))) * P).natDegree = m + 2 := by
        rw [(monic_X_add_C _).natDegree_mul h1, natDegree_X_add_C, d1]; omega
      have hlt' : (C (v (j + m)) * Q).natDegree < ((X + C (u (j + m + 1))) * P).natDegree := by
        rw [hd]
        exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
      exact ⟨hm.sub_of_left (degree_lt_degree hlt'), by rw [natDegree_sub_eq_left_of_natDegree_lt hlt', hd]⟩

theorem K_isIntegral {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {x y : ℕ → T}
    (hx : ∀ k, IsIntegral R (x k)) (hy : ∀ k, IsIntegral R (y k)) (j m : ℕ) : IsIntegral R (K x y j m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact isIntegral_one
    | 1 => exact hx _
    | m + 2 => exact ((hx _).mul (ih (m + 1) (by omega))).sub ((hy _).mul (ih m (by omega)))

theorem eval_K_hom {B : Type*} [CommRing B] (φ : ℂ[X] →+* B) (a b : ℕ → ℂ) (μ : B) (j m : ℕ) :
    ((K (dg a) (od b) j m).map φ).eval μ =
      K (fun k => μ + φ (C (a k))) (fun k => (φ X * φ (C (b k))) ^ 2) j m := by
  have h := map_K (dg a) (od b) ((evalRingHom μ).comp (mapRingHom φ)) j m
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom] at h
  rw [h]
  refine K_congr (fun k => ?_) (fun k => ?_) _ _
  · simp [dg]
  · rw [od, Polynomial.map_C, eval_C, map_pow, map_mul]

/-- The roots of a factor of `chi`, multiplied by `s = 1 / w`, are integral over the polynomials in `s`. -/
theorem isIntegral_root (a b : ℕ → ℂ) (n : ℕ) (s : Om) (hs : s = algebraMap ℂ[X] Om X) (hs0 : s ≠ 0)
    (ψ : ℂ[X] →+* Om) (hψX : ψ X = s⁻¹) (hψC : ∀ r, ψ (C r) = algebraMap ℂ[X] Om (C r)) (μ : Om)
    (hμ : ((chi a b n).map ψ).eval μ = 0) : IsIntegral ℂ[X] (s * μ) := by
  refine ⟨K (fun k => X + C (X * C (a k))) (fun k => C (C (b k) ^ 2)) 1 n, (K_monic _ _ _ _).1, ?_⟩
  have h := map_K (fun k => X + C (X * C (a k))) (fun k => (C (C (b k) ^ 2) : ℂ[X][X]))
    (eval₂RingHom (algebraMap ℂ[X] Om) (s * μ)) 1 n
  rw [coe_eval₂RingHom] at h
  rw [h]
  rw [chi, eval_K_hom] at hμ
  have h2 := K_scale (fun k => μ + ψ (C (a k))) (fun k => (ψ X * ψ (C (b k))) ^ 2) s 1 n
  rw [hμ, mul_zero] at h2
  rw [← h2]
  refine K_congr (fun k => ?_) (fun k => ?_) _ _
  · rw [hψC, eval₂_add, eval₂_X, eval₂_C, map_mul, ← hs]; ring
  · rw [hψC, hψX, eval₂_C, map_pow]; field_simp

/-- The degree bound: a resultant with a block of size `m` has degree at most `m` times the degree of the factor. -/
theorem natDegree_resultant_le (a b : ℕ → ℂ) (n : ℕ) (F : ℂ[X][X]) (hF : F.Monic) (hdvd : F ∣ chi a b n) (j m : ℕ) :
    (resultant F (K (dg a) (od b) j m)).natDegree ≤ F.natDegree * m := by
  set r := resultant F (K (dg a) (od b) j m) with hr
  by_contra hlt
  rw [not_le] at hlt
  have hs0 : algebraMap ℂ[X] Om X ≠ 0 := (map_ne_zero_iff _ iota_injective).2 X_ne_zero
  obtain ⟨s, hs⟩ : ∃ s, s = algebraMap ℂ[X] Om X := ⟨_, rfl⟩
  rw [← hs] at hs0
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = eval₂RingHom ((algebraMap ℂ[X] Om).comp C) s⁻¹ := ⟨_, rfl⟩
  have hψX : ψ X = s⁻¹ := by rw [hψ]; simp
  have hψC : ∀ q, ψ (C q) = algebraMap ℂ[X] Om (C q) := by intro q; rw [hψ]; simp
  have hsp : (F.map ψ).Splits := IsAlgClosed.splits _
  have hdF : (F.map ψ).natDegree = F.natDegree := hF.natDegree_map ψ
  have hprod : ψ r = ((F.map ψ).roots.map (((K (dg a) (od b) j m).map ψ).eval)).prod := by
    rw [hr, ← resultant_map_map, ← hdF, resultant_eq_prod_eval _ _ _ natDegree_map_le hsp, (hF.map ψ).leadingCoeff,
      one_pow, one_mul]
  have hz : IsIntegral ℂ[X] (s ^ (F.natDegree * m) * ψ r) := by
    have e : s ^ (F.natDegree * m) * ψ r =
        ((F.map ψ).roots.map fun μ => s ^ m * ((K (dg a) (od b) j m).map ψ).eval μ).prod := by
      rw [Multiset.prod_map_mul, hprod, Multiset.map_const', Multiset.prod_replicate, ← hsp.natDegree_eq_card_roots,
        hdF, ← pow_mul, mul_comm m]
    rw [e]
    refine IsIntegral.multiset_prod fun y hy => ?_
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hy
    have hroot : ((chi a b n).map ψ).eval μ = 0 := by
      obtain ⟨G, hG⟩ := hdvd
      rw [hG, Polynomial.map_mul, eval_mul, (mem_roots'.1 hμ).2, zero_mul]
    have hint := isIntegral_root a b n s hs hs0 ψ hψX hψC μ hroot
    rw [eval_K_hom, ← K_scale]
    refine K_isIntegral (fun k => ?_) (fun k => ?_) _ _
    · rw [mul_add, hψC, hs, ← map_mul]
      rw [hs] at hint
      exact hint.add isIntegral_algebraMap
    · have : s ^ 2 * (ψ X * ψ (C (b k))) ^ 2 = algebraMap ℂ[X] Om (C (b k) ^ 2) := by
        rw [hψX, hψC, map_pow]; field_simp
      rw [this]; exact isIntegral_algebraMap
  have hrev : algebraMap ℂ[X] Om (X ^ (r.natDegree - F.natDegree * m)) * (s ^ (F.natDegree * m) * ψ r) =
      algebraMap ℂ[X] Om r.reverse := by
    let _ : Invertible (s⁻¹) := invertibleOfNonzero (inv_ne_zero hs0)
    have h := eval₂_reverse_mul_pow ((algebraMap ℂ[X] Om).comp C) s⁻¹ r
    have hinv : ⅟(s⁻¹) = s := by rw [invOf_eq_inv, inv_inv]
    rw [hinv] at h
    have hι : eval₂ ((algebraMap ℂ[X] Om).comp C) s r.reverse = algebraMap ℂ[X] Om r.reverse := by
      have : eval₂RingHom ((algebraMap ℂ[X] Om).comp C) s = algebraMap ℂ[X] Om := by
        refine Polynomial.ringHom_ext (fun q => by simp) (by simp [hs])
      exact congrArg (fun f : ℂ[X] →+* Om => f r.reverse) this
    have hψr : ψ r = eval₂ ((algebraMap ℂ[X] Om).comp C) s⁻¹ r := by rw [hψ]; rfl
    rw [hψr, ← h, hι, map_pow, ← hs, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le, inv_pow]
    field_simp
  have hd := dvd_of_integral (pow_ne_zero _ X_ne_zero) hz hrev
  have hX : (X : ℂ[X]) ∣ r.reverse := (dvd_pow_self _ (by omega)).trans hd
  rw [X_dvd_iff, coeff_zero_reverse, leadingCoeff_eq_zero] at hX
  rw [hX] at hlt
  simp at hlt

end JacobiPencil
