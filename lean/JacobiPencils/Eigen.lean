/-
The conserved product, stated for the eigenvectors of `A + w B`.
-/
import JacobiPencils.Balance
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace JacobiPencil

open Polynomial Matrix

/-- `v` is an eigenvector of `A + w B` for the eigenvalue `-μ`. -/
def IsEigenvector (a b : ℕ → ℂ) (n : ℕ) (w μ : ℂ) (v : Fin n → ℂ) : Prop :=
  v ≠ 0 ∧ (matA a n + w • matB b n) *ᵥ v = (-μ) • v

theorem eval_K (a b : ℕ → ℂ) (w μ : ℂ) (j m : ℕ) : ((K (dg a) (od b) j m).map (evalRingHom w)).eval μ =
    K (fun k => μ + a k) (fun k => (w * b k) ^ 2) j m := by
  have h := map_K (dg a) (od b) ((evalRingHom μ).comp (mapRingHom (evalRingHom w))) j m
  simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom] at h
  rw [h]
  refine K_congr (fun k => ?_) (fun k => ?_) _ _
  · simp [dg]
  · simp [od]; ring

/-- Every root of a factor of `chi` belongs to an eigenvector. -/
theorem exists_eigenvector {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} (hF : F ∣ chi a b n) {w μ : ℂ}
    (hμ : (F.map (evalRingHom w)).IsRoot μ) : ∃ v, IsEigenvector a b n w μ v := by
  have h0 : ((chi a b n).map (evalRingHom w)).eval μ = 0 := by
    obtain ⟨G, hG⟩ := hF
    rw [hG, Polynomial.map_mul, eval_mul, hμ.eq_zero, zero_mul]
  have h1 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) + matA a n + w • matB b n).det = 0 := by
    rw [← h0, chi_eq_det]
    have := RingHom.map_det ((evalRingHom μ).comp (mapRingHom (evalRingHom w)))
      ((X : ℂ[X][X]) • (1 : Matrix (Fin n) (Fin n) ℂ[X][X]) + (matA a n).map (fun z => C (C z)) +
        (C X : ℂ[X][X]) • (matB b n).map (fun z => C (C z)))
    simp only [RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom] at this
    rw [this]
    congr 1
    ext r s
    simp [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite]
  obtain ⟨v, hv, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  refine ⟨v, hv, ?_⟩
  rw [add_assoc, add_mulVec, smul_mulVec, one_mulVec] at h2
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h2

section
variable {a b : ℕ → ℂ} {m : ℕ} {w μ : ℂ} {v : Fin (m + 1) → ℂ}

theorem eigen_row_zero (hv : (matA a (m + 1) + w • matB b (m + 1)) *ᵥ v = (-μ) • v) (h1 : 1 < m + 1) :
    w * b 1 * v ⟨1, h1⟩ = -(μ + a 1) * v 0 := by
  have h := congrFun hv 0
  rw [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, matA, mulVec_diagonal, mulVec, dotProduct,
    Finset.sum_eq_single_of_mem ⟨1, h1⟩ (Finset.mem_univ _)] at h
  · simp only [matB, of_apply, smul_eq_mul, Fin.val_zero, zero_add, ite_true] at h
    linear_combination h
  · intro s _ hs
    have : (1 : ℕ) ≠ s := fun e => hs (Fin.ext e.symm)
    simp [matB, this]

theorem eigen_row_succ (hv : (matA a (m + 1) + w • matB b (m + 1)) *ᵥ v = (-μ) • v) (k : ℕ) (hk : k + 2 < m + 1) :
    w * b (k + 2) * v ⟨k + 2, hk⟩ =
      -(μ + a (k + 2)) * v ⟨k + 1, by omega⟩ - w * b (k + 1) * v ⟨k, by omega⟩ := by
  have h := congrFun hv ⟨k + 1, by omega⟩
  rw [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, matA, mulVec_diagonal, mulVec, dotProduct,
    Finset.sum_eq_add_of_mem (⟨k + 2, hk⟩ : Fin (m + 1)) ⟨k, by omega⟩ (Finset.mem_univ _) (Finset.mem_univ _)
      (by simp [Fin.ext_iff])] at h
  · simp only [matB, of_apply, smul_eq_mul, ite_true] at h
    rw [ite_eq_right (by omega)] at h
    simp only [add_assoc, Nat.reduceAdd] at h ⊢
    linear_combination h
  · intro s _ hs
    have h1 : k + 1 + 1 ≠ s := fun e => hs.1 (Fin.ext e.symm)
    have h2 : (s : ℕ) + 1 ≠ k + 1 := fun e => hs.2 (Fin.ext (by simpa using e))
    simp only [matB, of_apply]
    rw [ite_eq_right h1, ite_eq_right h2, zero_mul]

/-- The components of an eigenvector are given by the determinants of the initial parts of the chain. -/
theorem eigen_component (hv : (matA a (m + 1) + w • matB b (m + 1)) *ᵥ v = (-μ) • v) :
    ∀ k (hk : k < m + 1), v ⟨k, hk⟩ * (w ^ k * ∏ j ∈ Finset.range k, b (1 + j)) =
      (-1) ^ k * K (fun k => μ + a k) (fun k => (w * b k) ^ 2) 1 k * v 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k with
    | 0 => simp
    | 1 =>
      have := eigen_row_zero hv hk
      simp only [pow_one, Finset.prod_range_one, add_zero, K_one]
      linear_combination this
    | k + 2 =>
      have h := eigen_row_succ hv k hk
      have h1 := ih (k + 1) (by omega) (by omega)
      have h0 := ih k (by omega) (by omega)
      rw [K_add_two, show 1 + k + 1 = k + 2 by omega, show 1 + k = k + 1 by omega]
      rw [Finset.prod_range_succ, show 1 + k = k + 1 by omega] at h1
      rw [Finset.prod_range_succ, Finset.prod_range_succ, show 1 + k = k + 1 by omega, show 1 + (k + 1) = k + 2 by omega]
      linear_combination (w ^ (k + 1) * ((∏ j ∈ Finset.range k, b (1 + j)) * b (k + 1))) * h - (μ + a (k + 2)) * h1 -
        (w * b (k + 1)) ^ 2 * h0

end

/-- **The conserved product.** Let `F` be a factor with the label `S` and let `w ≠ 0`. For every root `μ` of `F (·, w)`
take an eigenvector `v μ` of `A + w B`. The first components are not zero, and the product of
(last component) / (first component) over the roots of `F (·, w)`, with multiplicity, is a constant that does not
depend on `w`. -/
theorem conserved_product {a b : ℕ → ℂ} {m : ℕ} {F : ℂ[X][X]} {S : Finset ℕ} (h : IsLabelledFactor a b (m + 1) F S)
    {w : ℂ} (hw : w ≠ 0) (v : ℂ → Fin (m + 1) → ℂ)
    (hv : ∀ μ, (F.map (evalRingHom w)).IsRoot μ → IsEigenvector a b (m + 1) w μ (v μ)) :
    (∀ μ, (F.map (evalRingHom w)).IsRoot μ → v μ 0 ≠ 0) ∧
    ((F.map (evalRingHom w)).roots.map fun μ => v μ (Fin.last m) / v μ 0).prod = balance a b (m + 1) S := by
  obtain ⟨ρ, hres, hdeg, hρ⟩ := resultant_eq_monomial h
  obtain ⟨ha, hb, hF, hdvd, hS, h0⟩ := h
  have hbk : ∀ k ∈ Finset.Ico 1 (m + 1), b k ≠ 0 := fun k hk => hb k (by
    rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
  have hB : ∀ k ≤ m, w ^ k * ∏ j ∈ Finset.range k, b (1 + j) ≠ 0 := fun k hk =>
    mul_ne_zero (pow_ne_zero _ hw) (Finset.prod_ne_zero_iff.2 fun j hj => hbk _ (by
      rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega))
  have hv0 : ∀ μ, (F.map (evalRingHom w)).IsRoot μ → v μ 0 ≠ 0 := by
    intro μ hμ hz
    obtain ⟨hne, he⟩ := hv μ hμ
    refine hne (funext fun r => ?_)
    have := eigen_component he r r.2
    rw [hz, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (hB r (by omega))
  refine ⟨hv0, ?_⟩
  set B : ℂ := ∏ j ∈ Finset.range m, b (1 + j) with hBdef
  have hBm := hB m le_rfl
  have hsplit : (F.map (evalRingHom w)).Splits := IsAlgClosed.splits _
  have hmon : (F.map (evalRingHom w)).Monic := hF.map _
  have hd' : (F.map (evalRingHom w)).natDegree = S.card := by rw [hF.natDegree_map, hdeg]
  have hcard : (F.map (evalRingHom w)).roots.card = S.card := by rw [← hsplit.natDegree_eq_card_roots, hd']
  have h1 : ((F.map (evalRingHom w)).roots.map fun μ => v μ (Fin.last m) / v μ 0) =
      (F.map (evalRingHom w)).roots.map fun μ => (-1) ^ m / (w ^ m * B) *
        ((K (dg a) (od b) 1 m).map (evalRingHom w)).eval μ := by
    refine Multiset.map_congr rfl fun μ hμ => ?_
    have hr := isRoot_of_mem_roots hμ
    have := eigen_component (hv μ hr).2 m (by omega)
    rw [eval_K, div_eq_iff (hv0 μ hr), show Fin.last m = ⟨m, by omega⟩ from rfl, div_mul_eq_mul_div, div_mul_eq_mul_div,
      eq_div_iff hBm]
    exact this
  have h2 : ((F.map (evalRingHom w)).roots.map ((K (dg a) (od b) 1 m).map (evalRingHom w)).eval).prod =
      ρ * w ^ (S.card * m) := by
    have e := resultant_eq_prod_eval (F.map (evalRingHom w)) ((K (dg a) (od b) 1 m).map (evalRingHom w))
      (K (dg a) (od b) 1 m).natDegree natDegree_map_le hsplit
    rw [hmon.leadingCoeff, one_pow, one_mul, hF.natDegree_map, resultant_map_map, hres] at e
    rw [← e]; simp
  rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, h2]
  -- the constant
  have hT : ∀ i ∈ S, ∏ k ∈ Finset.Ioc i (m + 1), (a k - a i) ≠ 0 := by
    intro i hi
    have hi' := Finset.mem_Icc.1 (hS hi)
    refine Finset.prod_ne_zero_iff.2 fun k hk hz => ?_
    rw [Finset.mem_Ioc] at hk
    have := ha k (Finset.mem_Icc.2 ⟨by omega, hk.2⟩) i (hS hi) (sub_eq_zero.1 hz)
    omega
  have hρ' : ρ = ∏ i ∈ S, ((∏ k ∈ Finset.Ico i (m + 1), b k ^ 2) * ∏ k ∈ Finset.Ico 1 i, (a k - a i)) /
      ∏ k ∈ Finset.Ioc i (m + 1), (a k - a i) := by
    rw [Finset.prod_div_distrib, eq_div_iff (Finset.prod_ne_zero_iff.2 hT), hρ]
  have hc : ((-1 : ℂ) ^ m / (w ^ m * B)) ^ S.card * (ρ * w ^ (S.card * m)) = ρ * ((-1) ^ m / B) ^ S.card := by
    have hB' : B ≠ 0 := right_ne_zero_of_mul hBm
    rw [show S.card * m = m * S.card by ring, pow_mul, div_pow, mul_pow, div_pow]
    field_simp
  rw [hc, hρ', balance, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_Icc.1 (hS hi)
  have hsign : ∀ s : Finset ℕ, ∏ k ∈ s, (a k - a i) = (-1) ^ s.card * ∏ k ∈ s, (a i - a k) := by
    intro s
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by ring
  have hBsplit : B = (∏ k ∈ Finset.Ico 1 i, b k) * ∏ k ∈ Finset.Ico i (m + 1), b k := by
    rw [Finset.prod_Ico_consecutive _ hi'.1 hi'.2, hBdef, Finset.prod_Ico_eq_prod_range]; simp
  have hb1 : ∏ k ∈ Finset.Ico 1 i, b k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => hbk k (by
    rw [Finset.mem_Ico] at hk ⊢; omega)
  have hb2 : ∏ k ∈ Finset.Ico i (m + 1), b k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => hbk k (by
    rw [Finset.mem_Ico] at hk ⊢; omega)
  have hT' : ∏ k ∈ Finset.Ioc i (m + 1), (a i - a k) ≠ 0 := by
    have := hT i hi; rw [hsign] at this; exact right_ne_zero_of_mul this
  have hs : (-1 : ℂ) ^ m = (-1) ^ (i - 1) * (-1) ^ (m + 1 - i) := by rw [← pow_add]; congr 1; omega
  rw [hsign, hsign, Nat.card_Ico, Nat.card_Ioc, Finset.prod_pow, Finset.prod_inv_distrib, Finset.prod_inv_distrib,
    hBsplit, hs]
  have s1 : ((-1 : ℂ) ^ (i - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have s2 : (-1 : ℂ) ^ (m + 1 - i) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  linear_combination (∏ k ∈ Finset.Ico 1 i, (a i - a k)) * s1

/-- Eigenvectors for the same eigenvalue are proportional. So if two levels meet at some `w ≠ 0`, their eigenvectors
coincide up to a factor, and `A + w B` is not diagonalizable. -/
theorem eigenvector_unique {a b : ℕ → ℂ} {m : ℕ} (hb : ∀ k ∈ Finset.Icc 1 m, b k ≠ 0) {w μ : ℂ} (hw : w ≠ 0)
    {v v' : Fin (m + 1) → ℂ} (hv : IsEigenvector a b (m + 1) w μ v) (hv' : IsEigenvector a b (m + 1) w μ v') :
    ∃ c : ℂ, v' = c • v := by
  have hD : ∀ r : Fin (m + 1), w ^ (r : ℕ) * ∏ j ∈ Finset.range r, b (1 + j) ≠ 0 := fun r =>
    mul_ne_zero (pow_ne_zero _ hw) (Finset.prod_ne_zero_iff.2 fun j hj => hb _ (by
      rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega))
  have h0 : v 0 ≠ 0 := by
    intro hz
    refine hv.1 (funext fun r => ?_)
    have := eigen_component hv.2 r r.2
    rw [hz, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (hD r)
  refine ⟨v' 0 / v 0, funext fun r => ?_⟩
  have h1 := eigen_component hv.2 r r.2
  have h2 := eigen_component hv'.2 r r.2
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h0]
  apply mul_right_cancel₀ (hD r)
  linear_combination v 0 * h2 - v' 0 * h1

end JacobiPencil
