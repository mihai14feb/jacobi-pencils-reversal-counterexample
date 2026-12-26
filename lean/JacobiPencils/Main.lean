/-
Conjecture 7.3 (reversal invariance) of B. Shapiro, "Reducibility of spectral curves of finite Jacobi pencils",
arXiv:2605.14817v2: the labels of the factors are always centered, the conjecture holds for chains of length at most 6,
and it fails for length 7 (and for length 8, see `Eight.lean`).
-/
import JacobiPencils.Infinity
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

namespace JacobiPencil

open Polynomial

/-- `F` is a factor of the spectral polynomial `chi a b n = det (lam I + A + w B)`, monic in `lam`, and its label is
the set `S` of sites: `F (lam, 0) = ∏ i ∈ S, (lam + a i)`. The chain is on the principal stratum: the diagonal entries
`a 1, …, a n` are distinct and the entries `b 1, …, b (n - 1)` next to the diagonal are not zero. -/
structure IsLabeledFactor (a b : ℕ → ℂ) (n : ℕ) (F : ℂ[X][X]) (S : Finset ℕ) : Prop where
  distinct : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, a i = a j → i = j
  coupled : ∀ k ∈ Finset.Icc 1 (n - 1), b k ≠ 0
  monic : F.Monic
  dvd : F ∣ chi a b n
  subset : S ⊆ Finset.Icc 1 n
  label : F.map (evalRingHom 0) = ∏ i ∈ S, (X + C (a i))

/-- Shapiro's Conjecture 7.3 for chains of length `n`. -/
def Conjecture73 (n : ℕ) : Prop :=
  ∀ (a b : ℕ → ℂ) (F : ℂ[X][X]) (S : Finset ℕ), IsLabeledFactor a b n F S →
    ∀ i ∈ Finset.Icc 1 n, (i ∈ S ↔ n + 1 - i ∈ S)

/-- **Theorem 1.** The label of a factor is centered: its average is the middle of the chain. -/
theorem centered {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} {S : Finset ℕ} (h : IsLabeledFactor a b n F S) :
    2 * ∑ i ∈ S, i = S.card * (n + 1) := by
  obtain ⟨ha, hb, hF, hdvd, hS, h0⟩ := h
  match n, ha, hb, hdvd, hS with
  | 0, _, _, _, hS =>
    have : S = ∅ := by simpa using hS
    simp [this]
  | 1, _, _, _, hS =>
    have : S = ∅ ∨ S = {1} := by simpa [Finset.subset_singleton_iff] using hS
    rcases this with rfl | rfl <;> simp
  | m + 2, ha, hb, hdvd, hS =>
    obtain ⟨hdeg, hmul, hr, hl⟩ := resultants_at_zero a b m F hF hdvd ha S hS h0
    have dr := natDegree_resultant_le a b (m + 2) F hF hdvd 2 (m + 1)
    have dl := natDegree_resultant_le a b (m + 2) F hF hdvd 1 (m + 1)
    set r := resultant F (K (dg a) (od b) 2 (m + 1))
    set l := resultant F (K (dg a) (od b) 1 (m + 1))
    have hne : l * r ≠ 0 := by
      rw [hmul]
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (mul_ne_zero X_ne_zero ?_))
      rw [Finset.mem_range] at hk
      exact C_ne_zero.2 (hb _ (by rw [Finset.mem_Icc]; omega))
    have er := natDegree_le_of_dvd hr (right_ne_zero_of_mul hne)
    have el := natDegree_le_of_dvd hl (left_ne_zero_of_mul hne)
    rw [← pow_mul, natDegree_X_pow] at er el
    rw [hdeg] at dr dl
    have h1 : ∑ i ∈ S, (i - 1) + S.card = ∑ i ∈ S, i := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by have := Finset.mem_Icc.1 (hS hi); omega
    have h2 : ∑ i ∈ S, (m + 2 - i) + ∑ i ∈ S, i = S.card * (m + 2) := by
      rw [← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by have := Finset.mem_Icc.1 (hS hi); omega
    have e1 : S.card * (m + 2) = S.card * (m + 1) + S.card := by ring
    have e2 : S.card * (m + 2 + 1) = S.card * (m + 1) + 2 * S.card := by ring
    omega

/-- For `n ≤ 6` every centered set of sites is symmetric. -/
theorem symmetric_of_centered_small : ∀ n ≤ 6, ∀ S ∈ (Finset.Icc 1 n).powerset, 2 * ∑ i ∈ S, i = S.card * (n + 1) →
    ∀ i ∈ Finset.Icc 1 n, (i ∈ S ↔ n + 1 - i ∈ S) := by
  decide

/-- **Corollary 2.** Conjecture 7.3 holds for all chains of length at most 6. -/
theorem conjecture73_of_le_six {n : ℕ} (hn : n ≤ 6) : Conjecture73 n := fun _ _ _ S h =>
  symmetric_of_centered_small n hn S (Finset.mem_powerset.2 h.subset) (centered h)

/-- Conjecture 7.3 holds for factors of degree at most two, for chains of every length. -/
theorem reversal_of_card_le_two {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} {S : Finset ℕ} (h : IsLabeledFactor a b n F S)
    (hc : S.card ≤ 2) : ∀ i ∈ Finset.Icc 1 n, (i ∈ S ↔ n + 1 - i ∈ S) := by
  have hcen := centered h
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.1 h0]; simp
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    simp at hcen ⊢; omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
    rw [Finset.sum_pair hxy, Finset.card_pair hxy] at hcen
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- The diagonal of the counterexample. -/
def za : ℕ → ℤ
  | 2 => -12 | 3 => 30 | 4 => 5 | 5 => -15 | 6 => 10 | 7 => -20 | _ => 0
/-- The squares of the entries next to the diagonal. -/
def zc : ℕ → ℕ
  | 1 => 12 | 2 => 66 | 3 => 15 | 4 => 40 | 5 => 5 | 6 => 30 | _ => 1

/-- `F = lam (lam - 15) (lam + 10) - 15 w² (3 lam + 10)`. -/
noncomputable def F7 : ℂ[X][X] :=
  X ^ 3 + (C (-(45 * X ^ 2 + 150) : ℂ[X]) * X + (C (-5 : ℂ[X]) * X ^ 2 + C (-(150 * X ^ 2) : ℂ[X])))
/-- `G = (lam - 12) (lam + 30) (lam + 5) (lam - 20) - w² (123 lam² - 850 lam - 22200) + 2220 w⁴`. -/
noncomputable def G7 : ℂ[X][X] :=
  X ^ 4 + 3 * X ^ 3 - 730 * X ^ 2 + 3600 * X + 36000 - C (X : ℂ[X]) ^ 2 * (123 * X ^ 2 - 850 * X - 22200) +
    2220 * C (X : ℂ[X]) ^ 4

theorem F7_monic : F7.Monic := by
  unfold F7
  refine monic_X_pow_add ?_
  compute_degree!

theorem chi_seven : chi (fun i => za i) (fun k => (√(zc k : ℝ) : ℝ)) 7 = F7 * G7 := by
  have hod : ∀ k, od (fun k => ((√(zc k : ℝ) : ℝ) : ℂ)) k = C (X : ℂ[X]) ^ 2 * (zc k : ℂ[X][X]) := by
    intro k
    have h : ((√(zc k : ℝ) : ℝ) : ℂ) ^ 2 = (zc k : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
    rw [od, mul_pow, ← C_pow, h, C_mul, C_pow]; simp
  rw [chi, K_congr (fun _ => rfl) hod]
  simp only [K, dg, za, zc, F7, G7]
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Nat.cast_ofNat, map_neg, map_ofNat, map_mul, map_add, map_pow,
    map_zero]
  ring

/-- **Theorem 3.** The factor `F7` of a real Jacobi pencil of length 7 has the label `{1, 5, 6}`. -/
theorem isLabeledFactor_seven :
    IsLabeledFactor (fun i => za i) (fun k => (√(zc k : ℝ) : ℝ)) 7 F7 {1, 5, 6} where
  distinct := by
    intro i hi j hj hij
    have hz : za i = za j := by exact_mod_cast hij
    have : ∀ i ∈ Finset.Icc 1 7, ∀ j ∈ Finset.Icc 1 7, za i = za j → i = j := by decide
    exact this i hi j hj hz
  coupled := by
    intro k hk
    have : ∀ k ∈ Finset.Icc 1 (7 - 1), 0 < zc k := by decide
    have h : (0 : ℝ) < √(zc k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (this k hk))
    exact Complex.ofReal_ne_zero.2 h.ne'
  monic := F7_monic
  dvd := ⟨G7, chi_seven⟩
  subset := by decide
  label := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [F7, za, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      coe_evalRingHom, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_neg, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add]
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_neg, map_ofNat, map_zero]
    ring

/-- Conjecture 7.3 is false for chains of length 7. -/
theorem not_conjecture73_seven : ¬ Conjecture73 7 := by
  intro h
  have := h _ _ _ _ isLabeledFactor_seven 1 (by decide)
  revert this; decide

end JacobiPencil
