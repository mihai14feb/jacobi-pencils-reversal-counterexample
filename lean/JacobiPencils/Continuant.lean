/-
Continuants (determinants of tridiagonal matrices) and the facts about them that are used in the proof that
the labels of the factors of a Jacobi pencil are centered.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace JacobiPencil

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The continuant of the sites `j, …, j + m - 1`: the determinant of the tridiagonal matrix with diagonal entries
`x k`, where `y k` is the product of the two entries next to the diagonal between the sites `k` and `k + 1`. -/
def K (x y : ℕ → A) (j : ℕ) : ℕ → A
  | 0 => 1
  | 1 => x j
  | m + 2 => x (j + m + 1) * K x y j (m + 1) - y (j + m) * K x y j m

variable (x y : ℕ → A)

@[simp] theorem K_zero (j : ℕ) : K x y j 0 = 1 := rfl
@[simp] theorem K_one (j : ℕ) : K x y j 1 = x j := rfl
theorem K_add_two (j m : ℕ) : K x y j (m + 2) = x (j + m + 1) * K x y j (m + 1) - y (j + m) * K x y j m := rfl

theorem K_congr {x x' y y' : ℕ → A} (hx : ∀ k, x k = x' k) (hy : ∀ k, y k = y' k) (j m : ℕ) :
    K x y j m = K x' y' j m := by
  rw [funext hx, funext hy]

/-- Identity (1): cutting the chain at the edge between the sites `j + p` and `j + p + 1`. -/
theorem K_split (j p q : ℕ) : K x y j (p + 1 + (q + 1)) =
    K x y j (p + 1) * K x y (j + p + 1) (q + 1) - y (j + p) * K x y j p * K x y (j + p + 2) q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    match q with
    | 0 =>
      have h := K_add_two x y j p
      simp only [zero_add, K_one, K_zero]
      linear_combination h
    | 1 =>
      have h := K_add_two x y j (p + 1)
      have h' := K_add_two x y j p
      have e : K x y (j + p + 1) (1 + 1) = x (j + p + 2) * x (j + p + 1) - y (j + p + 1) := by
        have := K_add_two x y (j + p + 1) 0; simpa using this
      have e2 : x (j + (p + 1) + 1) = x (j + p + 2) := by congr 1
      have e3 : y (j + (p + 1)) = y (j + p + 1) := by congr 1
      rw [e, K_one]
      rw [e2, e3] at h
      have h0 : K x y j (p + 1 + (1 + 1)) = K x y j (p + 1 + 2) := rfl
      rw [h0]
      linear_combination h + x (j + p + 2) * h'
    | q + 2 =>
      have h1 := ih q (by omega)
      have h2 := ih (q + 1) (by omega)
      have h := K_add_two x y j (p + 1 + (q + 1))
      have a1 := K_add_two x y (j + p + 1) (q + 1)
      have a2 := K_add_two x y (j + p + 2) q
      have e1 : x (j + (p + 1 + (q + 1)) + 1) = x (j + p + q + 3) := by congr 1; omega
      have e2 : y (j + (p + 1 + (q + 1))) = y (j + p + q + 2) := by congr 1; omega
      have e3 : x (j + p + 1 + (q + 1) + 1) = x (j + p + q + 3) := by congr 1; omega
      have e4 : y (j + p + 1 + (q + 1)) = y (j + p + q + 2) := by congr 1; omega
      have e5 : x (j + p + 2 + q + 1) = x (j + p + q + 3) := by congr 1; omega
      have e6 : y (j + p + 2 + q) = y (j + p + q + 2) := by congr 1; omega
      rw [e1, e2] at h; rw [e3, e4] at a1; rw [e5, e6] at a2
      have g0 : K x y j (p + 1 + (q + 2 + 1)) = K x y j (p + 1 + (q + 1) + 2) := rfl
      have g1 : K x y (j + p + 1) (q + 2 + 1) = K x y (j + p + 1) (q + 1 + 2) := rfl
      have g2 : K x y j (p + 1 + (q + 1) + 1) = K x y j (p + 1 + (q + 1 + 1)) := rfl
      rw [g0, g1, h, a1, a2, g2, h1, h2]
      ring

/-- Identity (2), Desnanot–Jacobi for continuants. -/
theorem K_mul_K (j m : ℕ) : K x y j (m + 1) * K x y (j + 1) (m + 1) =
    ∏ k ∈ Finset.range (m + 1), y (j + k) + K x y j (m + 2) * K x y (j + 1) m := by
  induction m with
  | zero => simp [K_add_two]; ring
  | succ m ih =>
    have h := K_add_two x y j (m + 1)
    have h' := K_add_two x y (j + 1) m
    have e1 : x (j + 1 + m + 1) = x (j + (m + 1) + 1) := by congr 1; omega
    have e2 : y (j + 1 + m) = y (j + (m + 1)) := by congr 1; omega
    rw [e1, e2] at h'
    have g : K x y (j + 1) (m + 1 + 1) = K x y (j + 1) (m + 2) := rfl
    have g' : K x y j (m + 1 + 1) = K x y j (m + 2) := rfl
    rw [Finset.prod_range_succ, h, g, h', g']
    linear_combination y (j + (m + 1)) * ih

theorem map_K (f : A →+* B) (j m : ℕ) : f (K x y j m) = K (fun k => f (x k)) (fun k => f (y k)) j m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 => rw [K_add_two, K_add_two, map_sub, map_mul, map_mul, ih m (by omega), ih (m + 1) (by omega)]

/-- Continuants are homogeneous: `x` has weight one and `y` has weight two. -/
theorem K_scale (s : A) (j m : ℕ) : K (fun k => s * x k) (fun k => s ^ 2 * y k) j m = s ^ m * K x y j m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 => rw [K_add_two, K_add_two, ih m (by omega), ih (m + 1) (by omega)]; ring

theorem K_of_y_zero (hy : ∀ k, y k = 0) (j m : ℕ) : K x y j m = ∏ k ∈ Finset.range m, x (j + k) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 => rw [K_add_two, hy, ih (m + 1) (by omega), Finset.prod_range_succ _ (m + 1)]; simp [add_assoc, mul_comm]

variable {x y}

/-- Going from the site `i` to the left end collects one factor `W` at each step. -/
theorem dvd_right {W : A} (hy : ∀ k, W ∣ y k) {n i : ℕ} (hin : i ≤ n) (h0 : K x y 1 n = 0)
    (hu : ∀ k, k < i → IsUnit (K x y 1 k)) (e : ℕ) (he : e + 1 ≤ i) :
    W ^ e ∣ K x y (i - e + 1) (n - (i - e)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨p, hp⟩ : ∃ p, i - (e + 1) = p + 1 := ⟨i - (e + 1) - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, n - (p + 1) = q + 1 := ⟨n - (p + 1) - 1, by omega⟩
    have hs := K_split x y 1 p q
    rw [show p + 1 + (q + 1) = n by omega, h0] at hs
    have ih' := ih (by omega)
    rw [show i - e + 1 = 1 + p + 2 by omega, show n - (i - e) = q by omega] at ih'
    rw [hp, hq, show p + 1 + 1 = 1 + p + 1 by omega]
    have hu' := hu (p + 1) (by omega)
    rw [← hu'.dvd_mul_left]
    have : K x y 1 (p + 1) * K x y (1 + p + 1) (q + 1) = y (1 + p) * K x y 1 p * K x y (1 + p + 2) q := by
      linear_combination -hs
    rw [this, pow_succ, mul_comm (W ^ e) W]
    exact mul_dvd_mul (Dvd.dvd.mul_right (hy _) _) ih'

/-- Going from the site `i` to the right end collects one factor `W` at each step. -/
theorem dvd_left {W : A} (hy : ∀ k, W ∣ y k) {n i : ℕ} (hi : 1 ≤ i) (h0 : K x y 1 n = 0)
    (hu : ∀ k, i ≤ k → k ≤ n → IsUnit (K x y (k + 1) (n - k))) (e : ℕ) (he : i + e ≤ n) :
    W ^ e ∣ K x y 1 (i - 1 + e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨q, hq⟩ : ∃ q, n - (i + e) = q + 1 := ⟨n - (i + e) - 1, by omega⟩
    have hs := K_split x y 1 (i - 1 + e) q
    rw [show i - 1 + e + 1 + (q + 1) = n by omega, h0] at hs
    have hu' := hu (i + e) (by omega) (by omega)
    rw [hq, show i + e + 1 = 1 + (i - 1 + e) + 1 by omega] at hu'
    rw [show i - 1 + (e + 1) = i - 1 + e + 1 by omega, ← hu'.dvd_mul_right]
    have : K x y 1 (i - 1 + e + 1) * K x y (1 + (i - 1 + e) + 1) (q + 1) =
        y (1 + (i - 1 + e)) * K x y 1 (i - 1 + e) * K x y (1 + (i - 1 + e) + 2) q := by
      linear_combination -hs
    rw [this, pow_succ, mul_comm (W ^ e) W]
    exact Dvd.dvd.mul_right (mul_dvd_mul (hy _) (ih (by omega))) _

end JacobiPencil
