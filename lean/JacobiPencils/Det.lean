/-
The polynomial `chi a b n`, defined by the recurrence for continuants, is the determinant of `lam I + A + w B`.
-/
import JacobiPencils.Zero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace JacobiPencil

open Polynomial Matrix

/-- The symmetric tridiagonal matrix on the sites `j, …, j + m - 1`. -/
def T {A : Type*} [CommRing A] (x u : ℕ → A) (j m : ℕ) : Matrix (Fin m) (Fin m) A := Matrix.of fun r s =>
  if (r : ℕ) = s then x (j + r) else if (r : ℕ) + 1 = s then u (j + r) else if (s : ℕ) + 1 = r then u (j + s) else 0

theorem det_T {A : Type*} [CommRing A] (x u : ℕ → A) (m : ℕ) :
    ∀ j, (T x u j m).det = K x (fun k => u k ^ 2) j m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j
    match m with
    | 0 => simp
    | 1 => simp [T]
    | m + 2 =>
      have hK : K x (fun k => u k ^ 2) j (m + 2) =
          x j * K x (fun k => u k ^ 2) (j + 1) (m + 1) - u j ^ 2 * K x (fun k => u k ^ 2) (j + 2) m := by
        have h := K_split x (fun k => u k ^ 2) j 0 m
        rw [show 0 + 1 + (m + 1) = m + 2 by omega] at h
        simpa using h
      have h1 : (T x u j (m + 2)).submatrix Fin.succ (Fin.succAbove 0) = T x u (j + 1) (m + 1) := by
        ext r s
        simp only [T, submatrix_apply, of_apply, Fin.succAbove_zero, Fin.val_succ, add_left_inj]
        rw [show j + (↑r + 1) = j + 1 + ↑r by omega, show j + (↑s + 1) = j + 1 + ↑s by omega]
      have h2 : ((T x u j (m + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
          u j * (T x u (j + 2) m).det := by
        rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
        · have e : ((T x u j (m + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
              (Fin.succAbove 0) Fin.succ = T x u (j + 2) m := by
            ext r s
            have hs : (Fin.succAbove (Fin.succ (0 : Fin (m + 1))) (Fin.succ s)) = Fin.succ (Fin.succ s) := by
              rw [Fin.succ_succAbove_succ, Fin.succAbove_zero]
            simp only [T, submatrix_apply, of_apply, Fin.succAbove_zero, hs, Fin.val_succ, add_left_inj]
            rw [show j + (↑r + 1 + 1) = j + 2 + ↑r by omega, show j + (↑s + 1 + 1) = j + 2 + ↑s by omega]
          rw [e]
          simp [T]
        · intro r _
          simp [T]
      rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, h1, h2,
        ih (m + 1) (by omega), ih m (by omega), hK]
      · simp [T]; ring
      · intro s _
        have : T x u j (m + 2) 0 s.succ.succ = 0 := by simp [T]
        rw [this]; ring

/-- The diagonal matrix `A = diag (a 1, …, a n)`. -/
def matA (a : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun r => a (r + 1)
/-- The symmetric tridiagonal matrix `B` with zero diagonal and the entries `b 1, …, b (n - 1)` next to it. -/
def matB (b : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r s =>
  if (r : ℕ) + 1 = s then b (r + 1) else if (s : ℕ) + 1 = r then b (s + 1) else 0

/-- `chi a b n = det (lam I + A + w B)`. The outer variable `X` is `lam` and `C X` is `w`. -/
theorem chi_eq_det (a b : ℕ → ℂ) (n : ℕ) : chi a b n =
    ((X : ℂ[X][X]) • (1 : Matrix (Fin n) (Fin n) ℂ[X][X]) + (matA a n).map (fun z => C (C z)) +
      (C X : ℂ[X][X]) • (matB b n).map (fun z => C (C z))).det := by
  have h : ((X : ℂ[X][X]) • (1 : Matrix (Fin n) (Fin n) ℂ[X][X]) + (matA a n).map (fun z => C (C z)) +
      (C X : ℂ[X][X]) • (matB b n).map (fun z => C (C z))) = T (dg a) (fun k => C (X * C (b k))) 1 n := by
    ext1 r s
    simp only [T, matA, matB, dg, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, of_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.diagonal_apply, Fin.ext_iff, add_comm 1]
    by_cases h1 : (r : ℕ) = s
    · simp [h1]
    · by_cases h2 : (r : ℕ) + 1 = s
      · simp [h1, h2]; ring
      · by_cases h3 : (s : ℕ) + 1 = r
        · simp [h1, h2, h3]; ring
        · simp [h1, h2, h3]
  rw [h, det_T, chi]
  exact K_congr (fun _ => rfl) (fun k => by rw [od, C_pow]) _ _

end JacobiPencil
