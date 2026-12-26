/-
A chain of length 8 with a factor whose label is `{1, 4, 6, 7}`. This label is centered, but it is not symmetric, so
Conjecture 7.3 fails for `n = 8`. The entries of the chain are integral polynomials in a root `t` of
`t^8 - 3 t^7 + 4 t^6 - t^5 - 2 t^4 + 2 t^3 + t^2 - t + 1`. The chain is antisymmetric, `a (9 - i) = - a i` and
`c (8 - k) = c k`, and the second factor is `F (- lam, w)`.
-/
import JacobiPencils.Factors

namespace JacobiPencil

open Polynomial

section identity

variable {R : Type*} [CommRing R]

/-- The polynomial whose root generates the entries of the chain. -/
def m8 (t : R) : R := t^8 - 3*t^7 + 4*t^6 - t^5 - 2*t^4 + 2*t^3 + t^2 - t + 1
def be8 (t : R) : R := t^7 - 2*t^6 + t^5 + 3*t^4 - 3*t^3 + 2*t + 1
def ga8 (t : R) : R := t^7 - 2*t^6 + t^5 + 3*t^4 - 3*t^3 + 3*t
def c81 (t : R) : R := -3*t^7 + 4*t^6 - 5*t^4 - 5*t^3 + 7*t^2 - 2*t - 3
def c82 (t : R) : R := 8*t^3 - 8*t^2 + 8
def c83 (t : R) : R := -3*t^7 + 4*t^6 - 5*t^4 + 3*t^3 - t^2 - 2*t - 3
/-- The factor `F`, in the variables `l = lam` and `y = w²`. -/
def F8 (t l y : R) : R := (l + 1) * (l + ga8 t) * (l - be8 t) * (l - t) +
  y * ((6*t^7 - 8*t^6 + 10*t^4 - 6*t^3 + 2*t^2 + 4*t - 18) * l ^ 2 +
    (24*t^7 - 64*t^6 + 72*t^5 + 16*t^4 - 80*t^3 + 48*t^2 + 64*t - 48) * l +
    (10*t^7 - 24*t^6 + 16*t^5 + 30*t^4 - 34*t^3 - 2*t^2 + 36*t - 6)) +
  (9*t^7 - 44*t^6 + 48*t^5 + 7*t^4 - 17*t^3 - 21*t^2 + 6*t + 1) * y ^ 2
def L82 (t l y : R) : R := (l + t) * (l + 1) - c81 t * y
def L83 (t l y : R) : R :=
      (1)*l^3 + (t^7 - 2*t^6 + t^5 + 3*t^4 - 3*t^3 + 3*t + 2)*l^2 + (3*t^7 - 4*t^6 + 5*t^4 - 3*t^3 + t^2 + 2*t -
      5)*l^1*y^1 + (2*t^7 - 5*t^6 + 5*t^5 + 2*t^4 - 5*t^3 + t^2 + 5*t)*l^1 + (3*t^7 - 4*t^6 + 5*t^4 - 3*t^3 + t^2 +
      2*t + 3)*y^1 + (t^7 - 3*t^6 + 4*t^5 - t^4 - 2*t^3 + t^2 + 2*t - 1)
def L84 (t l y : R) : R :=
      (1)*l^4 + (2*t^7 - 4*t^6 + 2*t^5 + 6*t^4 - 6*t^3 + 6*t + 2)*l^3 + (6*t^7 - 8*t^6 + 10*t^4 - 6*t^3 + 2*t^2 +
      4*t - 2)*l^2*y^1 + (7*t^7 - 18*t^6 + 18*t^5 + 7*t^4 - 18*t^3 + 4*t^2 + 17*t - 3)*l^2 + (8*t^7 - 16*t^6 +
      8*t^5)*l^1*y^1 + (6*t^7 - 18*t^6 + 22*t^5 - t^4 - 17*t^3 + 9*t^2 + 12*t - 7)*l^1 + (9*t^7 - 44*t^6 + 48*t^5 +
      7*t^4 - 17*t^3 - 21*t^2 + 6*t + 1)*y^2 + (10*t^7 - 24*t^6 + 16*t^5 + 14*t^4 - 18*t^3 - 2*t^2 + 20*t - 6)*y^1
      + (t^7 - 4*t^6 + 6*t^5 - 2*t^4 - 5*t^3 + 5*t^2 + t - 3)

theorem L83_eq {t : R} (h : m8 t = 0) (l y : R) :
    (l + be8 t) * L82 t l y - c82 t * y * (l + 1) = L83 t l y := by
  simp only [m8] at h
  simp only [L82, L83, be8, c81, c82]
  linear_combination ((1)*l^1 + (3*t^6 - t^5 - 4*t^4 + 5*t^3 + 10*t^2 - 2*t - 8)*y^1 + (1)) * h

theorem L84_eq {t : R} (h : m8 t = 0) (l y : R) :
    (l + ga8 t) * L83 t l y - c83 t * y * L82 t l y = L84 t l y := by
  simp only [m8] at h
  simp only [L82, L83, L84, ga8, c81, c83]
  linear_combination (
      (t^6 - t^5 - t^4 + 4*t^3 - 3*t + 3)*l^2 + (3*t^6 - t^5 - 4*t^4 + 5*t^3 + 2*t^2 - 2*t + 6)*l^1*y^1 + (2*t^6 -
      3*t^5 + 7*t^3 - 3*t^2 - 4*t + 6)*l^1 + (9*t^6 + 3*t^5 - 11*t^4 - 6*t^3 + 13*t^2 + 14*t + 8)*y^2 + (3*t^6 -
      t^5 - 4*t^4 + 5*t^3 + 2*t^2 - 2*t + 6)*y^1 + (t^6 - 2*t^5 + t^4 + 3*t^3 - 3*t^2 - t + 3)) * h

theorem F8_mul {t : R} (h : m8 t = 0) (l y : R) :
    L84 t l y * L84 t (-l) y + 32 * y * (L83 t l y * L83 t (-l) y) = F8 t l y * F8 t (-l) y := by
  simp only [m8] at h
  simp only [L83, L84, F8, be8, ga8]
  linear_combination (
      (-2*t^6 + 2*t^5 + 2*t^4 - 8*t^3 + 6*t - 8)*l^6 + (12*t^13 - 28*t^12 + 4*t^11 + 84*t^10 - 96*t^9 - 40*t^8 +
      168*t^7 - 8*t^6 - 128*t^5 + 56*t^4 + 124*t^3 - 24*t^2 - 20*t + 104)*l^4*y^1 + (-t^20 + 5*t^19 - 9*t^18 -
      4*t^17 + 41*t^16 - 54*t^15 - 29*t^14 + 144*t^13 - 98*t^12 - 131*t^11 + 221*t^10 - 2*t^9 - 213*t^8 + 83*t^7 +
      144*t^6 - 136*t^5 - 23*t^4 + 57*t^3 + 3*t^2 - 38*t + 30)*l^4 + (-288*t^6 - 96*t^5 + 352*t^4 + 192*t^3 +
      352*t^2 + 64*t - 768)*l^2*y^3 + (18*t^13 - 106*t^12 + 166*t^11 + 78*t^10 - 496*t^9 + 308*t^8 + 444*t^7 -
      68*t^6 - 1864*t^5 + 2028*t^4 + 1498*t^3 - 2660*t^2 + 10*t + 2492)*l^2*y^2 + (36*t^14 - 176*t^13 + 328*t^12 -
      40*t^11 - 804*t^10 + 1192*t^9 + 48*t^8 - 1644*t^7 + 1272*t^6 + 784*t^5 - 1408*t^4 + 312*t^3 + 576*t^2 - 140*t
      - 92)*l^2*y^1 + (t^22 - 5*t^21 + 10*t^20 - t^19 - 32*t^18 + 58*t^17 - 12*t^16 - 90*t^15 + 127*t^14 - 13*t^13
      - 123*t^12 + 133*t^11 - 10*t^10 - 79*t^9 + 94*t^8 - 10*t^7 - 69*t^6 + 110*t^5 - 28*t^4 - 33*t^3 + 32*t^2 +
      29*t - 31)*l^2 + (288*t^6 + 96*t^5 - 352*t^4 - 480*t^3 + 480*t^2 + 640*t + 288)*y^3 + (-18*t^14 + 106*t^13 -
      166*t^12 - 78*t^11 + 496*t^10 - 308*t^9 - 444*t^8 + 514*t^7 + 488*t^6 - 720*t^5 - 108*t^4 + 222*t^3 + 44*t^2
      + 216*t - 198)*y^2 + (-20*t^14 + 68*t^13 - 60*t^12 - 156*t^11 + 352*t^10 - 72*t^9 - 568*t^8 + 484*t^7 +
      368*t^6 - 816*t^5 + 120*t^4 + 364*t^3 - 168*t^2 - 192*t + 68)*y^1 + (-t^22 + 5*t^21 - 9*t^20 - 4*t^19 +
      41*t^18 - 54*t^17 - 29*t^16 + 144*t^15 - 98*t^14 - 131*t^13 + 221*t^12 - 2*t^11 - 211*t^10 + 81*t^9 + 119*t^8
      - 73*t^7 - 73*t^6 + 24*t^5 + 49*t^4 - 16*t^3 - 35*t^2 + 3*t + 9)) * h

/-- The continuant of an antisymmetric chain of length 8. -/
theorem K_antisymmetric (x z : ℕ → R) (l y a1 a2 a3 a4 c1 c2 c3 c4 : R) (x1 : x 1 = l + a1) (x2 : x 2 = l + a2)
    (x3 : x 3 = l + a3) (x4 : x 4 = l + a4) (x5 : x 5 = l - a4) (x6 : x 6 = l - a3) (x7 : x 7 = l - a2)
    (x8 : x 8 = l - a1) (z1 : z 1 = c1 * y) (z2 : z 2 = c2 * y) (z3 : z 3 = c3 * y) (z4 : z 4 = c4 * y)
    (z5 : z 5 = c3 * y) (z6 : z 6 = c2 * y) (z7 : z 7 = c1 * y) (P2 P3 P4 : R → R)
    (h2 : ∀ l, P2 l = (l + a2) * (l + a1) - c1 * y) (h3 : ∀ l, P3 l = (l + a3) * P2 l - c2 * y * (l + a1))
    (h4 : ∀ l, P4 l = (l + a4) * P3 l - c3 * y * P2 l) :
    K x z 1 8 = P4 l * P4 (-l) + c4 * y * (P3 l * P3 (-l)) := by
  have hs := K_split x z 1 3 3
  norm_num at hs
  have e1 : K x z 1 4 = P4 l := by
    simp only [K, h4, h3, h2]; norm_num [x1, x2, x3, x4, z1, z2, z3]
  have e2 : K x z 1 3 = P3 l := by
    simp only [K, h3, h2]; norm_num [x1, x2, x3, z1, z2]
  have e3 : K x z 5 4 = P4 (-l) := by
    simp only [K, h4, h3, h2]; norm_num [x5, x6, x7, x8, z5, z6, z7]; ring
  have e4 : K x z 6 3 = - P3 (-l) := by
    simp only [K, h3, h2]; norm_num [x6, x7, x8, z6, z7]; ring
  rw [hs, e1, e2, e3, e4, z4]; ring

end identity

/-- The diagonal of the chain. -/
noncomputable def a8 (t : ℂ) : ℕ → ℂ
  | 1 => 1 | 2 => t | 3 => be8 t | 4 => ga8 t | 5 => - ga8 t | 6 => - be8 t | 7 => - t | 8 => - 1 | _ => 0
/-- The squares of the entries next to the diagonal. -/
noncomputable def c8 (t : ℂ) : ℕ → ℂ
  | 1 => c81 t | 2 => c82 t | 3 => c83 t | 4 => 32 | 5 => c83 t | 6 => c82 t | 7 => c81 t | _ => 1

theorem ne8_n1 {t : ℂ} (h : m8 t = 0) : 1 - t ≠ 0 := by
  intro h0
  simp only [m8] at h
  have : (2 : ℂ) = 0 := by
    linear_combination (
      t^7 - 2*t^6 + 2*t^5 + t^4 - t^3 + t^2 + 2*t + 1) * h0 + (
      1) * h
  norm_num at this

theorem ne8_n2 {t : ℂ} (h : m8 t = 0) : 1 - be8 t ≠ 0 := by
  intro h0
  simp only [m8, be8] at h h0
  have : (8 : ℂ) = 0 := by
    linear_combination (
      -3*t^7 + 4*t^6 - 5*t^4 - 5*t^3 + 7*t^2 - 2*t - 3) * h0 + (
      -3*t^6 + t^5 + 4*t^4 - 5*t^3 - 10*t^2 + 2*t + 8) * h
  norm_num at this

theorem ne8_n3 {t : ℂ} (h : m8 t = 0) : 1 - ga8 t ≠ 0 := by
  intro h0
  simp only [m8, ga8] at h h0
  have : (26 : ℂ) = 0 := by
    linear_combination (
      t^7 - 8*t^6 + 18*t^5 - 13*t^4 - 15*t^3 + 25*t^2 + 6*t - 5) * h0 + (
      t^6 - 7*t^5 + 10*t^4 + 5*t^3 - 28*t^2 + 10*t + 31) * h
  norm_num at this

theorem ne8_n4 {t : ℂ} (h : m8 t = 0) : 1 + t ≠ 0 := by
  intro h0
  simp only [m8] at h
  have : (8 : ℂ) = 0 := by
    linear_combination (
      -t^7 + 4*t^6 - 8*t^5 + 9*t^4 - 7*t^3 + 5*t^2 - 6*t + 7) * h0 + (
      1) * h
  norm_num at this

theorem ne8_n5 {t : ℂ} (h : m8 t = 0) : 1 + be8 t ≠ 0 := by
  intro h0
  simp only [m8, be8] at h h0
  have : (58 : ℂ) = 0 := by
    linear_combination (
      -19*t^7 + 36*t^6 - 24*t^5 - 35*t^4 + 39*t^3 - t^2 - 14*t + 31) * h0 + (
      19*t^6 - 17*t^5 - 12*t^4 + 59*t^3 - 4*t^2 - 38*t - 4) * h
  norm_num at this

theorem ne8_n6 {t : ℂ} (h : m8 t = 0) : 1 + ga8 t ≠ 0 := by
  intro h0
  simp only [m8, ga8] at h h0
  have : (16 : ℂ) = 0 := by
    linear_combination (
      -3*t^7 + 4*t^6 - 13*t^4 + 11*t^3 - 9*t^2 - 2*t + 5) * h0 + (
      3*t^6 - t^5 - 4*t^4 + 13*t^3 + 2*t^2 - 2*t + 11) * h
  norm_num at this

theorem ne8_n7 {t : ℂ} (h : m8 t = 0) : t - be8 t ≠ 0 := by
  intro h0
  simp only [m8, be8] at h h0
  have : (202 : ℂ) = 0 := by
    linear_combination (
      -57*t^7 + 76*t^6 - 34*t^5 - 67*t^4 - 65*t^3 + 47*t^2 - 46*t - 87) * h0 + (
      -57*t^6 + 19*t^5 + 42*t^4 - 101*t^3 - 132*t^2 - 18*t + 115) * h
  norm_num at this

theorem ne8_n8 {t : ℂ} (h : m8 t = 0) : t - ga8 t ≠ 0 := by
  intro h0
  simp only [m8, ga8] at h h0
  have : (8 : ℂ) = 0 := by
    linear_combination (
      -3*t^7 + 4*t^6 - 5*t^4 - 5*t^3 + 7*t^2 - 2*t - 3) * h0 + (
      -3*t^6 + t^5 + 4*t^4 - 5*t^3 - 10*t^2 + 2*t + 8) * h
  norm_num at this

theorem ne8_n9 {t : ℂ} (h : m8 t = 0) : be8 t - ga8 t ≠ 0 := by
  intro h0
  simp only [m8, be8, ga8] at h h0
  have : (2 : ℂ) = 0 := by
    linear_combination (
      t^7 - 2*t^6 + 2*t^5 + t^4 - t^3 + t^2 + 2*t + 1) * h0 + (
      1) * h
  norm_num at this

theorem ne8_n10 {t : ℂ} (h : m8 t = 0) : t + be8 t ≠ 0 := by
  intro h0
  simp only [m8, be8] at h h0
  have : (16 : ℂ) = 0 := by
    linear_combination (
      -3*t^7 + 4*t^6 - 13*t^4 + 11*t^3 - 9*t^2 - 2*t + 5) * h0 + (
      3*t^6 - t^5 - 4*t^4 + 13*t^3 + 2*t^2 - 2*t + 11) * h
  norm_num at this

theorem ne8_n11 {t : ℂ} (h : m8 t = 0) : t + ga8 t ≠ 0 := by
  intro h0
  simp only [m8, ga8] at h h0
  have : (254 : ℂ) = 0 := by
    linear_combination (
      -55*t^7 + 136*t^6 - 176*t^5 + 13*t^4 + 103*t^3 - 185*t^2 - 14*t + 43) * h0 + (
      55*t^6 - 81*t^5 + 40*t^4 + 163*t^3 - 116*t^2 + 82*t + 254) * h
  norm_num at this

theorem ne8_n12 {t : ℂ} (h : m8 t = 0) : be8 t + ga8 t ≠ 0 := by
  intro h0
  simp only [m8, be8, ga8] at h h0
  have : (8 : ℂ) = 0 := by
    linear_combination (
      -3*t^7 + 12*t^6 - 8*t^5 - 5*t^4 + 11*t^3 - t^2 - 2*t + 5) * h0 + (
      6*t^6 - 18*t^5 - 8*t^4 + 26*t^3 - 12*t^2 - 20*t + 3) * h
  norm_num at this

theorem ne8_n13 {t : ℂ} (h : m8 t = 0) : t ≠ 0 := by
  intro h0
  simp only [m8] at h
  have : (1 : ℂ) = 0 := by
    linear_combination (
      -t^7 + 3*t^6 - 4*t^5 + t^4 + 2*t^3 - 2*t^2 - t + 1) * h0 + (
      1) * h
  norm_num at this

theorem ne8_n14 {t : ℂ} (h : m8 t = 0) : be8 t ≠ 0 := by
  intro h0
  simp only [m8, be8] at h h0
  have : (1 : ℂ) = 0 := by
    linear_combination (
      t^6 - t^5 + 2*t^3 + 1) * h0 + (
      -t^5 + t^3 - 2*t^2 - 2*t) * h
  norm_num at this

theorem ne8_n15 {t : ℂ} (h : m8 t = 0) : ga8 t ≠ 0 := by
  intro h0
  simp only [m8, ga8] at h h0
  have : (1 : ℂ) = 0 := by
    linear_combination (
      -t^2) * h0 + (
      t + 1) * h
  norm_num at this

theorem ne8_c1 {t : ℂ} (h : m8 t = 0) : c81 t ≠ 0 := by
  intro h0
  simp only [m8, c81] at h h0
  have : (8 : ℂ) = 0 := by
    linear_combination (
      -t^7 + 2*t^6 - t^5 - 3*t^4 + 3*t^3 - 2*t) * h0 + (
      -3*t^6 + t^5 + 4*t^4 - 5*t^3 - 10*t^2 + 2*t + 8) * h
  norm_num at this

theorem ne8_c2 {t : ℂ} (h : m8 t = 0) : c82 t ≠ 0 := by
  intro h0
  simp only [m8, c82] at h h0
  have : (8 : ℂ) = 0 := by
    linear_combination (
      t^7 - 2*t^6 + t^5 + 2*t^4 - 2*t^3 + t) * h0 + (
      8 - 8*t^2) * h
  norm_num at this

theorem ne8_c3 {t : ℂ} (h : m8 t = 0) : c83 t ≠ 0 := by
  intro h0
  simp only [m8, c83] at h h0
  have : (8 : ℂ) = 0 := by
    linear_combination (
      -t^3 + t^2 - 2) * h0 + (
      -3*t^2 - 2*t + 2) * h
  norm_num at this

theorem a8_ne {t : ℂ} (h : m8 t = 0) : ∀ i ∈ Finset.Icc 1 8, ∀ j ∈ Finset.Icc 1 8, i < j → a8 t i ≠ a8 t j := by
  intro i hi j hj hij he
  rw [Finset.mem_Icc] at hi hj
  obtain ⟨hi1, hi8⟩ := hi
  obtain ⟨hj1, hj8⟩ := hj
  interval_cases i <;> interval_cases j
  all_goals simp only [a8] at he
  · exact ne8_n1 h (by linear_combination (1) * he)
  · exact ne8_n2 h (by linear_combination (1) * he)
  · exact ne8_n3 h (by linear_combination (1) * he)
  · exact ne8_n6 h (by linear_combination (1) * he)
  · exact ne8_n5 h (by linear_combination (1) * he)
  · exact ne8_n4 h (by linear_combination (1) * he)
  · norm_num at he
  · exact ne8_n7 h (by linear_combination (1) * he)
  · exact ne8_n8 h (by linear_combination (1) * he)
  · exact ne8_n11 h (by linear_combination (1) * he)
  · exact ne8_n10 h (by linear_combination (1) * he)
  · exact ne8_n13 h (by linear_combination (1/2) * he)
  · exact ne8_n4 h (by linear_combination (1) * he)
  · exact ne8_n9 h (by linear_combination (1) * he)
  · exact ne8_n12 h (by linear_combination (1) * he)
  · exact ne8_n14 h (by linear_combination (1/2) * he)
  · exact ne8_n10 h (by linear_combination (1) * he)
  · exact ne8_n5 h (by linear_combination (1) * he)
  · exact ne8_n15 h (by linear_combination (1/2) * he)
  · exact ne8_n12 h (by linear_combination (1) * he)
  · exact ne8_n11 h (by linear_combination (1) * he)
  · exact ne8_n6 h (by linear_combination (1) * he)
  · exact ne8_n9 h (by linear_combination (1) * he)
  · exact ne8_n8 h (by linear_combination (1) * he)
  · exact ne8_n3 h (by linear_combination (1) * he)
  · exact ne8_n7 h (by linear_combination (1) * he)
  · exact ne8_n2 h (by linear_combination (1) * he)
  · exact ne8_n1 h (by linear_combination (1) * he)

theorem F8_monic (t y : ℂ[X]) : (F8 (C t) X (C y) : ℂ[X][X]).Monic := by
  have key : ∀ g b p q r s : ℂ[X], ((X + C 1) * (X + C g) * (X - C b) * (X - C t) +
      (C y * (C p * X ^ 2 + C q * X + C r) + C s * C y ^ 2) : ℂ[X][X]).Monic := by
    intro g b p q r s
    have h1 : ((X + C 1) * (X + C g) * (X - C b) * (X - C t) : ℂ[X][X]).Monic :=
      (((monic_X_add_C 1).mul (monic_X_add_C g)).mul (monic_X_sub_C b)).mul (monic_X_sub_C t)
    have h2 : ((X + C 1) * (X + C g) * (X - C b) * (X - C t) : ℂ[X][X]).natDegree = 4 := by
      rw [(((monic_X_add_C 1).mul (monic_X_add_C g)).mul (monic_X_sub_C b)).natDegree_mul (monic_X_sub_C t),
        ((monic_X_add_C 1).mul (monic_X_add_C g)).natDegree_mul (monic_X_sub_C b),
        (monic_X_add_C 1).natDegree_mul (monic_X_add_C g)]
      simp only [natDegree_X_add_C, natDegree_X_sub_C]
    refine h1.add_of_left ?_
    rw [degree_eq_natDegree h1.ne_zero, h2]
    have h3 : (C y * (C p * X ^ 2 + C q * X + C r) + C s * C y ^ 2 : ℂ[X][X]).degree ≤ 2 := by
      rw [← C_pow]; compute_degree
    exact h3.trans_lt (by norm_num)
  refine (congrArg Monic ?_).mpr (key (ga8 t) (be8 t) (6*t^7 - 8*t^6 + 10*t^4 - 6*t^3 + 2*t^2 + 4*t - 18) (24*t^7 -
      64*t^6 + 72*t^5 + 16*t^4 - 80*t^3 + 48*t^2 + 64*t - 48) (10*t^7 - 24*t^6 + 16*t^5 + 30*t^4 - 34*t^3 - 2*t^2 +
          36*t - 6) (9*t^7 - 44*t^6 + 48*t^5 + 7*t^4 - 17*t^3 - 21*t^2 + 6*t + 1))
  simp only [F8, ga8, be8]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- There is a chain of length 8 with a factor whose label is `{1, 4, 6, 7}`. -/
theorem exists_label_eight : ∃ (a b : ℕ → ℂ) (F : ℂ[X][X]), IsLabeledFactor a b 8 F {1, 4, 6, 7} := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, m8 t = 0 := by
    have hd : (m8 (X : ℂ[X])).natDegree = 8 := by unfold m8; compute_degree!
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (m8 (X : ℂ[X])) (by
      intro h0; rw [natDegree_eq_of_degree_eq_some h0] at hd; norm_num at hd)
    exact ⟨t, by simpa [m8, IsRoot] using ht⟩
  choose b hb using fun k => IsAlgClosed.exists_pow_nat_eq (c8 t k) (n := 2) (by norm_num)
  set T : ℂ[X][X] := C (C t) with hT
  have hm : m8 T = 0 := by
    have : m8 T = C (C (m8 t)) := by simp only [m8, hT, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    rw [this, ht]; simp
  have hod : ∀ k, od b k = C (C (c8 t k)) * C (X : ℂ[X]) ^ 2 := by
    intro k; rw [od, mul_pow, ← C_pow, hb, C_mul, C_pow, mul_comm]
  have hchi : chi (a8 t) b 8 = F8 T X (C (X : ℂ[X]) ^ 2) * F8 T (-X) (C (X : ℂ[X]) ^ 2) := by
    rw [← F8_mul hm, chi]
    refine K_antisymmetric _ _ X (C (X : ℂ[X]) ^ 2) 1 T (be8 T) (ga8 T) (c81 T) (c82 T) (c83 T) 32 ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun l => L82 T l (C (X : ℂ[X]) ^ 2)) (fun l => L83 T l (C (X : ℂ[X]) ^ 2))
      (fun l => L84 T l (C (X : ℂ[X]) ^ 2)) (fun l => rfl) (fun l => (L83_eq hm l _).symm) (fun l => (L84_eq hm l
          _).symm)
    all_goals first
      | (rw [hod]; simp only [c8, c81, c82, c83, hT, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat])
      | (simp only [dg, a8, be8, ga8, hT, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring1)
      | (simp only [dg, a8, be8, ga8, hT, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat])
  refine ⟨a8 t, b, F8 T X (C (X : ℂ[X]) ^ 2), ⟨?_, ?_, ?_, ⟨_, hchi⟩, by decide, ?_⟩⟩
  · intro i hi j hj he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact a8_ne ht i hi j hj h he
    · exact a8_ne ht j hj i hi h he.symm
  · intro k hk h0
    have h := hb k
    rw [h0, zero_pow two_ne_zero] at h
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hk7⟩ := hk
    interval_cases k <;> simp only [c8] at h
    · exact ne8_c1 ht h.symm
    · exact ne8_c2 ht h.symm
    · exact ne8_c3 ht h.symm
    · norm_num at h
    · exact ne8_c3 ht h.symm
    · exact ne8_c2 ht h.symm
    · exact ne8_c1 ht h.symm
  · rw [← C_pow, hT]; exact F8_monic (C t) (X ^ 2)
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    simp only [F8, a8, be8, ga8, hT, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Polynomial.map_ofNat,
          coe_evalRingHom,
      eval_C, eval_X, map_zero, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
    ring

/-- Conjecture 7.3 is false for chains of length 8. -/
theorem not_conjecture73_eight : ¬ Conjecture73 8 := by
  intro h
  obtain ⟨a, b, F, hF⟩ := exists_label_eight
  have := h a b F _ hF 1 (by decide)
  revert this; decide

/-- The two factors with the labels `{1, 4, 6, 7}` and `{2, 3, 5, 8}` are irreducible. -/
theorem exists_irreducible_eight : ∃ (a b : ℕ → ℂ) (F G : ℂ[X][X]), chi a b 8 = F * G ∧ Irreducible F ∧ Irreducible
    G ∧
    IsLabeledFactor a b 8 F {1, 4, 6, 7} ∧ IsLabeledFactor a b 8 G {2, 3, 5, 8} := by
  obtain ⟨a, b, F, hF⟩ := exists_label_eight
  obtain ⟨G, hG⟩ := hF.dvd
  have hG' := hF.compl hG
  rw [show Finset.Icc 1 8 \ {1, 4, 6, 7} = ({2, 3, 5, 8} : Finset ℕ) by decide] at hG'
  exact ⟨a, b, F, G, hG, hF.irreducible_of_not_centered (by decide) (by decide),
    hG'.irreducible_of_not_centered (by decide) (by decide), hF, hG'⟩

end JacobiPencil
