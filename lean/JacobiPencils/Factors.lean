/-
Consequences of Theorem 1 for complementary factors and for irreducibility: Conjecture 7.3 holds for labels with at
least `n - 2` sites, and a factor whose label has no proper centred subset is irreducible. Both factors of the
counterexample of length 7 are irreducible.
-/
import JacobiPencils.Main
import JacobiPencils.Levels

namespace JacobiPencil

open Polynomial

/-- The complementary factor has the complementary label. -/
theorem IsLabelledFactor.compl {a b : ℕ → ℂ} {n : ℕ} {F G : ℂ[X][X]} {S : Finset ℕ} (h : IsLabelledFactor a b n F S)
    (hG : chi a b n = F * G) : IsLabelledFactor a b n G (Finset.Icc 1 n \ S) where
  distinct := h.distinct
  coupled := h.coupled
  monic := h.monic.of_mul_monic_left (hG ▸ (chi_monic a b n).1)
  dvd := ⟨F, by rw [hG, mul_comm]⟩
  subset := Finset.sdiff_subset
  label := by
    have h0 : (chi a b n).map (evalRingHom 0) = ∏ i ∈ Finset.Icc 1 n, (X + C (a i)) := fib_chi_zero a b n
    rw [hG, Polynomial.map_mul, h.label, ← Finset.prod_sdiff h.subset, mul_comm] at h0
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => X_add_C_ne_zero (a i)) h0

/-- Conjecture 7.3 holds for factors of degree at least `n - 2`, for chains of every length `n`. -/
theorem reversal_of_card_ge {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} {S : Finset ℕ} (h : IsLabelledFactor a b n F S)
    (hc : n ≤ S.card + 2) : ∀ i ∈ Finset.Icc 1 n, (i ∈ S ↔ n + 1 - i ∈ S) := by
  obtain ⟨G, hG⟩ := h.dvd
  have hcard : (Finset.Icc 1 n \ S).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset h.subset, Nat.card_Icc]; omega
  intro i hi
  have key := reversal_of_card_le_two (h.compl hG) hcard i hi
  have hi' : n + 1 - i ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc] at hi ⊢; omega
  simp only [Finset.mem_sdiff, hi, hi', true_and] at key
  exact not_iff_not.1 key

/-- A monic factorization of a product of linear factors splits the index set. -/
theorem exists_split (a : ℕ → ℂ) (S : Finset ℕ) : ∀ p q : ℂ[X], p.Monic → q.Monic → p * q = ∏ i ∈ S, (X + C (a i)) →
    ∃ T ⊆ S, p = ∏ i ∈ T, (X + C (a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro p q hp _ h
    rw [Finset.prod_empty] at h
    exact ⟨∅, subset_rfl, by simpa using hp.eq_one_of_isUnit (IsUnit.of_mul_eq_one _ h)⟩
  | insert i S hi ih =>
    intro p q hp hq h
    rw [Finset.prod_insert hi] at h
    have hm := monic_X_add_C (a i)
    have hprime : Prime (X + C (a i)) := by simpa using prime_X_sub_C (-(a i))
    rcases hprime.dvd_or_dvd (Dvd.intro _ h.symm) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · obtain ⟨T, hT, hr⟩ := ih r q (hm.of_mul_monic_left hp) hq
        (mul_left_cancel₀ (X_add_C_ne_zero (a i)) (by rw [← h]; ring))
      exact ⟨insert i T, Finset.insert_subset_insert i hT, by
        rw [Finset.prod_insert fun h => hi (hT h), hr]⟩
    · obtain ⟨T, hT, hr⟩ := ih p r hp (hm.of_mul_monic_left hq)
        (mul_left_cancel₀ (X_add_C_ne_zero (a i)) (by rw [← h]; ring))
      exact ⟨T, hT.trans (Finset.subset_insert i S), hr⟩

/-- A monic factor of a labelled factor has a label, which is a smaller set of sites. -/
theorem IsLabelledFactor.exists_sublabel {a b : ℕ → ℂ} {n : ℕ} {f g : ℂ[X][X]} {S : Finset ℕ}
    (h : IsLabelledFactor a b n (f * g) S) (hf : f.Monic) (hg : g.Monic) :
    ∃ T ⊆ S, IsLabelledFactor a b n f T := by
  have hl := h.label
  rw [Polynomial.map_mul] at hl
  obtain ⟨T, hT, hfT⟩ := exists_split a S _ _ (hf.map _) (hg.map _) hl
  exact ⟨T, hT, h.distinct, h.coupled, hf, (Dvd.intro _ rfl).trans h.dvd, hT.trans h.subset, hfT⟩

theorem IsLabelledFactor.natDegree {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} {S : Finset ℕ} (h : IsLabelledFactor a b n F
    S) :
    F.natDegree = S.card := by
  rw [← h.monic.natDegree_map (evalRingHom (0 : ℂ)), h.label, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  simp

/-- A labelled factor is irreducible if every factorization into monic factors is trivial on the labels. -/
theorem IsLabelledFactor.irreducible_of {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} {S : Finset ℕ}
    (h : IsLabelledFactor a b n F S) (hS : S.Nonempty)
    (hT : ∀ (f : ℂ[X][X]) (T : Finset ℕ), f ∣ F → T ⊆ S → IsLabelledFactor a b n f T → 2 * T.card ≤ S.card → T = ∅) :
    Irreducible F := by
  rw [h.monic.irreducible_iff_natDegree']
  refine ⟨fun h1 => ?_, fun f g hf hg hfg hmem => ?_⟩
  · have := h.natDegree
    rw [h1, natDegree_one] at this
    exact (Finset.card_pos.2 hS).ne this
  · rw [Finset.mem_Ioc, h.natDegree] at hmem
    have h' : IsLabelledFactor a b n (g * f) S := by rw [mul_comm, hfg]; exact h
    obtain ⟨T, hTS, hgT⟩ := h'.exists_sublabel hg hf
    have := hT g T ⟨f, by rw [mul_comm, hfg]⟩ hTS hgT (by rw [hgT.natDegree] at hmem; omega)
    rw [hgT.natDegree, this] at hmem
    simp at hmem

/-- If no nonempty set of at most half of the sites of the label is centred, the factor is irreducible. -/
theorem IsLabelledFactor.irreducible_of_not_centred {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} {S : Finset ℕ}
    (h : IsLabelledFactor a b n F S) (hS : S.Nonempty)
    (hT : ∀ T ∈ S.powerset, 2 * T.card ≤ S.card → 2 * ∑ i ∈ T, i = T.card * (n + 1) → T = ∅) : Irreducible F :=
  h.irreducible_of hS fun _ T _ hTS hf hc => hT T (Finset.mem_powerset.2 hTS) hc (centred hf)

/-- The factor `F7` of the counterexample of length 7 is irreducible. -/
theorem F7_irreducible : Irreducible F7 :=
  isLabelledFactor_seven.irreducible_of_not_centred (by decide) (by decide)

theorem isLabelledFactor_seven' :
    IsLabelledFactor (fun i => za i) (fun k => (√(zc k : ℝ) : ℝ)) 7 G7 {2, 3, 4, 7} := by
  have h := isLabelledFactor_seven.compl chi_seven
  rwa [show Finset.Icc 1 7 \ {1, 5, 6} = ({2, 3, 4, 7} : Finset ℕ) by decide] at h

/-- `G7` has no factor of degree one with the label `{4}`. -/
theorem G7_no_linear (p : ℂ[X]) (h0 : p.eval 0 = 5) : ¬ (X + C p) ∣ G7 := by
  intro hd
  have hroot : G7.eval (-p) = 0 := by
    obtain ⟨g, hg⟩ := hd
    rw [hg, eval_mul]; simp
  have he : p ^ 4 = 3 * p ^ 3 + 730 * p ^ 2 + 3600 * p - 36000 + X ^ 2 * (123 * p ^ 2 + 850 * p - 22200) - 2220 * X
      ^ 4 := by
    simp only [G7, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hroot
    linear_combination hroot
  have hdeg : p.natDegree ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    set m := p.natDegree with hm
    have h1 : (p ^ 4).natDegree = 4 * m := by rw [natDegree_pow]
    have h2 : (3 * p ^ 3 + 730 * p ^ 2 + 3600 * p - 36000 + X ^ 2 * (123 * p ^ 2 + 850 * p - 22200) - 2220 * X ^ 4 :
        ℂ[X]).natDegree ≤ 4 * m - 1 := by
      have hp : ∀ k, (p ^ k).natDegree ≤ k * m := fun k => by rw [natDegree_pow]
      have hc : ∀ (c : ℕ) [c.AtLeastTwo], ((OfNat.ofNat c : ℂ[X])).natDegree = 0 := fun c _ => natDegree_ofNat c
      have a3 : (3 * p ^ 3 : ℂ[X]).natDegree ≤ 4 * m - 1 := by
        refine natDegree_mul_le.trans ?_; rw [hc]; have := hp 3; omega
      have a2 : (730 * p ^ 2 : ℂ[X]).natDegree ≤ 4 * m - 1 := by
        refine natDegree_mul_le.trans ?_; rw [hc]; have := hp 2; omega
      have a1 : (3600 * p : ℂ[X]).natDegree ≤ 4 * m - 1 := by
        refine natDegree_mul_le.trans ?_; rw [hc]; omega
      have a0 : (36000 : ℂ[X]).natDegree ≤ 4 * m - 1 := by rw [hc]; omega
      have b2 : (123 * p ^ 2 : ℂ[X]).natDegree ≤ 2 * m := by
        refine natDegree_mul_le.trans ?_; rw [hc]; have := hp 2; omega
      have b1 : (850 * p : ℂ[X]).natDegree ≤ 2 * m := by
        refine natDegree_mul_le.trans ?_; rw [hc]; omega
      have b0 : (22200 : ℂ[X]).natDegree ≤ 2 * m := by rw [hc]; omega
      have b : (X ^ 2 * (123 * p ^ 2 + 850 * p - 22200) : ℂ[X]).natDegree ≤ 4 * m - 1 := by
        refine natDegree_mul_le.trans ?_
        have := natDegree_sub_le_of_le (natDegree_add_le_of_degree_le b2 b1) b0
        rw [natDegree_X_pow, max_self] at *; omega
      have d : (2220 * X ^ 4 : ℂ[X]).natDegree ≤ 4 * m - 1 := by
        refine natDegree_mul_le.trans ?_; rw [hc, natDegree_X_pow]; omega
      have s1 := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le a3 a2) a1
      have s2 := natDegree_sub_le_of_le s1 a0
      rw [max_self] at s2
      have s3 := natDegree_sub_le_of_le (natDegree_add_le_of_degree_le s2 b) d
      rwa [max_self] at s3
    rw [← he, h1] at h2
    omega
  obtain ⟨u, v, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  have hv : v = 5 := by simpa using h0
  subst hv
  have e1 := congrArg (eval 1) he
  have e2 := congrArg (eval (-1)) he
  have e3 := congrArg (eval 2) he
  have e4 := congrArg (eval (-2)) he
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at e1 e2 e3 e4
  have hu : u = 0 := by linear_combination (-1 / 63750) * (4 * (e1 - e2) - (e3 - e4) / 2)
  subst hu
  norm_num at e1

/-- The complementary factor `G7` of the counterexample of length 7 is irreducible. -/
theorem G7_irreducible : Irreducible G7 := by
  refine isLabelledFactor_seven'.irreducible_of (by decide) fun f T hd hTS hf hc => ?_
  have h2 : ∀ T ∈ ({2, 3, 4, 7} : Finset ℕ).powerset, 2 * T.card ≤ ({2, 3, 4, 7} : Finset ℕ).card →
      2 * ∑ i ∈ T, i = T.card * (7 + 1) → T = ∅ ∨ T = {4} := by decide
  rcases h2 T (Finset.mem_powerset.2 hTS) hc (centred hf) with h | rfl
  · exact h
  · exfalso
    have hdeg : f.natDegree = 1 := by rw [hf.natDegree]; rfl
    have hfe : f = X + C (f.coeff 0) := by
      conv_lhs => rw [hf.monic.eq_X_add_C hdeg]
    have hl := hf.label
    rw [hfe, Finset.prod_singleton] at hl
    have h0 : (f.coeff 0).eval 0 = 5 := by
      have := congrArg (coeff · 0) hl
      simpa [za] using this
    exact G7_no_linear _ h0 (hfe ▸ hd)

end JacobiPencil
