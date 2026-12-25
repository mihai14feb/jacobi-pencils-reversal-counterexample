/-
Energy levels of a finite Jacobi chain: a group of levels that is closed under all loops of the coupling is balanced,
that is, the average of its sites is the middle of the chain.
-/
import JacobiPencils.Factor
import JacobiPencils.Main
import JacobiPencils.Det
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Set.Card

namespace JacobiPencil

open Polynomial Filter Topology Set Function
open scoped unitInterval

/-- The Hamiltonian `H(w) = A + w B` of the chain with `n` sites, the energies `a i` and the couplings `w b k`. -/
def hamiltonian (a b : ℕ → ℂ) (n : ℕ) (w : ℂ) : Matrix (Fin n) (Fin n) ℂ := matA a n + w • matB b n

/-- `E` is an energy level of the chain at the coupling `w`. -/
def IsLevel (a b : ℕ → ℂ) (n : ℕ) (w E : ℂ) : Prop := E ∈ spectrum ℂ (hamiltonian a b n w)

/-- At the coupling `w` no two levels coincide: there are `n` different ones. -/
def IsRegular (a b : ℕ → ℂ) (n : ℕ) (w : ℂ) : Prop := (spectrum ℂ (hamiltonian a b n w)).ncard = n

/-- A set `S` of sites is closed if no loop of the coupling takes a level of `S` to a level outside `S`. The loop `γ`
starts and ends at `w = 0` and avoids the couplings where two levels coincide; `E` follows one level along `γ`. At
`w = 0` the level of the site `i` is `a i`. -/
structure ClosedGroup (a b : ℕ → ℂ) (n : ℕ) (S : Finset ℕ) : Prop where
  subset : S ⊆ Finset.Icc 1 n
  closed : ∀ γ E : C(I, ℂ), γ 0 = 0 → γ 1 = 0 → (∀ t, IsRegular a b n (γ t)) → (∀ t, IsLevel a b n (γ t) (E t)) →
    ∀ i ∈ S, E 0 = a i → ∃ j ∈ S, E 1 = a j

theorem chi_monic (a b : ℕ → ℂ) (n : ℕ) : (chi a b n).Monic ∧ (chi a b n).natDegree = n :=
  K_monic (fun k => C (a k)) (fun k => (X * C (b k)) ^ 2) 1 n

theorem fib_chi_zero (a b : ℕ → ℂ) (n : ℕ) : fib (chi a b n) 0 = ∏ i ∈ Finset.Icc 1 n, (X + C (a i)) := by
  have h : fib (chi a b n) 0 = mapRingHom (evalRingHom 0) (chi a b n) := rfl
  rw [h, chi, map_K]
  refine (K_of_y_zero _ _ (fun k => by simp [od]) 1 n).trans ?_
  refine Finset.prod_nbij' (fun k => 1 + k) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
  · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
  · intro k _; simp
  · intro i hi; simp only [Finset.mem_Icc] at hi; omega
  · intro k _; simp [dg]

theorem eval_fib_chi (a b : ℕ → ℂ) (n : ℕ) (w E : ℂ) :
    (fib (chi a b n) w).eval (-E) = (hamiltonian a b n w - E • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  have h : (fib (chi a b n) w).eval (-E) =
      ((evalRingHom (-E)).comp (mapRingHom (evalRingHom w))) (chi a b n) := rfl
  rw [h, chi_eq_det, RingHom.map_det]
  congr 1
  ext r s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, hamiltonian, RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom, Polynomial.map_add,
    Polynomial.map_mul, map_X, map_C, eval_add, eval_mul, eval_X, eval_C]
  by_cases hrs : r = s
  · subst hrs; simp; ring
  · simp [Matrix.one_apply_ne hrs]

theorem isLevel_iff (a b : ℕ → ℂ) (n : ℕ) (w E : ℂ) : IsLevel a b n w E ↔ (fib (chi a b n) w).eval (-E) = 0 := by
  rw [IsLevel, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, eval_fib_chi,
    Algebra.algebraMap_eq_smul_one, ← neg_sub, Matrix.det_neg]
  simp

theorem isRegular_iff (a b : ℕ → ℂ) (n : ℕ) (w : ℂ) : IsRegular a b n w ↔ (fib (chi a b n) w).Separable := by
  classical
  obtain ⟨hm, hd⟩ := chi_monic a b n
  have hp := fib_monic hm w
  have h1 : spectrum ℂ (hamiltonian a b n w) = Neg.neg '' (↑(fib (chi a b n) w).roots.toFinset : Set ℂ) := by
    ext E
    have h := isLevel_iff a b n w E
    rw [IsLevel] at h
    rw [h]
    simp only [Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp.ne_zero, IsRoot]
    exact ⟨fun h => ⟨-E, h, neg_neg E⟩, fun ⟨l, hl, e⟩ => by rw [← e, neg_neg]; exact hl⟩
  rw [IsRegular, h1, Set.ncard_image_of_injective _ neg_injective, Set.ncard_coe_finset,
    ← nodup_roots_iff_of_splits hp.ne_zero (IsAlgClosed.splits _), ← Multiset.toFinset_card_eq_card_iff_nodup,
    ← (IsAlgClosed.splits (fib (chi a b n) w)).natDegree_eq_card_roots, natDegree_fib hm, hd]

theorem separable_zero {a : ℕ → ℂ} (b : ℕ → ℂ) {n : ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, a i = a j → i = j) : (fib (chi a b n) 0).Separable := by
  rw [fib_chi_zero]
  have h : ∏ i ∈ Finset.Icc 1 n, (X + C (a i)) = ∏ i ∈ Finset.Icc 1 n, (X - C (-a i)) :=
    Finset.prod_congr rfl fun i _ => by simp
  rw [h]
  exact separable_prod_X_sub_C_iff'.2 fun i hi j hj e => ha i hi j hj (neg_injective e)

/-- The points `(w, lam)` with a root `lam` at a regular `w`. -/
def surface (Q : ℂ[X][X]) : Set (ℂ × ℂ) := {p | (fib Q p.1).Separable ∧ (fib Q p.1).eval p.2 = 0}

theorem locallyConstant_joined (Q : ℂ[X][X]) (A : Set ℂ) :
    LocallyConstant Q fun w l => ∃ x ∈ A, JoinedIn (surface Q) (0, x) (w, l) := by
  rintro w₀ ε ρ hρ h w hw w' hw' ⟨x, hx, hj⟩
  refine ⟨x, hx, hj.trans ?_⟩
  have hball : IsPathConnected (Metric.ball w₀ ε) := (convex_ball w₀ ε).isPathConnected ⟨w, hw⟩
  have himg := hball.image' (f := fun v => (v, ρ v)) (continuousOn_id.prodMk hρ)
  refine (himg.joinedIn _ (mem_image_of_mem _ hw) _ (mem_image_of_mem _ hw')).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

/-- The levels of a closed group of sites belong to a factor of the spectral polynomial. -/
theorem ClosedGroup.exists_isLabelledFactor {a b : ℕ → ℂ} {n : ℕ} {S : Finset ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, a i = a j → i = j) (hb : ∀ k ∈ Finset.Icc 1 (n - 1), b k ≠ 0)
    (h : ClosedGroup a b n S) : ∃ F, IsLabelledFactor a b n F S := by
  classical
  have hm := (chi_monic a b n).1
  have h0 := separable_zero b ha
  set Q := chi a b n with hQ
  obtain ⟨F, hF, hdvd, hfib⟩ := exists_factor hm h0 (locallyConstant_joined Q ((fun i => -a i) '' ↑S))
  refine ⟨F, ⟨ha, hb, hF, hdvd, h.subset, ?_⟩⟩
  have hroot : ∀ i ∈ S, (fib Q 0).eval (-a i) = 0 := fun i hi => by
    rw [hQ, fib_chi_zero, eval_prod]
    exact Finset.prod_eq_zero (h.subset hi) (by simp)
  have hsel : sel Q (fun w l => ∃ x ∈ (fun i => -a i) '' (↑S : Set ℕ), JoinedIn (surface Q) (0, x) (w, l)) 0 =
      S.image fun i => -a i := by
    ext l
    simp only [sel, Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨-, _, ⟨i, hi, rfl⟩, p, hp⟩
      obtain ⟨j, hj, hE⟩ := h.closed ⟨fun t => (p t).1, by fun_prop⟩ ⟨fun t => -(p t).2, by fun_prop⟩
        (by simp) (by simp) (fun t => (isRegular_iff a b n _).2 (hp t).1)
        (fun t => (isLevel_iff a b n _ _).2 (by simpa using (hp t).2)) i hi (by simp)
      refine ⟨j, hj, ?_⟩
      have : -l = a j := by simpa using hE
      rw [← this, neg_neg]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(mem_roots (fib_monic hm 0).ne_zero).2 (hroot i hi), -a i, ⟨i, hi, rfl⟩,
        JoinedIn.refl ⟨h0, hroot i hi⟩⟩
  have hinj : Set.InjOn (fun i => -a i) (↑S : Set ℕ) := fun i hi j hj e =>
    ha i (h.subset hi) j (h.subset hj) (neg_injective e)
  have h1 := hfib 0 h0
  rw [hsel, Finset.prod_image hinj] at h1
  refine h1.trans (Finset.prod_congr rfl fun i _ => by simp)

/-- The label of a factor is a closed group of sites. -/
theorem IsLabelledFactor.closedGroup {a b : ℕ → ℂ} {n : ℕ} {F : ℂ[X][X]} {S : Finset ℕ}
    (h : IsLabelledFactor a b n F S) : ClosedGroup a b n S := by
  refine ⟨h.subset, fun γ E h0 h1 hreg hlev i hi hE => ?_⟩
  obtain ⟨G, hG⟩ := h.dvd
  have hfib : ∀ w, fib (chi a b n) w = fib F w * fib G w := fun w => by rw [hG]; simp [fib]
  have hl : (fib F 0) = ∏ i ∈ S, (X + C (a i)) := h.label
  have hc : ∀ P : ℂ[X][X], Continuous fun t : I => (fib P (γ t)).eval (-E t) := fun P =>
    (contDiff_fib P).continuous.comp (f := fun t : I => (γ t, -E t)) (by fun_prop)
  have hcl : ∀ P : ℂ[X][X], IsClosed {t : I | (fib P (γ t)).eval (-E t) = 0} := fun P =>
    isClosed_singleton.preimage (hc P)
  have hdisj : ∀ t : I, (fib F (γ t)).eval (-E t) = 0 → (fib G (γ t)).eval (-E t) ≠ 0 := fun t hf hg => by
    have hs := (isRegular_iff a b n _).1 (hreg t)
    rw [hfib] at hs
    obtain ⟨u, v, huv⟩ := hs.isCoprime
    have := congrArg (Polynomial.eval (-E t)) huv
    simp [hf, hg] at this
  have hor : ∀ t : I, (fib F (γ t)).eval (-E t) = 0 ∨ (fib G (γ t)).eval (-E t) = 0 := fun t => by
    have := (isLevel_iff a b n _ _).1 (hlev t)
    rw [hfib, eval_mul] at this
    exact mul_eq_zero.1 this
  have hopen : IsOpen {t : I | (fib F (γ t)).eval (-E t) = 0} := by
    have : {t : I | (fib F (γ t)).eval (-E t) = 0} = {t : I | (fib G (γ t)).eval (-E t) = 0}ᶜ := by
      ext t; exact ⟨fun h => hdisj t h, fun h => (hor t).resolve_right h⟩
    rw [this]; exact (hcl G).isOpen_compl
  have huniv := IsClopen.eq_univ ⟨hcl F, hopen⟩ ⟨(0 : I), by
    rw [mem_ofPred_eq, h0, hl, hE, eval_prod]
    exact Finset.prod_eq_zero hi (by simp)⟩
  have hend : (1 : I) ∈ {t : I | (fib F (γ t)).eval (-E t) = 0} := huniv ▸ mem_univ _
  rw [mem_ofPred_eq, h1, hl, eval_prod, Finset.prod_eq_zero_iff] at hend
  obtain ⟨j, hj, he⟩ := hend
  refine ⟨j, hj, ?_⟩
  have h2 : -E 1 + a j = 0 := by simpa using he
  linear_combination -h2

/-- The closed groups of sites are exactly the labels of the factors of the spectral polynomial. -/
theorem closedGroup_iff {a b : ℕ → ℂ} {n : ℕ} {S : Finset ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, a i = a j → i = j) (hb : ∀ k ∈ Finset.Icc 1 (n - 1), b k ≠ 0) :
    ClosedGroup a b n S ↔ ∃ F, IsLabelledFactor a b n F S :=
  ⟨fun h => h.exists_isLabelledFactor ha hb, fun ⟨_, h⟩ => h.closedGroup⟩

/-- **Corollary 4.** A closed group of levels is balanced: the average of its sites is the middle of the chain. -/
theorem closedGroup_centred {a b : ℕ → ℂ} {n : ℕ} {S : Finset ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, a i = a j → i = j) (hb : ∀ k ∈ Finset.Icc 1 (n - 1), b k ≠ 0)
    (h : ClosedGroup a b n S) : 2 * ∑ i ∈ S, i = S.card * (n + 1) :=
  let ⟨_, hF⟩ := h.exists_isLabelledFactor ha hb
  centred hF

/-- In the real chain of length 7 of Theorem 3 the levels of the sites 1, 5, 6 form a closed group. -/
theorem closedGroup_seven : ClosedGroup (fun i => za i) (fun k => (√(zc k : ℝ) : ℝ)) 7 {1, 5, 6} :=
  isLabelledFactor_seven.closedGroup

end JacobiPencil
