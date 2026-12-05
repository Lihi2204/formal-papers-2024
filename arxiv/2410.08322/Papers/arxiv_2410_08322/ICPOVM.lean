module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08322.HolevoBound
public import Papers.arxiv_2410_08322.QuantumDeFinetti

import Mathlib.GroupTheory.Perm.Fin

/-!
# Spherical 4-Design POVM and Loopless 4-Vertex Tensor-Network Bound

Construction under standard Lean axioms of the POVM associated to a finite complex spherical design,
together with the downward reduction of spherical `(m + 1)`-designs to `m`-designs and the loopless
4-vertex tensor-network Cauchy–Schwarz inequality used to bound fourth moments of informationally
complete 4-design measurements (`arXiv:2410.08322v1`).

## Main declarations

* `Papers.arxiv_2410_08322.spherical_design_pred`: tracing out one tensor factor reduces a finite
  spherical `(m + 1)`-design on `ℂ^D` to an `m`-design with the same weights and unit vectors.
* `Papers.arxiv_2410_08322.designPOVM`: the finite POVM `M r = (|S| * w r) • |v r⟩⟨v r|`
  associated to a weighted ensemble `(w, v)` on `ℂ^S`.
* `Papers.arxiv_2410_08322.isPOVM_designPOVM`: `designPOVM w v` satisfies `Matrix.IsPOVM` whenever
  `w ≥ 0` satisfies the spherical 1-design identity.
* `Papers.arxiv_2410_08322.norm_sum_prod_derangement_le_frobenius_pow_four`: loopless 4-vertex
  tensor-network Cauchy–Schwarz bound for any pair of derangements `π, σ ∈ S₄`.

## Source correspondence

* Section `sec:spin_star` and the proofs of `thm:special_distinguish_psa` and
  `thm:gen_distinguish_psa` in `arXiv:2410.08322v1` (invoking the 4-design informational
  completeness construction of Brandão and Harrow, *Commun. Math. Phys.* **346** (2016), 397–434,
  Lemma 14).

## Formalization notes

None.
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder BigOperators

namespace Papers.arxiv_2410_08322

/-! ### 1. Spherical Design Reduction (`m + 1 → m`) and 4-Design POVM -/

private lemma sum_permMatrix_cons_eq {D : Type*} [Fintype D] [DecidableEq D] {m : ℕ}
    (x y : Fin m → D) :
    ∑ a : D, ∑ π : Equiv.Perm (Fin (m + 1)),
        permMatrix π (Fin.cons a x) (Fin.cons a y) =
      ((m + Fintype.card D : ℕ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin m), permMatrix σ x y := by
  have hswap :
      (∑ a : D, ∑ π : Equiv.Perm (Fin (m + 1)), permMatrix π (Fin.cons a x) (Fin.cons a y)) =
        ∑ j : Fin (m + 1), ∑ σ : Equiv.Perm (Fin m),
          ∑ a : D, permMatrix (Equiv.Perm.decomposeFin.symm (j, σ))
            (Fin.cons a x) (Fin.cons a y) := by
    rw [Finset.sum_comm]
    refine (Equiv.sum_comp Equiv.Perm.decomposeFin.symm
      (fun π ↦ ∑ a : D, permMatrix π (Fin.cons a x) (Fin.cons a y))).symm.trans ?_
    exact Fintype.sum_prod_type _
  rw [hswap, Fin.sum_univ_succ]
  have hzero :
      (∑ σ : Equiv.Perm (Fin m), ∑ a : D,
          permMatrix (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons a x) (Fin.cons a y)) =
        (Fintype.card D : ℂ) * ∑ σ : Equiv.Perm (Fin m), permMatrix σ x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcond (a : D) :
        (Fin.cons a x = Fin.cons a y ∘ Equiv.Perm.decomposeFin.symm (0, σ)) ↔ x = y ∘ σ := by
      constructor
      · intro h; funext i
        simpa [Equiv.Perm.decomposeFin_symm_apply_succ] using congrFun h i.succ
      · intro h; funext u
        refine Fin.cases (by simp) (fun i ↦ ?_) u
        simpa [Equiv.Perm.decomposeFin_symm_apply_succ] using congrFun h i
    simp_rw [permMatrix_apply, hcond]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsucc :
      (∑ k : Fin m, ∑ σ : Equiv.Perm (Fin m), ∑ a : D,
          permMatrix (Equiv.Perm.decomposeFin.symm (k.succ, σ)) (Fin.cons a x) (Fin.cons a y)) =
        (m : ℂ) * ∑ σ : Equiv.Perm (Fin m), permMatrix σ x y := by
    have hterm (k : Fin m) :
        (∑ σ : Equiv.Perm (Fin m), ∑ a : D,
            permMatrix (Equiv.Perm.decomposeFin.symm (k.succ, σ)) (Fin.cons a x) (Fin.cons a y)) =
          ∑ σ : Equiv.Perm (Fin m), permMatrix σ x y := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem (y k) (Finset.mem_univ _) fun a _ ha ↦ by
        rw [permMatrix_apply, ite_eq_right_iff]; intro h
        exact absurd (by simpa using congrFun h 0 : a = y k) ha]
      simp only [permMatrix_apply]
      congr 1; apply propext
      constructor
      · intro h; funext i
        have hu := congrFun h i.succ
        rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ] at hu
        by_cases hi : σ i = k
        · simpa [hi] using hu
        · have hne : (σ i).succ ≠ k.succ := fun h' ↦ hi (Fin.succ_injective m h')
          simpa [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne] using hu
      · intro h; funext u
        refine Fin.cases (by simp) (fun i ↦ ?_) u
        have hi_eq := congrFun h i
        rw [Function.comp_apply] at hi_eq
        rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
        by_cases hi : σ i = k
        · simp [hi, hi_eq]
        · have hne : (σ i).succ ≠ k.succ := fun h' ↦ hi (Fin.succ_injective m h')
          simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne, hi_eq]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hzero, hsucc, Nat.cast_add, add_comm (m : ℂ), add_mul]

/-- Tracing out the first tensor factor reduces a finite spherical `(m + 1)`-design on `ℂ^D` to a
spherical `m`-design with the same weights and unit vectors. -/
theorem spherical_design_pred {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    {R m : ℕ} {w : Fin R → ℝ} {v : Fin R → D → ℂ}
    (hv : ∀ r, ∑ a : D, ‖v r a‖ ^ 2 = 1)
    (hdes : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) (m + 1)) =
      ((Nat.choose (m + Fintype.card D) (m + 1) : ℝ)⁻¹ : ℂ) • symProj D (m + 1)) :
    (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) m) =
      ((Nat.choose (m + Fintype.card D - 1) m : ℝ)⁻¹ : ℂ) • symProj D m := by
  ext x y
  have hlhs (r : Fin R) :
      ∑ a : D, pureTensorPow (v r) (m + 1) (Fin.cons a x) (Fin.cons a y) =
        pureTensorPow (v r) m x y := by
    have hcons (a : D) :
        pureTensorPow (v r) (m + 1) (Fin.cons a x) (Fin.cons a y) =
          (v r a * star (v r a)) * pureTensorPow (v r) m x y := by
      rw [pureTensorPow_apply, Fin.prod_univ_succ, pureTensorPow_apply]; simp
    simp_rw [hcons, ← Finset.sum_mul]
    have hnorm : ∑ a : D, v r a * star (v r a) = 1 := by
      have h1 : ∑ a : D, v r a * star (v r a) = ((∑ a : D, ‖v r a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by
          simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, hv r, Complex.ofReal_one]
    rw [hnorm, one_mul]
  have hsum :
      ∑ a : D, (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) (m + 1))
          (Fin.cons a x) (Fin.cons a y) =
        (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) m) x y := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, hlhs r]
  rw [← hsum, hdes]
  simp only [Matrix.smul_apply, symProj_def, Matrix.sum_apply, smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [sum_permMatrix_cons_eq]
  have hd : 1 ≤ Fintype.card D := Fintype.card_pos
  have hch_nat : (m + 1) * Nat.choose (m + Fintype.card D) (m + 1) =
      (m + Fintype.card D) * Nat.choose (m + Fintype.card D - 1) m := by
    have h1 := Nat.add_one_mul_choose_eq (m + Fintype.card D - 1) m
    rw [show m + Fintype.card D - 1 + 1 = m + Fintype.card D by omega] at h1
    linarith
  have hch : ((m + 1 : ℂ) * (Nat.choose (m + Fintype.card D) (m + 1) : ℂ)) =
      ((m + Fintype.card D : ℕ) : ℂ) * (Nat.choose (m + Fintype.card D - 1) m : ℂ) := by
    exact_mod_cast hch_nat
  have hc1 : (Nat.choose (m + Fintype.card D) (m + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (Nat.choose (m + Fintype.card D - 1) m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hf0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hc1, hc2, hf0, show (m : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m]
  push_cast at hch ⊢
  linear_combination -hch * ∑ σ : Equiv.Perm (Fin m), permMatrix σ x y

/-- POVM associated to a finite spherical 1-design `(w, v)` on `ℂ^S`, with elements
`M r = (|S| * w r) • |v r⟩⟨v r|`. -/
def designPOVM {S : Type*} [Fintype S] {R : ℕ} (w : Fin R → ℝ) (v : Fin R → S → ℂ)
    (r : Fin R) : Matrix S S ℂ :=
  ((Fintype.card S : ℝ) * w r : ℂ) • pureState (v r)

/-- Explicit definition of `designPOVM`. -/
theorem designPOVM_def {S : Type*} [Fintype S] {R : ℕ} (w : Fin R → ℝ) (v : Fin R → S → ℂ)
    (r : Fin R) :
    designPOVM w v r = ((Fintype.card S : ℝ) * w r : ℂ) • pureState (v r) := by rfl

/-- Entrywise formula for `designPOVM`. -/
@[simp] theorem designPOVM_apply {S : Type*} [Fintype S] {R : ℕ} (w : Fin R → ℝ)
    (v : Fin R → S → ℂ) (r : Fin R) (a b : S) :
    designPOVM w v r a b = ((Fintype.card S : ℝ) * w r : ℂ) * (v r a * star (v r b)) := by
  simp [designPOVM]

/-- Whenever `(w, v)` has nonnegative weights and satisfies the spherical 1-design identity,
`designPOVM w v` is a valid POVM (`Matrix.IsPOVM`). -/
theorem isPOVM_designPOVM {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : ℕ} {w : Fin R → ℝ} {v : Fin R → S → ℂ} (hw : ∀ r, 0 ≤ w r)
    (hdes₁ : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) 1) =
      ((Nat.choose (1 + Fintype.card S - 1) 1 : ℝ)⁻¹ : ℂ) • symProj S 1) :
    Matrix.IsPOVM (designPOVM w v) := by
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [designPOVM, show (((Fintype.card S : ℝ) * w r : ℂ) • pureState (v r)) =
        ((Fintype.card S : ℝ) * w r) • pureState (v r) by
      ext a b; simp [Complex.real_smul]]
    exact (pureState_posSemidef (v r)).smul (mul_nonneg (Nat.cast_nonneg _) (hw r))
  · ext a b
    have hent := congrFun (congrFun hdes₁ (fun _ ↦ a)) (fun _ ↦ b)
    have hperm : (∑ π : Equiv.Perm (Fin 1),
        permMatrix π (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) =
        (1 : Matrix S S ℂ) a b := by
      rw [Finset.univ_unique, Finset.sum_singleton, Equiv.Perm.default_eq, permMatrix_one]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (fun _ : Fin 1 ↦ a) ≠ (fun _ : Fin 1 ↦ b) := fun h ↦ hab (congrFun h 0)
        simp [hab, hne]
    simp only [Matrix.sum_apply, Matrix.smul_apply, pureTensorPow_apply, Fin.prod_univ_one,
      symProj_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      show 1 + Fintype.card S - 1 = Fintype.card S by omega, Nat.choose_one_right,
      smul_eq_mul] at hent
    rw [hperm] at hent
    have hd0 : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.sum_apply, designPOVM_apply]
    calc ∑ r : Fin R, ((Fintype.card S : ℝ) * w r : ℂ) * (v r a * star (v r b))
        = (Fintype.card S : ℂ) * ∑ r : Fin R, (w r : ℂ) * (v r a * star (v r b)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; push_cast; ring
      _ = (Fintype.card S : ℂ) * (((Fintype.card S : ℂ)⁻¹) * (1 : Matrix S S ℂ) a b) := by
          rw [hent]; push_cast; rfl
      _ = (1 : Matrix S S ℂ) a b := by field_simp [hd0]

/-! ### 2. Loopless 4-Vertex Tensor-Network Cauchy–Schwarz Inequality -/

private def coordSelf : Fin 4 ⊕ Fin 4 → Fin 4
  | Sum.inl i => i
  | Sum.inr i => i

private def coordOther (π σ : Equiv.Perm (Fin 4)) : Fin 4 ⊕ Fin 4 → Fin 4
  | Sum.inl i => π⁻¹ i
  | Sum.inr i => σ⁻¹ i

private lemma coordOther_ne_coordSelf {π σ : Equiv.Perm (Fin 4)}
    (hπ : ∀ a, π a ≠ a) (hσ : ∀ a, σ a ≠ a) (c : Fin 4 ⊕ Fin 4) :
    coordOther π σ c ≠ coordSelf c := by
  cases c with
  | inl i =>
    change π⁻¹ i ≠ i
    intro h; exact hπ i (by simpa using congrArg π h.symm)
  | inr i =>
    change σ⁻¹ i ≠ i
    intro h; exact hσ i (by simpa using congrArg σ h.symm)

private def isLeftHalf (a : Fin 4) : Bool := decide (a.val < 2)

private def coordTag (π σ : Equiv.Perm (Fin 4)) (c : Fin 4 ⊕ Fin 4) : Fin 3 :=
  match isLeftHalf (coordSelf c), isLeftHalf (coordOther π σ c) with
  | true, true => 0
  | false, false => 1
  | _, _ => 2

private def extLeftIsZero (π σ : Equiv.Perm (Fin 4)) (c : Fin 4 ⊕ Fin 4) : Bool :=
  if (coordSelf c).val < 2 then decide (coordSelf c = 0)
  else decide (coordOther π σ c = 0)

private def extRightIsTwo (π σ : Equiv.Perm (Fin 4)) (c : Fin 4 ⊕ Fin 4) : Bool :=
  if ¬ (coordSelf c).val < 2 then decide (coordSelf c = 2)
  else decide (coordOther π σ c = 2)

private def vertexCoord (π σ : Equiv.Perm (Fin 4)) (a : Fin 4) : Fin 4 → Fin 4 ⊕ Fin 4
  | 0 => Sum.inl a
  | 1 => Sum.inr a
  | 2 => Sum.inl (π a)
  | 3 => Sum.inr (σ a)

private lemma vertexCoord_injective {π σ : Equiv.Perm (Fin 4)}
    (hπ : ∀ b, π b ≠ b) (hσ : ∀ b, σ b ≠ b) (a : Fin 4) :
    Function.Injective (vertexCoord π σ a) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [vertexCoord, (hπ a).symm, hπ a, (hσ a).symm, hσ a]

private lemma coord_incident_iff {π σ : Equiv.Perm (Fin 4)} (c : Fin 4 ⊕ Fin 4) (a : Fin 4) :
    (∃ i : Fin 4, vertexCoord π σ a i = c) ↔ (coordSelf c = a ∨ coordOther π σ c = a) := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [vertexCoord, coordSelf, coordOther]
  · intro h
    cases c with
    | inl j =>
      rcases h with rfl | h'
      · exact ⟨0, rfl⟩
      · exact ⟨2, by simp [vertexCoord]; simpa [coordOther] using congrArg π h'.symm⟩
    | inr j =>
      rcases h with rfl | h'
      · exact ⟨1, rfl⟩
      · exact ⟨3, by simp [vertexCoord]; simpa [coordOther] using congrArg σ h'.symm⟩

private lemma fin4_coordTag_left_aux (s o a : Fin 4) (hne : o ≠ s) (ha : a = 0 ∨ a = 1) :
    (s = a ∨ o = a) ↔
      ((s.val < 2 ∧ o.val < 2) ∨
        ((s.val < 2 ↔ ¬ o.val < 2) ∧
          (if s.val < 2 then decide (s = 0) else decide (o = 0)) = decide (a = 0))) := by
  fin_cases s <;> fin_cases o <;> fin_cases a <;> simp_all

private lemma fin4_coordTag_right_aux (s o a : Fin 4) (hne : o ≠ s) (ha : a = 2 ∨ a = 3) :
    (s = a ∨ o = a) ↔
      ((¬ s.val < 2 ∧ ¬ o.val < 2) ∨
        ((s.val < 2 ↔ ¬ o.val < 2) ∧
          (if ¬ s.val < 2 then decide (s = 2) else decide (o = 2)) = decide (a = 2))) := by
  fin_cases s <;> fin_cases o <;> fin_cases a <;> simp_all

private lemma coordTag_iff_aux (s o : Fin 4) :
    (match decide (s.val < 2), decide (o.val < 2) with
      | true, true => (0 : Fin 3)
      | false, false => 1
      | _, _ => 2) = 0 ↔ (s.val < 2 ∧ o.val < 2) := by
  fin_cases s <;> fin_cases o <;> decide

private lemma coordTag_iff_one_aux (s o : Fin 4) :
    (match decide (s.val < 2), decide (o.val < 2) with
      | true, true => (0 : Fin 3)
      | false, false => 1
      | _, _ => 2) = 1 ↔ (¬ s.val < 2 ∧ ¬ o.val < 2) := by
  fin_cases s <;> fin_cases o <;> decide

private lemma coordTag_iff_two_aux (s o : Fin 4) :
    (match decide (s.val < 2), decide (o.val < 2) with
      | true, true => (0 : Fin 3)
      | false, false => 1
      | _, _ => 2) = 2 ↔ (s.val < 2 ↔ ¬ o.val < 2) := by
  fin_cases s <;> fin_cases o <;> decide

private lemma left_half_coord_iff {π σ : Equiv.Perm (Fin 4)}
    (hπ : ∀ b, π b ≠ b) (hσ : ∀ b, σ b ≠ b)
    (a : Fin 4) (ha : a = 0 ∨ a = 1) (c : Fin 4 ⊕ Fin 4) :
    (∃ i : Fin 4, vertexCoord π σ a i = c) ↔
      (coordTag π σ c = 0 ∨
        (coordTag π σ c = 2 ∧ extLeftIsZero π σ c = decide (a = 0))) := by
  rw [coord_incident_iff, fin4_coordTag_left_aux _ _ a (coordOther_ne_coordSelf hπ hσ c) ha]
  unfold coordTag isLeftHalf extLeftIsZero
  rw [coordTag_iff_aux, coordTag_iff_two_aux]

private lemma right_half_coord_iff {π σ : Equiv.Perm (Fin 4)}
    (hπ : ∀ b, π b ≠ b) (hσ : ∀ b, σ b ≠ b)
    (a : Fin 4) (ha : a = 2 ∨ a = 3) (c : Fin 4 ⊕ Fin 4) :
    (∃ i : Fin 4, vertexCoord π σ a i = c) ↔
      (coordTag π σ c = 1 ∨
        (coordTag π σ c = 2 ∧ extRightIsTwo π σ c = decide (a = 2))) := by
  rw [coord_incident_iff, fin4_coordTag_right_aux _ _ a (coordOther_ne_coordSelf hπ hσ c) ha]
  unfold coordTag isLeftHalf extRightIsTwo
  rw [coordTag_iff_one_aux, coordTag_iff_two_aux]

private def boolSubSplitEquiv {α : Type*} (p : α → Bool) (S : Type*) :
    (α → S) ≃ ({x : α // p x = true} → S) × ({x : α // p x = false} → S) where
  toFun f := (fun x ↦ f x.1, fun x ↦ f x.1)
  invFun fg x := if hx : p x = true then fg.1 ⟨x, hx⟩
    else fg.2 ⟨x, Bool.eq_false_iff.mpr hx⟩
  left_inv f := funext fun x ↦ by dsimp only; split_ifs <;> rfl
  right_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
    (funext fun ⟨x, hx⟩ ↦ by simp [hx])
    (funext fun ⟨x, hx⟩ ↦ by simp [hx])

private lemma norm_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖f i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖g i‖ ^ 2) := by
  refine (le_trans (norm_sum_le s fun i ↦ f i * g i) ?_)
  simp_rw [norm_mul]
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖f i‖) (fun i ↦ ‖g i‖)

private def fourEntryEquiv (S : Type*) : (Fin 4 → S) ≃ (S × S) × (S × S) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun pq i := match i with
    | 0 => pq.1.1
    | 1 => pq.1.2
    | 2 => pq.2.1
    | 3 => pq.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private lemma sum_vertex_frob_eq {S : Type*} [Fintype S] (ξ : Matrix (S × S) (S × S) ℂ)
    {α : Type*} [Fintype α] [DecidableEq α] (emb : Fin 4 → α)
    (hinj : Function.Injective emb) (hsurj : Function.Surjective emb) :
    ∑ g : α → S, ‖ξ (g (emb 0), g (emb 1)) (g (emb 2), g (emb 3))‖ ^ 2 =
      ∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2 := by
  let eα : Fin 4 ≃ α := Equiv.ofBijective emb ⟨hinj, hsurj⟩
  let eCfg : (α → S) ≃ (S × S) × (S × S) :=
    (Equiv.arrowCongr eα (Equiv.refl S)).symm.trans (fourEntryEquiv S)
  rw [← Fintype.sum_prod_type (f := fun pq : (S × S) × (S × S) ↦ ‖ξ pq.1 pq.2‖ ^ 2)]
  exact Fintype.sum_equiv eCfg _ _ fun g ↦ rfl

private lemma eval_half_vertex_sq {S : Type*} [Fintype S] (ξ : Matrix (S × S) (S × S) ℂ)
    {π σ : Equiv.Perm (Fin 4)} (hπ : ∀ b, π b ≠ b) (hσ : ∀ b, σ b ≠ b)
    (a : Fin 4) (tagIn : Fin 3) (htag2 : tagIn ≠ 2)
    (pExt : Fin 4 ⊕ Fin 4 → Bool) (b : Bool)
    (hinc : ∀ c : Fin 4 ⊕ Fin 4,
      (∃ i : Fin 4, vertexCoord π σ a i = c) ↔
        (coordTag π σ c = tagIn ∨ (coordTag π σ c = 2 ∧ pExt c = b)))
    (mkCfg :
      ({c : {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = 2} // pExt c.1 = b} → S) →
        ({c : Fin 4 ⊕ Fin 4 // coordTag π σ c = tagIn} → S) → (Fin 4 ⊕ Fin 4 → S))
    (hIn : ∀ u z c (h : coordTag π σ c = tagIn), mkCfg u z c = z ⟨c, h⟩)
    (hExt : ∀ u z c (h2 : coordTag π σ c = 2) (hb : pExt c = b),
      mkCfg u z c = u ⟨⟨c, h2⟩, hb⟩) :
    ∑ u : {c : {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = 2} // pExt c.1 = b} → S,
      ∑ z : {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = tagIn} → S,
        ‖ξ (mkCfg u z (vertexCoord π σ a 0), mkCfg u z (vertexCoord π σ a 1))
          (mkCfg u z (vertexCoord π σ a 2), mkCfg u z (vertexCoord π σ a 3))‖ ^ 2 =
      ∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2 := by
  let CEb := {c : {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = 2} // pExt c.1 = b}
  let CIn := {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = tagIn}
  rw [← Fintype.sum_prod_type (f := fun p : (CEb → S) × (CIn → S) ↦
    ‖ξ (mkCfg p.1 p.2 (vertexCoord π σ a 0), mkCfg p.1 p.2 (vertexCoord π σ a 1))
      (mkCfg p.1 p.2 (vertexCoord π σ a 2), mkCfg p.1 p.2 (vertexCoord π σ a 3))‖ ^ 2)]
  let emb (i : Fin 4) : CEb ⊕ CIn :=
    if h : coordTag π σ (vertexCoord π σ a i) = tagIn then
      Sum.inr ⟨vertexCoord π σ a i, h⟩
    else
      have hh : coordTag π σ (vertexCoord π σ a i) = 2 ∧
          pExt (vertexCoord π σ a i) = b := by
        simpa [h] using (hinc (vertexCoord π σ a i)).mp ⟨i, rfl⟩
      Sum.inl ⟨⟨vertexCoord π σ a i, hh.1⟩, hh.2⟩
  have hinj : Function.Injective emb := fun i j hij ↦ vertexCoord_injective hπ hσ a <| by
    dsimp only [emb] at hij
    by_cases hi : coordTag π σ (vertexCoord π σ a i) = tagIn <;>
      by_cases hj : coordTag π σ (vertexCoord π σ a j) = tagIn
    · exact congrArg Subtype.val (by simpa [hi, hj] using hij)
    · exfalso; simp [hi, hj] at hij
    · exfalso; simp [hi, hj] at hij
    · exact congrArg (fun x : CEb ↦ x.1.1) (by simpa [hi, hj] using hij)
  have hsurj : Function.Surjective emb := by
    rintro (⟨⟨c, h2⟩, hb'⟩ | ⟨c, ht⟩)
    · obtain ⟨i, rfl⟩ := (hinc c).mpr (Or.inr ⟨h2, hb'⟩)
      have hne : coordTag π σ (vertexCoord π σ a i) ≠ tagIn := fun h ↦ htag2 (h.symm.trans h2)
      exact ⟨i, by simp [emb, hne]⟩
    · obtain ⟨i, rfl⟩ := (hinc c).mpr (Or.inl ht)
      exact ⟨i, by simp [emb, ht]⟩
  have hcoord (u : CEb → S) (z : CIn → S) (i : Fin 4) :
      mkCfg u z (vertexCoord π σ a i) =
        (Equiv.sumArrowEquivProdArrow CEb CIn S).symm (u, z) (emb i) := by
    by_cases ht : coordTag π σ (vertexCoord π σ a i) = tagIn
    · rw [hIn u z _ ht]; simp [emb, ht]
    · have hh : coordTag π σ (vertexCoord π σ a i) = 2 ∧
          pExt (vertexCoord π σ a i) = b := by
        simpa [ht] using (hinc (vertexCoord π σ a i)).mp ⟨i, rfl⟩
      rw [hExt u z _ hh.1 hh.2]; simp [emb, ht]
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow CEb CIn S).symm _
    (fun g ↦ ‖ξ (g (emb 0), g (emb 1)) (g (emb 2), g (emb 3))‖ ^ 2)
    fun ⟨u, z⟩ ↦ ?_).trans (sum_vertex_frob_eq ξ emb hinj hsurj)
  simp only [hcoord]

/-- **Loopless 4-vertex tensor-network Cauchy–Schwarz inequality**: for any bipartite matrix
`ξ : Matrix (S × S) (S × S) ℂ` and any two derangements `π, σ : Equiv.Perm (Fin 4)` (permutations
without fixed points), the contracted 4-copy tensor network is bounded in magnitude by the fourth
power of the Frobenius norm of `ξ`, i.e., `(∑ p, ∑ q, ‖ξ p q‖ ^ 2) ^ 2`. -/
theorem norm_sum_prod_derangement_le_frobenius_pow_four
    {S : Type*} [Fintype S] (ξ : Matrix (S × S) (S × S) ℂ)
    (π σ : Equiv.Perm (Fin 4)) (hπ : ∀ a, π a ≠ a) (hσ : ∀ a, σ a ≠ a) :
    ‖∑ x : Fin 4 → S, ∑ y : Fin 4 → S, ∏ a : Fin 4, ξ (x a, y a) (x (π a), y (σ a))‖ ≤
      (∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2) ^ 2 := by
  by_cases hS : IsEmpty S
  · have : IsEmpty (Fin 4 → S) := ⟨fun f ↦ hS.false (f 0)⟩
    have : IsEmpty (S × S) := ⟨fun p ↦ hS.false p.1⟩
    simp
  have : Nonempty S := not_isEmpty_iff.mp hS
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let C₀₁ := {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = 0}
  let C₂₃ := {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = 1}
  let CE := {c : Fin 4 ⊕ Fin 4 // coordTag π σ c = 2}
  let mergeCfg : (CE → S) → (C₀₁ → S) → (C₂₃ → S) → (Fin 4 ⊕ Fin 4 → S) :=
    fun zE z01 z23 c ↦
      if h0 : coordTag π σ c = 0 then z01 ⟨c, h0⟩
      else if h1 : coordTag π σ c = 1 then z23 ⟨c, h1⟩
      else zE ⟨c, by have := (coordTag π σ c).2; omega⟩
  let eSum : (Fin 4 → S) × (Fin 4 → S) ≃ (Fin 4 ⊕ Fin 4 → S) :=
    (Equiv.sumArrowEquivProdArrow (Fin 4) (Fin 4) S).symm
  let splitCfg : (Fin 4 ⊕ Fin 4 → S) ≃ (CE → S) × (C₀₁ → S) × (C₂₃ → S) :=
    { toFun := fun z ↦ (fun c ↦ z c.1, fun c ↦ z c.1, fun c ↦ z c.1)
      invFun := fun ⟨zE, z01, z23⟩ ↦ mergeCfg zE z01 z23
      left_inv := fun z ↦ funext fun c ↦ by dsimp only [mergeCfg]; split_ifs <;> rfl
      right_inv := fun ⟨zE, z01, z23⟩ ↦ Prod.ext
        (funext fun ⟨c, hc⟩ ↦ by dsimp only [mergeCfg]; simp [hc])
        (Prod.ext (funext fun ⟨c, hc⟩ ↦ by dsimp only [mergeCfg]; simp [hc])
          (funext fun ⟨c, hc⟩ ↦ by dsimp only [mergeCfg]; simp [hc])) }
  let d01 : C₀₁ → S := fun _ ↦ s₀
  let d23 : C₂₃ → S := fun _ ↦ s₀
  let fac (a : Fin 4) (z : Fin 4 ⊕ Fin 4 → S) : ℂ :=
    ξ (z (vertexCoord π σ a 0), z (vertexCoord π σ a 1))
      (z (vertexCoord π σ a 2), z (vertexCoord π σ a 3))
  have hfac_left (a : Fin 4) (ha : a = 0 ∨ a = 1) (zE : CE → S) (z01 : C₀₁ → S) (z23 : C₂₃ → S) :
      fac a (mergeCfg zE z01 z23) = fac a (mergeCfg zE z01 d23) := by
    have hcoord (i : Fin 4) :
        mergeCfg zE z01 z23 (vertexCoord π σ a i) = mergeCfg zE z01 d23 (vertexCoord π σ a i) := by
      have hmem := (left_half_coord_iff hπ hσ a ha (vertexCoord π σ a i)).mp ⟨i, rfl⟩
      have hnot1 : coordTag π σ (vertexCoord π σ a i) ≠ 1 := by
        rcases hmem with h0 | ⟨h2, _⟩ <;> omega
      dsimp only [mergeCfg]
      by_cases h0 : coordTag π σ (vertexCoord π σ a i) = 0 <;> simp [h0, hnot1]
    simp only [fac, hcoord]
  have hfac_right (a : Fin 4) (ha : a = 2 ∨ a = 3) (zE : CE → S) (z01 : C₀₁ → S) (z23 : C₂₃ → S) :
      fac a (mergeCfg zE z01 z23) = fac a (mergeCfg zE d01 z23) := by
    have hcoord (i : Fin 4) :
        mergeCfg zE z01 z23 (vertexCoord π σ a i) = mergeCfg zE d01 z23 (vertexCoord π σ a i) := by
      have hmem := (right_half_coord_iff hπ hσ a ha (vertexCoord π σ a i)).mp ⟨i, rfl⟩
      have hnot0 : coordTag π σ (vertexCoord π σ a i) ≠ 0 := by
        rcases hmem with h1 | ⟨h2, _⟩ <;> omega
      dsimp only [mergeCfg]; simp [hnot0]
    simp only [fac, hcoord]
  let G₀₁ (zE : CE → S) : ℂ :=
    ∑ z01 : C₀₁ → S, fac 0 (mergeCfg zE z01 d23) * fac 1 (mergeCfg zE z01 d23)
  let G₂₃ (zE : CE → S) : ℂ :=
    ∑ z23 : C₂₃ → S, fac 2 (mergeCfg zE d01 z23) * fac 3 (mergeCfg zE d01 z23)
  have hnet_eq :
      (∑ x : Fin 4 → S, ∑ y : Fin 4 → S, ∏ a : Fin 4, ξ (x a, y a) (x (π a), y (σ a))) =
        ∑ zE : CE → S, G₀₁ zE * G₂₃ zE := by
    rw [← Fintype.sum_prod_type (f := fun xy : (Fin 4 → S) × (Fin 4 → S) ↦
      ∏ a : Fin 4, ξ (xy.1 a, xy.2 a) (xy.1 (π a), xy.2 (σ a)))]
    refine (Fintype.sum_equiv (eSum.trans splitCfg) _
      (fun p ↦ (fac 0 (splitCfg.symm p) * fac 1 (splitCfg.symm p)) *
        (fac 2 (splitCfg.symm p) * fac 3 (splitCfg.symm p))) fun ⟨x, y⟩ ↦ ?_).trans ?_
    · rw [Fin.prod_univ_four]
      have hxy : splitCfg.symm (splitCfg (eSum (x, y))) = eSum (x, y) :=
        splitCfg.symm_apply_apply _
      simp only [Equiv.trans_apply, hxy, fac, vertexCoord, mul_assoc]; rfl
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun zE _ ↦ ?_
      rw [Fintype.sum_prod_type]
      dsimp only [G₀₁, G₂₃]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z01 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z23 _ ↦ ?_
      change (fac 0 (mergeCfg zE z01 z23) * fac 1 (mergeCfg zE z01 z23)) *
          (fac 2 (mergeCfg zE z01 z23) * fac 3 (mergeCfg zE z01 z23)) = _
      rw [hfac_left 0 (Or.inl rfl), hfac_left 1 (Or.inr rfl),
        hfac_right 2 (Or.inl rfl), hfac_right 3 (Or.inr rfl)]
  let F := ∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound_left : ∑ zE : CE → S, ‖G₀₁ zE‖ ^ 2 ≤ F ^ 2 := by
    have hcs (zE : CE → S) : ‖G₀₁ zE‖ ^ 2 ≤
        (∑ z01 : C₀₁ → S, ‖fac 0 (mergeCfg zE z01 d23)‖ ^ 2) *
          (∑ z01 : C₀₁ → S, ‖fac 1 (mergeCfg zE z01 d23)‖ ^ 2) := by
      have h1 := norm_sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun z01 : C₀₁ → S ↦ fac 0 (mergeCfg zE z01 d23))
        (fun z01 : C₀₁ → S ↦ fac 1 (mergeCfg zE z01 d23))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    refine (Finset.sum_le_sum fun zE _ ↦ hcs zE).trans ?_
    let pL : CE → Bool := fun c ↦ extLeftIsZero π σ c.1
    let eCE := boolSubSplitEquiv pL S
    let CE₀ := {c : CE // pL c = true}
    let CE₁ := {c : CE // pL c = false}
    let padE (u₀ : CE₀ → S) (u₁ : CE₁ → S) : CE → S := eCE.symm (u₀, u₁)
    have hfac0_indep (u₀ : CE₀ → S) (u₁ : CE₁ → S) (z01 : C₀₁ → S) :
        fac 0 (mergeCfg (padE u₀ u₁) z01 d23) =
          fac 0 (mergeCfg (padE u₀ (fun _ ↦ s₀)) z01 d23) := by
      have hcoord (i : Fin 4) :
          mergeCfg (padE u₀ u₁) z01 d23 (vertexCoord π σ 0 i) =
            mergeCfg (padE u₀ (fun _ ↦ s₀)) z01 d23 (vertexCoord π σ 0 i) := by
        have hmem := (left_half_coord_iff hπ hσ 0 (Or.inl rfl) (vertexCoord π σ 0 i)).mp ⟨i, rfl⟩
        rcases hmem with h0 | ⟨h2, hext⟩
        · dsimp only [mergeCfg]; simp [h0]
        · have hnot0 : coordTag π σ (vertexCoord π σ 0 i) ≠ 0 := by omega
          have hnot1 : coordTag π σ (vertexCoord π σ 0 i) ≠ 1 := by omega
          have hp : pL ⟨vertexCoord π σ 0 i, h2⟩ = true := by simpa [pL] using hext
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]
          simp [hnot0, hnot1, hp]
      simp only [fac, hcoord]
    have hfac1_indep (u₀ : CE₀ → S) (u₁ : CE₁ → S) (z01 : C₀₁ → S) :
        fac 1 (mergeCfg (padE u₀ u₁) z01 d23) =
          fac 1 (mergeCfg (padE (fun _ ↦ s₀) u₁) z01 d23) := by
      have hcoord (i : Fin 4) :
          mergeCfg (padE u₀ u₁) z01 d23 (vertexCoord π σ 1 i) =
            mergeCfg (padE (fun _ ↦ s₀) u₁) z01 d23 (vertexCoord π σ 1 i) := by
        have hmem := (left_half_coord_iff hπ hσ 1 (Or.inr rfl) (vertexCoord π σ 1 i)).mp ⟨i, rfl⟩
        rcases hmem with h0 | ⟨h2, hext⟩
        · dsimp only [mergeCfg]; simp [h0]
        · have hnot0 : coordTag π σ (vertexCoord π σ 1 i) ≠ 0 := by omega
          have hnot1 : coordTag π σ (vertexCoord π σ 1 i) ≠ 1 := by omega
          have hp : pL ⟨vertexCoord π σ 1 i, h2⟩ = false := by simpa [pL] using hext
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]
          simp [hnot0, hnot1, hp]
      simp only [fac, hcoord]
    have hsplit :
        (∑ zE : CE → S, (∑ z01 : C₀₁ → S, ‖fac 0 (mergeCfg zE z01 d23)‖ ^ 2) *
            (∑ z01 : C₀₁ → S, ‖fac 1 (mergeCfg zE z01 d23)‖ ^ 2)) =
          (∑ u₀ : CE₀ → S, ∑ z01 : C₀₁ → S, ‖fac 0 (mergeCfg (padE u₀ (fun _ ↦ s₀)) z01 d23)‖ ^ 2) *
            (∑ u₁ : CE₁ → S, ∑ z01 : C₀₁ → S,
              ‖fac 1 (mergeCfg (padE (fun _ ↦ s₀) u₁) z01 d23)‖ ^ 2) := by
      refine (Fintype.sum_equiv eCE _
        (fun p ↦ (∑ z01 : C₀₁ → S, ‖fac 0 (mergeCfg (padE p.1 p.2) z01 d23)‖ ^ 2) *
          (∑ z01 : C₀₁ → S, ‖fac 1 (mergeCfg (padE p.1 p.2) z01 d23)‖ ^ 2)) fun zE ↦ ?_).trans ?_
      · rw [show padE (eCE zE).1 (eCE zE).2 = zE from eCE.symm_apply_apply zE]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        congr 1
        · exact Finset.sum_congr rfl fun z01 _ ↦ by rw [hfac0_indep]
        · exact Finset.sum_congr rfl fun z01 _ ↦ by rw [hfac1_indep]
    have heval0 :
        (∑ u₀ : CE₀ → S, ∑ z01 : C₀₁ → S, ‖fac 0 (mergeCfg (padE u₀ (fun _ ↦ s₀)) z01 d23)‖ ^ 2) =
          F :=
      eval_half_vertex_sq ξ hπ hσ 0 0 (by decide) (extLeftIsZero π σ) true
        (left_half_coord_iff hπ hσ 0 (Or.inl rfl))
        (fun u₀ z01 ↦ mergeCfg (padE u₀ (fun _ ↦ s₀)) z01 d23)
        (fun u₀ z01 c h0 ↦ by dsimp only [mergeCfg]; simp [h0])
        (fun u₀ z01 c h2 hb ↦ by
          have h0 : coordTag π σ c ≠ 0 := by omega
          have h1 : coordTag π σ c ≠ 1 := by omega
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]; simp [h0, h1, pL, hb])
    have heval1 :
        (∑ u₁ : CE₁ → S, ∑ z01 : C₀₁ → S, ‖fac 1 (mergeCfg (padE (fun _ ↦ s₀) u₁) z01 d23)‖ ^ 2) =
          F :=
      eval_half_vertex_sq ξ hπ hσ 1 0 (by decide) (extLeftIsZero π σ) false
        (left_half_coord_iff hπ hσ 1 (Or.inr rfl))
        (fun u₁ z01 ↦ mergeCfg (padE (fun _ ↦ s₀) u₁) z01 d23)
        (fun u₁ z01 c h0 ↦ by dsimp only [mergeCfg]; simp [h0])
        (fun u₁ z01 c h2 hb ↦ by
          have h0 : coordTag π σ c ≠ 0 := by omega
          have h1 : coordTag π σ c ≠ 1 := by omega
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]; simp [h0, h1, pL, hb])
    rw [hsplit, heval0, heval1, sq]
  have hbound_right : ∑ zE : CE → S, ‖G₂₃ zE‖ ^ 2 ≤ F ^ 2 := by
    have hcs (zE : CE → S) : ‖G₂₃ zE‖ ^ 2 ≤
        (∑ z23 : C₂₃ → S, ‖fac 2 (mergeCfg zE d01 z23)‖ ^ 2) *
          (∑ z23 : C₂₃ → S, ‖fac 3 (mergeCfg zE d01 z23)‖ ^ 2) := by
      have h1 := norm_sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun z23 : C₂₃ → S ↦ fac 2 (mergeCfg zE d01 z23))
        (fun z23 : C₂₃ → S ↦ fac 3 (mergeCfg zE d01 z23))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    refine (Finset.sum_le_sum fun zE _ ↦ hcs zE).trans ?_
    let pR : CE → Bool := fun c ↦ extRightIsTwo π σ c.1
    let eCE := boolSubSplitEquiv pR S
    let CE₂ := {c : CE // pR c = true}
    let CE₃ := {c : CE // pR c = false}
    let padE (u₂ : CE₂ → S) (u₃ : CE₃ → S) : CE → S := eCE.symm (u₂, u₃)
    have hfac2_indep (u₂ : CE₂ → S) (u₃ : CE₃ → S) (z23 : C₂₃ → S) :
        fac 2 (mergeCfg (padE u₂ u₃) d01 z23) =
          fac 2 (mergeCfg (padE u₂ (fun _ ↦ s₀)) d01 z23) := by
      have hcoord (i : Fin 4) :
          mergeCfg (padE u₂ u₃) d01 z23 (vertexCoord π σ 2 i) =
            mergeCfg (padE u₂ (fun _ ↦ s₀)) d01 z23 (vertexCoord π σ 2 i) := by
        have hmem := (right_half_coord_iff hπ hσ 2 (Or.inl rfl) (vertexCoord π σ 2 i)).mp ⟨i, rfl⟩
        rcases hmem with h1 | ⟨h2, hext⟩
        · dsimp only [mergeCfg]; simp [h1]
        · have hnot0 : coordTag π σ (vertexCoord π σ 2 i) ≠ 0 := by omega
          have hnot1 : coordTag π σ (vertexCoord π σ 2 i) ≠ 1 := by omega
          have hp : pR ⟨vertexCoord π σ 2 i, h2⟩ = true := by simpa [pR] using hext
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]
          simp [hnot0, hnot1, hp]
      simp only [fac, hcoord]
    have hfac3_indep (u₂ : CE₂ → S) (u₃ : CE₃ → S) (z23 : C₂₃ → S) :
        fac 3 (mergeCfg (padE u₂ u₃) d01 z23) =
          fac 3 (mergeCfg (padE (fun _ ↦ s₀) u₃) d01 z23) := by
      have hcoord (i : Fin 4) :
          mergeCfg (padE u₂ u₃) d01 z23 (vertexCoord π σ 3 i) =
            mergeCfg (padE (fun _ ↦ s₀) u₃) d01 z23 (vertexCoord π σ 3 i) := by
        have hmem := (right_half_coord_iff hπ hσ 3 (Or.inr rfl) (vertexCoord π σ 3 i)).mp ⟨i, rfl⟩
        rcases hmem with h1 | ⟨h2, hext⟩
        · dsimp only [mergeCfg]; simp [h1]
        · have hnot0 : coordTag π σ (vertexCoord π σ 3 i) ≠ 0 := by omega
          have hnot1 : coordTag π σ (vertexCoord π σ 3 i) ≠ 1 := by omega
          have hp : pR ⟨vertexCoord π σ 3 i, h2⟩ = false := by simpa [pR] using hext
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]
          simp [hnot0, hnot1, hp]
      simp only [fac, hcoord]
    have hsplit :
        (∑ zE : CE → S, (∑ z23 : C₂₃ → S, ‖fac 2 (mergeCfg zE d01 z23)‖ ^ 2) *
            (∑ z23 : C₂₃ → S, ‖fac 3 (mergeCfg zE d01 z23)‖ ^ 2)) =
          (∑ u₂ : CE₂ → S, ∑ z23 : C₂₃ → S, ‖fac 2 (mergeCfg (padE u₂ (fun _ ↦ s₀)) d01 z23)‖ ^ 2) *
            (∑ u₃ : CE₃ → S, ∑ z23 : C₂₃ → S,
              ‖fac 3 (mergeCfg (padE (fun _ ↦ s₀) u₃) d01 z23)‖ ^ 2) := by
      refine (Fintype.sum_equiv eCE _
        (fun p ↦ (∑ z23 : C₂₃ → S, ‖fac 2 (mergeCfg (padE p.1 p.2) d01 z23)‖ ^ 2) *
          (∑ z23 : C₂₃ → S, ‖fac 3 (mergeCfg (padE p.1 p.2) d01 z23)‖ ^ 2)) fun zE ↦ ?_).trans ?_
      · rw [show padE (eCE zE).1 (eCE zE).2 = zE from eCE.symm_apply_apply zE]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₃ _ ↦ ?_
        congr 1
        · exact Finset.sum_congr rfl fun z23 _ ↦ by rw [hfac2_indep]
        · exact Finset.sum_congr rfl fun z23 _ ↦ by rw [hfac3_indep]
    have heval2 :
        (∑ u₂ : CE₂ → S, ∑ z23 : C₂₃ → S, ‖fac 2 (mergeCfg (padE u₂ (fun _ ↦ s₀)) d01 z23)‖ ^ 2) =
          F :=
      eval_half_vertex_sq ξ hπ hσ 2 1 (by decide) (extRightIsTwo π σ) true
        (right_half_coord_iff hπ hσ 2 (Or.inl rfl))
        (fun u₂ z23 ↦ mergeCfg (padE u₂ (fun _ ↦ s₀)) d01 z23)
        (fun u₂ z23 c h1 ↦ by dsimp only [mergeCfg]; simp [h1])
        (fun u₂ z23 c h2 hb ↦ by
          have h0 : coordTag π σ c ≠ 0 := by omega
          have h1 : coordTag π σ c ≠ 1 := by omega
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]; simp [h0, h1, pR, hb])
    have heval3 :
        (∑ u₃ : CE₃ → S, ∑ z23 : C₂₃ → S, ‖fac 3 (mergeCfg (padE (fun _ ↦ s₀) u₃) d01 z23)‖ ^ 2) =
          F :=
      eval_half_vertex_sq ξ hπ hσ 3 1 (by decide) (extRightIsTwo π σ) false
        (right_half_coord_iff hπ hσ 3 (Or.inr rfl))
        (fun u₃ z23 ↦ mergeCfg (padE (fun _ ↦ s₀) u₃) d01 z23)
        (fun u₃ z23 c h1 ↦ by dsimp only [mergeCfg]; simp [h1])
        (fun u₃ z23 c h2 hb ↦ by
          have h0 : coordTag π σ c ≠ 0 := by omega
          have h1 : coordTag π σ c ≠ 1 := by omega
          dsimp only [mergeCfg, padE, eCE, boolSubSplitEquiv]; simp [h0, h1, pR, hb])
    rw [hsplit, heval2, heval3, sq]
  rw [hnet_eq]
  calc ‖∑ zE : CE → S, G₀₁ zE * G₂₃ zE‖
      ≤ Real.sqrt (∑ zE : CE → S, ‖G₀₁ zE‖ ^ 2) * Real.sqrt (∑ zE : CE → S, ‖G₂₃ zE‖ ^ 2) :=
        norm_sum_mul_le_sqrt_mul_sqrt Finset.univ G₀₁ G₂₃
    _ ≤ Real.sqrt (F ^ 2) * Real.sqrt (F ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hbound_left) (Real.sqrt_le_sqrt hbound_right)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = F ^ 2 := by rw [Real.sqrt_sq hF_nn, sq]

end Papers.arxiv_2410_08322
