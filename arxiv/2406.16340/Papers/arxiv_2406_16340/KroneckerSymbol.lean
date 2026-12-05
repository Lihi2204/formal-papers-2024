module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. I. Krivoruchenko, "Eigenvectors in terms
   of reduced complements of minor determinants", arXiv:2406.16340 (v1),
   https://arxiv.org/abs/2406.16340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Generalized Kronecker Symbol, Antisymmetrization, and Cauchy–Binet Formula

This module formalizes the generalized Kronecker symbol, Levi-Civita symbol, tensor
antisymmetrization, minor determinants, contraction identities, and the generalized Cauchy–Binet
formula from Appendix A and Section 2 (Definition 2) of M. I. Krivoruchenko,
*Eigenvectors in terms of reduced complements of minor determinants* (`arXiv:2406.16340v1`).

## Main declarations

* `leviCivita`: the order-`n` Levi-Civita symbol on `Fin n → Fin n`.
* `genKronecker`: the generalized Kronecker symbol $\delta_{i_1 \ldots i_s}^{j_1 \ldots j_s}$
  defined as the determinant of the $s \times s$ Kronecker indicator matrix.
* `sum_leviCivita_mul_leviCivita`, `genKronecker_eq_inv_factorial_mul_sum_leviCivita`:
  Levi-Civita contraction representation (Appendix A, Definition 5, Eq. (A.1)).
* `antisymmetrize`, `antisymmetrize_of_alternating`: tensor antisymmetrization
  (Appendix A, Definition 6, Eq. (A.2)).
* `sum_genKronecker_append`, `sum_genKronecker_mul_genKronecker_double`,
  `sum_genKronecker_mul_genKronecker_left`: contraction identities
  (Appendix A, Remarks 5–7, Eqs. (A.3)–(A.5)).
* `minorDet`, `minorDet_eq_antisymmetrize`, `minorDet_eq_inv_factorial_mul_sum`,
  `minorDet_card_eq_genKronecker_mul_det`: minor determinant tensor
  (Section 2, Definition 2, Eqs. `\label{def 3}` and `\label{det}`).
* `generalized_cauchy_binet`, `cauchy_binet`: generalized and standard Cauchy–Binet formulas
  (Appendix A, Theorem 5 `\label{APP6}` and Corollary 3 `\label{APP7}`).

## Source correspondence

* `main.tex` (`arXiv:2406.16340v1`):
  Section 2 Definition 2;
  Appendix A Definition 5, Definition 6,
  Remarks 5–7, Theorem 5,
  Corollary 3.

## Formalization notes

None for the statements formalized in this module.
-/

namespace Papers.arxiv_2406_16340

open Matrix Equiv Finset

private lemma sign_mul_sign_int {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

private lemma descFactorial_mul_factorial_sub {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial,
    Nat.choose_mul_factorial_mul_factorial hk]

private lemma castAdd_ne_natAdd' {s k : ℕ} (a : Fin s) (b : Fin k) :
    Fin.castAdd k a ≠ Fin.natAdd s b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

public section

/-! ### Levi-Civita symbol -/

/-- The order-`n` Levi-Civita symbol $\epsilon_{i_1 \ldots i_n} \in \{-1, 0, 1\}$, equal to the
sign of the permutation determined by `i` when `i` is injective and `0` otherwise. -/
noncomputable def leviCivita {n : ℕ} (i : Fin n → Fin n) : ℤ :=
  if h : Function.Injective i then
    (Equiv.Perm.sign (Equiv.ofBijective i (Finite.injective_iff_bijective.mp h)) : ℤ)
  else 0

/-- Definitional expansion of `leviCivita`. -/
theorem leviCivita_def {n : ℕ} (i : Fin n → Fin n) :
    leviCivita i =
      if h : Function.Injective i then
        (Equiv.Perm.sign (Equiv.ofBijective i (Finite.injective_iff_bijective.mp h)) : ℤ)
      else 0 := by
  unfold leviCivita; rfl

/-- `leviCivita` vanishes on non-injective index tuples. -/
theorem leviCivita_eq_zero_of_not_injective {n : ℕ} {i : Fin n → Fin n}
    (hi : ¬ Function.Injective i) : leviCivita i = 0 := by
  simp [leviCivita_def, hi]

/-- On a permutation `σ : Equiv.Perm (Fin n)`, `leviCivita σ` equals `σ.sign`. -/
@[simp]
theorem leviCivita_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    leviCivita σ = (Equiv.Perm.sign σ : ℤ) := by
  have h : Equiv.ofBijective σ (Finite.injective_iff_bijective.mp σ.injective) = σ := by
    ext x; rfl
  simp [leviCivita_def, σ.injective, h]

/-- On the identity tuple, `leviCivita id = 1`. -/
@[simp]
theorem leviCivita_id (n : ℕ) : leviCivita (id : Fin n → Fin n) = 1 := by
  simpa using leviCivita_perm (1 : Equiv.Perm (Fin n))

/-- Right-composing by a permutation multiplies `leviCivita` by the permutation sign. -/
theorem leviCivita_comp_perm {n : ℕ} (i : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    leviCivita (i ∘ σ) = (Equiv.Perm.sign σ : ℤ) * leviCivita i := by
  by_cases hi : Function.Injective i
  · have hσi : Function.Injective (i ∘ σ) := hi.comp σ.injective
    have heq :
        Equiv.ofBijective (i ∘ σ) (Finite.injective_iff_bijective.mp hσi) =
          (Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)) * σ := by
      ext x; rfl
    simp only [leviCivita_def, hi, hσi, ↓reduceDIte, heq, map_mul, Units.val_mul, mul_comm]
  · have hσi : ¬ Function.Injective (i ∘ σ) := fun h ↦
      hi (by simpa [Function.comp_assoc] using h.comp σ.symm.injective)
    simp [leviCivita_def, hi, hσi]

/-- The square of `leviCivita i` is `1` if `i` is injective and `0` otherwise. -/
theorem leviCivita_mul_self {n : ℕ} (i : Fin n → Fin n) :
    leviCivita i * leviCivita i = if Function.Injective i then 1 else 0 := by
  by_cases hi : Function.Injective i
  · simp only [leviCivita_def, hi, ↓reduceDIte, ↓reduceIte]
    exact sign_mul_sign_int _
  · simp [leviCivita_def, hi]

/-! ### Generalized Kronecker symbol -/

/-- The generalized Kronecker symbol $\delta_{i_1 \ldots i_s}^{j_1 \ldots j_s} \in \{-1, 0, 1\}$,
defined as the determinant of the $s \times s$ Kronecker indicator matrix
$(\delta_{i_b}^{j_a})_{a,b}$. -/
def genKronecker {ι : Type*} [DecidableEq ι] {s : ℕ} (j i : Fin s → ι) : ℤ :=
  (Matrix.of fun a b : Fin s ↦ if j a = i b then (1 : ℤ) else 0).det

/-- Definitional expansion of `genKronecker`. -/
theorem genKronecker_def {ι : Type*} [DecidableEq ι] {s : ℕ} (j i : Fin s → ι) :
    genKronecker j i =
      (Matrix.of fun a b : Fin s ↦ if j a = i b then (1 : ℤ) else 0).det := by
  unfold genKronecker; rfl

/-- At order `0`, `genKronecker` equals `1`. -/
@[simp]
theorem genKronecker_zero {ι : Type*} [DecidableEq ι] (j i : Fin 0 → ι) :
    genKronecker j i = 1 := by
  simp [genKronecker_def]

/-- At order `1`, `genKronecker` reduces to the ordinary Kronecker delta. -/
@[simp]
theorem genKronecker_one {ι : Type*} [DecidableEq ι] (j i : Fin 1 → ι) :
    genKronecker j i = if j 0 = i 0 then 1 else 0 := by
  simp [genKronecker_def]

/-- Symmetry of the generalized Kronecker symbol under exchanging upper and lower index tuples. -/
theorem genKronecker_symm {ι : Type*} [DecidableEq ι] {s : ℕ} (j i : Fin s → ι) :
    genKronecker i j = genKronecker j i := by
  rw [genKronecker_def, genKronecker_def, ← Matrix.det_transpose]
  congr 1; ext a b; simp [eq_comm]

/-- Permuting the upper index tuple multiplies `genKronecker` by the permutation sign. -/
theorem genKronecker_comp_perm_left {ι : Type*} [DecidableEq ι] {s : ℕ}
    (j i : Fin s → ι) (σ : Equiv.Perm (Fin s)) :
    genKronecker (j ∘ σ) i = (Equiv.Perm.sign σ : ℤ) * genKronecker j i := by
  rw [genKronecker_def, genKronecker_def]
  have h : (Matrix.of fun a b : Fin s ↦ if (j ∘ σ) a = i b then (1 : ℤ) else 0) =
      (Matrix.of fun a b : Fin s ↦ if j a = i b then (1 : ℤ) else 0).submatrix σ id := by
    ext a b; rfl
  rw [h, Matrix.det_permute, Int.cast_id]

/-- Permuting the lower index tuple multiplies `genKronecker` by the permutation sign. -/
theorem genKronecker_comp_perm_right {ι : Type*} [DecidableEq ι] {s : ℕ}
    (j i : Fin s → ι) (σ : Equiv.Perm (Fin s)) :
    genKronecker j (i ∘ σ) = (Equiv.Perm.sign σ : ℤ) * genKronecker j i := by
  rw [genKronecker_symm, genKronecker_comp_perm_left, genKronecker_symm]

/-- Simultaneously permuting both upper and lower index tuples leaves `genKronecker` invariant. -/
theorem genKronecker_comp_perm_both {ι : Type*} [DecidableEq ι] {s : ℕ}
    (j i : Fin s → ι) (σ : Equiv.Perm (Fin s)) :
    genKronecker (j ∘ σ) (i ∘ σ) = genKronecker j i := by
  rw [genKronecker_comp_perm_left, genKronecker_comp_perm_right, ← mul_assoc,
    sign_mul_sign_int, one_mul]

/-- `genKronecker j i` vanishes whenever `j` is not injective. -/
theorem genKronecker_eq_zero_of_not_injective_left {ι : Type*} [DecidableEq ι] {s : ℕ}
    {j i : Fin s → ι} (hj : ¬ Function.Injective j) : genKronecker j i = 0 := by
  rw [Function.Injective] at hj; push Not at hj
  obtain ⟨a, b, hab, hne⟩ := hj
  rw [genKronecker_def]
  exact Matrix.det_zero_of_row_eq hne (by ext c; simp [hab])

/-- `genKronecker j i` vanishes whenever `i` is not injective. -/
theorem genKronecker_eq_zero_of_not_injective_right {ι : Type*} [DecidableEq ι] {s : ℕ}
    {j i : Fin s → ι} (hi : ¬ Function.Injective i) : genKronecker j i = 0 := by
  rw [genKronecker_symm]
  exact genKronecker_eq_zero_of_not_injective_left hi

/-- On an injective tuple, `genKronecker i i = 1`. -/
theorem genKronecker_self_of_injective {ι : Type*} [DecidableEq ι] {s : ℕ}
    {i : Fin s → ι} (hi : Function.Injective i) : genKronecker i i = 1 := by
  rw [genKronecker_def]
  have h : (Matrix.of fun a b : Fin s ↦ if i a = i b then (1 : ℤ) else 0) = 1 := by
    ext a b; simp [Matrix.one_apply, hi.eq_iff]
  rw [h, Matrix.det_one]

/-- Diagonal evaluation of `genKronecker`. -/
theorem genKronecker_self {ι : Type*} [DecidableEq ι] {s : ℕ} (i : Fin s → ι) :
    genKronecker i i = if Function.Injective i then 1 else 0 := by
  by_cases hi : Function.Injective i
  · simp [hi, genKronecker_self_of_injective hi]
  · simp [hi, genKronecker_eq_zero_of_not_injective_left hi]

/-- `genKronecker j i` vanishes if `j` and `i` have different ranges. -/
theorem genKronecker_eq_zero_of_range_ne {ι : Type*} [DecidableEq ι] {s : ℕ}
    {j i : Fin s → ι} (h : Set.range j ≠ Set.range i) : genKronecker j i = 0 := by
  have hex : (∃ x, x ∈ Set.range j ∧ x ∉ Set.range i) ∨
      (∃ x, x ∈ Set.range i ∧ x ∉ Set.range j) := by
    by_contra hc; push Not at hc
    exact h (Set.Subset.antisymm (fun x hx ↦ hc.1 x hx) (fun x hx ↦ hc.2 x hx))
  rcases hex with ⟨_, ⟨a, rfl⟩, hni⟩ | ⟨_, ⟨b, rfl⟩, hnj⟩
  · rw [genKronecker_def]
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun heq ↦ hni ⟨b, heq.symm⟩
  · rw [genKronecker_def]
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
    simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun heq ↦ hnj ⟨a, heq⟩

/-- On an injective tuple `j` and a permutation `σ`, `genKronecker j (j ∘ σ) = σ.sign`. -/
theorem genKronecker_eq_sign_of_comp {ι : Type*} [DecidableEq ι] {s : ℕ}
    {j : Fin s → ι} (hj : Function.Injective j) (σ : Equiv.Perm (Fin s)) :
    genKronecker j (j ∘ σ) = (Equiv.Perm.sign σ : ℤ) := by
  rw [genKronecker_comp_perm_right, genKronecker_self_of_injective hj, mul_one]

/-- Characterization of non-vanishing entries of `genKronecker`: both tuples are injective and
have the same range (equivalently, they are injective and coincide up to a permutation). -/
theorem genKronecker_ne_zero_iff {ι : Type*} [DecidableEq ι] {s : ℕ} {j i : Fin s → ι} :
    genKronecker j i ≠ 0 ↔
      Function.Injective j ∧ Function.Injective i ∧ Set.range j = Set.range i := by
  refine ⟨fun h ↦ ?_, fun ⟨hj, hi, hrange⟩ ↦ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · by_contra hc; exact h (genKronecker_eq_zero_of_not_injective_left hc)
    · by_contra hc; exact h (genKronecker_eq_zero_of_not_injective_right hc)
    · by_contra hc; exact h (genKronecker_eq_zero_of_range_ne hc)
  · have hbij : ∀ a : Fin s, ∃ b : Fin s, j b = i a := fun a ↦ by
      have : i a ∈ Set.range j := hrange ▸ Set.mem_range_self a
      exact this
    choose f hf using hbij
    have hfinj : Function.Injective f := fun a₁ a₂ hfa ↦ hi (by rw [← hf a₁, ← hf a₂, hfa])
    let σ : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hi_eq : i = j ∘ σ := funext fun a ↦ (hf a).symm
    rw [hi_eq, genKronecker_eq_sign_of_comp hj σ]
    exact Units.ne_zero _

/-- Composing both index tuples with an injective map preserves `genKronecker`. -/
theorem genKronecker_comp_injective {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {s : ℕ}
    {f : ι → κ} (hf : Function.Injective f) (j i : Fin s → ι) :
    genKronecker (f ∘ j) (f ∘ i) = genKronecker j i := by
  rw [genKronecker_def, genKronecker_def]
  congr 1; ext a b; simp [hf.eq_iff]

/-- Casting the order along an equality of natural numbers preserves `genKronecker`. -/
theorem genKronecker_cast {ι : Type*} [DecidableEq ι] {s t : ℕ} (h : s = t)
    (j i : Fin s → ι) :
    genKronecker (j ∘ Fin.cast h.symm) (i ∘ Fin.cast h.symm) = genKronecker j i := by
  subst h; rfl

/-- Block factorization of `genKronecker` on appended tuples when the upper left range is disjoint
from the lower right range. -/
theorem genKronecker_append_eq_mul_of_disjoint {ι : Type*} [DecidableEq ι] {s₁ s₂ : ℕ}
    {j₁ i₁ : Fin s₁ → ι} {j₂ i₂ : Fin s₂ → ι}
    (hdisj : Disjoint (Set.range j₁) (Set.range i₂)) :
    genKronecker (Fin.append j₁ j₂) (Fin.append i₁ i₂) =
      genKronecker j₁ i₁ * genKronecker j₂ i₂ := by
  rw [genKronecker_def, genKronecker_def, genKronecker_def]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have hblk :
      (Matrix.of fun a b : Fin (s₁ + s₂) ↦
          if Fin.append j₁ j₂ a = Fin.append i₁ i₂ b then (1 : ℤ) else 0).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (Matrix.of fun (a : Fin s₁) (b : Fin s₁) ↦ if j₁ a = i₁ b then (1 : ℤ) else 0)
        (0 : Matrix (Fin s₁) (Fin s₂) ℤ)
        (Matrix.of fun (a : Fin s₂) (b : Fin s₁) ↦ if j₂ a = i₁ b then (1 : ℤ) else 0)
        (Matrix.of fun (a : Fin s₂) (b : Fin s₂) ↦ if j₂ a = i₂ b then (1 : ℤ) else 0) := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl b => simp [finSumFinEquiv_apply_left]
      | inr b =>
        simp only [submatrix_apply, of_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right,
          fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [ite_eq_right_iff]
        intro heq
        exact False.elim (Set.disjoint_left.mp hdisj ⟨a, rfl⟩ ⟨b, heq.symm⟩)
    | inr a =>
      cases y with
      | inl b => simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      | inr b => simp [finSumFinEquiv_apply_right]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂]

/-- Full-order generalized Kronecker symbol equals the product of two Levi-Civita symbols. -/
theorem genKronecker_eq_leviCivita_mul {n : ℕ} (j i : Fin n → Fin n) :
    genKronecker j i = leviCivita j * leviCivita i := by
  by_cases hj : Function.Injective j
  · by_cases hi : Function.Injective i
    · let σj : Equiv.Perm (Fin n) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
      let σi : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
      have hj_eq : j = ⇑σj := rfl
      have hi_eq : i = ⇑σi := rfl
      have hj_id : (⇑σj : Fin n → Fin n) = id ∘ ⇑σj := rfl
      have hi_id : (⇑σi : Fin n → Fin n) = id ∘ ⇑σi := rfl
      rw [hj_eq, hi_eq, leviCivita_perm, leviCivita_perm]
      conv_lhs => rw [hj_id, hi_id]
      rw [genKronecker_comp_perm_left, genKronecker_comp_perm_right,
        genKronecker_self_of_injective Function.injective_id, mul_one]
    · rw [genKronecker_eq_zero_of_not_injective_right hi,
        leviCivita_eq_zero_of_not_injective hi, mul_zero]
  · rw [genKronecker_eq_zero_of_not_injective_left hj,
      leviCivita_eq_zero_of_not_injective hj, zero_mul]

/-- Factor-swap identity for full-order generalized Kronecker symbols on any finite index type:
$\delta_{i_1}^{j_1} \delta_{i_2}^{j_2} = \delta_{i_1}^{j_2} \delta_{i_2}^{j_1}$. -/
theorem genKronecker_mul_swap_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j₁ i₁ j₂ i₂ : Fin (Fintype.card ι) → ι) :
    genKronecker j₁ i₁ * genKronecker j₂ i₂ =
      genKronecker j₂ i₁ * genKronecker j₁ i₂ := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← genKronecker_comp_injective e.injective j₁ i₁,
    ← genKronecker_comp_injective e.injective j₂ i₂,
    ← genKronecker_comp_injective e.injective j₂ i₁,
    ← genKronecker_comp_injective e.injective j₁ i₂,
    genKronecker_eq_leviCivita_mul, genKronecker_eq_leviCivita_mul,
    genKronecker_eq_leviCivita_mul, genKronecker_eq_leviCivita_mul]
  ring

/-! ### Appendix A: Contraction identities and antisymmetrization -/

private lemma card_injective_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (k : ℕ) :
    (Finset.univ.filter fun m : Fin k → ι ↦
      Function.Injective m ∧ ∀ a, m a ∉ S).card =
      (Fintype.card ι - S.card).descFactorial k := by
  classical
  let T := (Finset.univ : Finset ι) \ S
  have hTcard : Fintype.card T = Fintype.card ι - S.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hbij :
      (Finset.univ.filter fun m : Fin k → ι ↦ Function.Injective m ∧ ∀ a, m a ∉ S).card =
        Fintype.card (Fin k ↪ T) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun (m : Fin k → ι) (hm : m ∈ Finset.univ.filter
          (fun m : Fin k → ι ↦ Function.Injective m ∧ ∀ a, m a ∉ S)) ↦
        ⟨fun a ↦ ⟨m a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.2 a⟩⟩,
          fun a b hab ↦ (Finset.mem_filter.mp hm).2.1 (congrArg Subtype.val hab)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ h ↦ funext fun a ↦ congrArg Subtype.val (DFunLike.congr_fun h a))
      (fun f _ ↦ ⟨fun a ↦ (f a).1, ?_, by ext a; rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun a b hab ↦ f.injective (Subtype.ext hab), fun a ↦ (Finset.mem_sdiff.mp (f a).2).2⟩
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, hTcard]

/-- **Appendix A, Remark 5 (Eq. (A.3), integer form)**: Contracting `k` upper and lower indices of
a generalized Kronecker symbol reduces its order and multiplies by `(card ι - s).descFactorial k`.
-/
theorem sum_genKronecker_append {ι : Type*} [Fintype ι] [DecidableEq ι] {s k : ℕ}
    (j i : Fin s → ι) :
    ∑ m : Fin k → ι, genKronecker (Fin.append j m) (Fin.append i m) =
      ((Fintype.card ι - s).descFactorial k : ℤ) * genKronecker j i := by
  by_cases hji : genKronecker j i = 0
  · rw [hji, mul_zero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_contra hne
    have h1 := genKronecker_ne_zero_iff.mp hne
    have hj_inj : Function.Injective j := fun a b hab ↦ by
      have := h1.1 (show Fin.append j m (Fin.castAdd k a) = Fin.append j m (Fin.castAdd k b) by
        simpa using hab)
      exact Fin.castAdd_injective s k this
    have hi_inj : Function.Injective i := fun a b hab ↦ by
      have := h1.2.1 (show Fin.append i m (Fin.castAdd k a) = Fin.append i m (Fin.castAdd k b) by
        simpa using hab)
      exact Fin.castAdd_injective s k this
    have hrange : Set.range j = Set.range i := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        have hmem : j a ∈ Set.range (Fin.append i m) := by
          rw [← h1.2.2]; exact ⟨Fin.castAdd k a, by simp⟩
        rcases hmem with ⟨c, hc⟩
        refine Fin.addCases (fun b hb ↦ ⟨b, by simpa using hb⟩) (fun b hb ↦ ?_) c hc
        exfalso
        simp only [Fin.append_right] at hb
        have hcol : Fin.append j m (Fin.castAdd k a) = Fin.append j m (Fin.natAdd s b) := by
          simp [hb]
        exact castAdd_ne_natAdd' a b (h1.1 hcol)
      · rintro ⟨a, rfl⟩
        have hmem : i a ∈ Set.range (Fin.append j m) := by
          rw [h1.2.2]; exact ⟨Fin.castAdd k a, by simp⟩
        rcases hmem with ⟨c, hc⟩
        refine Fin.addCases (fun b hb ↦ ⟨b, by simpa using hb⟩) (fun b hb ↦ ?_) c hc
        exfalso
        simp only [Fin.append_right] at hb
        have hcol : Fin.append i m (Fin.castAdd k a) = Fin.append i m (Fin.natAdd s b) := by
          simp [hb]
        exact castAdd_ne_natAdd' a b (h1.2.1 hcol)
    exact (genKronecker_ne_zero_iff.mpr ⟨hj_inj, hi_inj, hrange⟩) hji
  · obtain ⟨hj, _, _⟩ := genKronecker_ne_zero_iff.mp hji
    let S : Finset ι := Finset.univ.image j
    have hScard : S.card = s := by
      rw [Finset.card_image_of_injective _ hj, Finset.card_univ, Fintype.card_fin]
    have hterm : ∀ m : Fin k → ι,
        genKronecker (Fin.append j m) (Fin.append i m) =
          if Function.Injective m ∧ ∀ a, m a ∉ S then genKronecker j i else 0 := by
      intro m
      split_ifs with hm
      · have hdisj : Disjoint (Set.range j) (Set.range m) := by
          rw [Set.disjoint_left]
          rintro x ⟨a, rfl⟩ ⟨b, hb⟩
          exact hm.2 b (hb ▸ Finset.mem_image_of_mem j (Finset.mem_univ a))
        rw [genKronecker_append_eq_mul_of_disjoint hdisj,
          genKronecker_self_of_injective hm.1, mul_one]
      · by_contra hne
        obtain ⟨hjm_inj, _, _⟩ := genKronecker_ne_zero_iff.mp hne
        apply hm
        refine ⟨fun a b hab ↦ ?_, fun a ha ↦ ?_⟩
        · have := hjm_inj (show Fin.append j m (Fin.natAdd s a) =
              Fin.append j m (Fin.natAdd s b) by simpa using hab)
          exact Fin.natAdd_injective k s this
        · obtain ⟨b, _, hjb⟩ := Finset.mem_image.mp ha
          have := hjm_inj (show Fin.append j m (Fin.castAdd k b) =
              Fin.append j m (Fin.natAdd s a) by simpa using hjb)
          exact castAdd_ne_natAdd' b a this
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_injective_disjoint S k, hScard]

/-- **Appendix A, Remark 5 (Eq. (A.3), factorial-ratio form over a `ℚ`-algebra)**:
For $s \le p \le n$, contracting $p - s$ indices of $\delta$ gives
$\frac{(n-s)!}{(n-p)!} \delta_{i_1 \ldots i_s}^{j_1 \ldots j_s}$. -/
theorem sum_genKronecker_append_div_factorial {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] {s p : ℕ} (hsp : s ≤ p) (hp : p ≤ Fintype.card ι)
    (j i : Fin s → ι) :
    ∑ m : Fin (p - s) → ι, (genKronecker (Fin.append j m) (Fin.append i m) : R) =
      algebraMap ℚ R (((Fintype.card ι - s).factorial : ℚ) /
        ((Fintype.card ι - p).factorial : ℚ)) * (genKronecker j i : R) := by
  have hsum := congrArg (Int.cast (R := R)) (sum_genKronecker_append (k := p - s) j i)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hsum
  rw [hsum]
  congr 1
  have hdesc : (Fintype.card ι - s).descFactorial (p - s) * (Fintype.card ι - p).factorial =
      (Fintype.card ι - s).factorial := by
    have hsub : Fintype.card ι - s - (p - s) = Fintype.card ι - p := by omega
    rw [← hsub]
    exact descFactorial_mul_factorial_sub (by omega)
  have hpos : ((Fintype.card ι - p).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hq : ((Fintype.card ι - s).descFactorial (p - s) : ℚ) =
      ((Fintype.card ι - s).factorial : ℚ) / ((Fintype.card ι - p).factorial : ℚ) := by
    rw [eq_div_iff hpos]
    exact_mod_cast hdesc
  rw [← hq, map_natCast]

/-- Special case of Remark 5 contracting all remaining `card ι - s` indices. -/
theorem sum_genKronecker_append_card {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (j i : Fin s → ι) :
    ∑ m : Fin (Fintype.card ι - s) → ι, genKronecker (Fin.append j m) (Fin.append i m) =
      ((Fintype.card ι - s).factorial : ℤ) * genKronecker j i := by
  rw [sum_genKronecker_append, Nat.descFactorial_self]

/-- **Appendix A, Definition 5 (Eq. (A.1), integer form)**:
Contracting $n - s$ indices of two order-$n$ Levi-Civita symbols yields $(n-s)! \delta_i^j$. -/
theorem sum_leviCivita_mul_leviCivita {n s : ℕ} (hs : s ≤ n) (j i : Fin s → Fin n) :
    ∑ k : Fin (n - s) → Fin n,
      leviCivita (Fin.append j k ∘ Fin.cast (Nat.add_sub_of_le hs).symm) *
      leviCivita (Fin.append i k ∘ Fin.cast (Nat.add_sub_of_le hs).symm) =
      ((n - s).factorial : ℤ) * genKronecker j i := by
  have hterm : ∀ k : Fin (n - s) → Fin n,
      leviCivita (Fin.append j k ∘ Fin.cast (Nat.add_sub_of_le hs).symm) *
      leviCivita (Fin.append i k ∘ Fin.cast (Nat.add_sub_of_le hs).symm) =
        genKronecker (Fin.append j k) (Fin.append i k) := fun k ↦ by
    rw [← genKronecker_eq_leviCivita_mul, genKronecker_cast (Nat.add_sub_of_le hs)]
  simp_rw [hterm]
  have h := sum_genKronecker_append (ι := Fin n) (k := n - s) j i
  simpa [Fintype.card_fin, Nat.descFactorial_self] using h

/-- **Appendix A, Definition 5 (Eq. (A.1), `ℚ`-algebra form)**:
$\delta_{i_1 \ldots i_s}^{j_1 \ldots j_s} = \frac{1}{(n-s)!}
\sum_k \epsilon^{j_1 \ldots j_s k} \epsilon_{i_1 \ldots i_s k}$. -/
theorem genKronecker_eq_inv_factorial_mul_sum_leviCivita {R : Type*} [CommRing R] [Algebra ℚ R]
    {n s : ℕ} (hs : s ≤ n) (j i : Fin s → Fin n) :
    (genKronecker j i : R) =
      algebraMap ℚ R (((n - s).factorial : ℚ)⁻¹) *
        ∑ k : Fin (n - s) → Fin n,
          (leviCivita (Fin.append j k ∘ Fin.cast (Nat.add_sub_of_le hs).symm) : R) *
          (leviCivita (Fin.append i k ∘ Fin.cast (Nat.add_sub_of_le hs).symm) : R) := by
  have h := congrArg (Int.cast (R := R)) (sum_leviCivita_mul_leviCivita hs j i)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  rw [h, ← mul_assoc]
  have hne : ((n - s).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : algebraMap ℚ R (((n - s).factorial : ℚ)⁻¹) * ((n - s).factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hne, map_one]
  rw [h1, one_mul]

/-- **Appendix A, Definition 6 (Eq. (A.2))**: The antisymmetrized partner of an order-`s` tensor
$T_{i_1 \ldots i_s}$ is $T_{[i_1 \ldots i_s]} = \sum_j \delta_{i_1 \ldots i_s}^{j_1 \ldots j_s}
T_{j_1 \ldots j_s}$. -/
def antisymmetrize {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {s : ℕ}
    (T : (Fin s → ι) → R) (i : Fin s → ι) : R :=
  ∑ j : Fin s → ι, (genKronecker j i : R) * T j

/-- Definitional expansion of `antisymmetrize`. -/
theorem antisymmetrize_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {s : ℕ}
    (T : (Fin s → ι) → R) (i : Fin s → ι) :
    antisymmetrize T i = ∑ j : Fin s → ι, (genKronecker j i : R) * T j := by
  unfold antisymmetrize; rfl

/-- Antisymmetrizing an alternating order-`s` tensor multiplies it by `s!` (Appendix A,
comment after Definition 6). -/
theorem antisymmetrize_of_alternating {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {s : ℕ} {T : (Fin s → ι) → R}
    (hperm : ∀ (i : Fin s → ι) (σ : Equiv.Perm (Fin s)), T (i ∘ σ) = (Equiv.Perm.sign σ : R) * T i)
    (halt : ∀ i : Fin s → ι, ¬ Function.Injective i → T i = 0)
    (i : Fin s → ι) :
    antisymmetrize T i = (s.factorial : R) * T i := by
  rw [antisymmetrize_def]
  by_cases hi : Function.Injective i
  · have hfilt : ∑ j : Fin s → ι, (genKronecker j i : R) * T j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin s → ι ↦ genKronecker j i ≠ 0),
          (genKronecker j i : R) * T j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : genKronecker j i = 0 <;> simp [h]
    rw [hfilt]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin s → ι ↦ genKronecker j i ≠ 0),
          (genKronecker j i : R) * T j =
        ∑ σ : Equiv.Perm (Fin s), (genKronecker (i ∘ σ) i : R) * T (i ∘ σ) := by
      symm
      refine Finset.sum_bij (fun σ _ ↦ i ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro σ _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [genKronecker_comp_perm_left, genKronecker_self_of_injective hi, mul_one]
        exact Units.ne_zero _
      · intro σ₁ _ σ₂ _ h
        exact Equiv.ext fun a ↦ hi (congrFun h a)
      · intro j hj
        obtain ⟨hj_inj, _, hrange⟩ := genKronecker_ne_zero_iff.mp (Finset.mem_filter.mp hj).2
        have hex : ∀ a : Fin s, ∃ b : Fin s, i b = j a := fun a ↦ by
          have : j a ∈ Set.range i := hrange ▸ Set.mem_range_self a
          exact this
        choose f hf using hex
        have hfinj : Function.Injective f := fun a₁ a₂ hfa ↦
          hj_inj (by rw [← hf a₁, ← hf a₂, hfa])
        let σ : Equiv.Perm (Fin s) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        exact ⟨σ, Finset.mem_univ _, funext fun a ↦ hf a⟩
    rw [hbij]
    have hterm : ∀ σ : Equiv.Perm (Fin s),
        (genKronecker (i ∘ σ) i : R) * T (i ∘ σ) = T i := fun σ ↦ by
      rw [genKronecker_comp_perm_left, genKronecker_self_of_injective hi, mul_one,
        hperm i σ, ← mul_assoc]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
        rw [← Int.cast_mul, sign_mul_sign_int, Int.cast_one]
      rw [hsq, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  · rw [halt i hi, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [genKronecker_eq_zero_of_not_injective_right hi, Int.cast_zero, zero_mul]

/-- **Appendix A, Remark 7 (Eq. (A.5))**: Partial contraction of an order-`s` and an order-`(s+t)`
generalized Kronecker symbol multiplies by `s!`. -/
theorem sum_genKronecker_mul_genKronecker_left {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ℕ}
    (j₁ : Fin s → ι) (j₂ : Fin t → ι) (i : Fin (s + t) → ι) :
    ∑ k : Fin s → ι, genKronecker j₁ k * genKronecker (Fin.append k j₂) i =
      (s.factorial : ℤ) * genKronecker (Fin.append j₁ j₂) i := by
  have h := antisymmetrize_of_alternating (R := ℤ)
    (T := fun k : Fin s → ι ↦ genKronecker (Fin.append k j₂) i)
    (fun k σ ↦ by
      let σ' : Equiv.Perm (Fin (s + t)) :=
        Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ (Equiv.refl (Fin t)))
      have happ : Fin.append (k ∘ σ) j₂ = Fin.append k j₂ ∘ σ' := by
        ext x
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
        · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_apply_left]
        · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
            finSumFinEquiv_apply_right]
      have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
        simp [σ', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
      rw [happ, genKronecker_comp_perm_left, hsign]; rfl)
    (fun k hk ↦ genKronecker_eq_zero_of_not_injective_left fun hinj ↦
      hk fun a b hab ↦ Fin.castAdd_injective s t
        (hinj (show Fin.append k j₂ (Fin.castAdd t a) = Fin.append k j₂ (Fin.castAdd t b) by
          simpa using hab)))
    j₁
  rw [antisymmetrize_def] at h
  simpa [genKronecker_symm] using h

/-- **Appendix A, Remark 6 (Eq. (A.4), integer form)**: Double contraction of `s` covariant and
`s` contravariant indices in a product of generalized Kronecker symbols of order `s` and `s + t`.
-/
theorem sum_genKronecker_mul_genKronecker_double {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s t : ℕ} (j₂ i₂ : Fin t → ι) :
    ∑ j₁ : Fin s → ι, ∑ i₁ : Fin s → ι,
      genKronecker j₁ i₁ * genKronecker (Fin.append i₁ j₂) (Fin.append j₁ i₂) =
      (s.factorial : ℤ) * ((Fintype.card ι - t).descFactorial s : ℤ) * genKronecker j₂ i₂ := by
  have hinner : ∀ j₁ : Fin s → ι,
      ∑ i₁ : Fin s → ι,
        genKronecker j₁ i₁ * genKronecker (Fin.append i₁ j₂) (Fin.append j₁ i₂) =
      (s.factorial : ℤ) * genKronecker (Fin.append j₁ j₂) (Fin.append j₁ i₂) := fun j₁ ↦
    sum_genKronecker_mul_genKronecker_left j₁ j₂ (Fin.append j₁ i₂)
  simp_rw [hinner, ← Finset.mul_sum]
  have hswap : ∀ j₁ : Fin s → ι,
      genKronecker (Fin.append j₁ j₂) (Fin.append j₁ i₂) =
        genKronecker (Fin.append j₂ j₁) (Fin.append i₂ j₁) := fun j₁ ↦ by
    let e : Fin (t + s) ≃ Fin (s + t) :=
      finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin t) (Fin s)).trans finSumFinEquiv)
    have h1 : Fin.append j₂ j₁ = Fin.append j₁ j₂ ∘ e := by
      ext x
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
      · simp [e, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right]
      · simp [e, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left]
    have h2 : Fin.append i₂ j₁ = Fin.append j₁ i₂ ∘ e := by
      ext x
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
      · simp [e, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right]
      · simp [e, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left]
    rw [h1, h2]
    let σ : Equiv.Perm (Fin (s + t)) := (Fin.castOrderIso (Nat.add_comm s t)).toEquiv.trans e
    have he_eq : ∀ x, e x = σ (Fin.cast (Nat.add_comm t s) x) := fun x ↦ by simp [σ]
    have h1' : Fin.append j₁ j₂ ∘ e = (Fin.append j₁ j₂ ∘ σ) ∘ Fin.cast (Nat.add_comm t s) :=
      funext fun x ↦ congrArg (Fin.append j₁ j₂) (he_eq x)
    have h2' : Fin.append j₁ i₂ ∘ e = (Fin.append j₁ i₂ ∘ σ) ∘ Fin.cast (Nat.add_comm t s) :=
      funext fun x ↦ congrArg (Fin.append j₁ i₂) (he_eq x)
    rw [h1', h2', genKronecker_cast (Nat.add_comm s t), genKronecker_comp_perm_both]
  simp_rw [hswap, sum_genKronecker_append]
  ring

/-- **Appendix A, Remark 6 (Eq. (A.4), factorial-ratio form over a `ℚ`-algebra)**:
For $s \le p \le n$, double contraction gives
$s! \frac{(n - p + s)!}{(n - p)!} \delta_{i_{s+1}\ldots i_p}^{j_{s+1}\ldots j_p}$. -/
theorem sum_genKronecker_mul_genKronecker_double_div_factorial {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    {s p : ℕ} (hsp : s ≤ p) (hp : p ≤ Fintype.card ι) (j₂ i₂ : Fin (p - s) → ι) :
    ∑ j₁ : Fin s → ι, ∑ i₁ : Fin s → ι,
      (genKronecker j₁ i₁ : R) * (genKronecker (Fin.append i₁ j₂) (Fin.append j₁ i₂) : R) =
      (s.factorial : R) *
        algebraMap ℚ R (((Fintype.card ι - p + s).factorial : ℚ) /
          ((Fintype.card ι - p).factorial : ℚ)) * (genKronecker j₂ i₂ : R) := by
  have h := congrArg (Int.cast (R := R)) (sum_genKronecker_mul_genKronecker_double (s := s) j₂ i₂)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  rw [h]
  congr 2
  have hsub : Fintype.card ι - (p - s) = Fintype.card ι - p + s := by omega
  have hsub2 : Fintype.card ι - p + s - s = Fintype.card ι - p := by omega
  have hdesc : (Fintype.card ι - (p - s)).descFactorial s * (Fintype.card ι - p).factorial =
      (Fintype.card ι - p + s).factorial := by
    rw [hsub]
    have h0 := descFactorial_mul_factorial_sub (n := Fintype.card ι - p + s) (k := s) (by omega)
    rwa [hsub2] at h0
  have hpos : ((Fintype.card ι - p).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hq : ((Fintype.card ι - (p - s)).descFactorial s : ℚ) =
      ((Fintype.card ι - p + s).factorial : ℚ) / ((Fintype.card ι - p).factorial : ℚ) := by
    rw [eq_div_iff hpos]
    exact_mod_cast hdesc
  rw [← hq, map_natCast]

/-! ### Minor determinants (Section 2, Definition 2) and Cauchy–Binet (Appendix A, Theorem 5) -/

/-- **Section 2, Definition 2**: The order-`s` minor determinant tensor
$(\det \mathbf{A})_{i_1 \ldots i_s}^{j_1 \ldots j_s}$ of a matrix `A : Matrix m n R`,
defined as the determinant of the submatrix `A.submatrix j i`. -/
def minorDet {m n R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) : R :=
  (A.submatrix j i).det

/-- Definitional expansion of `minorDet`. -/
theorem minorDet_def {m n R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) :
    minorDet A j i = (A.submatrix j i).det := by
  unfold minorDet; rfl

/-- At order `0`, `minorDet` equals `1`. -/
@[simp]
theorem minorDet_zero {m n R : Type*} [CommRing R]
    (A : Matrix m n R) (j : Fin 0 → m) (i : Fin 0 → n) :
    minorDet A j i = 1 := by
  simp [minorDet_def]

/-- At order `1`, `minorDet` equals the matrix entry `A (j 0) (i 0)`. -/
@[simp]
theorem minorDet_one {m n R : Type*} [CommRing R]
    (A : Matrix m n R) (j : Fin 1 → m) (i : Fin 1 → n) :
    minorDet A j i = A (j 0) (i 0) := by
  simp [minorDet_def]

/-- Transposing a matrix swaps the row and column index tuples of `minorDet`. -/
theorem minorDet_transpose {m n R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) :
    minorDet Aᵀ i j = minorDet A j i := by
  rw [minorDet_def, minorDet_def, ← Matrix.det_transpose]
  rfl

/-- Permuting row indices multiplies `minorDet` by the permutation sign. -/
theorem minorDet_comp_perm_left {m n R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) (σ : Equiv.Perm (Fin s)) :
    minorDet A (j ∘ σ) i = (Equiv.Perm.sign σ : R) * minorDet A j i := by
  rw [minorDet_def, minorDet_def]
  have h : A.submatrix (j ∘ σ) i = (A.submatrix j i).submatrix σ id := rfl
  rw [h, Matrix.det_permute]

/-- Permuting column indices multiplies `minorDet` by the permutation sign. -/
theorem minorDet_comp_perm_right {m n R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) (σ : Equiv.Perm (Fin s)) :
    minorDet A j (i ∘ σ) = (Equiv.Perm.sign σ : R) * minorDet A j i := by
  rw [← minorDet_transpose, minorDet_comp_perm_left, minorDet_transpose]

/-- `minorDet A j i` vanishes when `j` is not injective. -/
theorem minorDet_eq_zero_of_not_injective_left {m n R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix m n R) {j : Fin s → m} (hj : ¬ Function.Injective j) (i : Fin s → n) :
    minorDet A j i = 0 := by
  rw [Function.Injective] at hj; push Not at hj
  obtain ⟨a, b, hab, hne⟩ := hj
  rw [minorDet_def]
  exact Matrix.det_zero_of_row_eq hne (by ext c; simp [hab])

/-- `minorDet A j i` vanishes when `i` is not injective. -/
theorem minorDet_eq_zero_of_not_injective_right {m n R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) {i : Fin s → n} (hi : ¬ Function.Injective i) :
    minorDet A j i = 0 := by
  rw [← minorDet_transpose]
  exact minorDet_eq_zero_of_not_injective_left Aᵀ hi j

/-- **Section 2, Definition 2 (first line of `\label{def 3}`)**:
$(\det \mathbf{A})_{i_1 \ldots i_s}^{j_1 \ldots j_s} = A_{[i_1}^{j_1} \cdots A_{i_s]}^{j_s} =
\sum_l \delta_{i_1 \ldots i_s}^{l_1 \ldots l_s} \prod_a A_{l_a}^{j_a}$. -/
theorem minorDet_eq_antisymmetrize {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {s : ℕ} (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) :
    minorDet A j i = antisymmetrize (fun l : Fin s → n ↦ ∏ a : Fin s, A (j a) (l a)) i := by
  rw [antisymmetrize_def]
  by_cases hi : Function.Injective i
  · rw [minorDet_def, Matrix.det_apply']
    have hfilt : ∑ l : Fin s → n, (genKronecker l i : R) * ∏ a : Fin s, A (j a) (l a) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin s → n ↦ genKronecker l i ≠ 0),
          (genKronecker l i : R) * ∏ a : Fin s, A (j a) (l a) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases h : genKronecker l i = 0 <;> simp [h]
    rw [hfilt]
    refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin s)) _ ↦ i ∘ ⇑σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [genKronecker_comp_perm_left, genKronecker_self_of_injective hi, mul_one]
      exact Units.ne_zero _
    · intro σ₁ _ σ₂ _ h
      have hinv : σ₁⁻¹ = σ₂⁻¹ := Equiv.ext fun a ↦ hi (congrFun h a)
      exact inv_injective hinv
    · intro l hl
      obtain ⟨hl_inj, _, hrange⟩ := genKronecker_ne_zero_iff.mp (Finset.mem_filter.mp hl).2
      have hex : ∀ a : Fin s, ∃ b : Fin s, i b = l a := fun a ↦ by
        have : l a ∈ Set.range i := hrange ▸ Set.mem_range_self a
        exact this
      choose f hf using hex
      have hfinj : Function.Injective f := fun a₁ a₂ hfa ↦
        hl_inj (by rw [← hf a₁, ← hf a₂, hfa])
      let τ : Equiv.Perm (Fin s) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      exact ⟨τ⁻¹, Finset.mem_univ _, funext fun a ↦ by simpa [τ] using hf a⟩
    · intro σ _
      rw [genKronecker_comp_perm_left, genKronecker_self_of_injective hi, mul_one,
        Equiv.Perm.sign_inv]
      congr 1
      simpa [Matrix.submatrix_apply] using
        (Fintype.prod_equiv σ (fun a ↦ A (j (σ a)) (i a)) (fun b ↦ A (j b) (i (σ⁻¹ b)))
          (fun a ↦ by simp))
  · rw [minorDet_eq_zero_of_not_injective_right A j hi]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [genKronecker_eq_zero_of_not_injective_right hi, Int.cast_zero, zero_mul]

/-- **Section 2, Definition 2 (second line of `\label{def 3}`, integer-scaled form)**:
$s! (\det \mathbf{A})_i^j = \sum_{k, l} \delta_k^j \delta_i^l \prod_a A_{l_a}^{k_a}$. -/
theorem factorial_mul_minorDet {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) :
    (s.factorial : R) * minorDet A j i =
      ∑ k : Fin s → m, ∑ l : Fin s → n,
        (genKronecker j k : R) * (genKronecker l i : R) * ∏ a : Fin s, A (k a) (l a) := by
  have h := antisymmetrize_of_alternating (T := fun k : Fin s → m ↦ minorDet A k i)
    (fun k σ ↦ minorDet_comp_perm_left A k i σ)
    (fun k hk ↦ minorDet_eq_zero_of_not_injective_left A hk i) j
  rw [← h, antisymmetrize_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [minorDet_eq_antisymmetrize, antisymmetrize_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [genKronecker_symm k j, mul_assoc]

/-- **Section 2, Definition 2 (second line of `\label{def 3}`, `ℚ`-algebra form)**:
$(\det \mathbf{A})_i^j = \frac{1}{s!} \sum_{k, l} \delta_k^j \delta_i^l \prod_a A_{l_a}^{k_a}$. -/
theorem minorDet_eq_inv_factorial_mul_sum {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] [Algebra ℚ R] {s : ℕ}
    (A : Matrix m n R) (j : Fin s → m) (i : Fin s → n) :
    minorDet A j i =
      algebraMap ℚ R ((s.factorial : ℚ)⁻¹) *
        ∑ k : Fin s → m, ∑ l : Fin s → n,
          (genKronecker j k : R) * (genKronecker l i : R) * ∏ a : Fin s, A (k a) (l a) := by
  rw [← factorial_mul_minorDet, ← mul_assoc]
  have hne : (s.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have h1 : algebraMap ℚ R ((s.factorial : ℚ)⁻¹) * (s.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hne, map_one]
  rw [h1, one_mul]

/-- **Section 2, Eq. `\label{det}`**: At full order `s = Fintype.card ι`,
$(\det \mathbf{A})_{i_1 \ldots i_n}^{j_1 \ldots j_n} =
\delta_{i_1 \ldots i_n}^{j_1 \ldots j_n} \det \mathbf{A}$. -/
theorem minorDet_card_eq_genKronecker_mul_det {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (j i : Fin (Fintype.card ι) → ι) :
    minorDet A j i = (genKronecker j i : R) * A.det := by
  by_cases hj : Function.Injective j
  · by_cases hi : Function.Injective i
    · let ej : Fin (Fintype.card ι) ≃ ι :=
        Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr
          ⟨hj, Fintype.card_fin _⟩)
      let ei : Fin (Fintype.card ι) ≃ ι :=
        Equiv.ofBijective i ((Fintype.bijective_iff_injective_and_card i).mpr
          ⟨hi, Fintype.card_fin _⟩)
      let σ : Equiv.Perm (Fin (Fintype.card ι)) := ei.trans ej.symm
      have hi_eq : i = j ∘ σ := funext fun a ↦ by
        change i a = ej (ej.symm (ei a))
        rw [ej.apply_symm_apply]; rfl
      rw [hi_eq, minorDet_comp_perm_right, genKronecker_eq_sign_of_comp hj σ]
      congr 1
      rw [minorDet_def]
      exact Matrix.det_submatrix_equiv_self ej A
    · rw [minorDet_eq_zero_of_not_injective_right A j hi,
        genKronecker_eq_zero_of_not_injective_right hi, Int.cast_zero, zero_mul]
  · rw [minorDet_eq_zero_of_not_injective_left A hj i,
      genKronecker_eq_zero_of_not_injective_left hj, Int.cast_zero, zero_mul]

/-- **Appendix A, Theorem 5 (`\label{APP6}`, Generalized Cauchy–Binet formula)**:
For a $p \times m$ matrix `A` and an $m \times q$ matrix `B`, the order-`s` minor determinant of
`A * B` equals the sum of products of matching order-`s` minors over all strictly increasing
index tuples `K : Fin s ↪o m` (equivalently unordered $s$-element subsets of `m`). -/
theorem generalized_cauchy_binet {p m q R : Type*} [Fintype m] [LinearOrder m] [CommRing R]
    {s : ℕ} (A : Matrix p m R) (B : Matrix m q R) (j : Fin s → p) (i : Fin s → q) :
    minorDet (A * B) j i =
      ∑ K : Fin s ↪o m, minorDet A j K * minorDet B K i := by
  rw [minorDet_def]
  have hsub : (A * B).submatrix j i = (A.submatrix j id) * (B.submatrix id i) := by
    ext a b; simp [Matrix.mul_apply]
  rw [hsub, Matrix.det_mul_eq_sum_orderEmb]
  rfl

/-- Unordered-subset (`Finset.powersetCard`) form of the generalized Cauchy–Binet formula
(Appendix A, Theorem 5), summing over all $s$-element subsets `K ⊆ Finset.univ`
via their canonical increasing enumeration `K.orderEmbOfFin`. -/
theorem generalized_cauchy_binet_powersetCard {p m q R : Type*} [Fintype m] [LinearOrder m]
    [CommRing R] {s : ℕ} (A : Matrix p m R) (B : Matrix m q R)
    (j : Fin s → p) (i : Fin s → q) :
    minorDet (A * B) j i =
      ∑ K ∈ (Finset.univ : Finset m).powersetCard s,
        if hK : K.card = s then
          minorDet A j (K.orderEmbOfFin hK) * minorDet B (K.orderEmbOfFin hK) i
        else 0 := by
  rw [generalized_cauchy_binet]
  refine Finset.sum_bij
    (fun (e : Fin s ↪o m) _ ↦ Finset.univ.map e.toEmbedding)
    (fun e _ ↦ by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simp⟩)
    (fun e₁ _ e₂ _ h ↦ by
      have h1 : (Finset.univ.map e₁.toEmbedding).orderEmbOfFin (by simp) = e₁ :=
        RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique (by simp)
          (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) e₁.strictMono).symm)
      have h2 : (Finset.univ.map e₂.toEmbedding).orderEmbOfFin (by simp) = e₂ :=
        RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique (by simp)
          (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) e₂.strictMono).symm)
      rw [← h1, ← h2]; congr 1)
    (fun K hK ↦ by
      have hcard : K.card = s := (Finset.mem_powersetCard.mp hK).2
      refine ⟨K.orderEmbOfFin hcard, Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      exact ⟨by rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem K hcard a,
        fun hx ↦ ⟨(K.orderIsoOfFin hcard).symm ⟨x, hx⟩, by
          change ((K.orderIsoOfFin hcard) ((K.orderIsoOfFin hcard).symm ⟨x, hx⟩) : m) = x
          simp⟩⟩)
    (fun e _ ↦ by
      have hcard : (Finset.univ.map e.toEmbedding).card = s := by simp
      have heq : (Finset.univ.map e.toEmbedding).orderEmbOfFin hcard = e :=
        RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique hcard
          (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) e.strictMono).symm)
      simp [hcard, heq])

/-- **Appendix A, Corollary 3 (`\label{APP7}`, The Cauchy–Binet formula)**:
For an $n \times m$ matrix `A` and an $m \times n$ matrix `B`,
$\det(\mathbf{A}\mathbf{B}) = \sum_{K \subseteq \{1,\ldots,m\}} (\det \mathbf{A})_K^{\Sigma_n}
(\det \mathbf{B})_{\Sigma_n}^K$. -/
theorem cauchy_binet {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (A * B).det = ∑ K : Fin n ↪o Fin m, minorDet A id K * minorDet B K id := by
  simpa [minorDet_def] using generalized_cauchy_binet A B id id

end

end Papers.arxiv_2406_16340
