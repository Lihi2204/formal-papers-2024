module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennett L. Dela Rosa, Juan Paolo C. Santos,
   "On commutators of unipotent matrices of index 2", arXiv:2409.13339,
   https://arxiv.org/abs/2409.13339, DOI: https://doi.org/10.1016/j.laa.2025.02.003. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Block
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Core Definitions for Unipotent Matrices and Block Direct Sums

Core definitions and APIs for Dela Rosa and Santos (2025), *On commutators of unipotent matrices
of index 2*: `IsUnipotentOfIndex`, `IsUnipotentCommutator`, `IsProdOfCommutators`,
`IsProdAtMostCommutators`, `IsProdAtMostUnipotents`, `blockDirectSum`, and `blockDiagConst`.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix

/-! ### 1. Unipotent matrices of index `k` -/

section UnipotentRing
variable {n k : ℕ} {R : Type*} [Ring R]

/-- `A` is unipotent of index `k` if `(A - 1) ^ k = 0` and `(A - 1) ^ (k - 1) ≠ 0`. -/
def IsUnipotentOfIndex (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (A - 1) ^ k = 0 ∧ (A - 1) ^ (k - 1) ≠ 0

theorem isUnipotentOfIndex_def (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsUnipotentOfIndex k A = ((A - 1) ^ k = 0 ∧ (A - 1) ^ (k - 1) ≠ 0) := by rfl
theorem isUnipotentOfIndex_iff {A : Matrix (Fin n) (Fin n) R} :
    IsUnipotentOfIndex k A ↔ (A - 1) ^ k = 0 ∧ (A - 1) ^ (k - 1) ≠ 0 := by rfl
theorem IsUnipotentOfIndex.one_le_index {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) : 1 ≤ k := by
  by_contra hk; obtain rfl : k = 0 := (by omega); exact hA.2 hA.1
theorem isUnipotentOfIndex_two_iff {A : Matrix (Fin n) (Fin n) R} :
    IsUnipotentOfIndex 2 A ↔ (A - 1) ^ 2 = 0 ∧ A ≠ 1 := by
  simp [isUnipotentOfIndex_iff, sub_eq_zero]
theorem IsUnipotentOfIndex.ne_one {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) (hk : 2 ≤ k) : A ≠ 1 :=
  fun h ↦ hA.2 (by rw [sub_eq_zero.mpr h, zero_pow (by omega)])
theorem IsUnipotentOfIndex.isNilpotent_sub_one {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) : IsNilpotent (A - 1) := ⟨k, hA.1⟩
private theorem geom_sum_ident {S : Type*} [Ring S] (x : S) (m : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range m, x ^ i = 1 - x ^ m ∧
      (∑ i ∈ Finset.range m, x ^ i) * (1 - x) = 1 - x ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2]
    exact ⟨by rw [sub_mul, one_mul, ← pow_succ']; abel,
      by rw [mul_sub, mul_one, ← pow_succ]; abel⟩

/-- Explicit `GL (Fin n) R` lift of a `U_k`-matrix via its Neumann series inverse. -/
def IsUnipotentOfIndex.toGL {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) : GL (Fin n) R where
  val := A
  inv := ∑ i ∈ Finset.range k, (-(A - 1)) ^ i
  val_inv := by
    conv_lhs => arg 1; rw [show A = 1 - (-(A - 1)) by abel]
    rw [(geom_sum_ident (-(A - 1)) k).1, neg_pow, hA.1, mul_zero, sub_zero]
  inv_val := by
    conv_lhs => arg 2; rw [show A = 1 - (-(A - 1)) by abel]
    rw [(geom_sum_ident (-(A - 1)) k).2, neg_pow, hA.1, mul_zero, sub_zero]

@[simp] theorem IsUnipotentOfIndex.coe_toGL {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) :
    ((hA.toGL : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = A := by rfl
theorem IsUnipotentOfIndex.toGL_inv_coe {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) : ((hA.toGL⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      ∑ i ∈ Finset.range k, (-(A - 1)) ^ i := by rfl
theorem IsUnipotentOfIndex.isUnit {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) : IsUnit A := hA.toGL.isUnit
theorem IsUnipotentOfIndex.one_le_dim {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentOfIndex k A) : 1 ≤ n := by
  by_contra hn; obtain rfl : n = 0 := (by omega); exact hA.2 (Subsingleton.elim _ _)
@[simp] theorem IsUnipotentOfIndex.inv_iff (u : GL (Fin n) R) :
    IsUnipotentOfIndex k (u⁻¹ : GL (Fin n) R).val ↔ IsUnipotentOfIndex k u.val := by
  have half (v : GL (Fin n) R) (m : ℕ) (h : (v.val - 1) ^ m = 0) :
      ((v⁻¹ : GL (Fin n) R).val - 1) ^ m = 0 := by
    have h1 : (v⁻¹ : GL (Fin n) R).val - 1 = (-v⁻¹.val) * (v.val - 1) := by
      rw [neg_mul, mul_sub, mul_one, v.inv_mul]; abel
    have h2 : Commute (-v⁻¹.val) (v.val - 1) := by
      rw [Commute, SemiconjBy, neg_mul, mul_neg, mul_sub, sub_mul, mul_one, one_mul,
        v.inv_mul, v.mul_inv]
    rw [h1, h2.mul_pow, h, mul_zero]
  have hz (m : ℕ) : ((u⁻¹ : GL (Fin n) R).val - 1) ^ m = 0 ↔ (u.val - 1) ^ m = 0 :=
    ⟨fun h ↦ by simpa using half u⁻¹ m h, half u m⟩
  simp only [isUnipotentOfIndex_iff, ne_eq, hz]
@[simp] theorem IsUnipotentOfIndex.conj_iff (P : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    IsUnipotentOfIndex k (P.val * A * P⁻¹.val) ↔ IsUnipotentOfIndex k A := by
  have hc (M : Matrix (Fin n) (Fin n) R) : P⁻¹.val * (P.val * M) = M := by
    rw [← mul_assoc, P.inv_mul, one_mul]
  have hp (m : ℕ) : (P.val * A * P⁻¹.val - 1) ^ m = P.val * (A - 1) ^ m * P⁻¹.val := by
    rw [show P.val * A * P⁻¹.val - 1 = P.val * (A - 1) * P⁻¹.val by simp [mul_sub, sub_mul]]
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ, pow_succ, ih]; simp [mul_assoc, hc]
  have hz (m : ℕ) : (P.val * A * P⁻¹.val - 1) ^ m = 0 ↔ (A - 1) ^ m = 0 := by
    rw [hp]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero, zero_mul]⟩
    simpa only [mul_zero, zero_mul, mul_assoc, hc, P.inv_mul, mul_one] using
      congrArg (fun M ↦ P⁻¹.val * M * P.val) h
  simp only [isUnipotentOfIndex_iff, ne_eq, hz]
theorem IsUnipotentOfIndex.of_isSimilar {A B : Matrix (Fin n) (Fin n) R}
    (hsim : IsSimilar A B) (hA : IsUnipotentOfIndex k A) : IsUnipotentOfIndex k B := by
  obtain ⟨P, rfl⟩ := isSimilar_iff.mp hsim; exact (IsUnipotentOfIndex.conj_iff P A).mpr hA
theorem IsUnipotentOfIndex.isSimilar_iff {A B : Matrix (Fin n) (Fin n) R}
    (hsim : IsSimilar A B) : IsUnipotentOfIndex k A ↔ IsUnipotentOfIndex k B :=
  ⟨fun h ↦ h.of_isSimilar hsim, fun h ↦ h.of_isSimilar hsim.symm⟩
end UnipotentRing

section UnipotentField
variable {n k : ℕ} {F : Type*} [Field F]
private theorem one_sub_charpoly_eq {A : Matrix (Fin n) (Fin n) F} (hk : (A - 1) ^ k = 0) :
    (1 - A).charpoly = Polynomial.X ^ n := by
  have heq : (1 - A).mulVecLin ^ k = ((1 - A) ^ k).mulVecLin :=
    (map_pow (Matrix.toLinAlgEquiv' (n := Fin n) (R := F)) (1 - A) k).symm
  have hnil : IsNilpotent ((1 - A).mulVecLin : Module.End F (Fin n → F)) := ⟨k, by
    rw [heq, show (1 - A) ^ k = 0 by rw [show 1 - A = -(A - 1) by abel, neg_pow, hk, mul_zero],
      Matrix.mulVecLin_zero]⟩
  have hcp := hnil.charpoly_eq_X_pow_finrank
  rwa [Matrix.charpoly_mulVecLin, Module.finrank_fin_fun] at hcp
theorem IsUnipotentOfIndex.det_eq_one {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) : A.det = 1 := by
  have h := congrArg (Polynomial.eval (1 : F)) (one_sub_charpoly_eq hA.1)
  rwa [Matrix.eval_charpoly, map_one, sub_sub_cancel, Polynomial.eval_X_pow, one_pow] at h
theorem IsUnipotentOfIndex.index_le_dim {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) : k ≤ n := by
  have hch := Matrix.aeval_self_charpoly (1 - A)
  rw [one_sub_charpoly_eq hA.1, map_pow, Polynomial.aeval_X] at hch
  have hAn : (A - 1) ^ n = 0 := by rw [show A - 1 = -(1 - A) by abel, neg_pow, hch, mul_zero]
  have hk1 : k - 1 < n := by
    by_contra hle
    exact hA.2 (by rw [show k - 1 = n + (k - 1 - n) by omega, pow_add, hAn, zero_mul])
  have := hA.one_le_index; omega
theorem IsUnipotentOfIndex.pos_of_le {m : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) (hm : m ≤ k) : m ≤ n := hm.trans hA.index_le_dim
theorem IsUnipotentOfIndex.two_le_dim {A : Matrix (Fin n) (Fin n) F}
    (hA : IsUnipotentOfIndex k A) (hk : 2 ≤ k) : 2 ≤ n := hA.pos_of_le hk
end UnipotentField

/-! ### 2. Unipotent commutators and bounded products -/

section CommutatorRing
variable {n k r s : ℕ} {R : Type*} [Ring R]

/-- `A` is a commutator of `U_k`-matrices if `A = X * Y * X⁻¹ * Y⁻¹` for `U_k`-units `X, Y`. -/
def IsUnipotentCommutator (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ X Y : GL (Fin n) R, IsUnipotentOfIndex k (X : Matrix (Fin n) (Fin n) R) ∧
    IsUnipotentOfIndex k (Y : Matrix (Fin n) (Fin n) R) ∧
      A = ((X * Y * X⁻¹ * Y⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)

theorem isUnipotentCommutator_def (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsUnipotentCommutator k A = (∃ X Y : GL (Fin n) R,
      IsUnipotentOfIndex k (X : Matrix (Fin n) (Fin n) R) ∧
        IsUnipotentOfIndex k (Y : Matrix (Fin n) (Fin n) R) ∧
          A = ((X * Y * X⁻¹ * Y⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) := by rfl
theorem isUnipotentCommutator_iff {A : Matrix (Fin n) (Fin n) R} :
    IsUnipotentCommutator k A ↔ ∃ X Y : GL (Fin n) R,
      IsUnipotentOfIndex k (X : Matrix (Fin n) (Fin n) R) ∧
        IsUnipotentOfIndex k (Y : Matrix (Fin n) (Fin n) R) ∧
          A = ((X * Y * X⁻¹ * Y⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by rfl
theorem IsUnipotentCommutator.isUnit {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUnipotentCommutator k A) : IsUnit A :=
  let ⟨X, Y, _, _, h⟩ := hA; h ▸ (X * Y * X⁻¹ * Y⁻¹).isUnit
theorem IsUnipotentCommutator.self_eq_one (X : GL (Fin n) R) :
    ((X * X * X⁻¹ * X⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [show (X * X * X⁻¹ * X⁻¹ : GL (Fin n) R) = 1 by
    rw [mul_assoc X X X⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel], Units.val_one]
theorem IsUnipotentOfIndex.one_isUnipotentCommutator {X : Matrix (Fin n) (Fin n) R}
    (hX : IsUnipotentOfIndex k X) : IsUnipotentCommutator k (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨hX.toGL, hX.toGL, hX, hX, (IsUnipotentCommutator.self_eq_one hX.toGL).symm⟩
theorem IsUnipotentCommutator.inv {u : GL (Fin n) R} (h : IsUnipotentCommutator k u.val) :
    IsUnipotentCommutator k (u⁻¹ : GL (Fin n) R).val := by
  obtain ⟨X, Y, hX, hY, hu⟩ := h; refine ⟨Y, X, hY, hX, congrArg Units.val ?_⟩
  rw [Units.ext hu]; simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
@[simp] theorem IsUnipotentCommutator.inv_iff (u : GL (Fin n) R) :
    IsUnipotentCommutator k (u⁻¹ : GL (Fin n) R).val ↔ IsUnipotentCommutator k u.val :=
  ⟨fun h ↦ by simpa using h.inv, IsUnipotentCommutator.inv⟩
theorem IsUnipotentCommutator.conj (P : GL (Fin n) R) {A : Matrix (Fin n) (Fin n) R}
    (h : IsUnipotentCommutator k A) : IsUnipotentCommutator k (P.val * A * P⁻¹.val) := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := h
  refine ⟨P * X * P⁻¹, P * Y * P⁻¹, (IsUnipotentOfIndex.conj_iff P X.val).mpr hX,
    (IsUnipotentOfIndex.conj_iff P Y.val).mpr hY, ?_⟩
  rw [show (P * X * P⁻¹) * (P * Y * P⁻¹) * (P * X * P⁻¹)⁻¹ * (P * Y * P⁻¹)⁻¹ =
    P * (X * Y * X⁻¹ * Y⁻¹) * P⁻¹ by simp [_root_.mul_inv_rev, mul_assoc]]
  simp only [Units.val_mul, mul_assoc]
@[simp] theorem IsUnipotentCommutator.conj_iff (P : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    IsUnipotentCommutator k (P.val * A * P⁻¹.val) ↔ IsUnipotentCommutator k A :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj P⁻¹, IsUnipotentCommutator.conj P⟩
theorem IsUnipotentCommutator.of_isSimilar {A B : Matrix (Fin n) (Fin n) R}
    (hsim : IsSimilar A B) (hA : IsUnipotentCommutator k A) : IsUnipotentCommutator k B := by
  obtain ⟨P, rfl⟩ := isSimilar_iff.mp hsim; exact hA.conj P

/-- `A` is a product of `r` commutators of `U_k`-matrices. -/
def IsProdOfCommutators (k r : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ cs : List (Matrix (Fin n) (Fin n) R),
    cs.length = r ∧ (∀ C ∈ cs, IsUnipotentCommutator k C) ∧ A = cs.prod

/-- `A` is a product of at most `r` commutators of `U_k`-matrices. -/
def IsProdAtMostCommutators (k r : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ t ≤ r, IsProdOfCommutators k t A

/-- `A` is a product of at most `m` `U_k`-matrices. -/
def IsProdAtMostUnipotents (k m : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ us : List (Matrix (Fin n) (Fin n) R),
    us.length ≤ m ∧ (∀ U ∈ us, IsUnipotentOfIndex k U) ∧ A = us.prod

theorem isProdOfCommutators_def (k r : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsProdOfCommutators k r A = (∃ cs : List (Matrix (Fin n) (Fin n) R),
      cs.length = r ∧ (∀ C ∈ cs, IsUnipotentCommutator k C) ∧ A = cs.prod) := by rfl
theorem isProdOfCommutators_iff {A : Matrix (Fin n) (Fin n) R} :
    IsProdOfCommutators k r A ↔ ∃ cs : List (Matrix (Fin n) (Fin n) R),
      cs.length = r ∧ (∀ C ∈ cs, IsUnipotentCommutator k C) ∧ A = cs.prod := by rfl
theorem isProdAtMostCommutators_def (k r : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsProdAtMostCommutators k r A = (∃ t ≤ r, IsProdOfCommutators k t A) := by rfl
theorem isProdAtMostCommutators_iff {A : Matrix (Fin n) (Fin n) R} :
    IsProdAtMostCommutators k r A ↔ ∃ t ≤ r, IsProdOfCommutators k t A := by rfl
theorem isProdAtMostUnipotents_def (k m : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsProdAtMostUnipotents k m A = (∃ us : List (Matrix (Fin n) (Fin n) R),
      us.length ≤ m ∧ (∀ U ∈ us, IsUnipotentOfIndex k U) ∧ A = us.prod) := by rfl
theorem isProdAtMostUnipotents_iff {m : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    IsProdAtMostUnipotents k m A ↔ ∃ us : List (Matrix (Fin n) (Fin n) R),
      us.length ≤ m ∧ (∀ U ∈ us, IsUnipotentOfIndex k U) ∧ A = us.prod := by rfl
private theorem list_prod_isUnit {P : Matrix (Fin n) (Fin n) R → Prop}
    (hP : ∀ C, P C → IsUnit C) (cs : List (Matrix (Fin n) (Fin n) R)) (hcs : ∀ C ∈ cs, P C) :
    IsUnit cs.prod := by
  induction cs with | nil => exact isUnit_one | cons C cs ih =>
    rw [List.prod_cons]
    exact (hP C (hcs C List.mem_cons_self)).mul (ih fun D hD ↦ hcs D (List.mem_cons_of_mem C hD))
theorem IsProdOfCommutators.isUnit {A : Matrix (Fin n) (Fin n) R}
    (hA : IsProdOfCommutators k r A) : IsUnit A :=
  let ⟨cs, _, hcs, h⟩ := hA; h ▸ list_prod_isUnit (fun _ h ↦ h.isUnit) cs hcs
theorem IsProdAtMostCommutators.isUnit {A : Matrix (Fin n) (Fin n) R}
    (hA : IsProdAtMostCommutators k r A) : IsUnit A := let ⟨_, _, ht⟩ := hA; ht.isUnit
theorem IsProdAtMostUnipotents.isUnit {A : Matrix (Fin n) (Fin n) R}
    (hA : IsProdAtMostUnipotents k r A) : IsUnit A :=
  let ⟨us, _, hus, h⟩ := hA; h ▸ list_prod_isUnit (fun _ h ↦ h.isUnit) us hus
theorem one_isProdOfCommutators_zero (k : ℕ) :
    IsProdOfCommutators k 0 (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
@[simp] theorem isProdOfCommutators_zero_iff {A : Matrix (Fin n) (Fin n) R} :
    IsProdOfCommutators k 0 A ↔ A = 1 :=
  ⟨fun ⟨cs, hlen, _, h⟩ ↦ by rw [h, List.length_eq_zero_iff.mp hlen, List.prod_nil],
    fun h ↦ h ▸ one_isProdOfCommutators_zero k⟩
@[simp] theorem isProdOfCommutators_one_iff {A : Matrix (Fin n) (Fin n) R} :
    IsProdOfCommutators k 1 A ↔ IsUnipotentCommutator k A := by
  refine ⟨fun ⟨cs, hlen, hcs, h⟩ ↦ ?_, fun h ↦ ⟨[A], rfl, fun C hC ↦ ?_, by simp⟩⟩
  · obtain ⟨C, rfl⟩ := List.length_eq_one_iff.mp hlen; simpa [h] using hcs C List.mem_cons_self
  · simpa [List.mem_singleton.mp hC] using h
theorem one_isProdAtMostCommutators (k r : ℕ) :
    IsProdAtMostCommutators k r (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨0, Nat.zero_le r, one_isProdOfCommutators_zero k⟩
@[simp] theorem isProdAtMostCommutators_zero_iff {A : Matrix (Fin n) (Fin n) R} :
    IsProdAtMostCommutators k 0 A ↔ A = 1 :=
  ⟨fun ⟨_, ht, hA⟩ ↦ isProdOfCommutators_zero_iff.mp (Nat.le_zero.mp ht ▸ hA),
    fun h ↦ h ▸ one_isProdAtMostCommutators k 0⟩
theorem isProdAtMostCommutators_mono (hrs : r ≤ s) {A : Matrix (Fin n) (Fin n) R}
    (hA : IsProdAtMostCommutators k r A) : IsProdAtMostCommutators k s A :=
  let ⟨t, ht, hAt⟩ := hA; ⟨t, ht.trans hrs, hAt⟩
theorem isProdOfCommutators_mul {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsProdOfCommutators k r A) (hB : IsProdOfCommutators k s B) :
    IsProdOfCommutators k (r + s) (A * B) := by
  obtain ⟨cs₁, hl₁, hc₁, rfl⟩ := hA; obtain ⟨cs₂, hl₂, hc₂, rfl⟩ := hB
  exact ⟨cs₁ ++ cs₂, by simp [hl₁, hl₂], fun C h ↦ (List.mem_append.mp h).elim (hc₁ C) (hc₂ C),
    by simp⟩
theorem isProdAtMostCommutators_mul {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsProdAtMostCommutators k r A) (hB : IsProdAtMostCommutators k s B) :
    IsProdAtMostCommutators k (r + s) (A * B) :=
  let ⟨t₁, ht₁, hAt₁⟩ := hA; let ⟨t₂, ht₂, hAt₂⟩ := hB
  ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, isProdOfCommutators_mul hAt₁ hAt₂⟩
private abbrev ListProdProp (P : Matrix (Fin n) (Fin n) R → Prop) (len : ℕ → Prop)
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ cs : List (Matrix (Fin n) (Fin n) R), len cs.length ∧ (∀ C ∈ cs, P C) ∧ A = cs.prod
private theorem list_prod_conj_iff {P : Matrix (Fin n) (Fin n) R → Prop} {len : ℕ → Prop}
    (hconj : ∀ Q : GL (Fin n) R, ∀ C, P C → P (Q.val * C * Q⁻¹.val))
    (Q : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    ListProdProp P len (Q.val * A * Q⁻¹.val) ↔ ListProdProp P len A := by
  have hdir (P₀ : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) (h : ListProdProp P len M) :
      ListProdProp P len (P₀.val * M * P₀⁻¹.val) := by
    obtain ⟨cs, hl, hcs, hm⟩ := h
    refine ⟨cs.map (fun C ↦ P₀.val * C * P₀⁻¹.val), by simpa using hl,
      fun _ hD ↦ let ⟨C, hC, h⟩ := List.mem_map.mp hD; h ▸ hconj P₀ C (hcs C hC), ?_⟩
    have hc (N : Matrix (Fin n) (Fin n) R) : P₀⁻¹.val * (P₀.val * N) = N := by
      rw [← mul_assoc, P₀.inv_mul, one_mul]
    rw [hm]; clear hm hl hcs; induction cs with | nil => simp | cons C cs ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ← ih]; simp [mul_assoc, hc]
  exact ⟨fun h ↦ by simpa [mul_assoc] using hdir Q⁻¹ (Q.val * A * Q⁻¹.val) h, hdir Q A⟩
private theorem list_prod_inv_iff {P : Matrix (Fin n) (Fin n) R → Prop} {len : ℕ → Prop}
    (hunit : ∀ C, P C → IsUnit C)
    (hinv : ∀ g : GL (Fin n) R, P g.val → P (g⁻¹ : GL (Fin n) R).val) (u : GL (Fin n) R) :
    ListProdProp P len (u⁻¹ : GL (Fin n) R).val ↔ ListProdProp P len u.val := by
  have hrev (cs : List (Matrix (Fin n) (Fin n) R)) : ∀ v : GL (Fin n) R,
      (∀ C ∈ cs, P C) → v.val = cs.prod → ∃ ds : List (Matrix (Fin n) (Fin n) R),
        ds.length = cs.length ∧ (∀ D ∈ ds, P D) ∧ (v⁻¹ : GL (Fin n) R).val = ds.prod := by
    induction cs with
    | nil => exact fun v _ hv ↦ ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil, by simpa using hv⟩
    | cons C cs ih =>
      intro v hcs hv; let g := (hunit C (hcs C List.mem_cons_self)).unit
      have hg : g.val = C := IsUnit.unit_spec _
      obtain ⟨ds, hl, hds, hp⟩ := ih (g⁻¹ * v) (fun D hD ↦ hcs D (List.mem_cons_of_mem C hD))
        (by rw [Units.val_mul, hv, List.prod_cons, ← hg, ← mul_assoc, g.inv_mul, one_mul])
      refine ⟨ds ++ [(g⁻¹ : GL (Fin n) R).val], by simp [hl], fun D hD ↦ ?_, ?_⟩
      · exact (List.mem_append.mp hD).elim (hds D) fun h ↦
          (List.mem_singleton.mp h) ▸ hinv g (hg ▸ hcs C List.mem_cons_self)
      · rw [List.prod_append, List.prod_singleton, ← hp,
          show v⁻¹ = (g⁻¹ * v)⁻¹ * g⁻¹ by simp [mul_assoc], Units.val_mul]
  have hdir (v : GL (Fin n) R) (hv : ListProdProp P len v.val) :
      ListProdProp P len (v⁻¹ : GL (Fin n) R).val :=
    let ⟨cs, hl, hcs, hp⟩ := hv; let ⟨ds, hl', hds, hdp⟩ := hrev cs v hcs hp
    ⟨ds, hl'.symm ▸ hl, hds, hdp⟩
  exact ⟨fun h ↦ by simpa using hdir u⁻¹ h, hdir u⟩
@[simp] theorem isProdOfCommutators_conj_iff (P : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    IsProdOfCommutators k r (P.val * A * P⁻¹.val) ↔ IsProdOfCommutators k r A :=
  list_prod_conj_iff (P := IsUnipotentCommutator k) (len := (· = r)) (fun Q _ h ↦ h.conj Q) P A
theorem isProdOfCommutators_of_isSimilar {A B : Matrix (Fin n) (Fin n) R}
    (hsim : IsSimilar A B) (hA : IsProdOfCommutators k r A) : IsProdOfCommutators k r B := by
  obtain ⟨P, rfl⟩ := isSimilar_iff.mp hsim; exact (isProdOfCommutators_conj_iff P A).mpr hA
@[simp] theorem isProdAtMostCommutators_conj_iff (P : GL (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) :
    IsProdAtMostCommutators k r (P.val * A * P⁻¹.val) ↔ IsProdAtMostCommutators k r A := by
  simp only [isProdAtMostCommutators_iff, isProdOfCommutators_conj_iff]
theorem isProdAtMostCommutators_of_isSimilar {A B : Matrix (Fin n) (Fin n) R}
    (hsim : IsSimilar A B) (hA : IsProdAtMostCommutators k r A) :
    IsProdAtMostCommutators k r B :=
  let ⟨t, ht, hAt⟩ := hA; ⟨t, ht, isProdOfCommutators_of_isSimilar hsim hAt⟩
@[simp] theorem isProdOfCommutators_inv_iff (u : GL (Fin n) R) :
    IsProdOfCommutators k r (u⁻¹ : GL (Fin n) R).val ↔ IsProdOfCommutators k r u.val :=
  list_prod_inv_iff (P := IsUnipotentCommutator k) (len := (· = r))
    (fun _ h ↦ h.isUnit) (fun _ h ↦ h.inv) u
@[simp] theorem isProdAtMostCommutators_inv_iff (u : GL (Fin n) R) :
    IsProdAtMostCommutators k r (u⁻¹ : GL (Fin n) R).val ↔ IsProdAtMostCommutators k r u.val := by
  simp only [isProdAtMostCommutators_iff, isProdOfCommutators_inv_iff]
theorem one_isProdAtMostUnipotents (k m : ℕ) :
    IsProdAtMostUnipotents k m (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨[], Nat.zero_le m, fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
theorem isProdAtMostUnipotents_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsProdAtMostUnipotents k m₁ A) :
    IsProdAtMostUnipotents k m₂ A := let ⟨us, hl, hus, hp⟩ := hA; ⟨us, hl.trans hm, hus, hp⟩
theorem isProdAtMostUnipotents_mul {m₁ m₂ : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsProdAtMostUnipotents k m₁ A) (hB : IsProdAtMostUnipotents k m₂ B) :
    IsProdAtMostUnipotents k (m₁ + m₂) (A * B) := by
  obtain ⟨us₁, hl₁, hu₁, rfl⟩ := hA; obtain ⟨us₂, hl₂, hu₂, rfl⟩ := hB
  exact ⟨us₁ ++ us₂, by simpa using Nat.add_le_add hl₁ hl₂,
    fun U h ↦ (List.mem_append.mp h).elim (hu₁ U) (hu₂ U), by simp⟩
@[simp] theorem isProdAtMostUnipotents_conj_iff (P : GL (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) :
    IsProdAtMostUnipotents k r (P.val * A * P⁻¹.val) ↔ IsProdAtMostUnipotents k r A :=
  list_prod_conj_iff (P := IsUnipotentOfIndex k) (len := (· ≤ r))
    (fun Q U h ↦ (IsUnipotentOfIndex.conj_iff Q U).mpr h) P A
theorem isProdAtMostUnipotents_of_isSimilar {A B : Matrix (Fin n) (Fin n) R}
    (hsim : IsSimilar A B) (hA : IsProdAtMostUnipotents k r A) :
    IsProdAtMostUnipotents k r B := by
  obtain ⟨P, rfl⟩ := isSimilar_iff.mp hsim; exact (isProdAtMostUnipotents_conj_iff P A).mpr hA
@[simp] theorem isProdAtMostUnipotents_inv_iff (u : GL (Fin n) R) :
    IsProdAtMostUnipotents k r (u⁻¹ : GL (Fin n) R).val ↔ IsProdAtMostUnipotents k r u.val :=
  list_prod_inv_iff (P := IsUnipotentOfIndex k) (len := (· ≤ r))
    (fun _ h ↦ h.isUnit) (fun g h ↦ (IsUnipotentOfIndex.inv_iff g).mpr h) u
end CommutatorRing

section CommutatorDet
variable {n k r : ℕ}
private theorem list_prod_det_eq_one {S : Type*} [CommRing S]
    {P : Matrix (Fin n) (Fin n) S → Prop} (hP : ∀ C, P C → C.det = 1)
    (cs : List (Matrix (Fin n) (Fin n) S)) (hcs : ∀ C ∈ cs, P C) : cs.prod.det = 1 := by
  induction cs with | nil => simp | cons C cs ih =>
    rw [List.prod_cons, Matrix.det_mul, hP C (hcs C List.mem_cons_self),
      ih fun D hD ↦ hcs D (List.mem_cons_of_mem C hD), one_mul]
theorem IsUnipotentCommutator.det_eq_one {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnipotentCommutator k A) : A.det = 1 := by
  obtain ⟨X, Y, _, _, rfl⟩ := hA
  refine congrArg Units.val (show GeneralLinearGroup.det (X * Y * X⁻¹ * Y⁻¹) = 1 by
    simp only [map_mul, map_inv]
    rw [mul_assoc (GeneralLinearGroup.det X), mul_comm (GeneralLinearGroup.det Y),
      ← mul_assoc (GeneralLinearGroup.det X), mul_inv_cancel, one_mul, mul_inv_cancel])
theorem IsProdOfCommutators.det_eq_one {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsProdOfCommutators k r A) : A.det = 1 :=
  let ⟨cs, _, hcs, h⟩ := hA; h ▸ list_prod_det_eq_one (fun _ h ↦ h.det_eq_one) cs hcs
theorem IsProdAtMostCommutators.det_eq_one {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsProdAtMostCommutators k r A) : A.det = 1 :=
  let ⟨_, _, ht⟩ := hA; ht.det_eq_one
theorem IsProdAtMostUnipotents.det_eq_one {F : Type*} [Field F] {A : Matrix (Fin n) (Fin n) F}
    (hA : IsProdAtMostUnipotents k r A) : A.det = 1 :=
  let ⟨us, _, hus, h⟩ := hA; h ▸ list_prod_det_eq_one (fun _ h ↦ h.det_eq_one) us hus
end CommutatorDet

/-! ### 3. Block direct sums and uniform block-diagonal matrices -/

section BlockZero
variable {m n : ℕ} {R : Type*} [Zero R]

/-- Block direct sum `A ⊕ B` of two square matrices over `Fin (m + n)`. -/
def blockDirectSum (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv

theorem blockDirectSum_def (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    blockDirectSum A B =
      (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv := by rfl
theorem blockDirectSum_apply (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (i j : Fin (m + n)) : blockDirectSum A B i j =
      Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl
@[simp] theorem blockDirectSum_apply_castAdd_castAdd (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (i j : Fin m) :
    blockDirectSum A B (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp [blockDirectSum_apply]
@[simp] theorem blockDirectSum_apply_castAdd_natAdd (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (i : Fin m) (j : Fin n) :
    blockDirectSum A B (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by simp [blockDirectSum_apply]
@[simp] theorem blockDirectSum_apply_natAdd_castAdd (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (i : Fin n) (j : Fin m) :
    blockDirectSum A B (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by simp [blockDirectSum_apply]
@[simp] theorem blockDirectSum_apply_natAdd_natAdd (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    blockDirectSum A B (Fin.natAdd m i) (Fin.natAdd m j) = B i j := by simp [blockDirectSum_apply]
@[simp] theorem blockDirectSum_zero :
    blockDirectSum (0 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  rw [blockDirectSum_def]; simp [Matrix.fromBlocks_zero]
@[simp] theorem blockDirectSum_eq_zero_iff (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : blockDirectSum A B = 0 ↔ A = 0 ∧ B = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ hA ▸ hB ▸ blockDirectSum_zero⟩
  · ext i j; simpa using congrFun (congrFun h (Fin.castAdd n i)) (Fin.castAdd n j)
  · ext i j; simpa using congrFun (congrFun h (Fin.natAdd m i)) (Fin.natAdd m j)
end BlockZero

section BlockAdd
variable {m n : ℕ}
@[simp] theorem blockDirectSum_add {R : Type*} [AddMonoid R] (A₁ A₂ : Matrix (Fin m) (Fin m) R)
    (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    blockDirectSum (A₁ + A₂) (B₁ + B₂) = blockDirectSum A₁ B₁ + blockDirectSum A₂ B₂ := by
  ext i j; obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
@[simp] theorem blockDirectSum_trace {R : Type*} [AddCommMonoid R] (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : (blockDirectSum A B).trace = A.trace + B.trace := by
  change ∑ i : Fin (m + n), blockDirectSum A B i i = (∑ i, A i i) + (∑ j, B j j)
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
@[simp] theorem blockDirectSum_sub {R : Type*} [AddGroup R] (A₁ A₂ : Matrix (Fin m) (Fin m) R)
    (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    blockDirectSum (A₁ - A₂) (B₁ - B₂) = blockDirectSum A₁ B₁ - blockDirectSum A₂ B₂ := by
  ext i j; obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
end BlockAdd

section BlockSemiring
variable {m n p : ℕ} {R : Type*} [Semiring R]
@[simp] theorem blockDirectSum_one :
    blockDirectSum (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [blockDirectSum_def, Matrix.fromBlocks_one, Matrix.reindex_apply,
    Matrix.submatrix_one _ finSumFinEquiv.symm.injective]
@[simp] theorem blockDirectSum_mul (A₁ A₂ : Matrix (Fin m) (Fin m) R)
    (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    blockDirectSum (A₁ * A₂) (B₁ * B₂) = blockDirectSum A₁ B₁ * blockDirectSum A₂ B₂ := by
  rw [blockDirectSum_def, blockDirectSum_def, blockDirectSum_def,
    show Matrix.fromBlocks (A₁ * A₂) 0 0 (B₁ * B₂) =
      Matrix.fromBlocks A₁ 0 0 B₁ * Matrix.fromBlocks A₂ 0 0 B₂ by
        rw [Matrix.fromBlocks_multiply]; simp]
  exact (Matrix.reindexRingEquiv R finSumFinEquiv).map_mul _ _
@[simp] theorem blockDirectSum_pow (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (t : ℕ) : blockDirectSum (A ^ t) (B ^ t) = (blockDirectSum A B) ^ t := by
  induction t with | zero => simp | succ t ih => simp only [pow_succ, ← ih, blockDirectSum_mul]

/-- Lift units in `GL (Fin m) R` and `GL (Fin n) R` to `GL (Fin (m + n)) R`. -/
def blockDirectSum_toGL (X : GL (Fin m) R) (Y : GL (Fin n) R) : GL (Fin (m + n)) R where
  val := blockDirectSum X.val Y.val
  inv := blockDirectSum X⁻¹.val Y⁻¹.val
  val_inv := by rw [← blockDirectSum_mul, X.mul_inv, Y.mul_inv, blockDirectSum_one]
  inv_val := by rw [← blockDirectSum_mul, X.inv_mul, Y.inv_mul, blockDirectSum_one]

@[simp] theorem coe_blockDirectSum_toGL (X : GL (Fin m) R) (Y : GL (Fin n) R) :
    ((blockDirectSum_toGL X Y : GL (Fin (m + n)) R) : Matrix (Fin (m + n)) (Fin (m + n)) R) =
      blockDirectSum X.val Y.val := by rfl
theorem blockDirectSum_inv_coe (X : GL (Fin m) R) (Y : GL (Fin n) R) :
    (((blockDirectSum_toGL X Y)⁻¹ : GL (Fin (m + n)) R) :
        Matrix (Fin (m + n)) (Fin (m + n)) R) = blockDirectSum X⁻¹.val Y⁻¹.val := by rfl
@[simp] theorem blockDirectSum_toGL_one :
    blockDirectSum_toGL (1 : GL (Fin m) R) (1 : GL (Fin n) R) = 1 := Units.ext (by simp)
@[simp] theorem blockDirectSum_toGL_mul (X₁ X₂ : GL (Fin m) R) (Y₁ Y₂ : GL (Fin n) R) :
    blockDirectSum_toGL (X₁ * X₂) (Y₁ * Y₂) =
      blockDirectSum_toGL X₁ Y₁ * blockDirectSum_toGL X₂ Y₂ := Units.ext (by simp)
@[simp] theorem blockDirectSum_toGL_inv (X : GL (Fin m) R) (Y : GL (Fin n) R) :
    (blockDirectSum_toGL X Y)⁻¹ = blockDirectSum_toGL X⁻¹ Y⁻¹ := Units.ext (by rfl)
theorem isSimilar_blockDirectSum {A A' : Matrix (Fin m) (Fin m) R}
    {B B' : Matrix (Fin n) (Fin n) R} (hA : IsSimilar A A') (hB : IsSimilar B B') :
    IsSimilar (blockDirectSum A B) (blockDirectSum A' B') := by
  obtain ⟨P, rfl⟩ := isSimilar_iff.mp hA; obtain ⟨Q, rfl⟩ := isSimilar_iff.mp hB
  refine isSimilar_iff.mpr ⟨blockDirectSum_toGL P Q, ?_⟩
  change blockDirectSum P.val Q.val * blockDirectSum A B * blockDirectSum P.inv Q.inv = _
  rw [← blockDirectSum_mul, ← blockDirectSum_mul]
theorem blockDirectSum_comm_isSimilar (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : IsSimilar (blockDirectSum A B)
      ((blockDirectSum B A).reindex (finCongr (Nat.add_comm n m))
        (finCongr (Nat.add_comm n m))) := by
  let e : Fin n ⊕ Fin m ≃ Fin (m + n) := finSumFinEquiv.trans (finCongr (Nat.add_comm n m))
  let π : Fin (m + n) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin n)).trans e)
  have hre : (blockDirectSum A B).reindex π π = (blockDirectSum B A).reindex
      (finCongr (Nat.add_comm n m)) (finCongr (Nat.add_comm n m)) := by
    ext i j; obtain ⟨x, rfl⟩ := e.surjective i; obtain ⟨y, rfl⟩ := e.surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blockDirectSum_apply, π, e,
      Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases x with a | a <;> rcases y with b | b <;> simp
  rw [← hre]; exact IsSimilar.reindex π (blockDirectSum A B)
theorem blockDirectSum_assoc (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin p) (Fin p) R) :
    (blockDirectSum (blockDirectSum A B) C).reindex (finCongr (Nat.add_assoc m n p))
        (finCongr (Nat.add_assoc m n p)) = blockDirectSum A (blockDirectSum B C) := by
  let e : Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  have hc : ∀ z, (finCongr (Nat.add_assoc m n p)).symm (e z) = match z with
      | Sum.inl a => Fin.castAdd p (Fin.castAdd n a)
      | Sum.inr (Sum.inl b) => Fin.castAdd p (Fin.natAdd m b)
      | Sum.inr (Sum.inr c) => Fin.natAdd (m + n) c := by
    rintro (a | b | c) <;> refine Fin.ext ?_ <;>
      simp [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Nat.add_assoc]
  ext i j; obtain ⟨x, rfl⟩ := e.surjective i; obtain ⟨y, rfl⟩ := e.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hc x, hc y]
  rcases x with a | b | c <;> rcases y with a' | b' | c' <;>
    simp [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
theorem blockDirectSum_assoc_isSimilar (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin p) (Fin p) R) :
    IsSimilar ((blockDirectSum (blockDirectSum A B) C).reindex (finCongr (Nat.add_assoc m n p))
      (finCongr (Nat.add_assoc m n p))) (blockDirectSum A (blockDirectSum B C)) := by
  rw [blockDirectSum_assoc]
end BlockSemiring

section BlockDetUnip
variable {m n k : ℕ}
@[simp] theorem blockDirectSum_det {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : (blockDirectSum A B).det = A.det * B.det := by
  rw [blockDirectSum_def, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
theorem blockDirectSum_isUnit_iff {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : IsUnit (blockDirectSum A B) ↔ IsUnit A ∧ IsUnit B := by
  simp only [Matrix.isUnit_iff_isUnit_det, blockDirectSum_det, IsUnit.mul_iff]
variable {R : Type*} [Ring R]
theorem isUnipotentOfIndex_blockDirectSum_iff (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : IsUnipotentOfIndex k (blockDirectSum A B) ↔
      (A - 1) ^ k = 0 ∧ (B - 1) ^ k = 0 ∧
        ((A - 1) ^ (k - 1) ≠ 0 ∨ (B - 1) ^ (k - 1) ≠ 0) := by
  have hp (t : ℕ) : (blockDirectSum A B - 1) ^ t =
      blockDirectSum ((A - 1) ^ t) ((B - 1) ^ t) := by
    rw [← blockDirectSum_one, ← blockDirectSum_sub, ← blockDirectSum_pow]
  simp only [isUnipotentOfIndex_iff, hp, ne_eq, blockDirectSum_eq_zero_iff]; tauto
theorem isUnipotentOfIndex_blockDirectSum_of_left {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin n) (Fin n) R} (hA : IsUnipotentOfIndex k A) (hB : (B - 1) ^ k = 0) :
    IsUnipotentOfIndex k (blockDirectSum A B) :=
  (isUnipotentOfIndex_blockDirectSum_iff A B).mpr ⟨hA.1, hB, Or.inl hA.2⟩
theorem isUnipotentOfIndex_blockDirectSum_of_right {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin n) (Fin n) R} (hA : (A - 1) ^ k = 0) (hB : IsUnipotentOfIndex k B) :
    IsUnipotentOfIndex k (blockDirectSum A B) :=
  (isUnipotentOfIndex_blockDirectSum_iff A B).mpr ⟨hA, hB.1, Or.inr hB.2⟩
theorem isUnipotentOfIndex_blockDirectSum_both {A : Matrix (Fin m) (Fin m) R}
    {B : Matrix (Fin n) (Fin n) R} (hA : IsUnipotentOfIndex k A) (hB : IsUnipotentOfIndex k B) :
    IsUnipotentOfIndex k (blockDirectSum A B) := isUnipotentOfIndex_blockDirectSum_of_left hA hB.1
theorem isUnipotentOfIndex_blockDirectSum_one_right {A : Matrix (Fin m) (Fin m) R}
    (hA : IsUnipotentOfIndex k A) :
    IsUnipotentOfIndex k (blockDirectSum A (1 : Matrix (Fin n) (Fin n) R)) :=
  isUnipotentOfIndex_blockDirectSum_of_left hA
    (by rw [sub_self, zero_pow (by have := hA.one_le_index; omega)])
theorem isUnipotentOfIndex_blockDirectSum_one_left {B : Matrix (Fin n) (Fin n) R}
    (hB : IsUnipotentOfIndex k B) :
    IsUnipotentOfIndex k (blockDirectSum (1 : Matrix (Fin m) (Fin m) R) B) :=
  isUnipotentOfIndex_blockDirectSum_of_right
    (by rw [sub_self, zero_pow (by have := hB.one_le_index; omega)]) hB
end BlockDetUnip

/-! ### 4. Uniform block-diagonal matrices and Jordan bridges -/

section BlockDiagZero
variable {k d : ℕ} {R : Type*} [Zero R]

/-- Block-diagonal matrix of `k` square blocks of uniform size `d × d`. -/
def blockDiagConst (k d : ℕ) (B : Fin k → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (k * d)) (Fin (k * d)) R :=
  sigmaBlockDiag (fun _ : Fin k ↦ d) (by simp) B

theorem blockDiagConst_def (k d : ℕ) (B : Fin k → Matrix (Fin d) (Fin d) R) :
    blockDiagConst k d B = sigmaBlockDiag (fun _ : Fin k ↦ d) (by simp) B := by rfl
@[simp] theorem blockDiagConst_apply_same (B : Fin k → Matrix (Fin d) (Fin d) R) (p : Fin k)
    (i j : Fin d) : blockDiagConst k d B
      (Fin.cast (by simp) (finSigmaFinEquiv (⟨p, i⟩ : Σ _ : Fin k, Fin d)))
      (Fin.cast (by simp) (finSigmaFinEquiv (⟨p, j⟩ : Σ _ : Fin k, Fin d))) = B p i j :=
  sigmaBlockDiag_apply_same (fun _ : Fin k ↦ d) (by simp) B p i j
@[simp] theorem blockDiagConst_apply_ne (B : Fin k → Matrix (Fin d) (Fin d) R) {p₁ p₂ : Fin k}
    (hp : p₁ ≠ p₂) (i j : Fin d) : blockDiagConst k d B
      (Fin.cast (by simp) (finSigmaFinEquiv (⟨p₁, i⟩ : Σ _ : Fin k, Fin d)))
      (Fin.cast (by simp) (finSigmaFinEquiv (⟨p₂, j⟩ : Σ _ : Fin k, Fin d))) = 0 :=
  sigmaBlockDiag_apply_ne (fun _ : Fin k ↦ d) (by simp) B hp i j
end BlockDiagZero

section BlockDiagSemiring
variable {k d : ℕ}
@[simp] theorem blockDiagConst_one (k d : ℕ) {R : Type*} [Semiring R] :
    blockDiagConst k d (1 : Fin k → Matrix (Fin d) (Fin d) R) = 1 :=
  sigmaBlockDiag_one (fun _ : Fin k ↦ d) (by simp)
@[simp] theorem blockDiagConst_mul {R : Type*} [Semiring R]
    (A B : Fin k → Matrix (Fin d) (Fin d) R) :
    blockDiagConst k d (fun i ↦ A i * B i) = blockDiagConst k d A * blockDiagConst k d B :=
  sigmaBlockDiag_mul (fun _ : Fin k ↦ d) (by simp) A B
@[simp] theorem blockDiagConst_sub {R : Type*} [AddGroup R]
    (A B : Fin k → Matrix (Fin d) (Fin d) R) :
    blockDiagConst k d (A - B) = blockDiagConst k d A - blockDiagConst k d B :=
  sigmaBlockDiag_sub (fun _ : Fin k ↦ d) (by simp) A B
@[simp] theorem blockDiagConst_pow {R : Type*} [Semiring R]
    (A : Fin k → Matrix (Fin d) (Fin d) R) (m : ℕ) :
    blockDiagConst k d (fun i ↦ A i ^ m) = (blockDiagConst k d A) ^ m :=
  sigmaBlockDiag_pow (fun _ : Fin k ↦ d) (by simp) A m
@[simp] theorem blockDiagConst_det {R : Type*} [CommRing R]
    (B : Fin k → Matrix (Fin d) (Fin d) R) :
    (blockDiagConst k d B).det = ∏ i : Fin k, (B i).det := by
  rw [blockDiagConst_def, sigmaBlockDiag_def, Matrix.det_reindex_self, Matrix.det_blockDiagonal']
theorem isSimilar_blockDiagConst {R : Type*} [Semiring R]
    {A B : Fin k → Matrix (Fin d) (Fin d) R} (h : ∀ i, IsSimilar (A i) (B i)) :
    IsSimilar (blockDiagConst k d A) (blockDiagConst k d B) :=
  isSimilar_sigmaBlockDiag (fun _ : Fin k ↦ d) (by simp) h
theorem blockDiagConst_succ_right {R : Type*} [Semiring R]
    (B : Fin (k + 1) → Matrix (Fin d) (Fin d) R) :
    (blockDiagConst (k + 1) d B).reindex (finCongr (Nat.succ_mul k d))
        (finCongr (Nat.succ_mul k d)) =
      blockDirectSum (blockDiagConst k d (fun i ↦ B i.castSucc)) (B (Fin.last k)) := by
  let ek : (Σ _ : Fin k, Fin d) ≃ Fin (k * d) := finSigmaFinEquiv.trans (finCongr (by simp))
  have hc (p : Fin k) (a : Fin d) : (finCongr (Nat.succ_mul k d)).symm (Fin.castAdd d
      (ek ⟨p, a⟩)) = Fin.cast (by simp) (finSigmaFinEquiv (⟨p.castSucc, a⟩ :
        Σ _ : Fin (k + 1), Fin d)) := Fin.ext (by simp [ek, finSigmaFinEquiv_apply, smul_eq_mul])
  have hn (a : Fin d) : (finCongr (Nat.succ_mul k d)).symm (Fin.natAdd (k * d) a) =
      Fin.cast (by simp) (finSigmaFinEquiv (⟨Fin.last k, a⟩ : Σ _ : Fin (k + 1), Fin d)) :=
    Fin.ext (by simp [finSigmaFinEquiv_apply, smul_eq_mul])
  ext i j
  obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.reindex_apply,
      Matrix.submatrix_apply, blockDirectSum_apply_castAdd_castAdd,
      blockDirectSum_apply_castAdd_natAdd, blockDirectSum_apply_natAdd_castAdd,
      blockDirectSum_apply_natAdd_natAdd]
  · obtain ⟨⟨p₁, a₁⟩, rfl⟩ := ek.surjective i₁; obtain ⟨⟨p₂, a₂⟩, rfl⟩ := ek.surjective j₁
    rw [hc, hc]; simp only [ek, Equiv.trans_apply, finCongr_apply]
    rcases eq_or_ne p₁ p₂ with rfl | hp
    · simp
    · rw [blockDiagConst_apply_ne B (Fin.castSucc_inj.ne.mpr hp), blockDiagConst_apply_ne _ hp]
  · obtain ⟨⟨p₁, a₁⟩, rfl⟩ := ek.surjective i₁; rw [hc, hn]
    exact blockDiagConst_apply_ne B (Fin.castSucc_lt_last p₁).ne a₁ j₂
  · obtain ⟨⟨p₂, a₂⟩, rfl⟩ := ek.surjective j₁; rw [hn, hc]
    exact blockDiagConst_apply_ne B (Fin.castSucc_lt_last p₂).ne.symm i₂ a₂
  · rw [hn, hn]; exact blockDiagConst_apply_same B (Fin.last k) i₂ j₂
end BlockDiagSemiring

section Bridges
variable {m n : ℕ} {R : Type*} [Semiring R]
theorem blockDirectSum_eq_sigmaBlockDiag (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : blockDirectSum A B =
      sigmaBlockDiag (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => m | ⟨1, _⟩ => n)
        (by simp [Fin.sum_univ_two])
        (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => A | ⟨1, _⟩ => B) := by
  let r : Fin 2 → ℕ | ⟨0, _⟩ => m | ⟨1, _⟩ => n
  let hsum : ∑ i : Fin 2, r i = m + n := by simp [r, Fin.sum_univ_two]
  let blk : ∀ i : Fin 2, Matrix (Fin (r i)) (Fin (r i)) R | ⟨0, _⟩ => A | ⟨1, _⟩ => B
  have h0 (a : Fin m) : Fin.cast hsum (finSigmaFinEquiv (⟨(0 : Fin 2), a⟩ : Σ i, Fin (r i))) =
      Fin.castAdd n a := Fin.ext (by simp [finSigmaFinEquiv_apply])
  have h1 (b : Fin n) : Fin.cast hsum (finSigmaFinEquiv (⟨(1 : Fin 2), b⟩ : Σ i, Fin (r i))) =
      Fin.natAdd m b := Fin.ext (by simp [finSigmaFinEquiv_apply, r])
  ext i j; change blockDirectSum A B i j = sigmaBlockDiag r hsum blk i j
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      blockDirectSum_apply_castAdd_castAdd, blockDirectSum_apply_castAdd_natAdd,
      blockDirectSum_apply_natAdd_castAdd, blockDirectSum_apply_natAdd_natAdd]
  · rw [← h0 a, ← h0 b, sigmaBlockDiag_apply_same]
  · rw [← h0 a, ← h1 b, sigmaBlockDiag_apply_ne r hsum blk (by decide)]
  · rw [← h1 a, ← h0 b, sigmaBlockDiag_apply_ne r hsum blk (by decide)]
  · rw [← h1 a, ← h1 b, sigmaBlockDiag_apply_same]
theorem blockDirectSum_isSimilar_sigmaBlockDiag (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : IsSimilar (blockDirectSum A B)
      (sigmaBlockDiag (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => m | ⟨1, _⟩ => n)
        (by simp [Fin.sum_univ_two])
        (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => A | ⟨1, _⟩ => B)) := by
  rw [blockDirectSum_eq_sigmaBlockDiag]
theorem jordanFormBlock_eq_upperJordanBlock (μ : R) (m : ℕ) :
    jordanFormBlock μ m = upperJordanBlock m μ := by
  ext i j; rw [Matrix.jordanFormBlock_apply, Matrix.upperJordanBlock_apply]
end Bridges

end Papers.arxiv_2409_13339
