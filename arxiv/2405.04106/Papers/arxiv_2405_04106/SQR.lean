module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.Similarity
public import Papers.arxiv_2405_04106.SingleClass
public import Mathlib.Data.Set.Card

import Papers.arxiv_2405_04106.ClassSizes
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# SQR subclasses and core subset counts in `M_2(F_q)`

This module formalizes the SQR subclass decomposition and exact enumeration of noncore and core
subsets in split quadratic repeated-root (`SQR`) minimal polynomial classes of `M_2(F_q)` from
Rissner and Werner (`arXiv:2405.04106`), working under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in arbitrary characteristic (including characteristic `2`).

## Main declarations

* `Papers.arxiv_2405_04106.sqrT0`, `Papers.arxiv_2405_04106.sqrT0'`,
  `Papers.arxiv_2405_04106.sqrT`, and `Papers.arxiv_2405_04106.sqrCollection`: the `q + 1`
  rank-one subclasses partitioning `C(X^2)` (`Definition \ref{SQR subclasses}`).
* `Papers.arxiv_2405_04106.ncard_mem_sqrCollection`,
  `Papers.arxiv_2405_04106.sqrCollection_pairwiseDisjoint`,
  `Papers.arxiv_2405_04106.sUnion_sqrCollection`,
  `Papers.arxiv_2405_04106.det_sub_eq_zero_iff_exists_mem_sqrCollection`, and
  `Papers.arxiv_2405_04106.not_isCore_iff_exists_subset_sqrCollection`:
  `Proposition \ref{SQR prop}` (parts 1–4).
* `Papers.arxiv_2405_04106.natCard_noncore_subsets_isSQR` and
  `Papers.arxiv_2405_04106.natCard_core_subsets_isSQR`: `Theorem \ref{SQR thm}` and core
  subset count for SQR classes.
* `Papers.arxiv_2405_04106.natCard_nonempty_singular_diff_subsets_isSQR`:
  `Corollary \ref{SQR cor}`.

## Source correspondence

* `section-SQR.tex:1-6`: scalar translation invariance of SQR classes and core subsets.
* `section-SQR.tex:8-19`: `Definition \ref{SQR subclasses}` (`sqrT0`, `sqrT0'`, `sqrT`,
  `sqrCollection`).
* `section-SQR.tex:21-65`: `Proposition \ref{SQR prop}` parts 1–4.
* `section-SQR.tex:67-80`: `Theorem \ref{SQR thm}`.
* `section-SQR.tex:82-89`: `Corollary \ref{SQR cor}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section SQRSubclasses

/-- The subclass `T₀` of nonzero strictly upper-triangular `2 × 2` matrices
(`Definition \ref{SQR subclasses}`). -/
def sqrT0 (F : Type*) [Field F] : Set (Matrix (Fin 2) (Fin 2) F) :=
  { A | ∃ a : F, a ≠ 0 ∧ A = !![0, a; 0, 0] }

/-- The subclass `T₀'` of nonzero strictly lower-triangular `2 × 2` matrices
(`Definition \ref{SQR subclasses}`). -/
def sqrT0' (F : Type*) [Field F] : Set (Matrix (Fin 2) (Fin 2) F) :=
  { A | ∃ a : F, a ≠ 0 ∧ A = !![0, 0; a, 0] }

/-- The subclass `T_λ` of nonzero multiples of `!![1, λ; -λ⁻¹, -1]`
(`Definition \ref{SQR subclasses}`). -/
def sqrT (F : Type*) [Field F] (lam : F) : Set (Matrix (Fin 2) (Fin 2) F) :=
  { A | ∃ a : F, a ≠ 0 ∧ A = !![a, lam * a; -lam⁻¹ * a, -a] }

/-- The collection `𝒫 = {T₀, T₀'} ∪ {T_λ | λ ≠ 0}` of SQR subclasses in `C(X^2)`
(`Definition \ref{SQR subclasses}`). -/
def sqrCollection (F : Type*) [Field F] : Set (Set (Matrix (Fin 2) (Fin 2) F)) :=
  {sqrT0 F, sqrT0' F} ∪ { T | ∃ lam : F, lam ≠ 0 ∧ T = sqrT F lam }

@[simp]
theorem mem_sqrT0_iff {F : Type*} [Field F] {A : Matrix (Fin 2) (Fin 2) F} :
    A ∈ sqrT0 F ↔ ∃ a : F, a ≠ 0 ∧ A = !![0, a; 0, 0] := Iff.rfl

theorem sqrT0_def (F : Type*) [Field F] :
    sqrT0 F = { A | ∃ a : F, a ≠ 0 ∧ A = !![0, a; 0, 0] } :=
  Set.ext fun _ => mem_sqrT0_iff

@[simp]
theorem mem_sqrT0'_iff {F : Type*} [Field F] {A : Matrix (Fin 2) (Fin 2) F} :
    A ∈ sqrT0' F ↔ ∃ a : F, a ≠ 0 ∧ A = !![0, 0; a, 0] := Iff.rfl

theorem sqrT0'_def (F : Type*) [Field F] :
    sqrT0' F = { A | ∃ a : F, a ≠ 0 ∧ A = !![0, 0; a, 0] } :=
  Set.ext fun _ => mem_sqrT0'_iff

@[simp]
theorem mem_sqrT_iff {F : Type*} [Field F] {lam : F} {A : Matrix (Fin 2) (Fin 2) F} :
    A ∈ sqrT F lam ↔ ∃ a : F, a ≠ 0 ∧ A = !![a, lam * a; -lam⁻¹ * a, -a] := Iff.rfl

theorem sqrT_def (F : Type*) [Field F] (lam : F) :
    sqrT F lam = { A | ∃ a : F, a ≠ 0 ∧ A = !![a, lam * a; -lam⁻¹ * a, -a] } :=
  Set.ext fun _ => mem_sqrT_iff

@[simp]
theorem mem_sqrCollection_iff {F : Type*} [Field F] {T : Set (Matrix (Fin 2) (Fin 2) F)} :
    T ∈ sqrCollection F ↔
      T = sqrT0 F ∨ T = sqrT0' F ∨ ∃ lam : F, lam ≠ 0 ∧ T = sqrT F lam := by
  simp [sqrCollection, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

theorem sqrCollection_def (F : Type*) [Field F] :
    sqrCollection F = {sqrT0 F, sqrT0' F} ∪ { T | ∃ lam : F, lam ≠ 0 ∧ T = sqrT F lam } := by
  ext T
  simp [sqrCollection, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

variable {F : Type*} [Field F]

/-- Every subclass `T₀` is nonempty. -/
theorem sqrT0_nonempty : (sqrT0 F).Nonempty :=
  ⟨!![0, 1; 0, 0], 1, one_ne_zero, rfl⟩

/-- Every subclass `T₀'` is nonempty. -/
theorem sqrT0'_nonempty : (sqrT0' F).Nonempty :=
  ⟨!![0, 0; 1, 0], 1, one_ne_zero, rfl⟩

/-- Every subclass `T_λ` is nonempty. -/
theorem sqrT_nonempty (lam : F) : (sqrT F lam).Nonempty :=
  ⟨!![1, lam; -lam⁻¹, -1], 1, one_ne_zero, by simp⟩

/-- Every member of `sqrCollection F` is nonempty. -/
theorem nonempty_of_mem_sqrCollection {T : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT : T ∈ sqrCollection F) : T.Nonempty := by
  rcases mem_sqrCollection_iff.mp hT with rfl | rfl | ⟨lam, _, rfl⟩
  · exact sqrT0_nonempty
  · exact sqrT0'_nonempty
  · exact sqrT_nonempty lam

/-- `T₀` and `T₀'` are disjoint in every characteristic. -/
theorem disjoint_sqrT0_sqrT0' : Disjoint (sqrT0 F) (sqrT0' F) := by
  rw [Set.disjoint_left]
  rintro A ⟨a, ha, rfl⟩ ⟨b, _, hb⟩
  exact ha (by simpa using congrFun₂ hb 0 1)

/-- `T₀` and `T_λ` are disjoint in every characteristic. -/
theorem disjoint_sqrT0_sqrT (lam : F) : Disjoint (sqrT0 F) (sqrT F lam) := by
  rw [Set.disjoint_left]
  rintro A ⟨a, _, rfl⟩ ⟨b, hb, h⟩
  exact hb (by simpa using (congrFun₂ h 0 0).symm)

/-- `T₀'` and `T_λ` are disjoint in every characteristic. -/
theorem disjoint_sqrT0'_sqrT (lam : F) : Disjoint (sqrT0' F) (sqrT F lam) := by
  rw [Set.disjoint_left]
  rintro A ⟨a, _, rfl⟩ ⟨b, hb, h⟩
  exact hb (by simpa using (congrFun₂ h 0 0).symm)

/-- Distinct parameters `λ ≠ μ` give disjoint subclasses `T_λ` and `T_μ`. -/
theorem disjoint_sqrT_of_ne {lam mu : F} (hne : lam ≠ mu) :
    Disjoint (sqrT F lam) (sqrT F mu) := by
  rw [Set.disjoint_left]
  rintro A ⟨a, ha, rfl⟩ ⟨b, _, h⟩
  have h00 := congrFun₂ h 0 0
  have h01 := congrFun₂ h 0 1
  simp only [Matrix.of_apply, Matrix.cons_val_zero] at h00 h01
  rw [← h00] at h01
  exact hne (mul_right_cancel₀ ha h01)

/-- `T₀ ≠ T₀'` in every field. -/
theorem sqrT0_ne_sqrT0' : sqrT0 F ≠ sqrT0' F := fun h =>
  let ⟨_, hA⟩ := sqrT0_nonempty (F := F)
  Set.disjoint_left.mp disjoint_sqrT0_sqrT0' hA (h ▸ hA)

/-- `T₀ ≠ T_λ` in every field. -/
theorem sqrT0_ne_sqrT (lam : F) : sqrT0 F ≠ sqrT F lam := fun h =>
  let ⟨_, hA⟩ := sqrT0_nonempty (F := F)
  Set.disjoint_left.mp (disjoint_sqrT0_sqrT lam) hA (h ▸ hA)

/-- `T₀' ≠ T_λ` in every field. -/
theorem sqrT0'_ne_sqrT (lam : F) : sqrT0' F ≠ sqrT F lam := fun h =>
  let ⟨_, hA⟩ := sqrT0'_nonempty (F := F)
  Set.disjoint_left.mp (disjoint_sqrT0'_sqrT lam) hA (h ▸ hA)

/-- The parameterization `λ ↦ T_λ` is injective on `F`. -/
theorem sqrT_injective : Function.Injective (sqrT F) := by
  intro lam mu heq
  by_contra hne
  let ⟨_, hA⟩ := sqrT_nonempty lam
  exact Set.disjoint_left.mp (disjoint_sqrT_of_ne hne) hA (heq ▸ hA)

/-- There are `q + 1` subclasses in `sqrCollection F` (`Definition \ref{SQR subclasses}`). -/
theorem ncard_sqrCollection [Fintype F] :
    (sqrCollection F).ncard = Fintype.card F + 1 := by
  have hset : sqrCollection F =
      insert (sqrT0 F) (insert (sqrT0' F) (sqrT F '' { lam : F | lam ≠ 0 })) := by
    ext T
    simp only [mem_sqrCollection_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor <;> rintro (rfl | rfl | ⟨lam, hlam, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨lam, hlam, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨lam, hlam, rfl⟩)
  have hdiff : ({ lam : F | lam ≠ 0 } : Set F) = Set.univ \ {0} := by
    ext x
    simp
  have hlam_card : ({ lam : F | lam ≠ 0 } : Set F).ncard = Fintype.card F - 1 := by
    rw [hdiff, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
      Set.ncard_singleton]
  have himg_card : (sqrT F '' { lam : F | lam ≠ 0 }).ncard = Fintype.card F - 1 := by
    rw [Set.ncard_image_of_injective _ sqrT_injective, hlam_card]
  have hnot1 : sqrT0' F ∉ sqrT F '' { lam : F | lam ≠ 0 } := by
    rintro ⟨lam, _, h⟩
    exact (sqrT0'_ne_sqrT lam).symm h
  have hnot0 : sqrT0 F ∉ insert (sqrT0' F) (sqrT F '' { lam : F | lam ≠ 0 }) := by
    rintro (h | ⟨lam, _, h⟩)
    · exact sqrT0_ne_sqrT0' h
    · exact (sqrT0_ne_sqrT lam).symm h
  have hlt : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hset, Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, himg_card]
  omega

end SQRSubclasses

section SQRProp

variable {F : Type*} [Field F]

private lemma ncard_smul_ne_zero [Fintype F] {M : Matrix (Fin 2) (Fin 2) F} (hM : M ≠ 0) :
    ({ A : Matrix (Fin 2) (Fin 2) F | ∃ a : F, a ≠ 0 ∧ A = a • M }).ncard =
      Fintype.card F - 1 := by
  have heq : { A : Matrix (Fin 2) (Fin 2) F | ∃ a : F, a ≠ 0 ∧ A = a • M } =
      (fun a : F => a • M) '' (Set.univ \ {0}) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩
  have hinj : Function.Injective (fun a : F => a • M) := by
    intro a b hab
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, M i j ≠ 0 := by
      by_contra! hz
      exact hM (Matrix.ext hz)
    have h0 : ((a - b) • M) i j = 0 := by
      rw [sub_smul, show a • M = b • M from hab, sub_self, Matrix.zero_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact sub_eq_zero.mp (h0.resolve_right hij)
  rw [heq, Set.ncard_image_of_injective _ hinj, Set.ncard_sdiff (Set.subset_univ _),
    Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton]

private lemma sqrT0_eq_smul :
    sqrT0 F = { A : Matrix (Fin 2) (Fin 2) F | ∃ a : F, a ≠ 0 ∧ A = a • !![0, 1; 0, 0] } := by
  ext A
  simp only [mem_sqrT0_iff, Set.mem_ofPred_eq]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have hsm : a • !![(0 : F), 1; 0, 0] = !![0, a; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsm]

private lemma sqrT0'_eq_smul :
    sqrT0' F = { A : Matrix (Fin 2) (Fin 2) F | ∃ a : F, a ≠ 0 ∧ A = a • !![0, 0; 1, 0] } := by
  ext A
  simp only [mem_sqrT0'_iff, Set.mem_ofPred_eq]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have hsm : a • !![(0 : F), 0; 1, 0] = !![0, 0; a, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsm]

private lemma sqrT_eq_smul (lam : F) :
    sqrT F lam =
      { A : Matrix (Fin 2) (Fin 2) F | ∃ a : F, a ≠ 0 ∧ A = a • !![1, lam; -lam⁻¹, -1] } := by
  ext A
  simp only [mem_sqrT_iff, Set.mem_ofPred_eq]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have hsm : a • !![(1 : F), lam; -lam⁻¹, -1] = !![a, lam * a; -lam⁻¹ * a, -a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hsm]

/-- Part 1 of `Proposition \ref{SQR prop}`: every subclass `T ∈ sqrCollection F` has cardinality
`q - 1`. -/
theorem ncard_mem_sqrCollection [Fintype F] {T : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT : T ∈ sqrCollection F) : T.ncard = Fintype.card F - 1 := by
  rcases mem_sqrCollection_iff.mp hT with rfl | rfl | ⟨lam, _, rfl⟩
  · rw [sqrT0_eq_smul]
    exact ncard_smul_ne_zero fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun₂ h 0 1)
  · rw [sqrT0'_eq_smul]
    exact ncard_smul_ne_zero fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun₂ h 1 0)
  · rw [sqrT_eq_smul]
    exact ncard_smul_ne_zero fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun₂ h 0 0)

/-- Part 2a of `Proposition \ref{SQR prop}`: the subclasses in `sqrCollection F` are pairwise
disjoint. -/
theorem sqrCollection_pairwiseDisjoint : (sqrCollection F).PairwiseDisjoint id := by
  intro T₁ hT₁ T₂ hT₂ hne
  rcases mem_sqrCollection_iff.mp hT₁ with rfl | rfl | ⟨lam, _, rfl⟩ <;>
    rcases mem_sqrCollection_iff.mp hT₂ with rfl | rfl | ⟨mu, _, rfl⟩
  · exact (hne rfl).elim
  · exact disjoint_sqrT0_sqrT0'
  · exact disjoint_sqrT0_sqrT mu
  · exact disjoint_sqrT0_sqrT0'.symm
  · exact (hne rfl).elim
  · exact disjoint_sqrT0'_sqrT mu
  · exact (disjoint_sqrT0_sqrT lam).symm
  · exact (disjoint_sqrT0'_sqrT lam).symm
  · exact disjoint_sqrT_of_ne fun h => hne (by subst h; rfl)

private lemma mem_minpolyClass_X_sq_of_trace_det_zero {A : Matrix (Fin 2) (Fin 2) F}
    (hns : A ∉ Set.range (Matrix.scalar (Fin 2))) (ht : A.trace = 0) (hd : A.det = 0) :
    A ∈ minpolyClass F (X ^ 2) := by
  rw [mem_minpolyClass_iff, minpoly_eq_charpoly_of_notMem_range_scalar hns,
    Matrix.charpoly_fin_two, ht, hd]
  simp

/-- `T₀ ⊆ C(X^2)`. -/
theorem sqrT0_subset_minpolyClass : sqrT0 F ⊆ minpolyClass F (X ^ 2) := by
  intro A hA
  obtain ⟨a, ha, rfl⟩ := mem_sqrT0_iff.mp hA
  refine mem_minpolyClass_X_sq_of_trace_det_zero ?_ ?_ ?_
  · rintro ⟨c, hc⟩
    exact ha (by simpa [Matrix.scalar_apply] using (congrFun₂ hc 0 1).symm)
  · simp [Matrix.trace]
  · simp [Matrix.det_fin_two]

/-- `T₀' ⊆ C(X^2)`. -/
theorem sqrT0'_subset_minpolyClass : sqrT0' F ⊆ minpolyClass F (X ^ 2) := by
  intro A hA
  obtain ⟨a, ha, rfl⟩ := mem_sqrT0'_iff.mp hA
  refine mem_minpolyClass_X_sq_of_trace_det_zero ?_ ?_ ?_
  · rintro ⟨c, hc⟩
    exact ha (by simpa [Matrix.scalar_apply] using (congrFun₂ hc 1 0).symm)
  · simp [Matrix.trace]
  · simp [Matrix.det_fin_two]

/-- `T_λ ⊆ C(X^2)` for every `λ ≠ 0`. -/
theorem sqrT_subset_minpolyClass {lam : F} (hlam : lam ≠ 0) :
    sqrT F lam ⊆ minpolyClass F (X ^ 2) := by
  intro A hA
  obtain ⟨a, ha, rfl⟩ := mem_sqrT_iff.mp hA
  refine mem_minpolyClass_X_sq_of_trace_det_zero ?_ ?_ ?_
  · rintro ⟨c, hc⟩
    exact mul_ne_zero hlam ha (by simpa [Matrix.scalar_apply] using (congrFun₂ hc 0 1).symm)
  · simp [Matrix.trace]
  · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    field_simp [hlam]
    ring

/-- Every subclass in `sqrCollection F` is contained in `C(X^2)`. -/
theorem subset_minpolyClass_of_mem_sqrCollection {T : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT : T ∈ sqrCollection F) : T ⊆ minpolyClass F (X ^ 2) := by
  rcases mem_sqrCollection_iff.mp hT with rfl | rfl | ⟨lam, hlam, rfl⟩
  · exact sqrT0_subset_minpolyClass
  · exact sqrT0'_subset_minpolyClass
  · exact sqrT_subset_minpolyClass hlam

/-- Part 2b of `Proposition \ref{SQR prop}`: the subclasses in `sqrCollection F` partition
`C(X^2)`. -/
theorem sUnion_sqrCollection : ⋃₀ sqrCollection F = minpolyClass F (X ^ 2) := by
  apply Set.Subset.antisymm
  · exact Set.sUnion_subset fun _ hT => subset_minpolyClass_of_mem_sqrCollection hT
  · intro A hA
    have hdeg2 : ((X : F[X]) ^ 2).natDegree = 2 := by simp
    have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
      notMem_range_scalar_of_natDegree_minpoly_eq_two ((mem_minpolyClass_iff.mp hA) ▸ hdeg2)
    obtain ⟨ht, hd⟩ := trace_and_det_eq_of_mem_minpolyClass hdeg2 hA
    simp only [coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, neg_zero,
      OfNat.zero_ne_ofNat] at ht hd
    have htr : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using ht
    have hdt : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
      simpa [Matrix.det_fin_two] using hd
    by_cases h00 : A 0 0 = 0
    · have h11 : A 1 1 = 0 := by linear_combination htr - h00
      have h010 : A 0 1 * A 1 0 = 0 := by
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdt
        exact hdt
      have hne_both : ¬ (A 0 1 = 0 ∧ A 1 0 = 0) := by
        rintro ⟨h01, h10⟩
        refine hns ⟨0, Matrix.ext fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h00, h01, h10, h11]
      rcases mul_eq_zero.mp h010 with h01 | h10
      · have h10nz : A 1 0 ≠ 0 := fun h => hne_both ⟨h01, h⟩
        refine Set.mem_sUnion.mpr ⟨sqrT0' F, by simp, mem_sqrT0'_iff.mpr ⟨A 1 0, h10nz, ?_⟩⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11]
      · have h01nz : A 0 1 ≠ 0 := fun h => hne_both ⟨h, h10⟩
        refine Set.mem_sUnion.mpr ⟨sqrT0 F, by simp, mem_sqrT0_iff.mpr ⟨A 0 1, h01nz, ?_⟩⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
    · have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
      have h010 : A 0 1 * A 1 0 = -(A 0 0 ^ 2) := by
        linear_combination -hdt + A 0 0 * htr
      have h01 : A 0 1 ≠ 0 := fun h => by
        rw [h, zero_mul] at h010
        exact h00 (sq_eq_zero_iff.mp (neg_eq_zero.mp h010.symm))
      set lam : F := A 0 1 / A 0 0
      have hlam : lam ≠ 0 := div_ne_zero h01 h00
      have hlam01 : lam * A 0 0 = A 0 1 := div_mul_cancel₀ (A 0 1) h00
      have hlam10 : -lam⁻¹ * A 0 0 = A 1 0 := by
        dsimp only [lam]
        rw [inv_div]
        field_simp [h01]
        linear_combination -h010
      refine Set.mem_sUnion.mpr ⟨sqrT F lam,
        mem_sqrCollection_iff.mpr (.inr (.inr ⟨lam, hlam, rfl⟩)),
        mem_sqrT_iff.mpr ⟨A 0 0, h00, ?_⟩⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hlam01, hlam10, h11]

private lemma det_sub_eq_zero_of_mem_sqrCollection {T : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT : T ∈ sqrCollection F) {A B : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ T) (hB : B ∈ T) :
    (A - B).det = 0 := by
  have hdetA : A.det = 0 := by
    have hAm := subset_minpolyClass_of_mem_sqrCollection hT hA
    have hdeg2 : ((X : F[X]) ^ 2).natDegree = 2 := by simp
    have h0 := (trace_and_det_eq_of_mem_minpolyClass hdeg2 hAm).2
    simpa [coeff_X_pow] using h0
  have hexM : ∃ M : Matrix (Fin 2) (Fin 2) F,
      ∃ a b : F, a ≠ 0 ∧ A = a • M ∧ B = b • M := by
    rcases mem_sqrCollection_iff.mp hT with rfl | rfl | ⟨lam, _, rfl⟩
    · rw [sqrT0_eq_smul] at hA hB
      obtain ⟨a, ha, rfl⟩ := hA
      obtain ⟨b, _, rfl⟩ := hB
      exact ⟨!![0, 1; 0, 0], a, b, ha, rfl, rfl⟩
    · rw [sqrT0'_eq_smul] at hA hB
      obtain ⟨a, ha, rfl⟩ := hA
      obtain ⟨b, _, rfl⟩ := hB
      exact ⟨!![0, 0; 1, 0], a, b, ha, rfl, rfl⟩
    · rw [sqrT_eq_smul] at hA hB
      obtain ⟨a, ha, rfl⟩ := hA
      obtain ⟨b, _, rfl⟩ := hB
      exact ⟨!![1, lam; -lam⁻¹, -1], a, b, ha, rfl, rfl⟩
  obtain ⟨M, a, b, ha, rfl, rfl⟩ := hexM
  have hB_eq : b • M = (b / a) • (a • M) := by
    rw [smul_smul, div_mul_cancel₀ _ ha]
  have hdiff : a • M - b • M = (1 - b / a) • (a • M) := by
    rw [hB_eq, sub_smul, one_smul]
  rw [hdiff, Matrix.det_smul, hdetA, mul_zero]

private lemma det_sub_sqrT0_sqrT0'_ne_zero {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ sqrT0 F) (hB : B ∈ sqrT0' F) : (A - B).det ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_sqrT0_iff.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_sqrT0'_iff.mp hB
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, zero_sub, sub_zero, zero_mul, mul_neg, neg_neg]
  exact mul_ne_zero ha hb

private lemma det_sub_sqrT0_sqrT_ne_zero {lam : F} (hlam : lam ≠ 0) {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ sqrT0 F) (hB : B ∈ sqrT F lam) : (A - B).det ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_sqrT0_iff.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_sqrT_iff.mp hB
  have hdet : (!![0, a; 0, 0] - !![b, lam * b; -lam⁻¹ * b, -b]).det = -(a * lam⁻¹ * b) := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    field_simp [hlam]
    ring
  rw [hdet]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha (inv_ne_zero hlam)) hb)

private lemma det_sub_sqrT0'_sqrT_ne_zero {lam : F} (hlam : lam ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ sqrT0' F) (hB : B ∈ sqrT F lam) :
    (A - B).det ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_sqrT0'_iff.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_sqrT_iff.mp hB
  have hdet : (!![0, 0; a, 0] - !![b, lam * b; -lam⁻¹ * b, -b]).det = lam * b * a := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    field_simp [hlam]
    ring
  rw [hdet]
  exact mul_ne_zero (mul_ne_zero hlam hb) ha

private lemma eq_of_det_sub_sqrT_eq_zero {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ sqrT F lam) (hB : B ∈ sqrT F mu)
    (hdet : (A - B).det = 0) : lam = mu := by
  obtain ⟨a, ha, rfl⟩ := mem_sqrT_iff.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_sqrT_iff.mp hB
  have hcalc : (!![a, lam * a; -lam⁻¹ * a, -a] - !![b, mu * b; -mu⁻¹ * b, -b]).det =
      -(a * b * (lam - mu) ^ 2) / (lam * mu) := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    field_simp [hlam, hmu]
    ring
  rw [hcalc, div_eq_zero_iff] at hdet
  rcases hdet with hnum | hden
  · have hsq : (lam - mu) ^ 2 = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp hnum)).resolve_left (mul_ne_zero ha hb)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · exact absurd hden (mul_ne_zero hlam hmu)

private lemma det_neg_sub (A B : Matrix (Fin 2) (Fin 2) F) : (B - A).det = (A - B).det := by
  rw [← neg_sub A B, Matrix.det_neg]
  simp

/-- Part 3 of `Proposition \ref{SQR prop}`: for `A, B ∈ C(X^2)`, `A - B` is singular iff `A` and
`B` lie in the same subclass `T ∈ sqrCollection F`. -/
theorem det_sub_eq_zero_iff_exists_mem_sqrCollection
    {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F (X ^ 2)) (hB : B ∈ minpolyClass F (X ^ 2)) :
    (A - B).det = 0 ↔ ∃ T ∈ sqrCollection F, A ∈ T ∧ B ∈ T := by
  constructor
  · intro hdet
    rw [← sUnion_sqrCollection, Set.mem_sUnion] at hA hB
    obtain ⟨T₁, hT₁, hAT₁⟩ := hA
    obtain ⟨T₂, hT₂, hBT₂⟩ := hB
    have hT_eq : T₁ = T₂ := by
      rcases mem_sqrCollection_iff.mp hT₁ with rfl | rfl | ⟨lam, hlam, rfl⟩ <;>
        rcases mem_sqrCollection_iff.mp hT₂ with rfl | rfl | ⟨mu, hmu, rfl⟩
      · rfl
      · exact absurd hdet (det_sub_sqrT0_sqrT0'_ne_zero hAT₁ hBT₂)
      · exact absurd hdet (det_sub_sqrT0_sqrT_ne_zero hmu hAT₁ hBT₂)
      · exact absurd (det_neg_sub A B ▸ hdet) (det_sub_sqrT0_sqrT0'_ne_zero hBT₂ hAT₁)
      · rfl
      · exact absurd hdet (det_sub_sqrT0'_sqrT_ne_zero hmu hAT₁ hBT₂)
      · exact absurd (det_neg_sub A B ▸ hdet) (det_sub_sqrT0_sqrT_ne_zero hlam hBT₂ hAT₁)
      · exact absurd (det_neg_sub A B ▸ hdet) (det_sub_sqrT0'_sqrT_ne_zero hlam hBT₂ hAT₁)
      · rw [eq_of_det_sub_sqrT_eq_zero hlam hmu hAT₁ hBT₂ hdet]
    subst hT_eq
    exact ⟨T₁, hT₁, hAT₁, hBT₂⟩
  · rintro ⟨T, hT, hAT, hBT⟩
    exact det_sub_eq_zero_of_mem_sqrCollection hT hAT hBT

/-- Part 4 of `Proposition \ref{SQR prop}`: a subset `S ⊆ C(X^2)` is noncore iff `S` is a
nonempty subset of some subclass `T ∈ sqrCollection F`. -/
theorem not_isCore_iff_exists_subset_sqrCollection [Finite F]
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F (X ^ 2)) :
    ¬ IsCore S ↔ ∃ T ∈ sqrCollection F, S.Nonempty ∧ S ⊆ T := by
  by_cases hne : S.Nonempty
  · have hsqr : IsSQR ((X : F[X]) ^ 2) := isSQR_iff.mpr ⟨0, by simp⟩
    rw [isCore_iff_exists_isUnit_sub_of_isSQR_or_isSQD (.inl hsqr) hS hne]
    push Not
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
    constructor
    · intro hdet
      obtain ⟨A₀, hA₀⟩ := hne
      have hA₀' : A₀ ∈ ⋃₀ sqrCollection F := sUnion_sqrCollection (F := F).symm ▸ hS hA₀
      obtain ⟨T, hT, hA₀T⟩ := Set.mem_sUnion.mp hA₀'
      refine ⟨T, hT, ⟨A₀, hA₀⟩, fun B hB => ?_⟩
      obtain ⟨T', hT', hA₀T', hBT'⟩ :=
        (det_sub_eq_zero_iff_exists_mem_sqrCollection (hS hA₀) (hS hB)).mp (hdet A₀ hA₀ B hB)
      have hTT' : T = T' := by
        by_contra hneT
        exact (sqrCollection_pairwiseDisjoint hT hT' hneT).notMem_of_mem_left hA₀T hA₀T'
      exact hTT' ▸ hBT'
    · rintro ⟨T, hT, _, hST⟩ A hA B hB
      exact (det_sub_eq_zero_iff_exists_mem_sqrCollection (hS hA) (hS hB)).mpr
        ⟨T, hT, hST hA, hST hB⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

end SQRProp

section SQRTheoremAndCorollary

variable {F : Type*} [Field F]

private lemma minpoly_add_scalar (A : Matrix (Fin 2) (Fin 2) F) (a : F) :
    minpoly F (A + Matrix.scalar (Fin 2) a) = (minpoly F A).comp (X - C a) := by
  have heval : ∀ (B : Matrix (Fin 2) (Fin 2) F) (c : F),
      aeval (B + Matrix.scalar (Fin 2) c) (X - C c) = B := fun B c => by
    have hsc : Matrix.scalar (Fin 2) c = algebraMap F (Matrix (Fin 2) (Fin 2) F) c := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
    simp [map_sub, aeval_X, aeval_C, hsc]
  have hdvd1 : minpoly F (A + Matrix.scalar (Fin 2) a) ∣
      (minpoly F A).comp (X - C a) := by
    refine minpoly.dvd F _ ?_
    rw [Polynomial.aeval_comp, heval, minpoly.aeval]
  have hcomp_add : ∀ (B : Matrix (Fin 2) (Fin 2) F) (c : F),
      minpoly F B ∣ (minpoly F (B + Matrix.scalar (Fin 2) c)).comp (X - C (-c)) := fun B c => by
    refine minpoly.dvd F _ ?_
    have hev' : aeval B (X - C (-c)) = B + Matrix.scalar (Fin 2) c := by
      have hsc : Matrix.scalar (Fin 2) c = algebraMap F (Matrix (Fin 2) (Fin 2) F) c := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
      rw [map_sub, aeval_X, aeval_C, map_neg, ← hsc, sub_neg_eq_add]
    rw [Polynomial.aeval_comp, hev', minpoly.aeval]
  have hdeg_le : (minpoly F A).natDegree ≤
      (minpoly F (A + Matrix.scalar (Fin 2) a)).natDegree := by
    have hm0 : ((minpoly F (A + Matrix.scalar (Fin 2) a)).comp (X - C (-a))).Monic :=
      (minpoly.monic (Matrix.isIntegral _)).comp (monic_X_sub_C (-a)) (by simp)
    have h := Polynomial.natDegree_le_of_dvd (hcomp_add A a) hm0.ne_zero
    rwa [Polynomial.natDegree_comp, natDegree_X_sub_C, mul_one] at h
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Matrix.isIntegral _))
    ((minpoly.monic (Matrix.isIntegral A)).comp (monic_X_sub_C a) (by simp))
    hdvd1 ?_).symm
  rw [Polynomial.natDegree_comp, natDegree_X_sub_C, mul_one]
  exact hdeg_le

private lemma add_scalar_bijective (a : F) :
    Function.Bijective (fun A : Matrix (Fin 2) (Fin 2) F => A + Matrix.scalar (Fin 2) a) := by
  refine ⟨fun A B h => ?_, fun B => ⟨B + Matrix.scalar (Fin 2) (-a), ?_⟩⟩
  · have h' := congrArg (· + Matrix.scalar (Fin 2) (-a)) h
    simpa only [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero] using h'
  · dsimp only
    rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]

/-- Scalar translation `A ↦ A + aI` maps `C(m)` bijectively onto `C(m(X - a))`. -/
theorem image_add_scalar_minpolyClass (m : F[X]) (a : F) :
    (fun A : Matrix (Fin 2) (Fin 2) F => A + Matrix.scalar (Fin 2) a) '' minpolyClass F m =
      minpolyClass F (m.comp (X - C a)) := by
  ext B
  simp only [Set.mem_image, mem_minpolyClass_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [minpoly_add_scalar, hA]
  · intro hB
    refine ⟨B + Matrix.scalar (Fin 2) (-a), ?_, ?_⟩
    · rw [minpoly_add_scalar, hB, Polynomial.comp_assoc]
      simp [Polynomial.sub_comp]
    · rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]

/-- Scalar translation `A ↦ A + aI` induces a bijection between noncore subsets of `C(X^2)` and
noncore subsets of `C((X - a)^2)`. -/
def noncoreSubsetShiftEquiv (a : F) :
    { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F (X ^ 2) ∧ ¬ IsCore S } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ minpolyClass F ((X - C a) ^ 2) ∧ ¬ IsCore S } where
  toFun S :=
    ⟨(fun A => A + Matrix.scalar (Fin 2) a) '' S.1,
      (Set.image_mono S.2.1).trans (by
        rw [image_add_scalar_minpolyClass]
        simp [Polynomial.pow_comp]),
      fun h => S.2.2 ((isCore_image_add_scalar_iff a S.1).mp h)⟩
  invFun S :=
    ⟨(fun A => A + Matrix.scalar (Fin 2) (-a)) '' S.1,
      (Set.image_mono S.2.1).trans (by
        rw [image_add_scalar_minpolyClass]
        simp [Polynomial.pow_comp, Polynomial.sub_comp]),
      fun h => S.2.2 ((isCore_image_add_scalar_iff (-a) S.1).mp h)⟩
  left_inv S := by
    ext A
    simp only [Set.mem_image, exists_exists_and_eq_and, add_assoc, ← map_add,
      add_neg_cancel, map_zero, add_zero, exists_eq_right]
  right_inv S := by
    ext A
    simp only [Set.mem_image, exists_exists_and_eq_and, add_assoc, ← map_add,
      neg_add_cancel, map_zero, add_zero, exists_eq_right]

private noncomputable def subsetToBoolEquiv {α : Type*} (T : Set α) :
    { S : Set α // S ⊆ T } ≃ (↑T → Bool) := by
  classical
  exact
    { toFun := fun ⟨S, _⟩ x => if x.1 ∈ S then true else false
      invFun := fun f =>
        ⟨{ a | ∃ ha : a ∈ T, f ⟨a, ha⟩ = true }, fun _ ⟨ha, _⟩ => ha⟩
      left_inv := fun ⟨S, hS⟩ => by
        ext A
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h⟩
          split_ifs at h with hAS
          exact hAS
        · intro hAS
          exact ⟨hS hAS, by simp [hAS]⟩
      right_inv := fun f => by
        ext x
        dsimp only
        split_ifs with hx
        · obtain ⟨_, h⟩ := hx
          exact h.symm
        · cases hval : f x
          · rfl
          · exact absurd ⟨x.2, hval⟩ hx }

private lemma natCard_subsets_eq {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T } = 2 ^ T.ncard := by
  rw [Nat.card_congr (subsetToBoolEquiv T), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.card_coe_set_eq]

private lemma natCard_nonempty_subsets {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T ∧ S.Nonempty } = 2 ^ T.ncard - 1 := by
  classical
  let e : { S : Set α // S ⊆ T } ≃ { S : Set α // S ⊆ T ∧ S.Nonempty } ⊕ Unit :=
    { toFun := fun ⟨S, hS⟩ => if hne : S.Nonempty then .inl ⟨S, hS, hne⟩ else .inr ()
      invFun := fun
        | .inl ⟨S, hS, _⟩ => ⟨S, hS⟩
        | .inr () => ⟨∅, Set.empty_subset T⟩
      left_inv := fun ⟨S, hS⟩ => by
        dsimp only
        split_ifs with hne
        · rfl
        · simp [Set.not_nonempty_iff_eq_empty.mp hne]
      right_inv := fun
        | .inl ⟨S, hS, hne⟩ => by simp [hne]
        | .inr () => by simp }
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  have hcard : Nat.card { S : Set α // S ⊆ T ∧ S.Nonempty } + 1 = 2 ^ T.ncard := by
    calc
      Nat.card { S : Set α // S ⊆ T ∧ S.Nonempty } + 1 =
          Nat.card ({ S : Set α // S ⊆ T ∧ S.Nonempty } ⊕ Unit) := by
            rw [Nat.card_sum, hunit]
      _ = Nat.card { S : Set α // S ⊆ T } := (Nat.card_congr e).symm
      _ = 2 ^ T.ncard := natCard_subsets_eq T
  omega

private noncomputable def sqrCollectionIndexEquiv :
    F ⊕ Unit ≃ ↑(sqrCollection F) := by
  classical
  let f : F ⊕ Unit → ↑(sqrCollection F) := fun
    | .inl lam =>
        if h : lam = 0 then ⟨sqrT0 F, by simp⟩
        else ⟨sqrT F lam, mem_sqrCollection_iff.mpr (.inr (.inr ⟨lam, h, rfl⟩))⟩
    | .inr () => ⟨sqrT0' F, by simp⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have hval := congrArg Subtype.val hxy
    rcases x with lam | ⟨⟩ <;> rcases y with mu | ⟨⟩ <;> dsimp only [f] at hval
    · split_ifs at hval
      · simp_all
      · exact absurd hval (sqrT0_ne_sqrT mu)
      · exact absurd hval.symm (sqrT0_ne_sqrT lam)
      · exact congrArg Sum.inl (sqrT_injective hval)
    · split_ifs at hval
      · exact absurd hval sqrT0_ne_sqrT0'
      · exact absurd hval.symm (sqrT0'_ne_sqrT lam)
    · split_ifs at hval
      · exact absurd hval.symm sqrT0_ne_sqrT0'
      · exact absurd hval (sqrT0'_ne_sqrT mu)
    · rfl
  · rintro ⟨T, hT⟩
    rcases mem_sqrCollection_iff.mp hT with rfl | rfl | ⟨lam, hlam, rfl⟩
    · exact ⟨.inl 0, by simp [f]⟩
    · exact ⟨.inr (), by simp [f]⟩
    · exact ⟨.inl lam, by simp [f, hlam]⟩

private noncomputable def noncoreSQRZeroEquiv [Finite F] :
    (Σ i : F ⊕ Unit,
      { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ (sqrCollectionIndexEquiv (F := F) i).1 ∧ S.Nonempty }) ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F (X ^ 2) ∧ ¬ IsCore S } := by
  let e := sqrCollectionIndexEquiv (F := F)
  let g : (Σ i : F ⊕ Unit,
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ (e i).1 ∧ S.Nonempty }) →
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F (X ^ 2) ∧ ¬ IsCore S } :=
    fun ⟨i, S, hST, hne⟩ =>
      ⟨S, hST.trans (subset_minpolyClass_of_mem_sqrCollection (e i).2),
        (not_isCore_iff_exists_subset_sqrCollection
          (hST.trans (subset_minpolyClass_of_mem_sqrCollection (e i).2))).mpr
          ⟨(e i).1, (e i).2, hne, hST⟩⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rintro ⟨i₁, S₁, h₁, hne₁⟩ ⟨i₂, S₂, h₂, hne₂⟩ heq
    have hS : S₁ = S₂ := congrArg Subtype.val heq
    subst hS
    obtain ⟨A, hA⟩ := hne₁
    have hi : i₁ = i₂ := by
      apply e.injective
      ext1
      by_contra hne_T
      exact (sqrCollection_pairwiseDisjoint (e i₁).2 (e i₂).2 hne_T).notMem_of_mem_left
        (h₁ hA) (h₂ hA)
    subst hi
    rfl
  · rintro ⟨S, hS, hnc⟩
    obtain ⟨T, hT, hne, hST⟩ := (not_isCore_iff_exists_subset_sqrCollection hS).mp hnc
    let i := e.symm ⟨T, hT⟩
    have hiT : (e i).1 = T := congrArg Subtype.val (e.apply_symm_apply ⟨T, hT⟩)
    exact ⟨⟨i, S, hiT ▸ hST, hne⟩, rfl⟩

/-- `Theorem \ref{SQR thm}`: every SQR minimal polynomial class over `F_q` has exactly
`(q + 1) * (2 ^ (q - 1) - 1)` noncore subsets. -/
theorem natCard_noncore_subsets_isSQR [Fintype F] {m : F[X]} (hm : IsSQR m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } =
      (Fintype.card F + 1) * (2 ^ (Fintype.card F - 1) - 1) := by
  obtain ⟨a, rfl⟩ := isSQR_iff.mp hm
  rw [Nat.card_congr (noncoreSubsetShiftEquiv a).symm,
    ← Nat.card_congr (noncoreSQRZeroEquiv (F := F)), Nat.card_sigma]
  have hterm : ∀ i : F ⊕ Unit,
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ (sqrCollectionIndexEquiv (F := F) i).1 ∧ S.Nonempty } =
      2 ^ (Fintype.card F - 1) - 1 := fun i => by
    rw [natCard_nonempty_subsets, ncard_mem_sqrCollection (sqrCollectionIndexEquiv (F := F) i).2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unique,
    smul_eq_mul]

/-- Every SQR minimal polynomial class over `F_q` has exactly
`2 ^ (q ^ 2 - 1) - (q + 1) * (2 ^ (q - 1) - 1)` core subsets. -/
theorem natCard_core_subsets_isSQR [Fintype F] {m : F[X]} (hm : IsSQR m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } =
      2 ^ (Fintype.card F ^ 2 - 1) - (Fintype.card F + 1) * (2 ^ (Fintype.card F - 1) - 1) := by
  classical
  let eSplit :
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m } ≃
        { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } ⊕
          { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } :=
    { toFun := fun ⟨S, hS⟩ =>
        if hc : IsCore S then .inl ⟨S, hS, hc⟩ else .inr ⟨S, hS, hc⟩
      invFun := fun
        | .inl ⟨S, hS, _⟩ => ⟨S, hS⟩
        | .inr ⟨S, hS, _⟩ => ⟨S, hS⟩
      left_inv := fun ⟨S, hS⟩ => by by_cases hc : IsCore S <;> simp [hc]
      right_inv := fun
        | .inl ⟨S, hS, hc⟩ => by simp [hc]
        | .inr ⟨S, hS, hc⟩ => by simp [hc] }
  have hsum :
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } +
        Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } =
      2 ^ (Fintype.card F ^ 2 - 1) := by
    calc
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } +
          Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } =
          Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m } := by
            rw [← Nat.card_sum, Nat.card_congr eSplit]
      _ = 2 ^ (minpolyClass F m).ncard := natCard_subsets_eq (minpolyClass F m)
      _ = 2 ^ (Fintype.card F ^ 2 - 1) := by rw [ncard_minpolyClass_isSQR hm]
  rw [natCard_noncore_subsets_isSQR hm] at hsum
  omega

/-- `Corollary \ref{SQR cor}`: every SQR minimal polynomial class `C(m)` over `F_q` contains
exactly `(q + 1) * (2 ^ (q - 1) - 1)` nonempty subsets `S` such that `A - B` is singular for all
`A, B ∈ S`. -/
theorem natCard_nonempty_singular_diff_subsets_isSQR [Fintype F] {m : F[X]} (hm : IsSQR m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
      S ⊆ minpolyClass F m ∧ S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } =
      (Fintype.card F + 1) * (2 ^ (Fintype.card F - 1) - 1) := by
  let e :
      { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ minpolyClass F m ∧ S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } :=
    Equiv.subtypeEquivRight fun S => by
      refine and_congr_right fun hS => ?_
      by_cases hne : S.Nonempty
      · simp only [hne, true_and]
        rw [isCore_iff_exists_isUnit_sub_of_isSQR_or_isSQD (.inl hm) hS hne]
        push Not
        simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp [isCore_empty]
  rw [Nat.card_congr e, natCard_noncore_subsets_isSQR hm]

end SQRTheoremAndCorollary

end Papers.arxiv_2405_04106
