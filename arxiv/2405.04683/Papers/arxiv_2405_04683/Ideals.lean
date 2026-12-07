module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Multicomplex Ideals, Modules and Hilbert Spaces", arXiv:2405.04683v4,
   https://arxiv.org/abs/2405.04683v2, DOI: https://doi.org/10.1007/s00006-025-01373-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Conjugation
public import PaperLib.Algebra.Multicomplex.Defs
public import PaperLib.Algebra.Multicomplex.Idempotent
public import PaperLib.Algebra.Multicomplex.Perplex
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Multiperplex and Multicomplex Ideals (`arXiv:2405.04683`, Section 3)

Formalization of Section 3 (*Multicomplex ideals*) of Derek Courchesne and Sébastien Tremblay,
*Multicomplex Ideals, Modules and Hilbert Spaces* (`arXiv:2405.04683`,
`main.tex` lines 346–554), built over
`PaperLib.Algebra.Multicomplex`.

## Main declarations

- **Section 3.1 (Multiperplex ideals)**:
  - `Papers.arxiv_2405_04683.idemElem`, `Papers.arxiv_2405_04683.perplexMinimalIdeal`,
    `Papers.arxiv_2405_04683.perplexSumIdeal`, `Papers.arxiv_2405_04683.perplexHyperplane`:
    canonical idempotents in `multiperplex ℝ (n + 1)`, minimal ideals `ℝ ε_j`, direct-sum
    principal ideals `⊕_{j ∈ J} ℝ ε_j`, and orthogonal hyperplanes `H_j`.
  - `Papers.arxiv_2405_04683.iSupIndep_perplexMinimalIdeal`,
    `Papers.arxiv_2405_04683.directSum_perplexMinimalIdeal`,
    `Papers.arxiv_2405_04683.eq_zero_or_isZeroDivisor_of_mem_proper_ideal`,
    `Papers.arxiv_2405_04683.isAtom_perplexMinimalIdeal`,
    `Papers.arxiv_2405_04683.exists_perplexMinimalIdeal_le`,
    `Papers.arxiv_2405_04683.perplexSumIdeal_eq_iSup`,
    `Papers.arxiv_2405_04683.exists_finset_perplexIdeal_eq`,
    `Papers.arxiv_2405_04683.isMaximal_perplexHyperplane`,
    `Papers.arxiv_2405_04683.perplexSumIdeal_eq_iInf_perplexHyperplane`,
    `Papers.arxiv_2405_04683.isAtom_perplexIdeal_iff`,
    `Papers.arxiv_2405_04683.isMaximal_perplexIdeal_iff`:
    complete lattice and ideal classification of `multiperplex ℝ (n + 1)`.
- **Section 3.2 (Complexification and realization)**:
  - `Papers.arxiv_2405_04683.complexifyIdeal`, `Papers.arxiv_2405_04683.realizeSet`,
    `Papers.arxiv_2405_04683.realizeIdeal`, `Papers.arxiv_2405_04683.totalConj_mem_of_mem_ideal`,
    `Papers.arxiv_2405_04683.realizeIdeal_complexifyIdeal`,
    `Papers.arxiv_2405_04683.complexifyIdeal_realizeIdeal`,
    `Papers.arxiv_2405_04683.idealOrderIso`, `Papers.arxiv_2405_04683.idealOrderIso_map_inf`:
    order isomorphism between multiperplex ideals and multicomplex ideals preserving arbitrary
    inclusions and finite intersections.
- **Section 3.3 (Translation to the multicomplex ring)**:
  - `Papers.arxiv_2405_04683.mplexMinimalIdeal`, `Papers.arxiv_2405_04683.mplexHyperplane`,
    `Papers.arxiv_2405_04683.mplexSumIdeal`, `Papers.arxiv_2405_04683.exists_finset_mplexIdeal_eq`,
    `Papers.arxiv_2405_04683.quotientMplexSumIdealEquiv`,
    `Papers.arxiv_2405_04683.quotientMplexSumIdealPiEquiv`,
    `Papers.arxiv_2405_04683.bicomplex_ideals_witness`: minimal/maximal ideal classification,
    quotient-ring isomorphism `M_n / I_J ≃ₙₐ[ℂ] I_{Jᶜ}`, product quotient isomorphism
    `M_n / I_J ≃ₐ[ℂ] (Jᶜ → ℂ)`, and a concrete bicomplex witness.

## Source correspondence

Target source: `main.tex` (`arXiv:2405.04683`).

- Section 3.1 (lines 347–430, `\label{lemma : multiperplexIdeals : containsMinimal}`,
  `\label{lemma : multiperplexIdeals : directIsIdeal}`,
  `\label{thm : multiperplexIdeals : directSum}`):
  `Papers.arxiv_2405_04683.idemElem`, `Papers.arxiv_2405_04683.perplexMinimalIdeal`,
  `Papers.arxiv_2405_04683.perplexSumIdeal`,
  `Papers.arxiv_2405_04683.iSupIndep_perplexMinimalIdeal`,
  `Papers.arxiv_2405_04683.directSum_perplexMinimalIdeal`,
  `Papers.arxiv_2405_04683.eq_zero_or_isZeroDivisor_of_mem_proper_ideal`,
  `Papers.arxiv_2405_04683.isAtom_perplexMinimalIdeal`,
  `Papers.arxiv_2405_04683.exists_perplexMinimalIdeal_le`,
  `Papers.arxiv_2405_04683.perplexSumIdeal_eq_iSup`,
  `Papers.arxiv_2405_04683.exists_finset_perplexIdeal_eq`,
  `Papers.arxiv_2405_04683.perplexHyperplane`,
  `Papers.arxiv_2405_04683.isMaximal_perplexHyperplane`,
  `Papers.arxiv_2405_04683.perplexSumIdeal_eq_iInf_perplexHyperplane`,
  `Papers.arxiv_2405_04683.isAtom_perplexIdeal_iff`,
  `Papers.arxiv_2405_04683.isMaximal_perplexIdeal_iff`.
- Section 3.2 (lines 431–531, `\label{prop : complexification : ConjugateInIdeal}`,
  `\label{lemma : complexification : RealizationAsInverse}`,
  `\label{thm : complexification : oneToOneAndInclusion}`):
  `Papers.arxiv_2405_04683.complexifyIdeal`,
  `Papers.arxiv_2405_04683.mem_complexifyIdeal_iff_exists`,
  `Papers.arxiv_2405_04683.realizeSet`, `Papers.arxiv_2405_04683.realizeIdeal`,
  `Papers.arxiv_2405_04683.mem_realizeIdeal_iff`,
  `Papers.arxiv_2405_04683.totalConj_mem_of_mem_ideal`,
  `Papers.arxiv_2405_04683.realizeIdeal_complexifyIdeal`,
  `Papers.arxiv_2405_04683.complexifyIdeal_realizeIdeal`,
  `Papers.arxiv_2405_04683.idealOrderIso`, `Papers.arxiv_2405_04683.idealOrderIso_map_inf`.
- Section 3.3 (lines 532–554):
  `Papers.arxiv_2405_04683.mplexMinimalIdeal`,
  `Papers.arxiv_2405_04683.complexifyIdeal_perplexMinimalIdeal`,
  `Papers.arxiv_2405_04683.isAtom_mplexMinimalIdeal`, `Papers.arxiv_2405_04683.mplexHyperplane`,
  `Papers.arxiv_2405_04683.complexifyIdeal_perplexHyperplane`,
  `Papers.arxiv_2405_04683.isMaximal_mplexHyperplane`, `Papers.arxiv_2405_04683.mplexSumIdeal`,
  `Papers.arxiv_2405_04683.complexifyIdeal_perplexSumIdeal`,
  `Papers.arxiv_2405_04683.exists_finset_mplexIdeal_eq`,
  `Papers.arxiv_2405_04683.quotientMplexSumIdealEquiv`,
  `Papers.arxiv_2405_04683.quotientMplexSumIdealPiEquiv`,
  `Papers.arxiv_2405_04683.bicomplex_ideals_witness`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2405_04683

open Multicomplex

section MultiperplexIdem

/-- The `j`-th canonical idempotent `canonIdem ℝ n j` viewed inside `multiperplex ℝ (n + 1)`. -/
noncomputable def idemElem (n : ℕ) (j : Fin (2 ^ n)) : multiperplex ℝ (n + 1) :=
  ⟨canonIdem ℝ n j, canonIdem_mem_multiperplex n j⟩

/-- Coercion of `idemElem n j` to `Multicomplex ℝ (n + 1)` equals `canonIdem ℝ n j`. -/
@[simp]
theorem idemElem_coe (n : ℕ) (j : Fin (2 ^ n)) :
    (idemElem n j : Multicomplex ℝ (n + 1)) = canonIdem ℝ n j :=
  rfl

/-- Each `idemElem n j` is idempotent. -/
@[simp]
theorem idemElem_mul_self (n : ℕ) (j : Fin (2 ^ n)) :
    idemElem n j * idemElem n j = idemElem n j := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, idemElem_coe, canonIdem_mul_self]

/-- Distinct canonical idempotents in `multiperplex ℝ (n + 1)` are orthogonal. -/
theorem idemElem_mul_of_ne (n : ℕ) {j k : Fin (2 ^ n)} (h : j ≠ k) :
    idemElem n j * idemElem n k = 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, idemElem_coe, idemElem_coe, Subalgebra.coe_zero, canonIdem_mul_of_ne n h]

/-- Product of two canonical idempotents in `multiperplex ℝ (n + 1)`. -/
theorem idemElem_mul (n : ℕ) (j k : Fin (2 ^ n)) :
    idemElem n j * idemElem n k = if j = k then idemElem n j else 0 := by
  split_ifs with h
  · subst h
    exact idemElem_mul_self n j
  · exact idemElem_mul_of_ne n h

/-- Sum of all `idemElem n j` equals `1`. -/
@[simp]
theorem sum_idemElem (n : ℕ) : ∑ j : Fin (2 ^ n), idemElem n j = 1 := by
  apply Subtype.ext
  calc
    ((∑ j : Fin (2 ^ n), idemElem n j : multiperplex ℝ (n + 1)) : Multicomplex ℝ (n + 1))
        = (multiperplex ℝ (n + 1)).val (∑ j : Fin (2 ^ n), idemElem n j) := rfl
    _ = ∑ j : Fin (2 ^ n), (multiperplex ℝ (n + 1)).val (idemElem n j) := map_sum _ _ _
    _ = 1 := by simp only [Subalgebra.val_apply, idemElem_coe, sum_canonIdem]

/-- Multiperplex projections evaluate to Kronecker deltas on `idemElem`. -/
@[simp]
theorem projPerplex_idemElem (n : ℕ) (j k : Fin (2 ^ n)) :
    projPerplex ℝ n j (idemElem n k) = if j = k then 1 else 0 :=
  projPerplex_canonIdem n j k

/-- Each `idemElem n j` is nonzero. -/
theorem idemElem_ne_zero (n : ℕ) (j : Fin (2 ^ n)) : idemElem n j ≠ 0 := by
  intro h
  exact canonIdem_ne_zero (R := ℝ) n j (congrArg Subtype.val h)

/-- Multiplication by `idemElem n j` extracts the `j`-th multiperplex projection. -/
theorem mul_idemElem_eq_projPerplex_smul (n : ℕ) (j : Fin (2 ^ n)) (η : multiperplex ℝ (n + 1)) :
    η * idemElem n j = projPerplex ℝ n j η • idemElem n j := by
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k (η * idemElem n j) =
    projPerplex ℝ n k (projPerplex ℝ n j η • idemElem n j)
  rw [map_mul, map_smul, projPerplex_idemElem, smul_eq_mul]
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj]

/-- Canonical idempotent expansion of any `η : multiperplex ℝ (n + 1)` in terms of `idemElem`. -/
theorem multiperplex_eq_sum_idemElem (n : ℕ) (η : multiperplex ℝ (n + 1)) :
    η = ∑ k : Fin (2 ^ n), projPerplex ℝ n k η • idemElem n k := by
  apply Subtype.ext
  calc
    (η : Multicomplex ℝ (n + 1)) = ∑ k : Fin (2 ^ n), projPerplex ℝ n k η • canonIdem ℝ n k :=
      multiperplex_repr n η
    _ = ∑ k : Fin (2 ^ n), (multiperplex ℝ (n + 1)).val (projPerplex ℝ n k η • idemElem n k) := by
      simp only [Subalgebra.val_apply, SetLike.val_smul, idemElem_coe]
    _ = (multiperplex ℝ (n + 1)).val (∑ k : Fin (2 ^ n), projPerplex ℝ n k η • idemElem n k) :=
      (map_sum _ _ _).symm

end MultiperplexIdem

section MultiperplexIdeals

/-- Principal ideal `ℝ ε_j` of `multiperplex ℝ (n + 1)` generated by `idemElem n j`. -/
noncomputable def perplexMinimalIdeal (n : ℕ) (j : Fin (2 ^ n)) :
    Ideal (multiperplex ℝ (n + 1)) :=
  Ideal.span {idemElem n j}

/-- Definitional formula for `perplexMinimalIdeal n j`. -/
theorem perplexMinimalIdeal_def (n : ℕ) (j : Fin (2 ^ n)) :
    perplexMinimalIdeal n j = Ideal.span {idemElem n j} :=
  rfl

/-- Membership in `perplexMinimalIdeal n j` means being an `ℝ`-scalar multiple of `idemElem n j`. -/
theorem mem_perplexMinimalIdeal_iff (n : ℕ) (j : Fin (2 ^ n)) (x : multiperplex ℝ (n + 1)) :
    x ∈ perplexMinimalIdeal n j ↔ ∃ r : ℝ, x = r • idemElem n j := by
  rw [perplexMinimalIdeal_def, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨projPerplex ℝ n j y, ?_⟩
    rw [mul_comm, mul_idemElem_eq_projPerplex_smul]
  · rintro ⟨r, rfl⟩
    refine ⟨algebraMap ℝ (multiperplex ℝ (n + 1)) r, ?_⟩
    rw [Algebra.smul_def, mul_comm]

/-- Membership in `perplexMinimalIdeal n j` in terms of `projPerplex`: all components `k ≠ j`
vanish. -/
theorem mem_perplexMinimalIdeal_iff_projPerplex (n : ℕ) (j : Fin (2 ^ n))
    (x : multiperplex ℝ (n + 1)) :
    x ∈ perplexMinimalIdeal n j ↔ ∀ k : Fin (2 ^ n), k ≠ j → projPerplex ℝ n k x = 0 := by
  rw [mem_perplexMinimalIdeal_iff]
  constructor
  · rintro ⟨r, rfl⟩ k hkj
    rw [map_smul, projPerplex_idemElem, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, smul_zero]
  · intro hk
    refine ⟨projPerplex ℝ n j x, ?_⟩
    apply (multiperplexEquivPi ℝ n).injective
    funext k
    change projPerplex ℝ n k x = projPerplex ℝ n k (projPerplex ℝ n j x • idemElem n j)
    rw [map_smul, projPerplex_idemElem, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hk k hkj, hkj]

/-- Sum ideal `⊕_{j ∈ J} ℝ ε_j` of `multiperplex ℝ (n + 1)` generated by `∑ j ∈ J, idemElem n j`. -/
noncomputable def perplexSumIdeal (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    Ideal (multiperplex ℝ (n + 1)) :=
  Ideal.span {∑ j ∈ J, idemElem n j}

/-- Definitional formula for `perplexSumIdeal n J`. -/
theorem perplexSumIdeal_def (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    perplexSumIdeal n J = Ideal.span {∑ j ∈ J, idemElem n j} :=
  rfl

/-- `perplexSumIdeal n ∅ = ⊥`. -/
@[simp]
theorem perplexSumIdeal_empty (n : ℕ) : perplexSumIdeal n ∅ = ⊥ := by
  rw [perplexSumIdeal_def, Finset.sum_empty, Ideal.span_singleton_zero]

/-- `perplexSumIdeal n Finset.univ = ⊤`. -/
@[simp]
theorem perplexSumIdeal_univ (n : ℕ) : perplexSumIdeal n Finset.univ = ⊤ := by
  rw [perplexSumIdeal_def, sum_idemElem, Ideal.span_singleton_one]

/-- `perplexSumIdeal n {j} = perplexMinimalIdeal n j`. -/
@[simp]
theorem perplexSumIdeal_singleton (n : ℕ) (j : Fin (2 ^ n)) :
    perplexSumIdeal n {j} = perplexMinimalIdeal n j := by
  rw [perplexSumIdeal_def, Finset.sum_singleton, perplexMinimalIdeal_def]

/-- Multiperplex projections of the sum idempotent `∑ j ∈ J, idemElem n j`. -/
theorem projPerplex_sum_idemElem (n : ℕ) (J : Finset (Fin (2 ^ n))) (k : Fin (2 ^ n)) :
    projPerplex ℝ n k (∑ j ∈ J, idemElem n j) = if k ∈ J then 1 else 0 := by
  classical
  rw [map_sum]
  simp only [projPerplex_idemElem, Finset.sum_ite_eq]

/-- Membership in `perplexSumIdeal n J` is equivalent to vanishing of all projections off `J`. -/
theorem mem_perplexSumIdeal_iff (n : ℕ) (J : Finset (Fin (2 ^ n)))
    (x : multiperplex ℝ (n + 1)) :
    x ∈ perplexSumIdeal n J ↔ ∀ k : Fin (2 ^ n), k ∉ J → projPerplex ℝ n k x = 0 := by
  rw [perplexSumIdeal_def, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩ k hk
    rw [map_mul, projPerplex_sum_idemElem, ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]
  · intro hk
    refine ⟨x, ?_⟩
    apply (multiperplexEquivPi ℝ n).injective
    funext k
    change projPerplex ℝ n k x = projPerplex ℝ n k ((∑ j ∈ J, idemElem n j) * x)
    rw [map_mul, projPerplex_sum_idemElem]
    by_cases hkJ : k ∈ J
    · simp [hkJ]
    · simp [hkJ, hk k hkJ]

/-- For any index subset `J`, `perplexSumIdeal n J` is the supremum of `perplexMinimalIdeal n j`
over `j ∈ J`. -/
theorem perplexSumIdeal_eq_iSup (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    perplexSumIdeal n J = ⨆ j ∈ J, perplexMinimalIdeal n j := by
  apply le_antisymm
  · rw [perplexSumIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    exact le_biSup (fun j ↦ perplexMinimalIdeal n j) hj (Ideal.subset_span rfl)
  · refine iSup₂_le fun j hj ↦ ?_
    rw [perplexMinimalIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_perplexSumIdeal_iff]
    intro k hkJ
    rw [projPerplex_idemElem]
    have hkj : k ≠ j := fun h ↦ hkJ (h ▸ hj)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hkj

/-- Orthogonal hyperplane ideal `H_j = { η | η * idemElem n j = 0 }` in
`multiperplex ℝ (n + 1)`. -/
noncomputable def perplexHyperplane (n : ℕ) (j : Fin (2 ^ n)) :
    Ideal (multiperplex ℝ (n + 1)) where
  carrier := { η | η * idemElem n j = 0 }
  zero_mem' := zero_mul _
  add_mem' ha hb := by
    change (_ + _) * idemElem n j = 0
    rw [add_mul, ha, hb, add_zero]
  smul_mem' c _ hx := by
    change (c * _) * idemElem n j = 0
    rw [mul_assoc, hx, mul_zero]

/-- Membership in `perplexHyperplane n j` via annihilation by `idemElem n j`. -/
@[simp]
theorem mem_perplexHyperplane_iff (n : ℕ) (j : Fin (2 ^ n)) (η : multiperplex ℝ (n + 1)) :
    η ∈ perplexHyperplane n j ↔ η * idemElem n j = 0 :=
  Iff.rfl

/-- Membership in `perplexHyperplane n j` is equivalent to `projPerplex ℝ n j η = 0`. -/
theorem mem_perplexHyperplane_iff_projPerplex (n : ℕ) (j : Fin (2 ^ n))
    (η : multiperplex ℝ (n + 1)) :
    η ∈ perplexHyperplane n j ↔ projPerplex ℝ n j η = 0 := by
  rw [mem_perplexHyperplane_iff, mul_idemElem_eq_projPerplex_smul]
  constructor
  · intro h
    have hp := congrArg (projPerplex ℝ n j) h
    rw [map_smul, projPerplex_idemElem, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul,
      mul_one, map_zero] at hp
    exact hp
  · intro h
    rw [h, zero_smul]

/-- The minimal ideals `(perplexMinimalIdeal n j).restrictScalars ℝ` are mutually independent. -/
theorem iSupIndep_perplexMinimalIdeal (n : ℕ) :
    iSupIndep (fun j : Fin (2 ^ n) ↦ (perplexMinimalIdeal n j).restrictScalars ℝ) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hxi hxne
  have hle : (⨆ (j : Fin (2 ^ n)) (_ : j ≠ i), (perplexMinimalIdeal n j).restrictScalars ℝ) ≤
      (perplexHyperplane n i).restrictScalars ℝ := by
    refine iSup₂_le fun j hji ↦ ?_
    intro y hy
    change y ∈ perplexHyperplane n i
    rw [mem_perplexHyperplane_iff_projPerplex]
    exact (mem_perplexMinimalIdeal_iff_projPerplex n j y).mp hy i hji.symm
  have hxi' : x ∈ perplexMinimalIdeal n i := hxi
  have hhi : projPerplex ℝ n i x = 0 := (mem_perplexHyperplane_iff_projPerplex n i x).mp (hle hxne)
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k x = projPerplex ℝ n k 0
  rw [map_zero]
  by_cases hki : k = i
  · subst hki
    exact hhi
  · exact (mem_perplexMinimalIdeal_iff_projPerplex n i x).mp hxi' k hki

/-- Ideal-lattice independence of the family `perplexMinimalIdeal n`. -/
theorem iSupIndep_perplexMinimalIdeal_ideal (n : ℕ) :
    iSupIndep (perplexMinimalIdeal n) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hxi hxne
  have hle : (⨆ (j : Fin (2 ^ n)) (_ : j ≠ i), perplexMinimalIdeal n j) ≤
      perplexHyperplane n i := by
    refine iSup₂_le fun j hji ↦ ?_
    rw [perplexMinimalIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_perplexHyperplane_iff]
    exact idemElem_mul_of_ne n hji
  have hhi : projPerplex ℝ n i x = 0 := (mem_perplexHyperplane_iff_projPerplex n i x).mp (hle hxne)
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k x = projPerplex ℝ n k 0
  rw [map_zero]
  by_cases hki : k = i
  · subst hki
    exact hhi
  · exact (mem_perplexMinimalIdeal_iff_projPerplex n i x).mp hxi k hki

/-- `multiperplex ℝ (n + 1)` decomposes as the internal direct sum of the minimal ideals
`perplexMinimalIdeal n j`. -/
theorem directSum_perplexMinimalIdeal (n : ℕ) :
    DirectSum.IsInternal (fun j : Fin (2 ^ n) ↦ (perplexMinimalIdeal n j).restrictScalars ℝ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_perplexMinimalIdeal n) ?_
  rw [eq_top_iff]
  intro η _
  rw [multiperplex_eq_sum_idemElem n η]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  refine Submodule.mem_iSup_of_mem j ?_
  change projPerplex ℝ n j η • idemElem n j ∈ perplexMinimalIdeal n j
  exact (mem_perplexMinimalIdeal_iff n j _).mpr ⟨projPerplex ℝ n j η, rfl⟩

/-- Every element of a proper ideal of `multiperplex ℝ (n + 1)` is either `0` or a zero
divisor. -/
theorem eq_zero_or_isZeroDivisor_of_mem_proper_ideal {n : ℕ}
    {I : Ideal (multiperplex ℝ (n + 1))} (hI : I ≠ ⊤) {η : multiperplex ℝ (n + 1)}
    (hη : η ∈ I) :
    η = 0 ∨ ∃ ζ : multiperplex ℝ (n + 1), ζ ≠ 0 ∧ η * ζ = 0 := by
  by_cases hη0 : η = 0
  · exact Or.inl hη0
  · refine Or.inr ?_
    by_cases hproj : ∃ k : Fin (2 ^ n), projPerplex ℝ n k η = 0
    · obtain ⟨k, hk⟩ := hproj
      refine ⟨idemElem n k, idemElem_ne_zero n k, ?_⟩
      rw [mul_idemElem_eq_projPerplex_smul, hk, zero_smul]
    · push Not at hproj
      let invη : multiperplex ℝ (n + 1) :=
        ∑ k : Fin (2 ^ n), (projPerplex ℝ n k η)⁻¹ • idemElem n k
      have hmul : invη * η = 1 := by
        apply (multiperplexEquivPi ℝ n).injective
        funext k
        change projPerplex ℝ n k (invη * η) = projPerplex ℝ n k 1
        rw [map_mul, map_one, map_sum]
        simp only [map_smul, projPerplex_idemElem, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact inv_mul_cancel₀ (hproj k)
      have hone : (1 : multiperplex ℝ (n + 1)) ∈ I := by
        rw [← hmul]
        exact I.mul_mem_left invη hη
      exact absurd (Ideal.eq_top_of_isUnit_mem I hone isUnit_one) hI

/-- Every `perplexMinimalIdeal n j` is an atom (minimal nonzero ideal) of
`multiperplex ℝ (n + 1)`. -/
theorem isAtom_perplexMinimalIdeal (n : ℕ) (j : Fin (2 ^ n)) :
    IsAtom (perplexMinimalIdeal n j) := by
  refine ⟨fun hbot ↦ ?_, fun I hI ↦ ?_⟩
  · have hmem : idemElem n j ∈ perplexMinimalIdeal n j := Ideal.subset_span rfl
    rw [hbot, Ideal.mem_bot] at hmem
    exact idemElem_ne_zero n j hmem
  · by_contra hne
    rw [← Ne.eq_def] at hne
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨r, rfl⟩ := (mem_perplexMinimalIdeal_iff n j x).mp (hI.le hxI)
    have hr0 : r ≠ 0 := by
      intro hr
      apply hx0
      rw [hr, zero_smul]
    have hidem : idemElem n j ∈ I := by
      have hmul : (algebraMap ℝ (multiperplex ℝ (n + 1)) r⁻¹) * (r • idemElem n j) =
          idemElem n j := by
        rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hr0, one_smul]
      rw [← hmul]
      exact I.mul_mem_left _ hxI
    have hle : perplexMinimalIdeal n j ≤ I := by
      rw [perplexMinimalIdeal_def, Ideal.span_le, Set.singleton_subset_iff]
      exact hidem
    exact hI.not_ge hle

/-- Every nonzero ideal of `multiperplex ℝ (n + 1)` contains at least one minimal ideal
`perplexMinimalIdeal n j`. -/
theorem exists_perplexMinimalIdeal_le {n : ℕ} {I : Ideal (multiperplex ℝ (n + 1))}
    (hI : I ≠ ⊥) : ∃ j : Fin (2 ^ n), perplexMinimalIdeal n j ≤ I := by
  obtain ⟨η, hηI, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hproj : ∃ j : Fin (2 ^ n), projPerplex ℝ n j η ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hη0
    apply (multiperplexEquivPi ℝ n).injective
    funext j
    change projPerplex ℝ n j η = projPerplex ℝ n j 0
    rw [map_zero, hall j]
  obtain ⟨j, hj⟩ := hproj
  refine ⟨j, ?_⟩
  rw [perplexMinimalIdeal_def, Ideal.span_le, Set.singleton_subset_iff]
  have hidem : (algebraMap ℝ (multiperplex ℝ (n + 1)) (projPerplex ℝ n j η)⁻¹ * idemElem n j) *
      η = idemElem n j := by
    rw [mul_assoc, mul_comm (idemElem n j) η, mul_idemElem_eq_projPerplex_smul,
      ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hj, one_smul]
  rw [← hidem]
  exact I.mul_mem_left _ hηI

/-- Complete classification of multiperplex ideals: every ideal `I` of `multiperplex ℝ (n + 1)`
equals `perplexSumIdeal n J` (and `⨆ j ∈ J, perplexMinimalIdeal n j`) for a subset `J`, with
`J.Nonempty` when `I ≠ ⊥`. -/
theorem exists_finset_perplexIdeal_eq {n : ℕ} (I : Ideal (multiperplex ℝ (n + 1))) :
    ∃ J : Finset (Fin (2 ^ n)),
      I = perplexSumIdeal n J ∧
        I = ⨆ j ∈ J, perplexMinimalIdeal n j ∧
        (I ≠ ⊥ → J.Nonempty) := by
  classical
  let J : Finset (Fin (2 ^ n)) := Finset.univ.filter fun j ↦ idemElem n j ∈ I
  have hI : I = perplexSumIdeal n J := by
    apply le_antisymm
    · intro η hη
      rw [mem_perplexSumIdeal_iff]
      intro k hkJ
      by_contra hk0
      have hk_mem : idemElem n k ∈ I := by
        have hmul : (algebraMap ℝ (multiperplex ℝ (n + 1)) (projPerplex ℝ n k η)⁻¹ *
            idemElem n k) * η = idemElem n k := by
          rw [mul_assoc, mul_comm (idemElem n k) η, mul_idemElem_eq_projPerplex_smul,
            ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hk0, one_smul]
        rw [← hmul]
        exact I.mul_mem_left _ hη
      exact hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_mem⟩)
    · rw [perplexSumIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact I.sum_mem fun j hj ↦ (Finset.mem_filter.mp hj).2
  refine ⟨J, hI, hI.trans (perplexSumIdeal_eq_iSup n J), fun hbot ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_perplexMinimalIdeal_le hbot
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj (Ideal.subset_span rfl)⟩⟩

/-- Every orthogonal hyperplane `perplexHyperplane n j` is a maximal ideal of
`multiperplex ℝ (n + 1)`. -/
theorem isMaximal_perplexHyperplane (n : ℕ) (j : Fin (2 ^ n)) :
    (perplexHyperplane n j).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun I x hHI hxH hxI ↦ ?_⟩
  · rw [mem_perplexHyperplane_iff, one_mul] at h1
    exact idemElem_ne_zero n j h1
  · rw [mem_perplexHyperplane_iff_projPerplex] at hxH
    have hidem : idemElem n j ∈ I := by
      have hmul : (algebraMap ℝ (multiperplex ℝ (n + 1)) (projPerplex ℝ n j x)⁻¹ *
          idemElem n j) * x = idemElem n j := by
        rw [mul_assoc, mul_comm (idemElem n j) x, mul_idemElem_eq_projPerplex_smul,
          ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hxH, one_smul]
      rw [← hmul]
      exact I.mul_mem_left _ hxI
    have hcomp : 1 - idemElem n j ∈ perplexHyperplane n j := by
      rw [mem_perplexHyperplane_iff, sub_mul, one_mul, idemElem_mul_self, sub_self]
    have hone : (1 : multiperplex ℝ (n + 1)) = (1 - idemElem n j) + idemElem n j := by
      abel
    rw [hone]
    exact I.add_mem (hHI hcomp) hidem

/-- Every sum ideal `perplexSumIdeal n J` equals the intersection of the hyperplanes
`perplexHyperplane n k` for `k ∈ Jᶜ`. -/
theorem perplexSumIdeal_eq_iInf_perplexHyperplane (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    perplexSumIdeal n J = ⨅ k ∈ Jᶜ, perplexHyperplane n k := by
  ext x
  simp only [mem_perplexSumIdeal_iff, Ideal.mem_iInf, Finset.mem_compl,
    mem_perplexHyperplane_iff_projPerplex]

/-- An ideal of `multiperplex ℝ (n + 1)` is an atom iff it equals `perplexMinimalIdeal n j` for
some `j`. -/
theorem isAtom_perplexIdeal_iff {n : ℕ} (I : Ideal (multiperplex ℝ (n + 1))) :
    IsAtom I ↔ ∃ j : Fin (2 ^ n), I = perplexMinimalIdeal n j := by
  constructor
  · intro hI
    obtain ⟨j, hj⟩ := exists_perplexMinimalIdeal_le hI.1
    exact ⟨j, (hI.le_iff.mp hj).resolve_left (isAtom_perplexMinimalIdeal n j).1 |>.symm⟩
  · rintro ⟨j, rfl⟩
    exact isAtom_perplexMinimalIdeal n j

/-- An ideal of `multiperplex ℝ (n + 1)` is maximal iff it equals `perplexHyperplane n j` for
some `j`. -/
theorem isMaximal_perplexIdeal_iff {n : ℕ} (I : Ideal (multiperplex ℝ (n + 1))) :
    I.IsMaximal ↔ ∃ j : Fin (2 ^ n), I = perplexHyperplane n j := by
  constructor
  · intro hI
    obtain ⟨J, hIJ, -⟩ := exists_finset_perplexIdeal_eq I
    have hne : J ≠ Finset.univ := by
      intro hJ
      rw [hJ, perplexSumIdeal_univ] at hIJ
      exact hI.ne_top hIJ
    obtain ⟨k, hk⟩ : Jᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hc
      apply hne
      rw [← compl_compl J, hc]
      simp
    have hle : I ≤ perplexHyperplane n k := by
      rw [hIJ, perplexSumIdeal_eq_iInf_perplexHyperplane]
      exact iInf₂_le k hk
    exact ⟨k, hI.eq_of_le (isMaximal_perplexHyperplane n k).ne_top hle⟩
  · rintro ⟨j, rfl⟩
    exact isMaximal_perplexHyperplane n j

end MultiperplexIdeals

section ComplexificationAndRealization

private lemma mul_rePerplex_imPerplex {n : ℕ} (c η : Multicomplex ℝ (n + 1)) :
    (((rePerplex n c * rePerplex n η - imPerplex n c * imPerplex n η :
        multiperplex ℝ (n + 1)) : Multicomplex ℝ (n + 1)) +
      Complex.I • ((rePerplex n c * imPerplex n η + imPerplex n c * rePerplex n η :
        multiperplex ℝ (n + 1)) : Multicomplex ℝ (n + 1))) = c * η := by
  have hc := (rePerplex_add_I_smul_imPerplex n c).symm
  have hη := (rePerplex_add_I_smul_imPerplex n η).symm
  conv_rhs => rw [hc, hη]
  rw [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul,
    Subalgebra.coe_mul, Subalgebra.coe_mul, smul_add]
  have hII : (Complex.I • (imPerplex n c : Multicomplex ℝ (n + 1))) *
      (Complex.I • (imPerplex n η : Multicomplex ℝ (n + 1))) =
      -((imPerplex n c : Multicomplex ℝ (n + 1)) * (imPerplex n η : Multicomplex ℝ (n + 1))) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
  have h12 : (rePerplex n c : Multicomplex ℝ (n + 1)) *
      (Complex.I • (imPerplex n η : Multicomplex ℝ (n + 1))) =
      Complex.I • ((rePerplex n c : Multicomplex ℝ (n + 1)) *
        (imPerplex n η : Multicomplex ℝ (n + 1))) := by
    rw [mul_smul_comm]
  have h21 : (Complex.I • (imPerplex n c : Multicomplex ℝ (n + 1))) *
      (rePerplex n η : Multicomplex ℝ (n + 1)) =
      Complex.I • ((imPerplex n c : Multicomplex ℝ (n + 1)) *
        (rePerplex n η : Multicomplex ℝ (n + 1))) := by
    rw [smul_mul_assoc]
  rw [add_mul, mul_add, mul_add, hII, h12, h21]
  abel

/-- Complexification `I_D ⊕ i I_D` of a multiperplex ideal `I_D : Ideal (multiperplex ℝ (n + 1))`,
forming an ideal of `Multicomplex ℝ (n + 1)`. -/
noncomputable def complexifyIdeal {n : ℕ} (I_D : Ideal (multiperplex ℝ (n + 1))) :
    Ideal (Multicomplex ℝ (n + 1)) where
  carrier := { η | rePerplex n η ∈ I_D ∧ imPerplex n η ∈ I_D }
  zero_mem' := by simp
  add_mem' ha hb := by
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact I_D.add_mem ha.1 hb.1
    · rw [map_add]
      exact I_D.add_mem ha.2 hb.2
  smul_mem' c η hη := by
    have heq := eq_rePerplex_imPerplex n (mul_rePerplex_imPerplex c η)
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, ← heq.1]
      exact I_D.sub_mem (I_D.mul_mem_left _ hη.1) (I_D.mul_mem_left _ hη.2)
    · rw [smul_eq_mul, ← heq.2]
      exact I_D.add_mem (I_D.mul_mem_left _ hη.2) (I_D.mul_mem_left _ hη.1)

/-- Membership in `complexifyIdeal I_D` in terms of `rePerplex` and `imPerplex`. -/
@[simp]
theorem mem_complexifyIdeal_iff {n : ℕ} {I_D : Ideal (multiperplex ℝ (n + 1))}
    {η : Multicomplex ℝ (n + 1)} :
    η ∈ complexifyIdeal I_D ↔ rePerplex n η ∈ I_D ∧ imPerplex n η ∈ I_D :=
  Iff.rfl

/-- Characterization of `complexifyIdeal I_D` as `I_D ⊕ i I_D`. -/
theorem mem_complexifyIdeal_iff_exists {n : ℕ} {I_D : Ideal (multiperplex ℝ (n + 1))}
    {η : Multicomplex ℝ (n + 1)} :
    η ∈ complexifyIdeal I_D ↔
      ∃ d₁ ∈ I_D, ∃ d₂ ∈ I_D,
        η = (d₁ : Multicomplex ℝ (n + 1)) + Complex.I • (d₂ : Multicomplex ℝ (n + 1)) := by
  constructor
  · intro hη
    rw [mem_complexifyIdeal_iff] at hη
    exact ⟨rePerplex n η, hη.1, imPerplex n η, hη.2, (rePerplex_add_I_smul_imPerplex n η).symm⟩
  · rintro ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    have heq := eq_rePerplex_imPerplex n (rfl :
      (d₁ : Multicomplex ℝ (n + 1)) + Complex.I • (d₂ : Multicomplex ℝ (n + 1)) = _)
    rw [mem_complexifyIdeal_iff, ← heq.1, ← heq.2]
    exact ⟨hd₁, hd₂⟩

/-- Set realization operator `R(A) = { η ∈ A | totalConj η = η }` on subsets
`A ⊆ Multicomplex ℝ (n + 1)`. -/
def realizeSet {n : ℕ} (A : Set (Multicomplex ℝ (n + 1))) : Set (Multicomplex ℝ (n + 1)) :=
  { η ∈ A | totalConj ℝ (n + 1) η = η }

/-- Membership in `realizeSet A`. -/
@[simp]
theorem mem_realizeSet_iff {n : ℕ} {A : Set (Multicomplex ℝ (n + 1))}
    {η : Multicomplex ℝ (n + 1)} :
    η ∈ realizeSet A ↔ η ∈ A ∧ totalConj ℝ (n + 1) η = η :=
  Iff.rfl

/-- Every element of `realizeSet A` lies in `multiperplex ℝ (n + 1)`. -/
theorem realizeSet_subset_multiperplex {n : ℕ} (A : Set (Multicomplex ℝ (n + 1))) :
    realizeSet A ⊆ (multiperplex ℝ (n + 1) : Set (Multicomplex ℝ (n + 1))) :=
  fun _ h ↦ h.2

/-- Realization `R(I_M)` of a multicomplex ideal `I_M : Ideal (Multicomplex ℝ (n + 1))` as an ideal
of `multiperplex ℝ (n + 1)`. -/
def realizeIdeal {n : ℕ} (I_M : Ideal (Multicomplex ℝ (n + 1))) :
    Ideal (multiperplex ℝ (n + 1)) :=
  I_M.comap (multiperplex ℝ (n + 1)).val.toRingHom

/-- Membership in `realizeIdeal I_M` means the coercion to `Multicomplex ℝ (n + 1)` lies in
`I_M`. -/
@[simp]
theorem mem_realizeIdeal_iff {n : ℕ} {I_M : Ideal (Multicomplex ℝ (n + 1))}
    {d : multiperplex ℝ (n + 1)} :
    d ∈ realizeIdeal I_M ↔ (d : Multicomplex ℝ (n + 1)) ∈ I_M := by
  rw [realizeIdeal, Ideal.mem_comap]
  rfl

/-- Image of `realizeIdeal I_M` in `Multicomplex ℝ (n + 1)` equals `realizeSet I_M`. -/
theorem coe_realizeIdeal_eq_realizeSet {n : ℕ} (I_M : Ideal (Multicomplex ℝ (n + 1))) :
    Subtype.val '' (realizeIdeal I_M : Set (multiperplex ℝ (n + 1))) =
      realizeSet (I_M : Set (Multicomplex ℝ (n + 1))) := by
  ext η
  simp only [Set.mem_image, SetLike.mem_coe, mem_realizeIdeal_iff, mem_realizeSet_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨hd, totalConj_of_mem_multiperplex d.2⟩
  · rintro ⟨hη, hconj⟩
    exact ⟨⟨η, hconj⟩, hη, rfl⟩

/-- Every ideal of `Multicomplex ℝ (n + 1)` is invariant under `totalConj`. -/
theorem totalConj_mem_of_mem_ideal {n : ℕ} {I_M : Ideal (Multicomplex ℝ (n + 1))}
    {η : Multicomplex ℝ (n + 1)} (hη : η ∈ I_M) :
    totalConj ℝ (n + 1) η ∈ I_M := by
  classical
  let ζ : Multicomplex ℝ (n + 1) :=
    ∑ k : Fin (2 ^ n),
      (if projℂ n k η = 0 then 0 else star (projℂ n k η) / projℂ n k η) • canonIdem ℝ n k
  have hmul : ζ * η = totalConj ℝ (n + 1) η := by
    apply (canonComplexEquiv n).injective
    funext k
    rw [← projℂ_apply, ← projℂ_apply, map_mul, projℂ_totalConj, map_sum]
    simp only [map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hk : projℂ n k η = 0
    · simp [hk]
    · simp [hk, div_mul_cancel₀ _ hk]
  rw [← hmul]
  exact I_M.mul_mem_left ζ hη

/-- Realization is a left inverse to complexification on multiperplex ideals. -/
theorem realizeIdeal_complexifyIdeal (n : ℕ) (I_D : Ideal (multiperplex ℝ (n + 1))) :
    realizeIdeal (complexifyIdeal I_D) = I_D := by
  ext d
  rw [mem_realizeIdeal_iff, mem_complexifyIdeal_iff]
  have heq := eq_rePerplex_imPerplex n (by simp :
    (d : Multicomplex ℝ (n + 1)) + Complex.I • ((0 : multiperplex ℝ (n + 1)) :
      Multicomplex ℝ (n + 1)) = (d : Multicomplex ℝ (n + 1)))
  rw [← heq.1, ← heq.2]
  simp [I_D.zero_mem]

/-- Complexification is a left inverse to realization on multicomplex ideals. -/
theorem complexifyIdeal_realizeIdeal (n : ℕ) (I_M : Ideal (Multicomplex ℝ (n + 1))) :
    complexifyIdeal (realizeIdeal I_M) = I_M := by
  ext η
  rw [mem_complexifyIdeal_iff, mem_realizeIdeal_iff, mem_realizeIdeal_iff]
  constructor
  · rintro ⟨hre, him⟩
    rw [← rePerplex_add_I_smul_imPerplex n η]
    have him' : Complex.I • (imPerplex n η : Multicomplex ℝ (n + 1)) ∈ I_M := by
      rw [Algebra.smul_def]
      exact I_M.mul_mem_left _ him
    exact I_M.add_mem hre him'
  · intro hη
    have hconj : totalConj ℝ (n + 1) η ∈ I_M := totalConj_mem_of_mem_ideal hη
    refine ⟨?_, ?_⟩
    · rw [rePerplex_coe, ← coe_smul (2 : ℝ)⁻¹ _, Algebra.smul_def]
      exact I_M.mul_mem_left _ (I_M.add_mem hη hconj)
    · rw [imPerplex_coe, ← coe_smul (-(2 : ℝ)⁻¹) _, Algebra.smul_def, Algebra.smul_def]
      exact I_M.mul_mem_left _ (I_M.mul_mem_left _ (I_M.sub_mem hη hconj))

/-- Order isomorphism between multiperplex ideals and multicomplex ideals given by complexification
and realization. -/
noncomputable def idealOrderIso (n : ℕ) :
    Ideal (multiperplex ℝ (n + 1)) ≃o Ideal (Multicomplex ℝ (n + 1)) where
  toFun := complexifyIdeal
  invFun := realizeIdeal
  left_inv := realizeIdeal_complexifyIdeal n
  right_inv := complexifyIdeal_realizeIdeal n
  map_rel_iff' := by
    intro I₁ I₂
    constructor
    · intro h d hd
      have h1 : (d : Multicomplex ℝ (n + 1)) ∈ complexifyIdeal I₁ := by
        rw [mem_complexifyIdeal_iff_exists]
        exact ⟨d, hd, 0, I₁.zero_mem, by simp⟩
      have h2 : (d : Multicomplex ℝ (n + 1)) ∈ complexifyIdeal I₂ := h h1
      rw [mem_complexifyIdeal_iff] at h2
      have heq := eq_rePerplex_imPerplex n (by simp :
        (d : Multicomplex ℝ (n + 1)) + Complex.I • ((0 : multiperplex ℝ (n + 1)) :
          Multicomplex ℝ (n + 1)) = (d : Multicomplex ℝ (n + 1)))
      rw [← heq.1] at h2
      exact h2.1
    · intro h η hη
      change η ∈ complexifyIdeal I₂
      change η ∈ complexifyIdeal I₁ at hη
      rw [mem_complexifyIdeal_iff] at hη ⊢
      exact ⟨h hη.1, h hη.2⟩

/-- Evaluation of `idealOrderIso n` is `complexifyIdeal`. -/
@[simp]
theorem idealOrderIso_apply (n : ℕ) (I_D : Ideal (multiperplex ℝ (n + 1))) :
    idealOrderIso n I_D = complexifyIdeal I_D :=
  rfl

/-- Inverse evaluation of `idealOrderIso n` is `realizeIdeal`. -/
@[simp]
theorem idealOrderIso_symm_apply (n : ℕ) (I_M : Ideal (Multicomplex ℝ (n + 1))) :
    (idealOrderIso n).symm I_M = realizeIdeal I_M :=
  rfl

/-- `idealOrderIso n` preserves finite intersections (lattice meets). -/
theorem idealOrderIso_map_inf (n : ℕ) (I₁ I₂ : Ideal (multiperplex ℝ (n + 1))) :
    idealOrderIso n (I₁ ⊓ I₂) = idealOrderIso n I₁ ⊓ idealOrderIso n I₂ :=
  (idealOrderIso n).map_inf I₁ I₂

end ComplexificationAndRealization

section MulticomplexIdeals

/-- Principal ideal `ℂ ε_j` of `Multicomplex ℝ (n + 1)` generated by `canonIdem ℝ n j`. -/
noncomputable def mplexMinimalIdeal (n : ℕ) (j : Fin (2 ^ n)) :
    Ideal (Multicomplex ℝ (n + 1)) :=
  Ideal.span {canonIdem ℝ n j}

/-- Definitional formula for `mplexMinimalIdeal n j`. -/
theorem mplexMinimalIdeal_def (n : ℕ) (j : Fin (2 ^ n)) :
    mplexMinimalIdeal n j = Ideal.span {canonIdem ℝ n j} :=
  rfl

/-- Membership in `mplexMinimalIdeal n j` means being a `ℂ`-scalar multiple of `canonIdem ℝ n j`. -/
theorem mem_mplexMinimalIdeal_iff (n : ℕ) (j : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    η ∈ mplexMinimalIdeal n j ↔ ∃ z : ℂ, η = z • canonIdem ℝ n j := by
  rw [mplexMinimalIdeal_def, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨ζ, rfl⟩
    refine ⟨projℂ n j ζ, ?_⟩
    rw [mul_comm, mul_canonIdem_eq_projℂ_smul]
  · rintro ⟨z, rfl⟩
    refine ⟨algebraMap ℂ (Multicomplex ℝ (n + 1)) z, ?_⟩
    rw [mul_comm, ← Algebra.smul_def]

/-- Membership in `mplexMinimalIdeal n j` is equivalent to vanishing of all `projℂ` components
at indices `k ≠ j`. -/
theorem mem_mplexMinimalIdeal_iff_projℂ (n : ℕ) (j : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    η ∈ mplexMinimalIdeal n j ↔ ∀ k : Fin (2 ^ n), k ≠ j → projℂ n k η = 0 := by
  rw [mem_mplexMinimalIdeal_iff]
  constructor
  · rintro ⟨z, rfl⟩ k hkj
    rw [map_smul, projℂ_canonIdem, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, smul_zero]
  · intro hk
    refine ⟨projℂ n j η, ?_⟩
    apply (canonComplexEquiv n).injective
    funext k
    rw [← projℂ_apply, map_smul, Pi.smul_apply, ← projℂ_apply, projℂ_canonIdem, smul_eq_mul]
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hk k hkj, hkj]

/-- Complexification of `perplexMinimalIdeal n j` is `mplexMinimalIdeal n j`. -/
@[simp]
theorem complexifyIdeal_perplexMinimalIdeal (n : ℕ) (j : Fin (2 ^ n)) :
    complexifyIdeal (perplexMinimalIdeal n j) = mplexMinimalIdeal n j := by
  ext η
  simp only [mem_complexifyIdeal_iff, mem_perplexMinimalIdeal_iff_projPerplex,
    mem_mplexMinimalIdeal_iff_projℂ, projPerplex_rePerplex, projPerplex_imPerplex]
  constructor
  · intro ⟨hre, him⟩ k hkj
    exact Complex.ext (hre k hkj) (him k hkj)
  · intro h
    exact ⟨fun k hkj ↦ congrArg Complex.re (h k hkj), fun k hkj ↦ congrArg Complex.im (h k hkj)⟩

/-- Every `mplexMinimalIdeal n j` is an atom of `Ideal (Multicomplex ℝ (n + 1))`. -/
theorem isAtom_mplexMinimalIdeal (n : ℕ) (j : Fin (2 ^ n)) :
    IsAtom (mplexMinimalIdeal n j) := by
  rw [← complexifyIdeal_perplexMinimalIdeal, ← idealOrderIso_apply, OrderIso.isAtom_iff]
  exact isAtom_perplexMinimalIdeal n j

/-- Orthogonal multicomplex hyperplane `E_j = { η | η * canonIdem ℝ n j = 0 }`. -/
noncomputable def mplexHyperplane (n : ℕ) (j : Fin (2 ^ n)) :
    Ideal (Multicomplex ℝ (n + 1)) where
  carrier := { η | η * canonIdem ℝ n j = 0 }
  zero_mem' := zero_mul _
  add_mem' ha hb := by
    change (_ + _) * canonIdem ℝ n j = 0
    rw [add_mul, ha, hb, add_zero]
  smul_mem' c _ hx := by
    change (c * _) * canonIdem ℝ n j = 0
    rw [mul_assoc, hx, mul_zero]

/-- Membership in `mplexHyperplane n j` via annihilation by `canonIdem ℝ n j`. -/
@[simp]
theorem mem_mplexHyperplane_iff (n : ℕ) (j : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    η ∈ mplexHyperplane n j ↔ η * canonIdem ℝ n j = 0 :=
  Iff.rfl

/-- Membership in `mplexHyperplane n j` is equivalent to `projℂ n j η = 0`. -/
theorem mem_mplexHyperplane_iff_projℂ (n : ℕ) (j : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    η ∈ mplexHyperplane n j ↔ projℂ n j η = 0 := by
  rw [mem_mplexHyperplane_iff, mul_canonIdem_eq_projℂ_smul]
  constructor
  · intro h
    have hp := congrArg (projℂ n j) h
    rw [map_smul, projℂ_canonIdem, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul,
      mul_one, map_zero] at hp
    exact hp
  · intro h
    rw [h, zero_smul]

/-- Complexification of `perplexHyperplane n j` is `mplexHyperplane n j`. -/
@[simp]
theorem complexifyIdeal_perplexHyperplane (n : ℕ) (j : Fin (2 ^ n)) :
    complexifyIdeal (perplexHyperplane n j) = mplexHyperplane n j := by
  ext η
  simp only [mem_complexifyIdeal_iff, mem_perplexHyperplane_iff_projPerplex,
    mem_mplexHyperplane_iff_projℂ, projPerplex_rePerplex, projPerplex_imPerplex,
    Complex.ext_iff, Complex.zero_re, Complex.zero_im]

/-- Every multicomplex hyperplane `mplexHyperplane n j` is a maximal ideal of
`Multicomplex ℝ (n + 1)`. -/
theorem isMaximal_mplexHyperplane (n : ℕ) (j : Fin (2 ^ n)) :
    (mplexHyperplane n j).IsMaximal := by
  rw [Ideal.isMaximal_def, ← complexifyIdeal_perplexHyperplane, ← idealOrderIso_apply,
    OrderIso.isCoatom_iff, ← Ideal.isMaximal_def]
  exact isMaximal_perplexHyperplane n j

/-- Sum ideal `I_J = ⊕_{j ∈ J} ℂ ε_j` of `Multicomplex ℝ (n + 1)` generated by
`∑ j ∈ J, canonIdem ℝ n j`. -/
noncomputable def mplexSumIdeal (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    Ideal (Multicomplex ℝ (n + 1)) :=
  Ideal.span {∑ j ∈ J, canonIdem ℝ n j}

/-- Definitional formula for `mplexSumIdeal n J`. -/
theorem mplexSumIdeal_def (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    mplexSumIdeal n J = Ideal.span {∑ j ∈ J, canonIdem ℝ n j} :=
  rfl

/-- `mplexSumIdeal n ∅ = ⊥`. -/
@[simp]
theorem mplexSumIdeal_empty (n : ℕ) : mplexSumIdeal n ∅ = ⊥ := by
  rw [mplexSumIdeal_def, Finset.sum_empty, Ideal.span_singleton_zero]

/-- `mplexSumIdeal n Finset.univ = ⊤`. -/
@[simp]
theorem mplexSumIdeal_univ (n : ℕ) : mplexSumIdeal n Finset.univ = ⊤ := by
  rw [mplexSumIdeal_def, sum_canonIdem, Ideal.span_singleton_one]

/-- `mplexSumIdeal n {j} = mplexMinimalIdeal n j`. -/
@[simp]
theorem mplexSumIdeal_singleton (n : ℕ) (j : Fin (2 ^ n)) :
    mplexSumIdeal n {j} = mplexMinimalIdeal n j := by
  rw [mplexSumIdeal_def, Finset.sum_singleton, mplexMinimalIdeal_def]

/-- Canonical `ℂ`-projections of the sum idempotent `∑ j ∈ J, canonIdem ℝ n j`. -/
theorem projℂ_sum_canonIdem (n : ℕ) (J : Finset (Fin (2 ^ n))) (k : Fin (2 ^ n)) :
    projℂ n k (∑ j ∈ J, canonIdem ℝ n j) = if k ∈ J then 1 else 0 := by
  classical
  rw [map_sum]
  simp only [projℂ_canonIdem, Finset.sum_ite_eq]

/-- Membership in `mplexSumIdeal n J` is equivalent to vanishing of `projℂ` at all indices outside
`J`. -/
theorem mem_mplexSumIdeal_iff (n : ℕ) (J : Finset (Fin (2 ^ n))) (η : Multicomplex ℝ (n + 1)) :
    η ∈ mplexSumIdeal n J ↔ ∀ k : Fin (2 ^ n), k ∉ J → projℂ n k η = 0 := by
  rw [mplexSumIdeal_def, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨ζ, rfl⟩ k hk
    rw [map_mul, projℂ_sum_canonIdem, ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]
  · intro hk
    refine ⟨η, ?_⟩
    apply (canonComplexEquiv n).injective
    funext k
    rw [← projℂ_apply, ← projℂ_apply, map_mul, projℂ_sum_canonIdem]
    by_cases hkJ : k ∈ J
    · simp [hkJ]
    · simp [hkJ, hk k hkJ]

/-- Complexification of `perplexSumIdeal n J` is `mplexSumIdeal n J`. -/
@[simp]
theorem complexifyIdeal_perplexSumIdeal (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    complexifyIdeal (perplexSumIdeal n J) = mplexSumIdeal n J := by
  ext η
  simp only [mem_complexifyIdeal_iff, mem_perplexSumIdeal_iff, mem_mplexSumIdeal_iff,
    projPerplex_rePerplex, projPerplex_imPerplex]
  constructor
  · intro ⟨hre, him⟩ k hkJ
    exact Complex.ext (hre k hkJ) (him k hkJ)
  · intro h
    exact ⟨fun k hkJ ↦ congrArg Complex.re (h k hkJ), fun k hkJ ↦ congrArg Complex.im (h k hkJ)⟩

/-- Complete classification of multicomplex ideals: every ideal `I` of `Multicomplex ℝ (n + 1)`
equals `mplexSumIdeal n J`, `⨆ j ∈ J, mplexMinimalIdeal n j`, and
`⨅ k ∈ Jᶜ, mplexHyperplane n k`, with `J.Nonempty` when `I ≠ ⊥`. -/
theorem exists_finset_mplexIdeal_eq {n : ℕ} (I : Ideal (Multicomplex ℝ (n + 1))) :
    ∃ J : Finset (Fin (2 ^ n)),
      I = mplexSumIdeal n J ∧
        I = ⨆ j ∈ J, mplexMinimalIdeal n j ∧
        I = ⨅ k ∈ Jᶜ, mplexHyperplane n k ∧
        (I ≠ ⊥ → J.Nonempty) := by
  obtain ⟨J, hJ, hsup, hne⟩ := exists_finset_perplexIdeal_eq (realizeIdeal I)
  have hI : I = complexifyIdeal (realizeIdeal I) := (complexifyIdeal_realizeIdeal n I).symm
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · rw [hI, hJ, complexifyIdeal_perplexSumIdeal]
  · rw [hI, hsup, ← idealOrderIso_apply]
    simp only [map_iSup, idealOrderIso_apply, complexifyIdeal_perplexMinimalIdeal]
  · rw [hI, hJ, perplexSumIdeal_eq_iInf_perplexHyperplane, ← idealOrderIso_apply]
    simp only [map_iInf, idealOrderIso_apply, complexifyIdeal_perplexHyperplane]
  · intro hbot
    apply hne
    intro hD
    apply hbot
    rw [hI, hD, ← idealOrderIso_apply, map_bot]

/-- Non-unital `ℂ`-algebra isomorphism `(Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) ≃ₙₐ[ℂ]
mplexSumIdeal n Jᶜ`. -/
noncomputable def quotientMplexSumIdealEquiv (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    (Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) ≃ₙₐ[ℂ] mplexSumIdeal n Jᶜ :=
  let eJc : Multicomplex ℝ (n + 1) := ∑ k ∈ Jᶜ, canonIdem ℝ n k
  have heJc (k : Fin (2 ^ n)) : projℂ n k eJc = if k ∈ Jᶜ then 1 else 0 :=
    projℂ_sum_canonIdem n Jᶜ k
  let baseAdd : Multicomplex ℝ (n + 1) →+ mplexSumIdeal n Jᶜ :=
    { toFun η := ⟨η * eJc, Ideal.mul_mem_left _ η (Ideal.subset_span rfl)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' η ζ := by apply Subtype.ext; simp [add_mul] }
  let fwdAdd : (Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) →+ mplexSumIdeal n Jᶜ :=
    QuotientAddGroup.lift (mplexSumIdeal n J).toAddSubgroup baseAdd fun η hη ↦ by
      apply Subtype.ext
      change η * eJc = 0
      have hη' : η ∈ mplexSumIdeal n J := hη
      rw [mem_mplexSumIdeal_iff] at hη'
      apply (canonComplexEquiv n).injective
      funext k
      rw [← projℂ_apply, map_mul, map_zero, Pi.zero_apply, heJc]
      by_cases hk : k ∈ J
      · simp [hk]
      · have hk' : k ∈ Jᶜ := Finset.mem_compl.mpr hk
        simp [hk', hη' k hk]
  let fwd : (Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) ≃+* mplexSumIdeal n Jᶜ :=
    { toFun := fwdAdd
      invFun x := Ideal.Quotient.mk (mplexSumIdeal n J) x.1
      left_inv x := by
        refine Quotient.inductionOn' x fun η ↦ ?_
        change Ideal.Quotient.mk (mplexSumIdeal n J) (η * eJc) =
          Ideal.Quotient.mk (mplexSumIdeal n J) η
        rw [Ideal.Quotient.eq, mem_mplexSumIdeal_iff]
        intro k hkJ
        rw [map_sub, map_mul, heJc,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_compl.mpr hkJ) h,
          mul_one, sub_self]
      right_inv x := by
        apply Subtype.ext
        change x.1 * eJc = x.1
        have hx := (mem_mplexSumIdeal_iff n Jᶜ x.1).mp x.2
        apply (canonComplexEquiv n).injective
        funext k
        rw [← projℂ_apply, ← projℂ_apply, map_mul, heJc]
        by_cases hk : k ∈ Jᶜ
        · simp [hk]
        · simp [hk, hx k hk]
      map_mul' x y := by
        refine Quotient.inductionOn₂' x y fun η ζ ↦ ?_
        apply Subtype.ext
        change (η * ζ) * eJc = (η * eJc) * (ζ * eJc)
        apply (canonComplexEquiv n).injective
        funext k
        simp only [← projℂ_apply, map_mul, heJc]
        by_cases hk : k ∈ Jᶜ <;> simp [hk]
      map_add' := fwdAdd.map_add' }
  { toRingEquiv := fwd
    map_smul' c x := by
      refine Quotient.inductionOn' x fun η ↦ ?_
      apply Subtype.ext
      have hsmul : c • Ideal.Quotient.mk (mplexSumIdeal n J) η =
          Ideal.Quotient.mk (mplexSumIdeal n J) (c • η) :=
        (_root_.map_smul (Ideal.Quotient.mkₐ ℂ (mplexSumIdeal n J)) c η).symm
      change (fwd (c • Ideal.Quotient.mk (mplexSumIdeal n J) η) : Multicomplex ℝ (n + 1)) =
        c • (fwd (Ideal.Quotient.mk (mplexSumIdeal n J) η) : Multicomplex ℝ (n + 1))
      rw [hsmul]
      change (c • η) * eJc = c • (η * eJc)
      rw [smul_mul_assoc] }

/-- Evaluation of `quotientMplexSumIdealEquiv n J` on `Ideal.Quotient.mk`. -/
@[simp]
theorem quotientMplexSumIdealEquiv_mk (n : ℕ) (J : Finset (Fin (2 ^ n)))
    (η : Multicomplex ℝ (n + 1)) :
    (quotientMplexSumIdealEquiv n J (Ideal.Quotient.mk (mplexSumIdeal n J) η) :
      Multicomplex ℝ (n + 1)) = η * ∑ k ∈ Jᶜ, canonIdem ℝ n k :=
  rfl

/-- Inverse evaluation of `quotientMplexSumIdealEquiv n J`. -/
@[simp]
theorem quotientMplexSumIdealEquiv_symm_apply (n : ℕ) (J : Finset (Fin (2 ^ n)))
    (x : mplexSumIdeal n Jᶜ) :
    (quotientMplexSumIdealEquiv n J).symm x = Ideal.Quotient.mk (mplexSumIdeal n J) x.1 :=
  rfl

/-- Unital `ℂ`-algebra isomorphism `(Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) ≃ₐ[ℂ]
(Jᶜ → ℂ)`. -/
noncomputable def quotientMplexSumIdealPiEquiv (n : ℕ) (J : Finset (Fin (2 ^ n))) :
    (Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) ≃ₐ[ℂ] (↥Jᶜ → ℂ) :=
  let φ : Multicomplex ℝ (n + 1) →ₐ[ℂ] (↥Jᶜ → ℂ) :=
    { toFun η k := projℂ n k.1 η
      map_one' := funext fun _ ↦ map_one _
      map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
      map_zero' := funext fun _ ↦ map_zero _
      map_add' _ _ := funext fun _ ↦ map_add _ _ _
      commutes' _ := funext fun _ ↦ AlgHom.commutes _ _ }
  let fwd : (Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) →ₐ[ℂ] (↥Jᶜ → ℂ) :=
    Ideal.Quotient.liftₐ (mplexSumIdeal n J) φ fun η hη ↦ by
      change φ η = 0
      ext k
      exact (mem_mplexSumIdeal_iff n J η).mp hη k.1 (Finset.mem_compl.mp k.2)
  let inv : (↥Jᶜ → ℂ) → (Multicomplex ℝ (n + 1) ⧸ mplexSumIdeal n J) :=
    fun f ↦ Ideal.Quotient.mk (mplexSumIdeal n J) (∑ k : ↥Jᶜ, f k • canonIdem ℝ n k.1)
  { toFun := fwd
    invFun := inv
    left_inv x := by
      refine Quotient.inductionOn' x fun η ↦ ?_
      dsimp only [fwd, inv]
      rw [Ideal.Quotient.liftₐ_apply]
      change Ideal.Quotient.mk (mplexSumIdeal n J)
          (∑ k : ↥Jᶜ, projℂ n k.1 η • canonIdem ℝ n k.1) =
        Ideal.Quotient.mk (mplexSumIdeal n J) η
      rw [Ideal.Quotient.eq, mem_mplexSumIdeal_iff]
      intro k hkJ
      have hkc : k ∈ Jᶜ := Finset.mem_compl.mpr hkJ
      let k' : ↥Jᶜ := ⟨k, hkc⟩
      rw [map_sub, map_sum]
      have hsum : (∑ i : ↥Jᶜ, projℂ n k (projℂ n i.1 η • canonIdem ℝ n i.1)) =
          projℂ n k η := by
        classical
        simp only [map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one, mul_zero]
        have hmem : k' ∈ (Finset.univ : Finset ↥Jᶜ) := Finset.mem_univ k'
        rw [Finset.sum_eq_single k']
        · simp [k']
        · intro i _ hi
          have hne : k ≠ i.1 := fun h ↦ hi (Subtype.ext h.symm)
          simp [hne]
        · intro habs
          exact absurd hmem habs
      change (∑ i : ↥Jᶜ, projℂ n k (projℂ n i.1 η • canonIdem ℝ n i.1)) - projℂ n k η = 0
      rw [hsum, sub_self]
    right_inv f := by
      dsimp only [fwd, inv]
      rw [Ideal.Quotient.liftₐ_apply]
      funext k
      change projℂ n k.1 (∑ i : ↥Jᶜ, f i • canonIdem ℝ n i.1) = f k
      classical
      rw [map_sum]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi
        have hne : k.1 ≠ i.1 := fun h ↦ hi (Subtype.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
    map_mul' := fwd.map_mul'
    map_add' := fwd.map_add'
    commutes' := fwd.commutes' }

/-- Evaluation of `quotientMplexSumIdealPiEquiv n J` on `Ideal.Quotient.mk`. -/
@[simp]
theorem quotientMplexSumIdealPiEquiv_mk (n : ℕ) (J : Finset (Fin (2 ^ n)))
    (η : Multicomplex ℝ (n + 1)) (k : ↥Jᶜ) :
    quotientMplexSumIdealPiEquiv n J (Ideal.Quotient.mk (mplexSumIdeal n J) η) k =
      projℂ n k.1 η :=
  rfl

/-- Concrete non-degenerate witness in the real bicomplex algebra `Multicomplex ℝ 2`:
proper minimal ideals `perplexMinimalIdeal 1 0` and `mplexMinimalIdeal 1 0`, maximal ideals
`perplexHyperplane 1 0` and `mplexHyperplane 1 0`, order-isomorphism correspondence
`idealOrderIso 1`, and concrete quotient isomorphism evaluation on `unit ℝ 2 0 + unit ℝ 2 1`. -/
theorem bicomplex_ideals_witness :
    perplexMinimalIdeal 1 0 ≠ ⊥ ∧
      perplexMinimalIdeal 1 0 ≠ ⊤ ∧
      IsAtom (perplexMinimalIdeal 1 0) ∧
      (perplexHyperplane 1 0).IsMaximal ∧
      perplexMinimalIdeal 1 0 = perplexHyperplane 1 1 ∧
      idealOrderIso 1 (perplexMinimalIdeal 1 0) = mplexMinimalIdeal 1 0 ∧
      mplexMinimalIdeal 1 0 ≠ ⊥ ∧
      mplexMinimalIdeal 1 0 ≠ ⊤ ∧
      (mplexHyperplane 1 0).IsMaximal ∧
      mplexMinimalIdeal 1 1 = mplexHyperplane 1 0 ∧
      (quotientMplexSumIdealEquiv 1 {0}
          (Ideal.Quotient.mk (mplexSumIdeal 1 {0}) (unit ℝ 2 0 + unit ℝ 2 1)) :
        Multicomplex ℝ 2) = unit ℝ 2 0 + unit ℝ 2 1 ∧
      quotientMplexSumIdealPiEquiv 1 {0}
          (Ideal.Quotient.mk (mplexSumIdeal 1 {0}) (unit ℝ 2 0 + unit ℝ 2 1))
          ⟨1, by decide⟩ = (2 : ℂ) * Complex.I := by
  have hp0_ne_bot : perplexMinimalIdeal 1 0 ≠ ⊥ := (isAtom_perplexMinimalIdeal 1 0).1
  have hp0_ne_top : perplexMinimalIdeal 1 0 ≠ ⊤ := by
    intro htop
    have h1 : (1 : multiperplex ℝ 2) ∈ perplexMinimalIdeal 1 0 := htop ▸ Submodule.mem_top
    have hproj1 := (mem_perplexMinimalIdeal_iff_projPerplex 1 0 1).mp h1 1 (by decide)
    rw [map_one] at hproj1
    exact one_ne_zero hproj1
  have hp_eq : perplexMinimalIdeal 1 0 = perplexHyperplane 1 1 := by
    ext x
    rw [mem_perplexMinimalIdeal_iff_projPerplex, mem_perplexHyperplane_iff_projPerplex]
    constructor
    · intro h
      exact h 1 (by decide)
    · intro h k hk
      fin_cases k
      · exact absurd rfl hk
      · exact h
  have hm0_ne_bot : mplexMinimalIdeal 1 0 ≠ ⊥ := (isAtom_mplexMinimalIdeal 1 0).1
  have hm0_ne_top : mplexMinimalIdeal 1 0 ≠ ⊤ := by
    intro htop
    have h1 : (1 : Multicomplex ℝ 2) ∈ mplexMinimalIdeal 1 0 := htop ▸ Submodule.mem_top
    have hproj1 := (mem_mplexMinimalIdeal_iff_projℂ 1 0 1).mp h1 1 (by decide)
    rw [map_one] at hproj1
    exact one_ne_zero hproj1
  have hm_eq : mplexMinimalIdeal 1 1 = mplexHyperplane 1 0 := by
    ext η
    rw [mem_mplexMinimalIdeal_iff_projℂ, mem_mplexHyperplane_iff_projℂ]
    constructor
    · intro h
      exact h 0 (by decide)
    · intro h k hk
      fin_cases k
      · exact h
      · exact absurd rfl hk
  have he0 : canonIdem ℝ 1 0 = stdGamma ℝ 0 := by
    have hidx : (0 : Fin (2 ^ 1)) = finTwoPowEquiv 0 (Sum.inl 0) := rfl
    rw [hidx, canonIdem_succ_inl, canonIdem_zero, map_one, one_mul]
  have he1 : canonIdem ℝ 1 1 = stdGammaConj ℝ 0 := by
    have hidx : (1 : Fin (2 ^ 1)) = finTwoPowEquiv 0 (Sum.inr 0) := rfl
    rw [hidx, canonIdem_succ_inr, canonIdem_zero, map_one, one_mul]
  have hu0 : unit ℝ 2 0 = complexToMulticomplex 1 Complex.I := by
    rw [complexToMulticomplex_I]
  have hu1 : unit ℝ 2 1 = -(unit ℝ 2 0 * (canonIdem ℝ 1 0 - canonIdem ℝ 1 1)) := by
    have hu : unit ℝ 2 0 = stepHom ℝ 1 (omegaSucc ℝ 0) := by
      rw [show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, unit_castSucc, unit_last]
    rw [he0, he1, show (1 : Fin 2) = Fin.last 1 from rfl, unit_last, omegaSucc_eq_sub_stdGamma,
      ← hu]
    ring
  have hp0 : ∀ k : Fin 2, projℂ 1 k (unit ℝ 2 0) = Complex.I := fun k ↦ by
    rw [hu0, projℂ_complexToMulticomplex]
  have hp1_0 : projℂ 1 0 (unit ℝ 2 1) = -Complex.I := by
    rw [hu1, map_neg, map_mul, map_sub, hp0 0, projℂ_canonIdem, projℂ_canonIdem]
    simp
  have hp1_1 : projℂ 1 1 (unit ℝ 2 1) = Complex.I := by
    rw [hu1, map_neg, map_mul, map_sub, hp0 1, projℂ_canonIdem, projℂ_canonIdem]
    simp
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hq1 :
      (quotientMplexSumIdealEquiv 1 {0}
          (Ideal.Quotient.mk (mplexSumIdeal 1 {0}) (unit ℝ 2 0 + unit ℝ 2 1)) :
        Multicomplex ℝ 2) = unit ℝ 2 0 + unit ℝ 2 1 := by
    rw [quotientMplexSumIdealEquiv_mk, hcompl, Finset.sum_singleton]
    apply (canonComplexEquiv 1).injective
    funext k
    rw [← projℂ_apply, ← projℂ_apply, map_mul, map_add, projℂ_canonIdem]
    fin_cases k
    · simp [hp0 0, hp1_0]
    · simp [hp0 1, hp1_1]
  have hq2 :
      quotientMplexSumIdealPiEquiv 1 {0}
          (Ideal.Quotient.mk (mplexSumIdeal 1 {0}) (unit ℝ 2 0 + unit ℝ 2 1))
          ⟨1, by decide⟩ = (2 : ℂ) * Complex.I := by
    rw [quotientMplexSumIdealPiEquiv_mk, map_add, hp0 1, hp1_1, two_mul]
  exact ⟨hp0_ne_bot, hp0_ne_top, isAtom_perplexMinimalIdeal 1 0,
    isMaximal_perplexHyperplane 1 0, hp_eq, complexifyIdeal_perplexMinimalIdeal 1 0,
    hm0_ne_bot, hm0_ne_top, isMaximal_mplexHyperplane 1 0, hm_eq, hq1, hq2⟩

end MulticomplexIdeals

end Papers.arxiv_2405_04683
