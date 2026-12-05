module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17833.StarPowers
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Coordinate Action Spaces, Column/Row Ranks, and Star-Power Step Lemmas

This module computes the left and right action subspaces (`leftActionSpace`, `rightActionSpace`)
and the column and row ranks (`colRank`, `rowRank`) of any standard regular subalgebra
`mkStdRegular SE hc SH` directly from its coordinate row and column supports, and provides
one-step recurrence lemmas for the row and column supports of iterated star-matrix powers
`supportPow S k`.

## Main declarations

* `coordSupportSubspace`, `finrank_coordSupportSubspace`: coordinate subspace of $\mathbb C^n$
  supported on a finite index set `I : Finset (Fin n)`.
* `rowSupport`, `colSupport`: active row and column indices of `mkStdRegular SE hc SH`.
* `leftActionSpace_mkStdRegular`, `rightActionSpace_mkStdRegular`, `colRank_mkStdRegular`,
  `rowRank_mkStdRegular`: exact coordinate-space descriptions and rank formulas.
* `mem_image_fst_supportPow_succ`, `mem_image_snd_supportPow_succ`: one-step recurrences for the
  active rows and columns of `supportPow S (k + 1)`.

## Source correspondence

Supports the star-matrix action calculations of Section 1, Section 2.3 (`acting on column vectors
lemma`, `acting on row vectors lemma`), and Sections 3–4 of `arXiv:2406.17833`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Coordinate support subspaces -/

/-- The coordinate subspace of $\mathbb C^n$ consisting of vectors supported on `I`. -/
def coordSupportSubspace (n : ℕ) (I : Finset (Fin n)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ j : Fin n, j ∉ I → v j = 0}
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv j hj := by simp [hv j hj]

@[simp]
lemma mem_coordSupportSubspace_iff {n : ℕ} {I : Finset (Fin n)} {v : Fin n → ℂ} :
    v ∈ coordSupportSubspace n I ↔ ∀ j : Fin n, j ∉ I → v j = 0 := by rfl

/-- Dimension of `coordSupportSubspace n I` equals `I.card`. -/
theorem finrank_coordSupportSubspace (n : ℕ) (I : Finset (Fin n)) :
    Module.finrank ℂ (coordSupportSubspace n I) = I.card := by
  classical
  have heq : coordSupportSubspace n I ≃ₗ[ℂ] ({j : Fin n // j ∈ I} → ℂ) :=
    { toFun := fun v j ↦ v.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun j ↦ if h : j ∈ I then f ⟨j, h⟩ else 0, by
        intro j hj; simp [hj]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; ext j
        by_cases hj : j ∈ I
        · simp [hj]
        · simp [hj, v.2 j hj]
      right_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj] }
  rw [heq.finrank_eq, Module.finrank_pi, Fintype.card_coe]

lemma coordSubspace_eq_coordSupportSubspace (n k : ℕ) :
    coordSubspace n k = coordSupportSubspace n (Finset.univ.filter fun j : Fin n ↦ j.val < k) := by
  ext v
  simp only [mem_coordSubspace_iff, mem_coordSupportSubspace_iff, Finset.mem_filter,
    Finset.mem_univ, true_and, not_lt]

lemma rowCoordSubspace_eq_coordSupportSubspace (n k : ℕ) :
    rowCoordSubspace n k =
      coordSupportSubspace n (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val) := by
  ext v
  simp only [mem_rowCoordSubspace_iff, mem_coordSupportSubspace_iff, Finset.mem_filter,
    Finset.mem_univ, true_and, not_le]

lemma single_mem_coordSupportSubspace_iff {n : ℕ} {I : Finset (Fin n)} {i : Fin n} :
    Pi.single i (1 : ℂ) ∈ coordSupportSubspace n I ↔ i ∈ I := by
  classical
  rw [mem_coordSupportSubspace_iff]
  constructor
  · intro h
    by_contra hi
    have h0 := h i hi
    simp at h0
  · intro hi j hj
    have hne : j ≠ i := fun heq ↦ hj (heq ▸ hi)
    simp [Pi.single_eq_of_ne hne]

/-! ### Active row and column supports of standard regular subalgebras -/

/-- The set of active row indices of `mkStdRegular SE hc SH`. -/
def rowSupport {n : ℕ} (SE : Finset (Fin n × Fin n)) (SH : Finset (Fin (n - 1))) :
    Finset (Fin n) :=
  SE.image Prod.fst ∪ SH.image idxCast ∪ SH.image idxSucc

/-- The set of active column indices of `mkStdRegular SE hc SH`. -/
def colSupport {n : ℕ} (SE : Finset (Fin n × Fin n)) (SH : Finset (Fin (n - 1))) :
    Finset (Fin n) :=
  SE.image Prod.snd ∪ SH.image idxCast ∪ SH.image idxSucc

@[simp]
lemma mem_rowSupport_iff {n : ℕ} {SE : Finset (Fin n × Fin n)} {SH : Finset (Fin (n - 1))}
    {i : Fin n} :
    i ∈ rowSupport SE SH ↔
      (∃ j : Fin n, (i, j) ∈ SE) ∨ (∃ k ∈ SH, idxCast k = i ∨ idxSucc k = i) := by
  simp only [rowSupport, Finset.mem_union, Finset.mem_image, Prod.exists]
  constructor
  · rintro ((⟨a, b, hab, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨b, hab⟩
    · exact Or.inr ⟨k, hk, Or.inl rfl⟩
    · exact Or.inr ⟨k, hk, Or.inr rfl⟩
  · rintro (⟨b, hab⟩ | ⟨k, hk, rfl | rfl⟩)
    · exact Or.inl (Or.inl ⟨i, b, hab, rfl⟩)
    · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨k, hk, rfl⟩

@[simp]
lemma mem_colSupport_iff {n : ℕ} {SE : Finset (Fin n × Fin n)} {SH : Finset (Fin (n - 1))}
    {j : Fin n} :
    j ∈ colSupport SE SH ↔
      (∃ i : Fin n, (i, j) ∈ SE) ∨ (∃ k ∈ SH, idxCast k = j ∨ idxSucc k = j) := by
  simp only [colSupport, Finset.mem_union, Finset.mem_image, Prod.exists]
  constructor
  · rintro ((⟨a, b, hab, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨a, hab⟩
    · exact Or.inr ⟨k, hk, Or.inl rfl⟩
    · exact Or.inr ⟨k, hk, Or.inr rfl⟩
  · rintro (⟨a, hab⟩ | ⟨k, hk, rfl | rfl⟩)
    · exact Or.inl (Or.inl ⟨a, j, hab, rfl⟩)
    · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨k, hk, rfl⟩

@[simp]
lemma rowSupport_empty {n : ℕ} (SE : Finset (Fin n × Fin n)) :
    rowSupport SE ∅ = SE.image Prod.fst := by
  simp [rowSupport]

@[simp]
lemma colSupport_empty {n : ℕ} (SE : Finset (Fin n × Fin n)) :
    colSupport SE ∅ = SE.image Prod.snd := by
  simp [colSupport]

private lemma eMat_mulVec_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (eMat i j hij).val.mulVec (Pi.single j (1 : ℂ)) = Pi.single i (1 : ℂ) := by
  classical
  ext a
  rw [Matrix.mulVec, dotProduct]
  simp only [val_eMat_apply, Pi.single_apply]
  by_cases ha : i = a
  · subst ha
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (fun h ↦ absurd h.symm ha)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]

private lemma vecMul_eMat_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.vecMul (Pi.single i (1 : ℂ)) (eMat i j hij).val = Pi.single j (1 : ℂ) := by
  classical
  ext b
  rw [Matrix.vecMul, dotProduct]
  simp only [val_eMat_apply, Pi.single_apply]
  by_cases hb : j = b
  · subst hb
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [hai]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (fun h ↦ absurd h.symm hb)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [hb]

private lemma hSimple_mulVec_cast {n : ℕ} (k : Fin (n - 1)) :
    (hSimple k).val.mulVec (Pi.single (idxCast k) (1 : ℂ)) = Pi.single (idxCast k) (1 : ℂ) := by
  classical
  ext a
  rw [Matrix.mulVec, dotProduct]
  simp only [val_hSimple_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (idxCast k)]
  · by_cases ha : idxCast k = a
    · subst ha
      simp [Ne.symm (idxCast_ne_idxSucc k)]
    · have ha' : a ≠ idxCast k := Ne.symm ha
      simp [ha, ha', Ne.symm (idxCast_ne_idxSucc k)]
  · intro b _ hbk; simp [hbk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hSimple_mulVec_succ {n : ℕ} (k : Fin (n - 1)) :
    (hSimple k).val.mulVec (Pi.single (idxSucc k) (-1 : ℂ)) = Pi.single (idxSucc k) (1 : ℂ) := by
  classical
  ext a
  rw [Matrix.mulVec, dotProduct]
  simp only [val_hSimple_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (idxSucc k)]
  · by_cases ha : idxSucc k = a
    · subst ha
      simp [idxCast_ne_idxSucc k]
    · have ha' : a ≠ idxSucc k := Ne.symm ha
      simp [ha, ha', idxCast_ne_idxSucc k]
  · intro b _ hbk; simp [hbk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma vecMul_hSimple_cast {n : ℕ} (k : Fin (n - 1)) :
    Matrix.vecMul (Pi.single (idxCast k) (1 : ℂ)) (hSimple k).val =
      Pi.single (idxCast k) (1 : ℂ) := by
  classical
  ext b
  rw [Matrix.vecMul, dotProduct]
  simp only [val_hSimple_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (idxCast k)]
  · by_cases hb : idxCast k = b
    · subst hb
      simp [Ne.symm (idxCast_ne_idxSucc k)]
    · have hb' : b ≠ idxCast k := Ne.symm hb
      simp [hb, hb', Ne.symm (idxCast_ne_idxSucc k)]
  · intro a _ hak; simp [hak]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma vecMul_hSimple_succ {n : ℕ} (k : Fin (n - 1)) :
    Matrix.vecMul (Pi.single (idxSucc k) (-1 : ℂ)) (hSimple k).val =
      Pi.single (idxSucc k) (1 : ℂ) := by
  classical
  ext b
  rw [Matrix.vecMul, dotProduct]
  simp only [val_hSimple_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (idxSucc k)]
  · by_cases hb : idxSucc k = b
    · subst hb
      simp [idxCast_ne_idxSucc k]
    · have hb' : b ≠ idxSucc k := Ne.symm hb
      simp [hb, hb', idxCast_ne_idxSucc k]
  · intro a _ hak; simp [hak]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mem_mkStdRegular_entry_zero_of_not_rowSupport {n : ℕ}
    {SE : Finset (Fin n × Fin n)} (hSE : SE ⊆ upperPairs n) {hc : IsTransClosed SE}
    {SH : Finset (Fin (n - 1))} {X : sl (Fin n) ℂ} (hX : X ∈ mkStdRegular SE hc SH)
    {i : Fin n} (hi : i ∉ rowSupport SE SH) (j : Fin n) : X.val i j = 0 := by
  have hXsub : X ∈ (mkStdRegular SE hc SH).toSubmodule := hX
  rw [mkStdRegular_toSubmodule_eq_span SE hSE hc SH] at hXsub
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simp [ha, hb])
    (fun c a _ ha ↦ by simp [ha]) hXsub
  rintro _ (⟨⟨a, b⟩, hab, rfl⟩ | ⟨k, hk, rfl⟩)
  · simp only [val_eMat_apply]
    have hne : a ≠ i := fun h ↦ hi (mem_rowSupport_iff.mpr (Or.inl ⟨b, h ▸ hab⟩))
    simp [hne]
  · simp only [val_hSimple_apply]
    have h1 : idxCast k ≠ i := fun h ↦ hi (mem_rowSupport_iff.mpr (Or.inr ⟨k, hk, Or.inl h⟩))
    have h2 : idxSucc k ≠ i := fun h ↦ hi (mem_rowSupport_iff.mpr (Or.inr ⟨k, hk, Or.inr h⟩))
    simp [h1, h2]

private lemma mem_mkStdRegular_entry_zero_of_not_colSupport {n : ℕ}
    {SE : Finset (Fin n × Fin n)} (hSE : SE ⊆ upperPairs n) {hc : IsTransClosed SE}
    {SH : Finset (Fin (n - 1))} {X : sl (Fin n) ℂ} (hX : X ∈ mkStdRegular SE hc SH)
    {j : Fin n} (hj : j ∉ colSupport SE SH) (i : Fin n) : X.val i j = 0 := by
  have hXsub : X ∈ (mkStdRegular SE hc SH).toSubmodule := hX
  rw [mkStdRegular_toSubmodule_eq_span SE hSE hc SH] at hXsub
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simp [ha, hb])
    (fun c a _ ha ↦ by simp [ha]) hXsub
  rintro _ (⟨⟨a, b⟩, hab, rfl⟩ | ⟨k, hk, rfl⟩)
  · simp only [val_eMat_apply]
    have hne : b ≠ j := fun h ↦ hj (mem_colSupport_iff.mpr (Or.inl ⟨a, h ▸ hab⟩))
    simp [hne]
  · simp only [val_hSimple_apply]
    have h1 : idxCast k ≠ j := fun h ↦ hj (mem_colSupport_iff.mpr (Or.inr ⟨k, hk, Or.inl h⟩))
    have h2 : idxSucc k ≠ j := fun h ↦ hj (mem_colSupport_iff.mpr (Or.inr ⟨k, hk, Or.inr h⟩))
    simp [h1, h2]

private lemma vec_eq_sum_single {n : ℕ} (v : Fin n → ℂ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
  classical
  ext a
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [Pi.single_eq_of_ne (Ne.symm hia)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The left-action subspace of `mkStdRegular SE hc SH` equals `coordSupportSubspace n (rowSupport
SE SH)`. -/
theorem leftActionSpace_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hc : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    leftActionSpace (mkStdRegular SE hc SH) = coordSupportSubspace n (rowSupport SE SH) := by
  classical
  apply le_antisymm
  · rw [leftActionSpace_def, Submodule.span_le]
    rintro _ ⟨X, hX, v, rfl⟩
    change X.val.mulVec v ∈ coordSupportSubspace n (rowSupport SE SH)
    rw [mem_coordSupportSubspace_iff]
    intro i hi
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mem_mkStdRegular_entry_zero_of_not_rowSupport hSE hX hi j, zero_mul]
  · intro v hv
    rw [mem_coordSupportSubspace_iff] at hv
    rw [vec_eq_sum_single v]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ rowSupport SE SH
    · refine Submodule.smul_mem _ _ ?_
      rw [leftActionSpace_def]
      apply Submodule.subset_span
      rcases mem_rowSupport_iff.mp hi with ⟨j, hij⟩ | ⟨k, hk, rfl | rfl⟩
      · have hlt : i < j := mem_upperPairs_iff.mp (hSE hij)
        exact ⟨eMat i j (ne_of_lt hlt), (eMat_mem_mkStdRegular_iff hlt).mpr hij,
          Pi.single j (1 : ℂ), eMat_mulVec_single (ne_of_lt hlt)⟩
      · exact ⟨hSimple k, (hSimple_mem_mkStdRegular_iff k).mpr hk,
          Pi.single (idxCast k) (1 : ℂ), hSimple_mulVec_cast k⟩
      · exact ⟨hSimple k, (hSimple_mem_mkStdRegular_iff k).mpr hk,
          Pi.single (idxSucc k) (-1 : ℂ), hSimple_mulVec_succ k⟩
    · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _

/-- The right-action subspace of `mkStdRegular SE hc SH` equals `coordSupportSubspace n (colSupport
SE SH)`. -/
theorem rightActionSpace_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n))
    (hSE : SE ⊆ upperPairs n) (hc : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    rightActionSpace (mkStdRegular SE hc SH) = coordSupportSubspace n (colSupport SE SH) := by
  classical
  apply le_antisymm
  · rw [rightActionSpace_def, Submodule.span_le]
    rintro _ ⟨X, hX, v, rfl⟩
    change Matrix.vecMul v X.val ∈ coordSupportSubspace n (colSupport SE SH)
    rw [mem_coordSupportSubspace_iff]
    intro j hj
    rw [Matrix.vecMul, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mem_mkStdRegular_entry_zero_of_not_colSupport hSE hX hj i, mul_zero]
  · intro v hv
    rw [mem_coordSupportSubspace_iff] at hv
    rw [vec_eq_sum_single v]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j ∈ colSupport SE SH
    · refine Submodule.smul_mem _ _ ?_
      rw [rightActionSpace_def]
      apply Submodule.subset_span
      rcases mem_colSupport_iff.mp hj with ⟨i, hij⟩ | ⟨k, hk, rfl | rfl⟩
      · have hlt : i < j := mem_upperPairs_iff.mp (hSE hij)
        exact ⟨eMat i j (ne_of_lt hlt), (eMat_mem_mkStdRegular_iff hlt).mpr hij,
          Pi.single i (1 : ℂ), vecMul_eMat_single (ne_of_lt hlt)⟩
      · exact ⟨hSimple k, (hSimple_mem_mkStdRegular_iff k).mpr hk,
          Pi.single (idxCast k) (1 : ℂ), vecMul_hSimple_cast k⟩
      · exact ⟨hSimple k, (hSimple_mem_mkStdRegular_iff k).mpr hk,
          Pi.single (idxSucc k) (-1 : ℂ), vecMul_hSimple_succ k⟩
    · rw [hv j hj, zero_smul]; exact Submodule.zero_mem _

/-- Column rank of `mkStdRegular SE hc SH` equals `(rowSupport SE SH).card`. -/
theorem colRank_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hc : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    colRank (mkStdRegular SE hc SH) = (rowSupport SE SH).card := by
  rw [colRank_def, leftActionSpace_mkStdRegular SE hSE hc SH, finrank_coordSupportSubspace]

/-- Row rank of `mkStdRegular SE hc SH` equals `(colSupport SE SH).card`. -/
theorem rowRank_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hc : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    rowRank (mkStdRegular SE hc SH) = (colSupport SE SH).card := by
  rw [rowRank_def, rightActionSpace_mkStdRegular SE hSE hc SH, finrank_coordSupportSubspace]

/-- Column rank of a purely nilpotent standard regular subalgebra `mkStdRegular SE hc ∅` equals
`(SE.image Prod.fst).card`. -/
theorem colRank_mkStdRegular_nilpotent {n : ℕ} (SE : Finset (Fin n × Fin n))
    (hSE : SE ⊆ upperPairs n) (hc : IsTransClosed SE) :
    colRank (mkStdRegular SE hc ∅) = (SE.image Prod.fst).card := by
  rw [colRank_mkStdRegular SE hSE hc ∅, rowSupport_empty]

/-- Row rank of a purely nilpotent standard regular subalgebra `mkStdRegular SE hc ∅` equals
`(SE.image Prod.snd).card`. -/
theorem rowRank_mkStdRegular_nilpotent {n : ℕ} (SE : Finset (Fin n × Fin n))
    (hSE : SE ⊆ upperPairs n) (hc : IsTransClosed SE) :
    rowRank (mkStdRegular SE hc ∅) = (SE.image Prod.snd).card := by
  rw [rowRank_mkStdRegular SE hSE hc ∅, colSupport_empty]

/-! ### Star-power row and column support recurrences -/

/-- Associativity of `supportMul` on subsets of `upperPairs n`. -/
theorem supportMul_assoc {n : ℕ} {A B C : Finset (Fin n × Fin n)}
    (hA : A ⊆ upperPairs n) (hB : B ⊆ upperPairs n) (hC : C ⊆ upperPairs n) :
    supportMul (supportMul A B) C = supportMul A (supportMul B C) := by
  ext ⟨i, j⟩
  simp only [mem_supportMul_iff]
  constructor
  · rintro ⟨hij, r, ⟨_, q, hiq, hqr⟩, hrj⟩
    have hq_lt : q < j := lt_trans (mem_upperPairs_iff.mp (hB hqr)) (mem_upperPairs_iff.mp (hC hrj))
    exact ⟨hij, q, hiq, ⟨mem_upperPairs_iff.mpr hq_lt, r, hqr, hrj⟩⟩
  · rintro ⟨hij, q, hiq, ⟨_, r, hqr, hrj⟩⟩
    have hir_lt : i < r :=
      lt_trans (mem_upperPairs_iff.mp (hA hiq)) (mem_upperPairs_iff.mp (hB hqr))
    exact ⟨hij, r, ⟨mem_upperPairs_iff.mpr hir_lt, q, hiq, hqr⟩, hrj⟩

/-- Commutation of `supportPow S k` with `S` under `supportMul`. -/
theorem supportPow_mul_comm {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) :
    ∀ k : ℕ, supportMul (supportPow S k) S = supportMul S (supportPow S k)
  | 0 => by simp
  | k + 1 => by
    rw [supportPow_succ]
    have hpow_sub : supportPow S k ⊆ upperPairs n :=
      Finset.Subset.trans (supportPow_subset hc k) hS
    rw [supportMul_assoc hS hpow_sub hS, supportPow_mul_comm hS hc k]

/-- One-step recurrence for the active rows of `supportPow S (k + 1)`: `i` is an active row of
`S^{k+2}` iff there exists `m` with `(i, m) ∈ S` and `m` an active row of `S^{k+1}`. -/
theorem mem_image_fst_supportPow_succ {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) (k : ℕ) (i : Fin n) :
    i ∈ (supportPow S (k + 1)).image Prod.fst ↔
      ∃ m : Fin n, (i, m) ∈ S ∧ m ∈ (supportPow S k).image Prod.fst := by
  simp only [supportPow_succ, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    obtain ⟨_, m, ham, hmb⟩ := mem_supportMul_iff.mp hab
    exact ⟨m, ham, m, b, hmb, rfl⟩
  · rintro ⟨m, him, a, b, hab, rfl⟩
    have hlt1 : i < a := mem_upperPairs_iff.mp (hS him)
    have hlt2 : a < b := mem_upperPairs_iff.mp (hS (supportPow_subset hc k hab))
    exact ⟨i, b, mem_supportMul_iff.mpr ⟨mem_upperPairs_iff.mpr (lt_trans hlt1 hlt2), a, him, hab⟩,
      rfl⟩

/-- One-step recurrence for the active columns of `supportPow S (k + 1)`: `j` is an active column
of `S^{k+2}` iff there exists `m` with `m` an active column of `S^{k+1}` and `(m, j) ∈ S`. -/
theorem mem_image_snd_supportPow_succ {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) (k : ℕ) (j : Fin n) :
    j ∈ (supportPow S (k + 1)).image Prod.snd ↔
      ∃ m : Fin n, m ∈ (supportPow S k).image Prod.snd ∧ (m, j) ∈ S := by
  have heq : supportPow S (k + 1) = supportMul (supportPow S k) S := by
    rw [supportPow_succ, supportPow_mul_comm hS hc k]
  rw [heq]
  simp only [Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    obtain ⟨_, m, ham, hmb⟩ := mem_supportMul_iff.mp hab
    exact ⟨m, ⟨a, m, ham, rfl⟩, hmb⟩
  · rintro ⟨m, ⟨a, b, hab, rfl⟩, hbj⟩
    have hlt1 : a < b := mem_upperPairs_iff.mp (hS (supportPow_subset hc k hab))
    have hlt2 : b < j := mem_upperPairs_iff.mp (hS hbj)
    exact ⟨a, j, mem_supportMul_iff.mpr ⟨mem_upperPairs_iff.mpr (lt_trans hlt1 hlt2), b, hab, hbj⟩,
      rfl⟩

/-- Left-action subspace of `lcsTerm (mkStdRegular S hc ∅) k` equals `coordSupportSubspace n
((supportPow S k).image Prod.fst)`. -/
theorem leftActionSpace_lcsTerm_mkStdRegular_nilpotent {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) (k : ℕ) :
    leftActionSpace (lcsTerm (mkStdRegular S hc ∅) k) =
      coordSupportSubspace n ((supportPow S k).image Prod.fst) := by
  rw [lcsTerm_mkStdRegular_nilpotent S hS hc k,
    leftActionSpace_mkStdRegular _ (Finset.Subset.trans (supportPow_subset hc k) hS)
      (isTransClosed_supportPow hc k) ∅, rowSupport_empty]

/-- Right-action subspace of `lcsTerm (mkStdRegular S hc ∅) k` equals `coordSupportSubspace n
((supportPow S k).image Prod.snd)`. -/
theorem rightActionSpace_lcsTerm_mkStdRegular_nilpotent {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) (k : ℕ) :
    rightActionSpace (lcsTerm (mkStdRegular S hc ∅) k) =
      coordSupportSubspace n ((supportPow S k).image Prod.snd) := by
  rw [lcsTerm_mkStdRegular_nilpotent S hS hc k,
    rightActionSpace_mkStdRegular _ (Finset.Subset.trans (supportPow_subset hc k) hS)
      (isTransClosed_supportPow hc k) ∅, colSupport_empty]

/-- Column rank of `lcsTerm (mkStdRegular S hc ∅) k` equals
`((supportPow S k).image Prod.fst).card`. -/
theorem colRank_lcsTerm_mkStdRegular_nilpotent {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) (k : ℕ) :
    colRank (lcsTerm (mkStdRegular S hc ∅) k) = ((supportPow S k).image Prod.fst).card := by
  rw [colRank_def, leftActionSpace_lcsTerm_mkStdRegular_nilpotent S hS hc k,
    finrank_coordSupportSubspace]

/-- Row rank of `lcsTerm (mkStdRegular S hc ∅) k` equals
`((supportPow S k).image Prod.snd).card`. -/
theorem rowRank_lcsTerm_mkStdRegular_nilpotent {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S ⊆ upperPairs n) (hc : IsTransClosed S) (k : ℕ) :
    rowRank (lcsTerm (mkStdRegular S hc ∅) k) = ((supportPow S k).image Prod.snd).card := by
  rw [rowRank_def, rightActionSpace_lcsTerm_mkStdRegular_nilpotent S hS hc k,
    finrank_coordSupportSubspace]

end

end Papers.arxiv_2406_17833
