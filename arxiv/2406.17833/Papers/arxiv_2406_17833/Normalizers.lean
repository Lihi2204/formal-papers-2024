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

public import Papers.arxiv_2406_17833.ActionRanks
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Normalizers of Full and Codimension-1 Nilpotent Subalgebras

This module classifies the codimension-1 nilpotent standard regular subalgebras `nilpWithoutE i`
up to $\mathrm{SL}(n, \mathbb C)$-conjugacy, computes the normalizers of `strictlyUpperSL n`
(upper-triangular matrices) and `nilpWithoutE i` (parabolic block-upper-triangular matrices with
a single $2 \times 2$ block at `{i, i + 1}`), and establishes the exact conjugacy classification
for regular subalgebras having full or codimension-1 nilpotent part.

## Main declarations

* `pairsWithoutE`, `nilpWithoutE`: codimension-1 strictly upper-triangular support and nilpotent
  regular subalgebra omitting $E_{i, i+1}$.
* `image_fst_supportPow_upperPairs`, `leftActionSpace_lcsTerm_strictlyUpperSL`: lower central
  series left-action spaces of `strictlyUpperSL n`.
* `image_fst_supportPow_pairsWithoutE`, `leftActionSpace_lcsTerm_nilpWithoutE_eq`: lower central
  series left-action spaces of `nilpWithoutE i` (Lemma `Nilpotent inductive classification`).
* `isSLConjugate_nilpWithoutE_iff`: distinctness of conjugacy classes of `nilpWithoutE i`
  (Theorem `N_i theorem`).
* `isUpperTriangular_of_normalizes_strictlyUpperSL`, `diagPart_slConj_of_isUpperTriangular`,
  `diagPart_slConj_eq_of_conj_full`, `isSLConjugate_mkRegularDiag_full_iff`,
  `isSLConjugate_mkStdRegular_full_iff`, `isSLConjugate_full_span_hMat_singleton_iff`:
  normalizer of `strictlyUpperSL n` and exact conjugacy classification for full nilpotent basis.
* `isParabolic_of_normalizes_nilpWithoutE`, `diagPart_slConj_of_conj_nilpWithoutE`,
  `isSLConjugate_mkRegularDiag_nilpWithoutE_iff`, `isSLConjugate_mkStdRegular_nilpWithoutE_iff`,
  `isSLConjugate_nilpWithoutE_span_hMat_singleton_iff`: parabolic normalizer of `nilpWithoutE i`
  and exact conjugacy classification for codimension-1 nilpotent basis.

## Source correspondence

Corresponds to Section 3 (Corollaries `full E, H center`, `one less than full E`, Lemmas
`H_i exact conjugation`, `conjugacy of H for full nilpotent basis`, `conjugacy when p is not equal
to a`, `conjugacy for the second case`, Theorems `conjugacy of l_ab`, `N_i theorem`, and the
classification theorem for nilpotent part $E \setminus \{E_{i,i+1}\}$) and Section 4.1 (Lemma
`Nilpotent inductive classification`, Theorem `N_i theorem`) of `arXiv:2406.17833`.

## Formalization notes

* In Section 3 (`full E, H center`, `one less than full E`, `H_i exact conjugation`), conjugation
  of a diagonal element $H_k$ by an upper-triangular or parabolic normalizer matrix adds strictly
  upper-triangular terms; the sharp invariant statement holds for the diagonal projection
  `diagPart (slConj g X)` (equivalently modulo the nilpotent ideal).
* In Section 3.2 (`conjugacy when p is not equal to a`, `conjugacy for the second case`, and the
  classification theorem for nilpotent part $E \setminus \{E_{i,i+1}\}$), the parabolic normalizer
  contains the transposition swapping `i` and `i + 1` for every `i`, not only for the last index
  `i = n - 1` (where the source also writes `n - 2, n - 1` in place of `n - 1, n`). The exact
  necessary and sufficient conjugacy criterion is proved in
  `isSLConjugate_mkRegularDiag_nilpWithoutE_iff` and
  `isSLConjugate_nilpWithoutE_span_hMat_singleton_iff`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

private lemma mkStdRegular_eq_mkRegularDiag {n : ℕ} (SE : Finset (Fin n × Fin n))
    (hc : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    mkStdRegular SE hc SH = mkRegularDiag SE hc (spanHSimple SH) := by
  ext X
  simp only [mem_mkStdRegular_iff, mem_mkRegularDiag_iff, mem_spanHSimple_iff,
    diagPart_mem_diagSL, true_and, corootCoord_diagPart]

private lemma hSimple_mem_spanHSimple_iff {n : ℕ} {SH : Finset (Fin (n - 1))} {k : Fin (n - 1)} :
    hSimple k ∈ spanHSimple SH ↔ k ∈ SH := by
  rw [mem_spanHSimple_iff]
  constructor
  · intro h
    by_contra hk
    have h0 := h.2 k hk
    simp at h0
  · intro hk
    refine ⟨hSimple_mem_diagSL k, fun m hm ↦ ?_⟩
    have hne : k ≠ m := fun h ↦ hm (h ▸ hk)
    simp [hne]

private lemma spanHSimple_eq_iff {n : ℕ} {SH₁ SH₂ : Finset (Fin (n - 1))} :
    spanHSimple SH₁ = spanHSimple SH₂ ↔ SH₁ = SH₂ := by
  constructor
  · intro heq
    ext k
    rw [← hSimple_mem_spanHSimple_iff (SH := SH₁), ← hSimple_mem_spanHSimple_iff (SH := SH₂), heq]
  · rintro rfl; rfl

private lemma finrank_map_slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (D : Submodule ℂ (sl (Fin n) ℂ)) :
    Module.finrank ℂ (D.map (slConj g).toLinearMap) = Module.finrank ℂ D :=
  ((slConj g).toLinearEquiv.submoduleMap D).finrank_eq.symm

/-! ### Part A: Codimension-1 nilpotent subalgebras and lower central series action spaces -/

/-- Strictly upper-triangular pairs with the superdiagonal entry `(i, i + 1)` removed. -/
def pairsWithoutE {n : ℕ} (i : Fin (n - 1)) : Finset (Fin n × Fin n) :=
  (upperPairs n).erase (idxCast i, idxSucc i)

lemma pairsWithoutE_def {n : ℕ} (i : Fin (n - 1)) :
    pairsWithoutE i = (upperPairs n).erase (idxCast i, idxSucc i) := by rfl

@[simp]
lemma mem_pairsWithoutE_iff {n : ℕ} {i : Fin (n - 1)} {p : Fin n × Fin n} :
    p ∈ pairsWithoutE i ↔ p ≠ (idxCast i, idxSucc i) ∧ p.1 < p.2 := by
  simp [pairsWithoutE]

lemma pairsWithoutE_subset_upperPairs {n : ℕ} (i : Fin (n - 1)) :
    pairsWithoutE i ⊆ upperPairs n :=
  Finset.erase_subset _ _

lemma isTransClosed_pairsWithoutE {n : ℕ} (i : Fin (n - 1)) :
    IsTransClosed (pairsWithoutE i) :=
  (remove_off_diagonal (Finset.Subset.refl (upperPairs n))
    (isTransClosed_upperPairs n) ∅ i).1

lemma card_pairsWithoutE_add_one {n : ℕ} (i : Fin (n - 1)) :
    (pairsWithoutE i).card + 1 = n * (n - 1) / 2 := by
  have hmem : (idxCast i, idxSucc i) ∈ upperPairs n :=
    mem_upperPairs_iff.mpr (idxCast_lt_idxSucc i)
  have hpos : 0 < (upperPairs n).card := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [pairsWithoutE, Finset.card_erase_of_mem hmem, card_upperPairs]
  rw [card_upperPairs] at hpos
  omega

lemma card_pairsWithoutE {n : ℕ} (i : Fin (n - 1)) :
    (pairsWithoutE i).card = n * (n - 1) / 2 - 1 := by
  have h := card_pairsWithoutE_add_one i
  omega

/-- The codimension-1 purely nilpotent standard regular subalgebra `N_{i, i+1}` spanned by
`E \ {E_{i, i+1}}`. -/
def nilpWithoutE {n : ℕ} (i : Fin (n - 1)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  mkStdRegular (pairsWithoutE i) (isTransClosed_pairsWithoutE i) ∅

lemma nilpWithoutE_def {n : ℕ} (i : Fin (n - 1)) :
    nilpWithoutE i = mkStdRegular (pairsWithoutE i) (isTransClosed_pairsWithoutE i) ∅ := by rfl

lemma nilpWithoutE_le_upperSL {n : ℕ} (i : Fin (n - 1)) :
    nilpWithoutE i ≤ upperSL n := by
  rw [nilpWithoutE, mkStdRegular_eq_mkRegularDiag]
  exact mkRegularDiag_le_upperSL _ _ _

lemma finrank_nilpWithoutE {n : ℕ} (i : Fin (n - 1)) :
    Module.finrank ℂ (nilpWithoutE i) = n * (n - 1) / 2 - 1 := by
  rw [nilpWithoutE, finrank_mkStdRegular _ (pairsWithoutE_subset_upperPairs i) _ ∅,
    Finset.card_empty, add_zero, card_pairsWithoutE]

/-- `strictlyUpperSL n` coincides with `mkStdRegular (upperPairs n) _ ∅`. -/
lemma strictlyUpperSL_eq_mkStdRegular (n : ℕ) :
    strictlyUpperSL n = mkStdRegular (upperPairs n) (isTransClosed_upperPairs n) ∅ := by
  ext X
  rw [mem_mkStdRegular_iff]
  constructor
  · intro hX
    have hX' := mem_strictlyUpperSL_iff.mp hX
    refine ⟨mem_upperSL_iff.mpr fun i j hij ↦ hX' i j (le_of_lt hij),
      fun p hp hnot ↦ absurd hp hnot, fun i _ ↦ ?_⟩
    rw [← corootCoord_diagPart, diagPart_eq_zero_of_mem_strictlyUpperSL hX, corootCoord_zero]
  · rintro ⟨hXu, _, hcor⟩
    rw [mem_strictlyUpperSL_iff]
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have hd0 : diagPart X = 0 := by
        rw [eq_sum_corootCoord_hSimple (diagPart_mem_diagSL X)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [corootCoord_diagPart, hcor k (Finset.notMem_empty k), zero_smul]
      have h0 := congrArg (fun M : sl (Fin n) ℂ ↦ M.val j j) hd0
      simpa using h0
    · exact mem_upperSL_iff.mp hXu i j hlt

/-- The nilpotent part of `mkRegularDiag SE hc D` is the purely nilpotent standard regular
subalgebra `mkStdRegular SE hc ∅`. -/
lemma nilpotentPart_mkRegularDiag {n : ℕ} (SE : Finset (Fin n × Fin n)) (hc : IsTransClosed SE)
    (D : Submodule ℂ (sl (Fin n) ℂ)) :
    nilpotentPart (mkRegularDiag SE hc D) = mkStdRegular SE hc ∅ := by
  ext X
  rw [mem_nilpotentPart_iff, mem_mkRegularDiag_iff, mem_mkStdRegular_iff]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, hsu⟩
    refine ⟨h1, h2, fun i _ ↦ ?_⟩
    rw [← corootCoord_diagPart, diagPart_eq_zero_of_mem_strictlyUpperSL hsu, corootCoord_zero]
  · rintro ⟨h1, h2, hcor⟩
    have hd0 : diagPart X = 0 := by
      rw [eq_sum_corootCoord_hSimple (diagPart_mem_diagSL X)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [corootCoord_diagPart, hcor k (Finset.notMem_empty k), zero_smul]
    refine ⟨⟨h1, h2, by rw [hd0]; exact D.zero_mem⟩, ?_⟩
    have hsu := strictUpperPart_mem_strictlyUpperSL h1
    have hXeq : strictUpperPart X = X := by
      have hsum := diagPart_add_strictUpperPart X
      rw [hd0, zero_add] at hsum
      exact hsum
    rwa [hXeq] at hsu

lemma nilpotentPart_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hc : IsTransClosed SE)
    (SH : Finset (Fin (n - 1))) :
    nilpotentPart (mkStdRegular SE hc SH) = mkStdRegular SE hc ∅ := by
  rw [mkStdRegular_eq_mkRegularDiag]
  exact nilpotentPart_mkRegularDiag SE hc _

/-- Active rows of the `k`-th star power of `upperPairs n`: `a` is active iff `a + k + 1 < n`. -/
theorem image_fst_supportPow_upperPairs (n k : ℕ) :
    (supportPow (upperPairs n) k).image Prod.fst =
      Finset.univ.filter fun a : Fin n ↦ a.val + k + 1 < n := by
  induction k with
  | zero =>
    ext a
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, mem_upperPairs_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, b, hxb, rfl⟩
      have hb : b.val < n := b.isLt
      have hlt : x.val < b.val := hxb
      omega
    · intro ha
      exact ⟨a, ⟨a.val + 1, by omega⟩, by simp [Fin.lt_def], rfl⟩
  | succ k ih =>
    ext a
    rw [mem_image_fst_supportPow_succ (Finset.Subset.refl _) (isTransClosed_upperPairs n) k a, ih]
    simp only [mem_upperPairs_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, ham, hm⟩
      have hlt : a.val < m.val := ham
      omega
    · intro ha
      refine ⟨⟨a.val + 1, by omega⟩, by simp [Fin.lt_def], ?_⟩
      dsimp; omega

/-- Left-action subspace of the `k`-th lower central series term of `strictlyUpperSL n` equals
`coordSubspace n (n - (k + 1))`. -/
theorem leftActionSpace_lcsTerm_strictlyUpperSL (n k : ℕ) :
    leftActionSpace (lcsTerm (strictlyUpperSL n) k) = coordSubspace n (n - (k + 1)) := by
  rw [strictlyUpperSL_eq_mkStdRegular,
    leftActionSpace_lcsTerm_mkStdRegular_nilpotent _ (Finset.Subset.refl _)
      (isTransClosed_upperPairs n) k,
    image_fst_supportPow_upperPairs, coordSubspace_eq_coordSupportSubspace]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Active rows of the `k`-th star power of `pairsWithoutE i`: for `i + k + 2 < n`, active rows
satisfy `a + k + 1 < n`; once `n ≤ i + k + 2`, active rows satisfy `a + k + 2 < n`. -/
theorem image_fst_supportPow_pairsWithoutE {n : ℕ} (i : Fin (n - 1)) (k : ℕ) :
    (supportPow (pairsWithoutE i) k).image Prod.fst =
      if i.val + k + 2 < n then
        Finset.univ.filter fun a : Fin n ↦ a.val + k + 1 < n
      else
        Finset.univ.filter fun a : Fin n ↦ a.val + k + 2 < n := by
  have hi : i.val < n - 1 := i.isLt
  induction k with
  | zero =>
    ext a
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, mem_pairsWithoutE_iff]
    split_ifs with hlt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, b, ⟨_, hxb⟩, rfl⟩
        have hb : b.val < n := b.isLt
        have hlt' : x.val < b.val := hxb
        omega
      · intro ha
        by_cases hai : a.val = i.val
        · refine ⟨a, ⟨i.val + 2, by omega⟩, ⟨?_, by simp [Fin.lt_def]; omega⟩, rfl⟩
          intro heq
          have h2 : i.val + 2 = i.val + 1 := by
            simpa [idxSucc_val] using congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
          omega
        · refine ⟨a, ⟨a.val + 1, by omega⟩, ⟨?_, by simp [Fin.lt_def]⟩, rfl⟩
          intro heq
          have h1 : a.val = i.val := by
            simpa [idxCast_val] using congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
          exact hai h1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, b, ⟨hne, hxb⟩, rfl⟩
        have hb : b.val < n := b.isLt
        have hlt' : x.val < b.val := hxb
        by_contra hge
        have hx : x = idxCast i := Fin.ext (by simp [idxCast_val]; omega)
        have hbeq : b = idxSucc i := Fin.ext (by simp [idxSucc_val]; omega)
        exact hne (Prod.ext hx hbeq)
      · intro ha
        refine ⟨a, ⟨a.val + 1, by omega⟩, ⟨?_, by simp [Fin.lt_def]⟩, rfl⟩
        intro heq
        have h1 : a.val = i.val := by
          simpa [idxCast_val] using congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
  | succ k ih =>
    ext a
    rw [mem_image_fst_supportPow_succ (pairsWithoutE_subset_upperPairs i)
      (isTransClosed_pairsWithoutE i) k a, ih]
    split_ifs with hlt1 hlt2
    · simp only [mem_pairsWithoutE_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, ⟨_, ham⟩, hm⟩
        have hlt' : a.val < m.val := ham
        omega
      · intro ha
        by_cases hai : a.val = i.val
        · refine ⟨⟨i.val + 2, by omega⟩, ⟨?_, by simp [Fin.lt_def]; omega⟩, by dsimp; omega⟩
          intro heq
          have h2 : i.val + 2 = i.val + 1 := by
            simpa [idxSucc_val] using congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
          omega
        · refine ⟨⟨a.val + 1, by omega⟩, ⟨?_, by simp [Fin.lt_def]⟩, by dsimp; omega⟩
          intro heq
          have h1 : a.val = i.val := by
            simpa [idxCast_val] using congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
          exact hai h1
    · simp only [mem_pairsWithoutE_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, ⟨hne, ham⟩, hm⟩
        have hlt' : a.val < m.val := ham
        by_contra hge
        have ha : a = idxCast i := Fin.ext (by simp [idxCast_val]; omega)
        have hmeq : m = idxSucc i := Fin.ext (by simp [idxSucc_val]; omega)
        exact hne (Prod.ext ha hmeq)
      · intro ha
        refine ⟨⟨a.val + 1, by omega⟩, ⟨?_, by simp [Fin.lt_def]⟩, by dsimp; omega⟩
        intro heq
        have h1 : a.val = i.val := by
          simpa [idxCast_val] using congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
    · exfalso; omega
    · simp only [mem_pairsWithoutE_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, ⟨_, ham⟩, hm⟩
        have hlt' : a.val < m.val := ham
        omega
      · intro ha
        refine ⟨⟨a.val + 1, by omega⟩, ⟨?_, by simp [Fin.lt_def]⟩, by dsimp; omega⟩
        intro heq
        have h1 : a.val = i.val := by
          simpa [idxCast_val] using congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega

/-- Left-action space of `lcsTerm (nilpWithoutE i) k` before the jump (`i + k + 2 < n`). -/
theorem leftActionSpace_lcsTerm_nilpWithoutE_of_lt {n : ℕ} (i : Fin (n - 1)) {k : ℕ}
    (hk : i.val + k + 2 < n) :
    leftActionSpace (lcsTerm (nilpWithoutE i) k) = coordSubspace n (n - (k + 1)) := by
  rw [nilpWithoutE,
    leftActionSpace_lcsTerm_mkStdRegular_nilpotent _ (pairsWithoutE_subset_upperPairs i)
      (isTransClosed_pairsWithoutE i) k,
    image_fst_supportPow_pairsWithoutE, coordSubspace_eq_coordSupportSubspace]
  simp only [hk, ↓reduceIte]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Left-action space of `lcsTerm (nilpWithoutE i) k` at or after the jump (`n ≤ i + k + 2`). -/
theorem leftActionSpace_lcsTerm_nilpWithoutE_of_le {n : ℕ} (i : Fin (n - 1)) {k : ℕ}
    (hk : n ≤ i.val + k + 2) :
    leftActionSpace (lcsTerm (nilpWithoutE i) k) = coordSubspace n (n - (k + 2)) := by
  rw [nilpWithoutE,
    leftActionSpace_lcsTerm_mkStdRegular_nilpotent _ (pairsWithoutE_subset_upperPairs i)
      (isTransClosed_pairsWithoutE i) k,
    image_fst_supportPow_pairsWithoutE, coordSubspace_eq_coordSupportSubspace]
  simp only [not_lt.mpr hk, ↓reduceIte]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Lemma `Nilpotent inductive classification`: at lower central series index `k = n - 2 - i`,
`nilpWithoutE i` has left-action space `coordSubspace n i` (column rank `i`), whereas every
`nilpWithoutE j` with `j < i` has left-action space `coordSubspace n (i + 1)` (column rank
`i + 1`). -/
theorem leftActionSpace_lcsTerm_nilpWithoutE_eq {n : ℕ} (i : Fin (n - 1)) :
    leftActionSpace (lcsTerm (nilpWithoutE i) (n - 2 - i.val)) = coordSubspace n i.val ∧
      colRank (lcsTerm (nilpWithoutE i) (n - 2 - i.val)) = i.val ∧
      ∀ j : Fin (n - 1), j < i →
        leftActionSpace (lcsTerm (nilpWithoutE j) (n - 2 - i.val)) =
          coordSubspace n (i.val + 1) ∧
        colRank (lcsTerm (nilpWithoutE j) (n - 2 - i.val)) = i.val + 1 := by
  have hi : i.val < n - 1 := i.isLt
  have h1 : leftActionSpace (lcsTerm (nilpWithoutE i) (n - 2 - i.val)) = coordSubspace n i.val := by
    rw [leftActionSpace_lcsTerm_nilpWithoutE_of_le i (by omega)]
    congr 1; omega
  have h2 : colRank (lcsTerm (nilpWithoutE i) (n - 2 - i.val)) = i.val := by
    rw [colRank_def, h1, finrank_coordSubspace]; omega
  refine ⟨h1, h2, fun j hj ↦ ?_⟩
  have hjlt : j.val < i.val := hj
  have h3 : leftActionSpace (lcsTerm (nilpWithoutE j) (n - 2 - i.val)) =
      coordSubspace n (i.val + 1) := by
    rw [leftActionSpace_lcsTerm_nilpWithoutE_of_lt j (by omega)]
    congr 1; omega
  have h4 : colRank (lcsTerm (nilpWithoutE j) (n - 2 - i.val)) = i.val + 1 := by
    rw [colRank_def, h3, finrank_coordSubspace]; omega
  exact ⟨h3, h4⟩

/-- Theorem `N_i theorem` (Complete Classification of codimension-1 nilpotent upper-triangular
regular subalgebras): the subalgebras `nilpWithoutE i` lie in pairwise distinct
$\mathrm{SL}(n, \mathbb C)$-conjugacy classes. -/
theorem isSLConjugate_nilpWithoutE_iff {n : ℕ} (i j : Fin (n - 1)) :
    IsSLConjugate (nilpWithoutE i) (nilpWithoutE j) ↔ i = j := by
  constructor
  · intro hconj
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hcr := hconj.symm.lcsTerm_colRank_eq (n - 2 - j.val)
      have h1 := (leftActionSpace_lcsTerm_nilpWithoutE_eq j).2.1
      have h2 := ((leftActionSpace_lcsTerm_nilpWithoutE_eq j).2.2 i hij).2
      omega
    · rfl
    · have hcr := hconj.lcsTerm_colRank_eq (n - 2 - i.val)
      have h1 := (leftActionSpace_lcsTerm_nilpWithoutE_eq i).2.1
      have h2 := ((leftActionSpace_lcsTerm_nilpWithoutE_eq i).2.2 j hji).2
      omega
  · rintro rfl; exact IsSLConjugate.refl _

/-! ### Helper lemmas for invariant coordinate flags -/

private lemma mulVec_single_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    M.mulVec (Pi.single b (1 : ℂ)) a = M a b := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma entry_zero_of_maps_coordSubspace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {r : ℕ}
    (hmap : ∀ v ∈ coordSubspace n r, M.mulVec v ∈ coordSubspace n r)
    {a b : Fin n} (hb : b.val < r) (ha : r ≤ a.val) : M a b = 0 := by
  classical
  have hsingle : Pi.single b (1 : ℂ) ∈ coordSubspace n r := by
    rw [mem_coordSubspace_iff]
    intro k hk
    have hne : k ≠ b := fun h ↦ by subst h; omega
    exact Pi.single_eq_of_ne hne _
  have hmem := hmap _ hsingle
  rw [mem_coordSubspace_iff] at hmem
  rw [← mulVec_single_apply M a b]
  exact hmem a ha

private lemma sl_coe_mul_inv {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    (g : Matrix (Fin n) (Fin n) ℂ) *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl_coe_inv_mul {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma toLin'_preserves_coordSubspace_of_eq {n : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ} {r : ℕ}
    (heq : (coordSubspace n r).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap =
      coordSubspace n r) :
    (∀ v ∈ coordSubspace n r, (g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ coordSubspace n r) ∧
      (∀ v ∈ coordSubspace n r,
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈
          coordSubspace n r) := by
  constructor
  · intro v hv
    have hmem : (Matrix.SpecialLinearGroup.toLin' g) v ∈ coordSubspace n r := by
      rw [← heq]; exact ⟨v, hv, rfl⟩
    exact hmem
  · intro v hv
    rw [← heq] at hv
    rcases hv with ⟨u, hu, huv⟩
    have hback : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ).mulVec v = u := by
      have huv' : (g : Matrix (Fin n) (Fin n) ℂ).mulVec u = v := huv
      rw [← huv', Matrix.mulVec_mulVec, sl_coe_inv_mul g, Matrix.one_mulVec]
    rwa [hback]

/-! ### Part B: Normalizer of `strictlyUpperSL n` and Section 3.1 (full nilpotent basis) -/

/-- Any `g ∈ SL(n, ℂ)` normalizing `strictlyUpperSL n` is upper-triangular. -/
theorem isUpperTriangular_of_normalizes_strictlyUpperSL {n : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : (strictlyUpperSL n).map (slConj g).toLieHom = strictlyUpperSL n) :
    ∀ a b : Fin n, b < a → (g : Matrix (Fin n) (Fin n) ℂ) a b = 0 := by
  intro a b hba
  let r : ℕ := b.val + 1
  have hr_lt : r < n := by
    have ha : a.val < n := a.isLt
    have hlt : b.val < a.val := hba
    omega
  let k : ℕ := n - 1 - r
  have hlcs : (lcsTerm (strictlyUpperSL n) k).map (slConj g).toLieHom =
      lcsTerm (strictlyUpperSL n) k := by
    rw [← lcsTerm_map_equiv (slConj g), hg]
  have hflag : (coordSubspace n r).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap =
      coordSubspace n r := by
    have hrk : n - (k + 1) = r := by omega
    rw [← hrk, ← leftActionSpace_lcsTerm_strictlyUpperSL n k, leftActionSpace_slConj, hlcs]
  exact entry_zero_of_maps_coordSubspace (toLin'_preserves_coordSubspace_of_eq hflag).1 (by omega)
    (by have hlt : b.val < a.val := hba; omega)

private lemma inv_isUpperTriangular_of_isUpperTriangular {n : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : ∀ a b : Fin n, b < a → (g : Matrix (Fin n) (Fin n) ℂ) a b = 0) :
    ∀ a b : Fin n, b < a →
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a b = 0 := by
  have hflag : ∀ r : ℕ,
      (coordSubspace n r).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap =
        coordSubspace n r := by
    intro r
    have hle : (coordSubspace n r).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap ≤
        coordSubspace n r := by
      rintro _ ⟨v, hv, rfl⟩
      have hv' : v ∈ coordSubspace n r := hv
      rw [mem_coordSubspace_iff] at hv'
      rw [mem_coordSubspace_iff]
      intro a ha
      change ((g : Matrix (Fin n) (Fin n) ℂ).mulVec v) a = 0
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbr : b.val < r
      · rw [hg a b (Fin.lt_def.mpr (by omega)), zero_mul]
      · rw [hv' b (not_lt.mp hbr), mul_zero]
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((Matrix.SpecialLinearGroup.toLin' g).submoduleMap (coordSubspace n r)).finrank_eq.symm
  intro a b hba
  exact entry_zero_of_maps_coordSubspace
    (toLin'_preserves_coordSubspace_of_eq (hflag (b.val + 1))).2
    (by omega) (by have hlt : b.val < a.val := hba; omega)

/-- Conjugation by an upper-triangular matrix `g ∈ SL(n, ℂ)` fixes the diagonal part of every
upper-triangular matrix `X ∈ upperSL n`. -/
theorem diagPart_slConj_of_isUpperTriangular {n : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : ∀ a b : Fin n, b < a → (g : Matrix (Fin n) (Fin n) ℂ) a b = 0)
    {X : sl (Fin n) ℂ} (hX : X ∈ upperSL n) :
    diagPart (slConj g X) = diagPart X := by
  have hginv := inv_isUpperTriangular_of_isUpperTriangular hg
  have hXu := mem_upperSL_iff.mp hX
  apply Subtype.ext; ext a b
  by_cases hab : a = b
  · subst hab
    simp only [val_diagPart_apply, ↓reduceIte, val_slConj]
    have hprod : (g : Matrix (Fin n) (Fin n) ℂ) a a *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a a = 1 := by
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a a) (sl_coe_mul_inv g)
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at h1
      · exact h1
      · intro k _ hka
        rcases lt_or_gt_of_ne hka with hlt | hgt
        · rw [hg a k hlt, zero_mul]
        · rw [hginv k a hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · linear_combination X.val a a * hprod
      · intro m _ hma
        rcases lt_or_gt_of_ne hma with hlt | hgt
        · rw [hg a m hlt, zero_mul]
        · rw [hXu m a hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hka
      rcases lt_or_gt_of_ne hka with hlt | hgt
      · have hzero : ((g : Matrix (Fin n) (Fin n) ℂ) * X.val) a k = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hma : m < a
          · rw [hg a m hma, zero_mul]
          · rw [hXu m k (lt_of_lt_of_le hlt (not_lt.mp hma)), mul_zero]
        rw [hzero, zero_mul]
      · rw [hginv k a hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hab]

/-- Sharp modulo-nilpotent form of Corollary `full E, H center` and Lemma `H_i exact conjugation`:
any `g ∈ SL(n, ℂ)` conjugating two regular subalgebras with full nilpotent basis fixes the
diagonal part of every `X ∈ upperSL n`. -/
theorem diagPart_slConj_eq_of_conj_full {n : ℕ}
    {D₁ D₂ : Submodule ℂ (sl (Fin n) ℂ)} {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : (mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n) D₁).map (slConj g).toLieHom =
      mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n) D₂)
    {X : sl (Fin n) ℂ} (hX : X ∈ upperSL n) :
    diagPart (slConj g X) = diagPart X := by
  have hnil := slConj_nilpotentPart (mkRegularDiag_le_upperSL _ _ _)
    (mkRegularDiag_le_upperSL _ _ _) hg
  rw [nilpotentPart_mkRegularDiag, nilpotentPart_mkRegularDiag,
    ← strictlyUpperSL_eq_mkStdRegular] at hnil
  exact diagPart_slConj_of_isUpperTriangular
    (isUpperTriangular_of_normalizes_strictlyUpperSL hnil) hX

/-- Exact conjugacy classification for regular subalgebras with full nilpotent basis `upperPairs n`:
two such subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate if and only if their diagonal
subspaces coincide. -/
theorem isSLConjugate_mkRegularDiag_full_iff {n : ℕ}
    {D₁ D₂ : Submodule ℂ (sl (Fin n) ℂ)}
    (hD₁ : D₁ ≤ (diagSL n).toSubmodule) (hD₂ : D₂ ≤ (diagSL n).toSubmodule) :
    IsSLConjugate (mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n) D₁)
      (mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n) D₂) ↔ D₁ = D₂ := by
  constructor
  · intro hconj
    have hfin := hconj.finrank_eq
    rw [finrank_mkRegularDiag _ (Finset.Subset.refl _) _ D₁ hD₁,
      finrank_mkRegularDiag _ (Finset.Subset.refl _) _ D₂ hD₂] at hfin
    have hDfin : Module.finrank ℂ D₁ = Module.finrank ℂ D₂ := by omega
    rw [isSLConjugate_def] at hconj
    obtain ⟨g, hg⟩ := hconj
    have hle : D₁ ≤ D₂ := by
      intro X hX
      have hXdiag : X ∈ diagSL n := hD₁ hX
      have hXL₁ : X ∈ mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n) D₁ :=
        (diag_mem_mkRegularDiag_iff hXdiag).mpr hX
      have hY : slConj g X ∈ mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n) D₂ := by
        rw [← hg]; exact ⟨X, hXL₁, rfl⟩
      have hdp := diagPart_slConj_eq_of_conj_full hg (diagSL_le_upperSL n hXdiag)
      rw [diagPart_eq_self_of_mem_diagSL hXdiag] at hdp
      have hmem : diagPart (slConj g X) ∈ D₂ := (mem_mkRegularDiag_iff.mp hY).2.2
      rwa [hdp] at hmem
    exact Submodule.eq_of_le_of_finrank_eq hle hDfin
  · rintro rfl; exact IsSLConjugate.refl _

/-- Sharp form of Theorem `conjugacy of l_ab` for standard regular subalgebras with full nilpotent
basis: `mkStdRegular (upperPairs n) _ SH₁` and `mkStdRegular (upperPairs n) _ SH₂` are conjugate
iff `SH₁ = SH₂`. -/
theorem isSLConjugate_mkStdRegular_full_iff {n : ℕ} (SH₁ SH₂ : Finset (Fin (n - 1))) :
    IsSLConjugate (mkStdRegular (upperPairs n) (isTransClosed_upperPairs n) SH₁)
      (mkStdRegular (upperPairs n) (isTransClosed_upperPairs n) SH₂) ↔ SH₁ = SH₂ := by
  rw [mkStdRegular_eq_mkRegularDiag, mkStdRegular_eq_mkRegularDiag,
    isSLConjugate_mkRegularDiag_full_iff (spanHSimple_le_diagSL SH₁) (spanHSimple_le_diagSL SH₂),
    spanHSimple_eq_iff]

private lemma span_hMat_eq_iff {n : ℕ} {p q a b : Fin n} (hpq : p ≠ q) (hab : a ≠ b) :
    Submodule.span ℂ ({hMat p q} : Set (sl (Fin n) ℂ)) =
      Submodule.span ℂ ({hMat a b} : Set (sl (Fin n) ℂ)) ↔
    ({p, q} : Finset (Fin n)) = {a, b} := by
  constructor
  · intro heq
    have hmem : hMat a b ∈ Submodule.span ℂ ({hMat p q} : Set (sl (Fin n) ℂ)) := by
      rw [heq]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hent : ∀ k : Fin n, c * ((if p = k then (1 : ℂ) else 0) - (if q = k then 1 else 0)) =
        (if a = k then (1 : ℂ) else 0) - (if b = k then 1 else 0) := by
      intro k
      have hk := congrArg (fun M : sl (Fin n) ℂ ↦ M.val k k) hc
      rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_hMat_apply, val_hMat_apply] at hk
      simpa only [and_self] using hk
    have ha_mem : a = p ∨ a = q := by
      by_contra h; push Not at h
      have h0 := hent a
      simp [Ne.symm h.1, Ne.symm h.2, Ne.symm hab] at h0
    have hb_mem : b = p ∨ b = q := by
      by_contra h; push Not at h
      have h0 := hent b
      simp [Ne.symm h.1, Ne.symm h.2, hab] at h0
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact absurd rfl hab
    · simp
    · simp [or_comm]
    · exact absurd rfl hab
  · intro hset
    have ha : a ∈ ({p, q} : Finset (Fin n)) := by rw [hset]; simp
    have hb : b ∈ ({p, q} : Finset (Fin n)) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · rw [hMat_swap b a]
      ext X
      simp only [Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by simpa using hc⟩, fun ⟨c, hc⟩ ↦ ⟨-c, by simpa using hc⟩⟩
    · exact absurd rfl hab

private lemma pair_finset_eq_iff_of_lt {n : ℕ} {p q a b : Fin n} (hpq : p < q) (hab : a < b) :
    ({p, q} : Finset (Fin n)) = {a, b} ↔ p = a ∧ q = b := by
  constructor
  · intro hset
    have hp : p ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
    have hq : q ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl
    · rcases hq with hqp | rfl
      · exact absurd hqp (ne_of_gt hpq)
      · exact ⟨rfl, rfl⟩
    · rcases hq with rfl | rfl
      · exact absurd (lt_trans hpq hab) (lt_irrefl _)
      · exact absurd rfl (ne_of_lt hpq)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Sharp form of Lemma `conjugacy of H for full nilpotent basis` and Theorem `conjugacy of l_ab`
for single diagonal generators `H_{pq}` (`p < q`) and `H_{ab}` (`a < b`). -/
theorem isSLConjugate_full_span_hMat_singleton_iff {n : ℕ} {p q a b : Fin n}
    (hpq : p < q) (hab : a < b) :
    IsSLConjugate
      (mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n)
        (Submodule.span ℂ {hMat p q}))
      (mkRegularDiag (upperPairs n) (isTransClosed_upperPairs n)
        (Submodule.span ℂ {hMat a b})) ↔ p = a ∧ q = b := by
  have hDp : Submodule.span ℂ ({hMat p q} : Set (sl (Fin n) ℂ)) ≤ (diagSL n).toSubmodule := by
    rw [Submodule.span_le]; rintro _ rfl; exact hMat_mem_diagSL p q
  have hDa : Submodule.span ℂ ({hMat a b} : Set (sl (Fin n) ℂ)) ≤ (diagSL n).toSubmodule := by
    rw [Submodule.span_le]; rintro _ rfl; exact hMat_mem_diagSL a b
  rw [isSLConjugate_mkRegularDiag_full_iff hDp hDa,
    span_hMat_eq_iff (ne_of_lt hpq) (ne_of_lt hab), pair_finset_eq_iff_of_lt hpq hab]

/-! ### Part C: Parabolic normalizer of `nilpWithoutE i` and Section 3.2 -/

private def IsParabolic {n : ℕ} (i : Fin (n - 1)) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ a b : Fin n, b < a → ¬(a = idxSucc i ∧ b = idxCast i) → M a b = 0

/-- Any `g ∈ SL(n, ℂ)` normalizing `nilpWithoutE i` is parabolic (block upper-triangular with a
single `2 × 2` block at `{idxCast i, idxSucc i}`). -/
theorem isParabolic_of_normalizes_nilpWithoutE {n : ℕ} {i : Fin (n - 1)}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : (nilpWithoutE i).map (slConj g).toLieHom = nilpWithoutE i) :
    ∀ a b : Fin n, b < a → ¬(a = idxSucc i ∧ b = idxCast i) →
      (g : Matrix (Fin n) (Fin n) ℂ) a b = 0 := by
  have hi : i.val < n - 1 := i.isLt
  have hflag : ∀ r : ℕ, 1 ≤ r → r < n → r ≠ i.val + 1 →
      (coordSubspace n r).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap =
        coordSubspace n r := by
    intro r hr1 hrn hrne
    by_cases hgt : i.val + 1 < r
    · let k : ℕ := n - 1 - r
      have hlcs : (lcsTerm (nilpWithoutE i) k).map (slConj g).toLieHom =
          lcsTerm (nilpWithoutE i) k := by
        rw [← lcsTerm_map_equiv (slConj g), hg]
      have hrk : n - (k + 1) = r := by omega
      rw [← hrk, ← leftActionSpace_lcsTerm_nilpWithoutE_of_lt i (by omega),
        leftActionSpace_slConj, hlcs]
    · let k : ℕ := n - 2 - r
      have hlcs : (lcsTerm (nilpWithoutE i) k).map (slConj g).toLieHom =
          lcsTerm (nilpWithoutE i) k := by
        rw [← lcsTerm_map_equiv (slConj g), hg]
      have hrk : n - (k + 2) = r := by omega
      rw [← hrk, ← leftActionSpace_lcsTerm_nilpWithoutE_of_le i (by omega),
        leftActionSpace_slConj, hlcs]
  intro a b hba hnot
  have ha_lt : a.val < n := a.isLt
  have hba' : b.val < a.val := hba
  by_cases hbi : b.val = i.val
  · have hane : a.val ≠ i.val + 1 := fun ha1 ↦
      hnot ⟨Fin.ext (by simp [idxSucc_val, ha1]), Fin.ext (by simp [idxCast_val, hbi])⟩
    exact entry_zero_of_maps_coordSubspace
      (toLin'_preserves_coordSubspace_of_eq
        (hflag (i.val + 2) (by omega) (by omega) (by omega))).1 (by omega) (by omega)
  · exact entry_zero_of_maps_coordSubspace
      (toLin'_preserves_coordSubspace_of_eq
        (hflag (b.val + 1) (by omega) (by omega) (by omega))).1 (by omega) (by omega)

private lemma inv_isParabolic_of_isParabolic {n : ℕ} {i : Fin (n - 1)}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : IsParabolic i (g : Matrix (Fin n) (Fin n) ℂ)) :
    IsParabolic i
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  have hflag : ∀ r : ℕ, r ≠ i.val + 1 →
      (coordSubspace n r).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap =
        coordSubspace n r := by
    intro r hr
    have hle : (coordSubspace n r).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap ≤
        coordSubspace n r := by
      rintro _ ⟨v, hv, rfl⟩
      have hv' : v ∈ coordSubspace n r := hv
      rw [mem_coordSubspace_iff] at hv'
      rw [mem_coordSubspace_iff]
      intro a ha
      change ((g : Matrix (Fin n) (Fin n) ℂ).mulVec v) a = 0
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbr : b.val < r
      · have hnot : ¬(a = idxSucc i ∧ b = idxCast i) := by
          rintro ⟨rfl, rfl⟩
          simp only [idxSucc_val, idxCast_val] at ha hbr; omega
        rw [hg a b (Fin.lt_def.mpr (by omega)) hnot, zero_mul]
      · rw [hv' b (not_lt.mp hbr), mul_zero]
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((Matrix.SpecialLinearGroup.toLin' g).submoduleMap (coordSubspace n r)).finrank_eq.symm
  intro a b hba hnot
  have hba' : b.val < a.val := hba
  by_cases hbi : b.val = i.val
  · have hane : a.val ≠ i.val + 1 := fun ha1 ↦
      hnot ⟨Fin.ext (by simp [idxSucc_val, ha1]), Fin.ext (by simp [idxCast_val, hbi])⟩
    exact entry_zero_of_maps_coordSubspace
      (toLin'_preserves_coordSubspace_of_eq (hflag (i.val + 2) (by omega))).2 (by omega) (by omega)
  · exact entry_zero_of_maps_coordSubspace
      (toLin'_preserves_coordSubspace_of_eq (hflag (b.val + 1) (by omega))).2 (by omega) (by omega)

private lemma val_slConj_diag_apply {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    {X : sl (Fin n) ℂ} (hX : X ∈ diagSL n) (a b : Fin n) :
    (slConj g X).val a b =
      ∑ k : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) a k * X.val k k *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k b := by
  rw [val_slConj, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro m _ hmk
    rw [mem_diagSL_iff.mp hX hmk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma parabolic_diag_outside {n : ℕ} {i : Fin (n - 1)}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : IsParabolic i (g : Matrix (Fin n) (Fin n) ℂ))
    (hgi : IsParabolic i ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ))
    {X : sl (Fin n) ℂ} (hX : X ∈ diagSL n)
    {r : Fin n} (hrp : r ≠ idxCast i) (hrq : r ≠ idxSucc i) :
    (slConj g X).val r r = X.val r r := by
  have hprod : (g : Matrix (Fin n) (Fin n) ℂ) r r *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r r = 1 := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M r r) (sl_coe_mul_inv g)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single r] at h1
    · exact h1
    · intro k _ hkr
      rcases lt_or_gt_of_ne hkr with hlt | hgt
      · rw [hg r k hlt (fun h ↦ hrq h.1), zero_mul]
      · rw [hgi k r hgt (fun h ↦ hrp h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [val_slConj_diag_apply g hX r r, Finset.sum_eq_single r]
  · linear_combination X.val r r * hprod
  · intro k _ hkr
    rcases lt_or_gt_of_ne hkr with hlt | hgt
    · rw [hg r k hlt (fun h ↦ hrq h.1), zero_mul, zero_mul]
    · rw [hgi k r hgt (fun h ↦ hrp h.2), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma parabolic_block_sum {n : ℕ} {i : Fin (n - 1)}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : IsParabolic i M₁) (h₂ : IsParabolic i M₂) (f : Fin n → ℂ)
    {a b : Fin n} (ha : a = idxCast i ∨ a = idxSucc i) (hb : b = idxCast i ∨ b = idxSucc i) :
    ∑ k : Fin n, M₁ a k * f k * M₂ k b =
      M₁ a (idxCast i) * f (idxCast i) * M₂ (idxCast i) b +
      M₁ a (idxSucc i) * f (idxSucc i) * M₂ (idxSucc i) b := by
  have hsub : ∑ k : Fin n, M₁ a k * f k * M₂ k b =
      ∑ k ∈ ({idxCast i, idxSucc i} : Finset (Fin n)), M₁ a k * f k * M₂ k b := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hkp : k.val ≠ i.val := fun h ↦ hk.1 (Fin.ext (by simp [idxCast_val, h]))
    have hkq : k.val ≠ i.val + 1 := fun h ↦ hk.2 (Fin.ext (by simp [idxSucc_val, h]))
    by_cases hlt : k.val < i.val
    · have hka : k < a := by
        rcases ha with rfl | rfl <;> simp only [Fin.lt_def, idxCast_val, idxSucc_val] <;> omega
      rw [h₁ a k hka (fun h ↦ hk.1 h.2), zero_mul, zero_mul]
    · have hbk : b < k := by
        rcases hb with rfl | rfl <;> simp only [Fin.lt_def, idxCast_val, idxSucc_val] <;> omega
      rw [h₂ k b hbk (fun h ↦ hk.2 h.1), mul_zero]
  rw [hsub, Finset.sum_pair (idxCast_ne_idxSucc i)]

private lemma parabolic_diag_dichotomy {n : ℕ} {i : Fin (n - 1)}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : IsParabolic i (g : Matrix (Fin n) (Fin n) ℂ))
    {D₁ : Submodule ℂ (sl (Fin n) ℂ)} (hD₁ : D₁ ≤ (diagSL n).toSubmodule)
    (hupper : ∀ X ∈ D₁, slConj g X ∈ upperSL n) :
    (∀ X ∈ D₁, diagPart (slConj g X) = X) ∨
      (∀ X ∈ D₁, diagPart (slConj g X) =
        slConj (signedPermSL (Equiv.swap (idxCast i) (idxSucc i))) X) := by
  have hgi := inv_isParabolic_of_isParabolic hg
  set p : Fin n := idxCast i
  set q : Fin n := idxSucc i
  have hqp_ne : q ≠ p := Ne.symm (idxCast_ne_idxSucc i)
  set G : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ)
  set H : Matrix (Fin n) (Fin n) ℂ :=
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hGH : ∀ a b, (a = p ∨ a = q) → (b = p ∨ b = q) →
      G a p * H p b + G a q * H q b = (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
    intro a b ha hb
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) (sl_coe_mul_inv g)
    rw [Matrix.mul_apply] at h1
    have h2 := parabolic_block_sum hg hgi (fun _ ↦ 1) ha hb
    simp only [mul_one] at h2
    exact h2.symm.trans h1
  have hHG : ∀ a b, (a = p ∨ a = q) → (b = p ∨ b = q) →
      H a p * G p b + H a q * G q b = (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
    intro a b ha hb
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) (sl_coe_inv_mul g)
    rw [Matrix.mul_apply] at h1
    have h2 := parabolic_block_sum hgi hg (fun _ ↦ 1) ha hb
    simp only [mul_one] at h2
    exact h2.symm.trans h1
  have hpp : G p p * H p p + G p q * H q p = 1 := by
    simpa [Matrix.one_apply_eq] using hGH p p (Or.inl rfl) (Or.inl rfl)
  have hqp : G q p * H p p + G q q * H q p = 0 := by
    simpa [Matrix.one_apply_ne hqp_ne] using hGH q p (Or.inr rfl) (Or.inl rfl)
  have hqq : G q p * H p q + G q q * H q q = 1 := by
    simpa [Matrix.one_apply_eq] using hGH q q (Or.inr rfl) (Or.inr rfl)
  have hpp' : H p p * G p p + H p q * G q p = 1 := by
    simpa [Matrix.one_apply_eq] using hHG p p (Or.inl rfl) (Or.inl rfl)
  have hXblock : ∀ {X : sl (Fin n) ℂ}, X ∈ diagSL n →
      ∀ a b, (a = p ∨ a = q) → (b = p ∨ b = q) →
      (slConj g X).val a b = G a p * X.val p p * H p b + G a q * X.val q q * H q b := by
    intro X hX a b ha hb
    rw [val_slConj_diag_apply g hX a b]
    exact parabolic_block_sum hg hgi (fun k ↦ X.val k k) ha hb
  by_cases hconst : ∀ X ∈ D₁, X.val p p = X.val q q
  · left
    intro X hX
    have hXdiag := hD₁ hX
    apply Subtype.ext; ext a b
    by_cases hab : a = b
    · subst hab; simp only [val_diagPart_apply, ↓reduceIte]
      by_cases hap : a = p
      · subst hap
        rw [hXblock hXdiag p p (Or.inl rfl) (Or.inl rfl), ← hconst X hX]
        linear_combination X.val p p * hpp
      · by_cases haq : a = q
        · subst haq
          rw [hXblock hXdiag q q (Or.inr rfl) (Or.inr rfl), hconst X hX]
          linear_combination X.val q q * hqq
        · exact parabolic_diag_outside hg hgi hXdiag hap haq
    · simp [hab, mem_diagSL_iff.mp hXdiag hab]
  · push Not at hconst
    obtain ⟨X₀, hX₀, hne⟩ := hconst
    have hX₀u : (slConj g X₀).val q p = 0 :=
      mem_upperSL_iff.mp (hupper X₀ hX₀) q p (idxCast_lt_idxSucc i)
    rw [hXblock (hD₁ hX₀) q p (Or.inr rfl) (Or.inl rfl)] at hX₀u
    have hprod0 : G q p * H p p * (X₀.val p p - X₀.val q q) = 0 := by
      linear_combination hX₀u - X₀.val q q * hqp
    have hCA : G q p * H p p = 0 :=
      (mul_eq_zero.mp hprod0).resolve_right (sub_ne_zero.mpr hne)
    rcases mul_eq_zero.mp hCA with hC | hA'
    · left
      have hAA' : G p p * H p p = 1 := by linear_combination hpp' - H p q * hC
      have hDD' : G q q * H q q = 1 := by linear_combination hqq - H p q * hC
      have hDne : G q q ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hDD'; exact zero_ne_one hDD'
      have hDC' : G q q * H q p = 0 := by linear_combination hqp - H p p * hC
      have hC' : H q p = 0 := (mul_eq_zero.mp hDC').resolve_left hDne
      intro X hX
      have hXdiag := hD₁ hX
      apply Subtype.ext; ext a b
      by_cases hab : a = b
      · subst hab; simp only [val_diagPart_apply, ↓reduceIte]
        by_cases hap : a = p
        · subst hap
          rw [hXblock hXdiag p p (Or.inl rfl) (Or.inl rfl), hC']
          linear_combination X.val p p * hAA'
        · by_cases haq : a = q
          · subst haq
            rw [hXblock hXdiag q q (Or.inr rfl) (Or.inr rfl), hC]
            linear_combination X.val q q * hDD'
          · exact parabolic_diag_outside hg hgi hXdiag hap haq
      · simp [hab, mem_diagSL_iff.mp hXdiag hab]
    · right
      have hBC' : G p q * H q p = 1 := by linear_combination hpp - G p p * hA'
      have hC'ne : H q p ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hBC'; exact zero_ne_one hBC'
      have hDC' : G q q * H q p = 0 := by linear_combination hqp - G q p * hA'
      have hD : G q q = 0 := (mul_eq_zero.mp hDC').resolve_right hC'ne
      have hCB' : G q p * H p q = 1 := by linear_combination hpp' - G p p * hA'
      intro X hX
      have hXdiag := hD₁ hX
      apply Subtype.ext; ext a b
      rw [slConj_signedPermSL_diag (Equiv.swap p q) hXdiag]
      by_cases hab : a = b
      · subst hab
        simp only [val_diagPart_apply, ↓reduceIte, Matrix.diagonal_apply_eq, Equiv.symm_swap]
        by_cases hap : a = p
        · subst hap
          rw [hXblock hXdiag p p (Or.inl rfl) (Or.inl rfl), hA', Equiv.swap_apply_left]
          linear_combination X.val q q * hBC'
        · by_cases haq : a = q
          · subst haq
            rw [hXblock hXdiag q q (Or.inr rfl) (Or.inr rfl), hD, Equiv.swap_apply_right]
            linear_combination X.val p p * hCB'
          · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
            exact parabolic_diag_outside hg hgi hXdiag hap haq
      · simp [hab]

private lemma swap_preserves_mkRegularDiag {n : ℕ} (i : Fin (n - 1))
    {D₁ : Submodule ℂ (sl (Fin n) ℂ)} (hD₁ : D₁ ≤ (diagSL n).toSubmodule) :
    let σ := Equiv.swap (idxCast i) (idxSucc i)
    (mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁).map
      (slConj (signedPermSL σ)).toLieHom =
    mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i)
      (D₁.map (slConj (signedPermSL σ)).toLinearMap) := by
  intro σ
  set p : Fin n := idxCast i
  set q : Fin n := idxSucc i
  have hD₂ : D₁.map (slConj (signedPermSL σ)).toLinearMap ≤ (diagSL n).toSubmodule := by
    rintro _ ⟨X, hX, rfl⟩
    change slConj (signedPermSL σ) X ∈ diagSL n
    rw [mem_diagSL_iff, slConj_signedPermSL_diag σ (hD₁ hX)]
    exact Matrix.isDiag_diagonal _
  have hle : (mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁).map
      (slConj (signedPermSL σ)).toLieHom ≤
      mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i)
        (D₁.map (slConj (signedPermSL σ)).toLinearMap) := by
    rintro _ ⟨X, hX, rfl⟩
    have hX' : X ∈ mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁ := hX
    rw [mem_mkRegularDiag_iff] at hX'
    change slConj (signedPermSL σ) X ∈ _
    rw [mem_mkRegularDiag_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_upperSL_iff]
      intro a b hba
      rw [val_slConj_signedPermSL_apply, Equiv.symm_swap]
      by_cases hqp : a = q ∧ b = p
      · rcases hqp with ⟨rfl, rfl⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
          hX'.2.1 (p, q) (mem_upperPairs_iff.mpr (idxCast_lt_idxSucc i)) (by simp [p, q])]
        ring
      · have hlt : σ b < σ a := by
          have hba' : b.val < a.val := hba
          by_cases ha1 : a = p
          · subst ha1
            have hb1 : b ≠ p := ne_of_lt hba
            have hb2 : b ≠ q := fun h ↦ by
              subst h; simp only [p, q, idxCast_val, idxSucc_val] at hba'; omega
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
            simp only [Fin.lt_def, p, idxCast_val, idxSucc_val] at hba' ⊢; omega
          · by_cases ha2 : a = q
            · subst ha2
              have hb1 : b ≠ p := fun h ↦ hqp ⟨rfl, h⟩
              have hb2 : b ≠ q := ne_of_lt hba
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
              have hbp : b.val ≠ i.val := fun h ↦ hb1 (Fin.ext (by simp [p, idxCast_val, h]))
              simp only [Fin.lt_def, q, idxCast_val, idxSucc_val] at hba' ⊢; omega
            · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
              by_cases hb1 : b = p
              · subst hb1; rw [Equiv.swap_apply_left]
                have haq : a.val ≠ i.val + 1 := fun h ↦
                  ha2 (Fin.ext (by simp [q, idxSucc_val, h]))
                simp only [Fin.lt_def, p, idxCast_val, idxSucc_val] at hba' ⊢; omega
              · by_cases hb2 : b = q
                · subst hb2; rw [Equiv.swap_apply_right]
                  simp only [Fin.lt_def, q, idxCast_val, idxSucc_val] at hba' ⊢; omega
                · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]; exact hba
        rw [mem_upperSL_iff.mp hX'.1 (σ a) (σ b) hlt]; ring
    · intro r hr hnot
      have hr_eq : r = (p, q) := by
        by_contra hne
        exact hnot (mem_pairsWithoutE_iff.mpr ⟨hne, mem_upperPairs_iff.mp hr⟩)
      rw [hr_eq, val_slConj_signedPermSL_apply, Equiv.symm_swap,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        mem_upperSL_iff.mp hX'.1 q p (idxCast_lt_idxSucc i)]
      ring
    · have hdp : diagPart (slConj (signedPermSL σ) X) =
          slConj (signedPermSL σ) (diagPart X) := by
        apply Subtype.ext; ext a b
        rw [slConj_signedPermSL_diag σ (diagPart_mem_diagSL X)]
        by_cases hab : a = b
        · subst hab
          simp only [val_diagPart_apply, ↓reduceIte, Matrix.diagonal_apply_eq]
          rw [val_slConj_signedPermSL_apply]
          linear_combination X.val (σ.symm a) (σ.symm a) * permSignDiag_mul_self σ a
        · simp [hab]
      rw [hdp]
      exact ⟨diagPart X, hX'.2.2, rfl⟩
  apply LieSubalgebra.toSubmodule_injective
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 : Module.finrank ℂ
      ((mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁).map
        (slConj (signedPermSL σ)).toLieHom) =
      Module.finrank ℂ (mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁) :=
    (LieEquiv.lieSubalgebraMap _ (slConj (signedPermSL σ))).toLinearEquiv.finrank_eq.symm
  change Module.finrank ℂ ((mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁).map
      (slConj (signedPermSL σ)).toLieHom) =
    Module.finrank ℂ (mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i)
      (D₁.map (slConj (signedPermSL σ)).toLinearMap))
  rw [h1, finrank_mkRegularDiag _ (pairsWithoutE_subset_upperPairs i) _ D₁ hD₁,
    finrank_mkRegularDiag _ (pairsWithoutE_subset_upperPairs i) _ _ hD₂,
    finrank_map_slConj (signedPermSL σ) D₁]

/-- Sharp modulo-nilpotent form of Corollary `one less than full E` and Lemma `H_i exact
conjugation`: if `g ∈ SL(n, ℂ)` conjugates `mkRegularDiag (pairsWithoutE i) _ D₁` onto
`mkRegularDiag (pairsWithoutE i) _ D₂`, then on `D₁`, `diagPart ∘ slConj g` acts either as the
identity or as conjugation by `signedPermSL (Equiv.swap (idxCast i) (idxSucc i))`. -/
theorem diagPart_slConj_of_conj_nilpWithoutE {n : ℕ} {i : Fin (n - 1)}
    {D₁ D₂ : Submodule ℂ (sl (Fin n) ℂ)} (hD₁ : D₁ ≤ (diagSL n).toSubmodule)
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : (mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁).map
        (slConj g).toLieHom =
      mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₂) :
    (∀ X ∈ D₁, diagPart (slConj g X) = X) ∨
      (∀ X ∈ D₁, diagPart (slConj g X) =
        slConj (signedPermSL (Equiv.swap (idxCast i) (idxSucc i))) X) := by
  have hgnorm : (nilpWithoutE i).map (slConj g).toLieHom = nilpWithoutE i := by
    have h := slConj_nilpotentPart (mkRegularDiag_le_upperSL _ _ _)
      (mkRegularDiag_le_upperSL _ _ _) hg
    rwa [nilpotentPart_mkRegularDiag, nilpotentPart_mkRegularDiag] at h
  have hgpar : IsParabolic i (g : Matrix (Fin n) (Fin n) ℂ) :=
    isParabolic_of_normalizes_nilpWithoutE hgnorm
  have hupper : ∀ X ∈ D₁, slConj g X ∈ upperSL n := fun X hX ↦ by
    have hY : slConj g X ∈ mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₂ := by
      rw [← hg]
      exact ⟨X, (diag_mem_mkRegularDiag_iff (hD₁ hX)).mpr hX, rfl⟩
    exact (mem_mkRegularDiag_iff.mp hY).1
  exact parabolic_diag_dichotomy hgpar hD₁ hupper

/-- Exact conjugacy classification for regular subalgebras with codimension-1 nilpotent basis
`pairsWithoutE i`: two such subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate if and only if
`i = j` and `D₂` equals either `D₁` or its image under the transposition `swap (idxCast i)
(idxSucc i)`. -/
theorem isSLConjugate_mkRegularDiag_nilpWithoutE_iff {n : ℕ}
    {i j : Fin (n - 1)} {D₁ D₂ : Submodule ℂ (sl (Fin n) ℂ)}
    (hD₁ : D₁ ≤ (diagSL n).toSubmodule) (hD₂ : D₂ ≤ (diagSL n).toSubmodule) :
    IsSLConjugate (mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₁)
      (mkRegularDiag (pairsWithoutE j) (isTransClosed_pairsWithoutE j) D₂) ↔
    i = j ∧ (D₂ = D₁ ∨
      D₂ = D₁.map (slConj (signedPermSL (Equiv.swap (idxCast i) (idxSucc i)))).toLinearMap) := by
  constructor
  · intro hconj
    have hnil_conj := hconj.nilpotentPart (mkRegularDiag_le_upperSL _ _ _)
      (mkRegularDiag_le_upperSL _ _ _)
    rw [nilpotentPart_mkRegularDiag, nilpotentPart_mkRegularDiag] at hnil_conj
    have hij : i = j := (isSLConjugate_nilpWithoutE_iff i j).mp hnil_conj
    subst hij
    refine ⟨rfl, ?_⟩
    have hfin := hconj.finrank_eq
    rw [finrank_mkRegularDiag _ (pairsWithoutE_subset_upperPairs i) _ D₁ hD₁,
      finrank_mkRegularDiag _ (pairsWithoutE_subset_upperPairs i) _ D₂ hD₂] at hfin
    have hDfin : Module.finrank ℂ D₁ = Module.finrank ℂ D₂ := by omega
    rw [isSLConjugate_def] at hconj
    obtain ⟨g, hg⟩ := hconj
    have hmem_D2 : ∀ X ∈ D₁,
        slConj g X ∈ mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i) D₂ := by
      intro X hX
      rw [← hg]
      exact ⟨X, (diag_mem_mkRegularDiag_iff (hD₁ hX)).mpr hX, rfl⟩
    rcases diagPart_slConj_of_conj_nilpWithoutE hD₁ hg with hsame | hswap
    · left
      have hle : D₁ ≤ D₂ := fun X hX ↦ by
        have hmem : diagPart (slConj g X) ∈ D₂ := (mem_mkRegularDiag_iff.mp (hmem_D2 X hX)).2.2
        rwa [hsame X hX] at hmem
      exact (Submodule.eq_of_le_of_finrank_eq hle hDfin).symm
    · right
      let σ := Equiv.swap (idxCast i) (idxSucc i)
      have hle : D₁.map (slConj (signedPermSL σ)).toLinearMap ≤ D₂ := by
        rintro _ ⟨X, hX, rfl⟩
        have hmem : diagPart (slConj g X) ∈ D₂ := (mem_mkRegularDiag_iff.mp (hmem_D2 X hX)).2.2
        rwa [hswap X hX] at hmem
      have hfin' : Module.finrank ℂ (D₁.map (slConj (signedPermSL σ)).toLinearMap) =
          Module.finrank ℂ D₂ := by
        rw [finrank_map_slConj (signedPermSL σ) D₁, hDfin]
      exact (Submodule.eq_of_le_of_finrank_eq hle hfin').symm
  · rintro ⟨rfl, rfl | rfl⟩
    · exact IsSLConjugate.refl _
    · rw [isSLConjugate_def]
      exact ⟨signedPermSL (Equiv.swap (idxCast i) (idxSucc i)),
        swap_preserves_mkRegularDiag i hD₁⟩

private lemma corootCoord_slConj_swap_ne {n : ℕ} (i k : Fin (n - 1)) (hki : k ≠ i)
    {X : sl (Fin n) ℂ} (hX : X ∈ diagSL n) :
    corootCoord (slConj (signedPermSL (Equiv.swap (idxCast i) (idxSucc i))) X) k =
      corootCoord X k := by
  set σ := Equiv.swap (idxCast i) (idxSucc i)
  rw [corootCoord_def, corootCoord_def]
  have hent : ∀ j : Fin n,
      (slConj (signedPermSL σ) X).val j j = X.val (σ j) (σ j) := by
    intro j
    rw [slConj_signedPermSL_diag σ hX, Matrix.diagonal_apply_eq, Equiv.symm_swap]
  simp_rw [hent]
  have hpres : ∀ j : Fin n, j.val ≤ k.val → (σ j).val ≤ k.val := by
    intro j hj
    by_cases hjp : j = idxCast i
    · subst hjp; rw [Equiv.swap_apply_left]
      simp only [idxCast_val, idxSucc_val] at hj ⊢
      have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h); omega
    · by_cases hjq : j = idxSucc i
      · subst hjq; rw [Equiv.swap_apply_right]
        simp only [idxCast_val, idxSucc_val] at hj ⊢; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]; exact hj
  refine Finset.sum_bij (fun j _ ↦ σ j) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_ (fun _ _ ↦ rfl)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hpres j hj
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨σ j, by simp [hpres j hj], Equiv.swap_apply_self _ _ _⟩

/-- Standard regular subalgebras with codimension-1 nilpotent basis `pairsWithoutE i` are
$\mathrm{SL}(n, \mathbb C)$-conjugate if and only if they have the same missing `E` index and the
same simple-coroot set `SH`. -/
theorem isSLConjugate_mkStdRegular_nilpWithoutE_iff {n : ℕ}
    (i j : Fin (n - 1)) (SH₁ SH₂ : Finset (Fin (n - 1))) :
    IsSLConjugate (mkStdRegular (pairsWithoutE i) (isTransClosed_pairsWithoutE i) SH₁)
      (mkStdRegular (pairsWithoutE j) (isTransClosed_pairsWithoutE j) SH₂) ↔
    i = j ∧ SH₁ = SH₂ := by
  rw [mkStdRegular_eq_mkRegularDiag, mkStdRegular_eq_mkRegularDiag,
    isSLConjugate_mkRegularDiag_nilpWithoutE_iff (spanHSimple_le_diagSL SH₁)
      (spanHSimple_le_diagSL SH₂)]
  constructor
  · rintro ⟨rfl, hsame | hswap⟩
    · exact ⟨rfl, (spanHSimple_eq_iff.mp hsame).symm⟩
    · refine ⟨rfl, ?_⟩
      have hcard : SH₁.card = SH₂.card := by
        have hfin : Module.finrank ℂ (spanHSimple SH₂) = Module.finrank ℂ (spanHSimple SH₁) := by
          rw [hswap, finrank_map_slConj]
        rw [finrank_spanHSimple, finrank_spanHSimple] at hfin
        exact hfin.symm
      have hne_iff : ∀ k : Fin (n - 1), k ≠ i → (k ∈ SH₁ ↔ k ∈ SH₂) := by
        intro k hki
        constructor
        · intro hk1
          by_contra hk2
          have hmem : slConj (signedPermSL (Equiv.swap (idxCast i) (idxSucc i))) (hSimple k) ∈
              spanHSimple SH₂ := by
            rw [hswap]
            exact ⟨hSimple k, hSimple_mem_spanHSimple_iff.mpr hk1, rfl⟩
          have h0 := (mem_spanHSimple_iff.mp hmem).2 k hk2
          rw [corootCoord_slConj_swap_ne i k hki (hSimple_mem_diagSL k)] at h0
          simp at h0
        · intro hk2
          by_contra hk1
          have hmem : hSimple k ∈ (spanHSimple SH₁).map
              (slConj (signedPermSL (Equiv.swap (idxCast i) (idxSucc i)))).toLinearMap := by
            rw [← hswap]; exact hSimple_mem_spanHSimple_iff.mpr hk2
          rcases hmem with ⟨X, hX, hXk⟩
          have h0 := (mem_spanHSimple_iff.mp hX).2 k hk1
          have hXk' : slConj (signedPermSL (Equiv.swap (idxCast i) (idxSucc i))) X = hSimple k :=
            hXk
          have h1 : corootCoord (hSimple k) k = 0 := by
            rw [← hXk', corootCoord_slConj_swap_ne i k hki (spanHSimple_le_diagSL SH₁ hX), h0]
          simp at h1
      have herase : SH₁.erase i = SH₂.erase i := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, hne_iff k hki]
      ext k
      by_cases hki : k = i
      · subst hki
        constructor
        · intro hi1
          by_contra hi2
          have h1 := Finset.card_erase_of_mem hi1
          have h2 : (SH₂.erase k).card = SH₂.card := by rw [Finset.erase_eq_of_notMem hi2]
          rw [herase, h2, ← hcard] at h1
          have hpos : 0 < SH₁.card := Finset.card_pos.mpr ⟨k, hi1⟩
          omega
        · intro hi2
          by_contra hi1
          have h2 := Finset.card_erase_of_mem hi2
          have h1 : (SH₁.erase k).card = SH₁.card := by rw [Finset.erase_eq_of_notMem hi1]
          rw [← herase, h1, hcard] at h2
          have hpos : 0 < SH₂.card := Finset.card_pos.mpr ⟨k, hi2⟩
          omega
      · exact hne_iff k hki
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl rfl⟩

/-- Sharp conjugacy classification for regular subalgebras with codimension-1 nilpotent part
`nilpWithoutE i` and a single diagonal generator `H_{pq}` (`p < q`): two such subalgebras are
conjugate iff `i = j` and `{p, q}` either equals `{a, b}` or is its image under the transposition
`swap (idxCast i) (idxSucc i)`. This resolves Lemmas `conjugacy when p is not equal to a`,
`conjugacy for the second case`, and the Section 3.2 classification theorem. -/
theorem isSLConjugate_nilpWithoutE_span_hMat_singleton_iff {n : ℕ}
    {i j : Fin (n - 1)} {p q a b : Fin n} (hpq : p < q) (hab : a < b) :
    IsSLConjugate
      (mkRegularDiag (pairsWithoutE i) (isTransClosed_pairsWithoutE i)
        (Submodule.span ℂ {hMat p q}))
      (mkRegularDiag (pairsWithoutE j) (isTransClosed_pairsWithoutE j)
        (Submodule.span ℂ {hMat a b})) ↔
    i = j ∧ ((p = a ∧ q = b) ∨
      ({p, q} : Finset (Fin n)) =
        {Equiv.swap (idxCast i) (idxSucc i) a, Equiv.swap (idxCast i) (idxSucc i) b}) := by
  have hDp : Submodule.span ℂ ({hMat p q} : Set (sl (Fin n) ℂ)) ≤ (diagSL n).toSubmodule := by
    rw [Submodule.span_le]; rintro _ rfl; exact hMat_mem_diagSL p q
  have hDa : Submodule.span ℂ ({hMat a b} : Set (sl (Fin n) ℂ)) ≤ (diagSL n).toSubmodule := by
    rw [Submodule.span_le]; rintro _ rfl; exact hMat_mem_diagSL a b
  rw [isSLConjugate_mkRegularDiag_nilpWithoutE_iff hDp hDa]
  refine and_congr_right fun hij ↦ ?_
  subst hij
  let σ := Equiv.swap (idxCast i) (idxSucc i)
  have hmap : (Submodule.span ℂ ({hMat p q} : Set (sl (Fin n) ℂ))).map
      (slConj (signedPermSL σ)).toLinearMap =
      Submodule.span ℂ ({hMat (σ p) (σ q)} : Set (sl (Fin n) ℂ)) := by
    rw [Submodule.map_span, Set.image_singleton]
    change Submodule.span ℂ {slConj (signedPermSL σ) (hMat p q)} = _
    rw [slConj_signedPermSL_hMat]
  rw [hmap]
  have h1 : Submodule.span ℂ ({hMat a b} : Set (sl (Fin n) ℂ)) =
      Submodule.span ℂ ({hMat p q} : Set (sl (Fin n) ℂ)) ↔ p = a ∧ q = b := by
    rw [eq_comm, span_hMat_eq_iff (ne_of_lt hpq) (ne_of_lt hab), pair_finset_eq_iff_of_lt hpq hab]
  have hinv : ∀ u v : Fin n, σ u = v ↔ u = σ v := fun u v ↦
    ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩
  have h2 : Submodule.span ℂ ({hMat a b} : Set (sl (Fin n) ℂ)) =
      Submodule.span ℂ ({hMat (σ p) (σ q)} : Set (sl (Fin n) ℂ)) ↔
      ({p, q} : Finset (Fin n)) = {σ a, σ b} := by
    rw [eq_comm, span_hMat_eq_iff (σ.injective.ne (ne_of_lt hpq)) (ne_of_lt hab)]
    constructor
    · intro hset; ext x
      have hx : σ x ∈ ({σ p, σ q} : Finset (Fin n)) ↔ σ x ∈ ({a, b} : Finset (Fin n)) := by
        rw [hset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      simpa only [σ.injective.eq_iff, hinv x a, hinv x b] using hx
    · intro hset; ext x
      have hx : σ x ∈ ({p, q} : Finset (Fin n)) ↔ σ x ∈ ({σ a, σ b} : Finset (Fin n)) := by
        rw [hset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      simpa only [σ.injective.eq_iff, hinv x p, hinv x q] using hx
  exact or_congr h1 h2

end

end Papers.arxiv_2406_17833
