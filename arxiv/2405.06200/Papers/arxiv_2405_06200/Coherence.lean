module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Pop, Iuliana Teodorescu, Razvan
   Teodorescu, "Restricted isometric compression of sparse datasets into low-dimensional
   varieties", arXiv:2405.06200 (v1), https://arxiv.org/abs/2405.06200. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2405_06200.SparseBasics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Coherence, Welch Bounds, and Coherence-Based Recovery

Formalizes column coherence, the `ℓ₁`-coherence function, unitary invariance, equiangular
systems, tight frame characterizations, the classical and `ℓ₁` Welch bounds with equality
characterizations via equiangular tight frames, the asymptotic Welch limit, and coherence-based
sparse recovery via basis pursuit from Section 1.2 (Definitions 1.6–1.10, Remark 1.8,
Theorems 1.11–1.12, Remark 1.13, and Theorem 1.14) of Vasile Pop, Iuliana Teodorescu, and
Razvan Teodorescu, *"Restricted isometric compression of sparse datasets into low-dimensional
varieties"* (`arXiv:2405.06200v1`).

## Main declarations

- `Papers.arxiv_2405_06200.HasL2NormalizedCols`, `Papers.arxiv_2405_06200.coherence`,
  `Papers.arxiv_2405_06200.l1Coherence`:
  column `ℓ₂`-normalization, mutual coherence `μ(A)`, and `ℓ₁`-coherence `μ₁(s)`, together with
  nonnegativity, monotonicity, upper bounds (`coherence_le_one`, `l1Coherence_le_mul_coherence`),
  and left-unitary invariance (`inner_frameCol_unitary_mul`, `hasL2NormalizedCols_unitary_mul`,
  `coherence_unitary_mul`, `l1Coherence_unitary_mul`).
- `Papers.arxiv_2405_06200.IsEquiangularSystem`,
  `Papers.arxiv_2405_06200.isEquiangularSystem_frameCol_iff`:
  equiangular vector systems in `EuclideanSpace 𝕜 (Fin m)` and bridge to `Matrix.IsEquiangular`.
- `Papers.arxiv_2405_06200.IsTightFrameSystem`,
  `Papers.arxiv_2405_06200.isTightFrameSystem_tfae`,
  `Papers.arxiv_2405_06200.isTightFrameSystem_frameCol_iff`,
  `Papers.arxiv_2405_06200.isTightFrameSystem_iff_isTightFrame`,
  `Papers.arxiv_2405_06200.isEquiangularSystem_and_isTightFrameSystem_iff_isETF`:
  tight frame systems in `EuclideanSpace 𝕜 (Fin m)`, three-way `TFAE` equivalence, and bridges to
  `Matrix.IsTightFrameMatrix`, `InnerProductSpace.IsTightFrame`, and `Matrix.IsETF`.
- `Papers.arxiv_2405_06200.welch_bound`, `Papers.arxiv_2405_06200.welch_bound_eq_iff`:
  Welch coherence lower bound and equality characterization via `Matrix.IsETF`.
- `Papers.arxiv_2405_06200.l1Welch_bound`, `Papers.arxiv_2405_06200.l1Welch_bound_eq_iff`:
  `ℓ₁`-Welch lower bound for `s < √(N - 1)` and equality characterization via `Matrix.IsETF`.
- `Papers.arxiv_2405_06200.tendsto_welch_lowerBound`:
  asymptotic convergence of the Welch bound to `1 / √m` as `N → ∞`.
- `Papers.arxiv_2405_06200.hasNullSpaceProperty_of_l1Coherence_lt`,
  `Papers.arxiv_2405_06200.isUniqueL1Minimizer_of_l1Coherence_lt`,
  `Papers.arxiv_2405_06200.hasNullSpaceProperty_of_coherence_lt`,
  `Papers.arxiv_2405_06200.isUniqueL1Minimizer_of_coherence_lt`:
  sufficient `ℓ₁`-coherence and mutual-coherence conditions for the null space property and exact
  sparse recovery via `ℓ₁`-minimization.

## Source correspondence

- `main.tex` (`arXiv:2405.06200v1`, compiled body before
  `\end{document}`):
  - Definition 1.6 (`main.tex:193`): `HasL2NormalizedCols`, `coherence`.
  - Definition 1.7 (`main.tex:203`): `l1Coherence`.
  - Remark 1.8 (`main.tex:209`): `inner_frameCol_unitary_mul`, `hasL2NormalizedCols_unitary_mul`,
    `coherence_unitary_mul`, `l1Coherence_unitary_mul`, `coherence_le_one`.
  - Definition 1.9 (`main.tex:215`): `IsEquiangularSystem`, `isEquiangularSystem_frameCol_iff`.
  - Definition 1.10 (`main.tex:220`): `IsTightFrameSystem`, `isTightFrameSystem_tfae`,
    `isTightFrameSystem_frameCol_iff`.
  - Theorem 1.11 (`main.tex:231`): `welch_bound`, `welch_bound_eq_iff`.
  - Theorem 1.12 (`main.tex:241`): `l1Welch_bound`, `l1Welch_bound_eq_iff`.
  - Remark 1.13 (`main.tex:247`): `tendsto_welch_lowerBound`.
  - Theorem 1.14 (`main.tex:251`): `hasNullSpaceProperty_of_l1Coherence_lt`,
    `isUniqueL1Minimizer_of_l1Coherence_lt`, `isUniqueL1Minimizer_of_coherence_lt`.

## Formalization Notes

None.
-/

public section

open Finset Filter Real Topology
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2405_06200

section CoherenceAndUnitary

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

/-- A matrix `A : Matrix (Fin m) (Fin N) 𝕜` has `ℓ₂`-normalized columns if every column
`Matrix.frameCol A j` has Euclidean norm `1`. -/
def HasL2NormalizedCols (A : Matrix (Fin m) (Fin N) 𝕜) : Prop :=
  ∀ j : Fin N, ‖Matrix.frameCol A j‖ = 1

/-- Definitional equation for `HasL2NormalizedCols`. -/
lemma hasL2NormalizedCols_def (A : Matrix (Fin m) (Fin N) 𝕜) :
    HasL2NormalizedCols A = (∀ j : Fin N, ‖Matrix.frameCol A j‖ = 1) := by rfl

/-- Characterization of `HasL2NormalizedCols`. -/
@[simp, grind =]
lemma hasL2NormalizedCols_iff {A : Matrix (Fin m) (Fin N) 𝕜} :
    HasL2NormalizedCols A ↔ ∀ j : Fin N, ‖Matrix.frameCol A j‖ = 1 := Iff.rfl

/-- Every column of a column-normalized matrix has norm `1`. -/
lemma HasL2NormalizedCols.norm_frameCol {A : Matrix (Fin m) (Fin N) 𝕜}
    (hA : HasL2NormalizedCols A) (j : Fin N) : ‖Matrix.frameCol A j‖ = 1 :=
  hA j

/-- Every column of a column-normalized matrix has squared norm `1`. -/
lemma HasL2NormalizedCols.norm_sq_frameCol {A : Matrix (Fin m) (Fin N) 𝕜}
    (hA : HasL2NormalizedCols A) (j : Fin N) : ‖Matrix.frameCol A j‖ ^ 2 = 1 := by
  rw [hA j, one_pow]

/-- The mutual coherence `μ(A)` of `A : Matrix (Fin m) (Fin N) 𝕜`, defined as the maximum of
`‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖` over distinct column indices `i ≠ j` (and `0`
when `N < 2`). -/
noncomputable def coherence (A : Matrix (Fin m) (Fin N) 𝕜) : ℝ :=
  if h : 2 ≤ N then
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).sup'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
      fun p ↦ ‖⟪Matrix.frameCol A p.1, Matrix.frameCol A p.2⟫_𝕜‖
  else 0

/-- Definitional equation for `coherence`. -/
lemma coherence_def (A : Matrix (Fin m) (Fin N) 𝕜) :
    coherence A =
      if h : 2 ≤ N then
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).sup'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
          fun p ↦ ‖⟪Matrix.frameCol A p.1, Matrix.frameCol A p.2⟫_𝕜‖
      else 0 := by rfl

/-- When `N < 2`, `coherence A = 0`. -/
lemma coherence_eq_zero_of_lt (A : Matrix (Fin m) (Fin N) 𝕜) (hN : N < 2) :
    coherence A = 0 := by
  rw [coherence_def]
  split_ifs with h
  · omega
  · rfl

/-- Mutual coherence is always nonnegative. -/
lemma coherence_nonneg (A : Matrix (Fin m) (Fin N) 𝕜) : 0 ≤ coherence A := by
  rw [coherence_def]
  split_ifs with hN
  · let p₀ : Fin N × Fin N := (⟨0, by omega⟩, ⟨1, by omega⟩)
    refine le_trans (norm_nonneg ⟪Matrix.frameCol A p₀.1, Matrix.frameCol A p₀.2⟫_𝕜)
      (Finset.le_sup'
        (f := fun p : Fin N × Fin N ↦ ‖⟪Matrix.frameCol A p.1, Matrix.frameCol A p.2⟫_𝕜‖) ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p₀, Fin.ext_iff]⟩
  · exact le_rfl

/-- Every off-diagonal inner-product magnitude is bounded above by `coherence A`. -/
lemma norm_inner_frameCol_le_coherence {A : Matrix (Fin m) (Fin N) 𝕜} {i j : Fin N}
    (hij : i ≠ j) : ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ≤ coherence A := by
  have hN : 2 ≤ N := by
    have hi := i.isLt
    have hj := j.isLt
    have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    omega
  rw [coherence_def]
  split_ifs
  exact Finset.le_sup'
    (f := fun p : Fin N × Fin N ↦ ‖⟪Matrix.frameCol A p.1, Matrix.frameCol A p.2⟫_𝕜‖)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)

/-- When `2 ≤ N`, some pair of distinct columns attains `coherence A`. -/
lemma exists_ne_norm_inner_frameCol_eq_coherence {A : Matrix (Fin m) (Fin N) 𝕜} (hN : 2 ≤ N) :
    ∃ i j : Fin N, i ≠ j ∧ ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ = coherence A := by
  rw [coherence_def]
  split_ifs
  obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    (fun p : Fin N × Fin N ↦ ‖⟪Matrix.frameCol A p.1, Matrix.frameCol A p.2⟫_𝕜‖)
  exact ⟨i, j, (Finset.mem_filter.mp hij).2, heq.symm⟩

/-- By Cauchy–Schwarz, a matrix with `ℓ₂`-normalized columns satisfies `coherence A ≤ 1`. -/
theorem coherence_le_one {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A) :
    coherence A ≤ 1 := by
  by_cases hN : 2 ≤ N
  · obtain ⟨i, j, _, heq⟩ := exists_ne_norm_inner_frameCol_eq_coherence (A := A) hN
    calc coherence A
        = ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := heq.symm
      _ ≤ ‖Matrix.frameCol A i‖ * ‖Matrix.frameCol A j‖ :=
          norm_inner_le_norm (Matrix.frameCol A i) (Matrix.frameCol A j)
      _ = 1 := by rw [hA i, hA j, mul_one]
  · rw [coherence_eq_zero_of_lt A (lt_of_not_ge hN)]
    exact zero_le_one

private lemma card_erase_univ (i : Fin N) : (Finset.univ.erase i).card = N - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- The `ℓ₁`-coherence function `μ₁(s)` of `A : Matrix (Fin m) (Fin N) 𝕜`, defined for `1 ≤ N`
and `s ≤ N - 1` as the maximum over `i : Fin N` and `s`-element subsets `S ⊆ univ \ {i}` of
`∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖` (and `0` otherwise). -/
noncomputable def l1Coherence (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) : ℝ :=
  if h : 1 ≤ N ∧ s ≤ N - 1 then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦
      ((Finset.univ.erase i).powersetCard s).sup'
        (Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact h.2))
        fun S ↦ ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖
  else 0

/-- Definitional equation for `l1Coherence`. -/
lemma l1Coherence_def (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) :
    l1Coherence A s =
      if h : 1 ≤ N ∧ s ≤ N - 1 then
        (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦
          ((Finset.univ.erase i).powersetCard s).sup'
            (Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact h.2))
            fun S ↦ ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖
      else 0 := by rfl

/-- The `ℓ₁`-coherence at sparsity `0` vanishes. -/
@[simp, grind =]
lemma l1Coherence_zero (A : Matrix (Fin m) (Fin N) 𝕜) : l1Coherence A 0 = 0 := by
  rw [l1Coherence_def]
  split_ifs with h
  · have hinner : ∀ i : Fin N,
        ((Finset.univ.erase i).powersetCard 0).sup'
          (Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact h.2))
          (fun S ↦ ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) = 0 := by
      intro i
      have hp : ((Finset.univ.erase i).powersetCard 0) = {∅} := Finset.powersetCard_zero _
      simp [hp]
    simp only [hinner]
    exact Finset.sup'_const _ _
  · rfl

/-- The `ℓ₁`-coherence function is always nonnegative. -/
lemma l1Coherence_nonneg (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) : 0 ≤ l1Coherence A s := by
  rw [l1Coherence_def]
  split_ifs with h
  · let i₀ : Fin N := ⟨0, by omega⟩
    have hne : ((Finset.univ.erase i₀).powersetCard s).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact h.2)
    obtain ⟨S₀, hS₀⟩ := hne
    have hle1 : (0 : ℝ) ≤ ∑ j ∈ S₀, ‖⟪Matrix.frameCol A i₀, Matrix.frameCol A j⟫_𝕜‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hle2 := Finset.le_sup'
      (f := fun S ↦ ∑ j ∈ S, ‖⟪Matrix.frameCol A i₀, Matrix.frameCol A j⟫_𝕜‖) hS₀
    have hle3 := Finset.le_sup' (f := fun i : Fin N ↦
      ((Finset.univ.erase i).powersetCard s).sup'
        (Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact h.2))
        fun S ↦ ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) (Finset.mem_univ i₀)
    exact hle1.trans (hle2.trans hle3)
  · exact le_rfl

/-- Every `s`-element off-diagonal subset `S` around `i` has inner-product norm sum at most
`l1Coherence A s`. -/
lemma sum_norm_inner_le_l1Coherence {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} (hs : s ≤ N - 1)
    {i : Fin N} {S : Finset (Fin N)} (hiS : i ∉ S) (hScard : S.card = s) :
    ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ≤ l1Coherence A s := by
  have hN : 1 ≤ N := Fin.pos i
  rw [l1Coherence_def]
  split_ifs with h
  · have hSmem : S ∈ (Finset.univ.erase i).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, hiS⟩, hScard⟩
    have hle1 := Finset.le_sup'
      (f := fun T ↦ ∑ j ∈ T, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) hSmem
    have hle2 := Finset.le_sup' (f := fun k : Fin N ↦
      ((Finset.univ.erase k).powersetCard s).sup'
        (Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact hs))
        fun T ↦ ∑ j ∈ T, ‖⟪Matrix.frameCol A k, Matrix.frameCol A j⟫_𝕜‖) (Finset.mem_univ i)
    exact hle1.trans hle2
  · omega

/-- When `1 ≤ N` and `s ≤ N - 1`, some index `i` and `s`-element subset `S` with `i ∉ S` attain
`l1Coherence A s`. -/
lemma exists_notMem_card_sum_norm_inner_eq_l1Coherence {A : Matrix (Fin m) (Fin N) 𝕜}
    (hN : 1 ≤ N) {s : ℕ} (hs : s ≤ N - 1) :
    ∃ (i : Fin N) (S : Finset (Fin N)), i ∉ S ∧ S.card = s ∧
      ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ = l1Coherence A s := by
  rw [l1Coherence_def]
  split_ifs with h
  · obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin N)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k : Fin N ↦
        ((Finset.univ.erase k).powersetCard s).sup'
          (Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact hs))
          fun T ↦ ∑ j ∈ T, ‖⟪Matrix.frameCol A k, Matrix.frameCol A j⟫_𝕜‖)
    obtain ⟨S, hSmem, hS_eq⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ.erase i).powersetCard s)
      (Finset.powersetCard_nonempty.mpr (by rw [card_erase_univ]; exact hs))
      (fun T ↦ ∑ j ∈ T, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖)
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSmem
    exact ⟨i, S, (Finset.subset_erase.mp hSsub).2, hScard, hS_eq.symm.trans hi_eq.symm⟩
  · omega

/-- When `2 ≤ N`, `l1Coherence A 1 = coherence A`. -/
theorem l1Coherence_one_eq_coherence (A : Matrix (Fin m) (Fin N) 𝕜) (hN : 2 ≤ N) :
    l1Coherence A 1 = coherence A := by
  have h1N : 1 ≤ N := by omega
  have h1s : 1 ≤ N - 1 := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨i, S, hiS, hScard, heq⟩ :=
      exists_notMem_card_sum_norm_inner_eq_l1Coherence (A := A) h1N h1s
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hScard
    have hij : i ≠ j := fun h ↦ hiS (by simp [h])
    rw [← heq, Finset.sum_singleton]
    exact norm_inner_frameCol_le_coherence hij
  · obtain ⟨i, j, hij, heq⟩ := exists_ne_norm_inner_frameCol_eq_coherence (A := A) hN
    rw [← heq, ← Finset.sum_singleton (f := fun k ↦ ‖⟪Matrix.frameCol A i, Matrix.frameCol A k⟫_𝕜‖)
      j]
    exact sum_norm_inner_le_l1Coherence h1s (by simp [hij]) (Finset.card_singleton j)

/-- Monotonicity of `l1Coherence A` in the sparsity parameter `k ≤ s ≤ N - 1`. -/
theorem l1Coherence_mono (A : Matrix (Fin m) (Fin N) 𝕜) {k s : ℕ} (hks : k ≤ s)
    (hs : s ≤ N - 1) : l1Coherence A k ≤ l1Coherence A s := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [l1Coherence_def]
  · obtain ⟨i, T, hiT, hTcard, heq⟩ :=
      exists_notMem_card_sum_norm_inner_eq_l1Coherence (A := A) hN (hks.trans hs)
    have hsub : T ⊆ Finset.univ.erase i :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ _, hiT⟩
    have hdiff_card : s - k ≤ ((Finset.univ.erase i) \ T).card := by
      rw [Finset.card_sdiff_of_subset hsub, card_erase_univ, hTcard]
      omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff_card
    have hdisj : Disjoint T U :=
      Finset.disjoint_left.mpr fun x hxT hxU ↦ (Finset.mem_sdiff.mp (hUsub hxU)).2 hxT
    let S : Finset (Fin N) := T ∪ U
    have hiS : i ∉ S := fun hi ↦ by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hiT hi
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hUsub hi)).1).1 rfl
    have hScard : S.card = s := by
      rw [Finset.card_union_of_disjoint hdisj, hTcard, hUcard]
      omega
    have hsum_le : ∑ j ∈ T, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ≤
        ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ ↦ norm_nonneg _
    exact heq.symm.trans_le (hsum_le.trans (sum_norm_inner_le_l1Coherence hs hiS hScard))

/-- Upper bound `l1Coherence A s ≤ s * coherence A` for `s ≤ N - 1`. -/
theorem l1Coherence_le_mul_coherence (A : Matrix (Fin m) (Fin N) 𝕜) {s : ℕ}
    (hs : s ≤ N - 1) : l1Coherence A s ≤ (s : ℝ) * coherence A := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [l1Coherence_def]
    split_ifs with h
    · omega
    · exact mul_nonneg (Nat.cast_nonneg s) (coherence_nonneg A)
  · obtain ⟨i, S, hiS, hScard, heq⟩ :=
      exists_notMem_card_sum_norm_inner_eq_l1Coherence (A := A) hN hs
    rw [← heq]
    calc ∑ j ∈ S, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖
        ≤ ∑ _j ∈ S, coherence A := Finset.sum_le_sum fun j hjS ↦
          norm_inner_frameCol_le_coherence (fun hij ↦ hiS (hij ▸ hjS))
      _ = (s : ℝ) * coherence A := by
          rw [Finset.sum_const, hScard, nsmul_eq_mul]

/-- Left-multiplication by a matrix `U` satisfying `Uᴴ * U = 1` preserves column inner products. -/
theorem inner_frameCol_unitary_mul {U : Matrix (Fin m) (Fin m) 𝕜} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin m) (Fin N) 𝕜) (i j : Fin N) :
    ⟪Matrix.frameCol (U * A) i, Matrix.frameCol (U * A) j⟫_𝕜 =
      ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜 := by
  rw [Matrix.inner_frameCol_eq_conjTranspose_mul, Matrix.inner_frameCol_eq_conjTranspose_mul]
  have hgram : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    calc (U * A)ᴴ * (U * A) = Aᴴ * Uᴴ * (U * A) := by rw [Matrix.conjTranspose_mul]
      _ = Aᴴ * (Uᴴ * U) * A := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * (1 : Matrix (Fin m) (Fin m) 𝕜) * A := by rw [hU]
      _ = Aᴴ * A := by rw [Matrix.mul_one]
  rw [hgram]

/-- Left-multiplication by a matrix `U` satisfying `Uᴴ * U = 1` preserves column norms. -/
theorem norm_frameCol_unitary_mul {U : Matrix (Fin m) (Fin m) 𝕜} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin m) (Fin N) 𝕜) (j : Fin N) :
    ‖Matrix.frameCol (U * A) j‖ = ‖Matrix.frameCol A j‖ := by
  have hsq : ‖Matrix.frameCol (U * A) j‖ ^ 2 = ‖Matrix.frameCol A j‖ ^ 2 := by
    apply (RCLike.ofReal_inj (K := 𝕜)).mp
    rw [RCLike.ofReal_pow, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      ← inner_self_eq_norm_sq_to_K, inner_frameCol_unitary_mul hU]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Left-multiplication by a matrix `U` satisfying `Uᴴ * U = 1` preserves `HasL2NormalizedCols`. -/
theorem hasL2NormalizedCols_unitary_mul {U : Matrix (Fin m) (Fin m) 𝕜} (hU : Uᴴ * U = 1)
    {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A) :
    HasL2NormalizedCols (U * A) := fun j ↦ by
  rw [hasL2NormalizedCols_iff] at hA
  rw [norm_frameCol_unitary_mul hU, hA j]

/-- Left-multiplication by a matrix `U` satisfying `Uᴴ * U = 1` preserves and reflects
`HasL2NormalizedCols`. -/
lemma hasL2NormalizedCols_unitary_mul_iff {U : Matrix (Fin m) (Fin m) 𝕜} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin m) (Fin N) 𝕜) :
    HasL2NormalizedCols (U * A) ↔ HasL2NormalizedCols A :=
  ⟨fun h j ↦ by rw [← norm_frameCol_unitary_mul hU]; exact h j,
    hasL2NormalizedCols_unitary_mul hU⟩

/-- Left-multiplication by a matrix `U` satisfying `Uᴴ * U = 1` preserves mutual coherence. -/
theorem coherence_unitary_mul {U : Matrix (Fin m) (Fin m) 𝕜} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin m) (Fin N) 𝕜) : coherence (U * A) = coherence A := by
  simp only [coherence_def, inner_frameCol_unitary_mul hU]

/-- Left-multiplication by a matrix `U` satisfying `Uᴴ * U = 1` preserves `ℓ₁`-coherence. -/
theorem l1Coherence_unitary_mul {U : Matrix (Fin m) (Fin m) 𝕜} (hU : Uᴴ * U = 1)
    (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) : l1Coherence (U * A) s = l1Coherence A s := by
  simp only [l1Coherence_def, inner_frameCol_unitary_mul hU]

end CoherenceAndUnitary

section EquiangularAndTightFrames

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

/-- A system of vectors `a : Fin N → EuclideanSpace 𝕜 (Fin m)` is equiangular if every vector
has Euclidean norm `1` and all pairs of distinct vectors have the same inner-product magnitude. -/
def IsEquiangularSystem (a : Fin N → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  (∀ j : Fin N, ‖a j‖ = 1) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : Fin N, i ≠ j → ‖⟪a i, a j⟫_𝕜‖ = c

/-- Definitional equation for `IsEquiangularSystem`. -/
lemma isEquiangularSystem_def (a : Fin N → EuclideanSpace 𝕜 (Fin m)) :
    IsEquiangularSystem a =
      ((∀ j : Fin N, ‖a j‖ = 1) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : Fin N, i ≠ j → ‖⟪a i, a j⟫_𝕜‖ = c) := by rfl

/-- Characterization of `IsEquiangularSystem`. -/
@[simp, grind =]
lemma isEquiangularSystem_iff {a : Fin N → EuclideanSpace 𝕜 (Fin m)} :
    IsEquiangularSystem a ↔
      (∀ j : Fin N, ‖a j‖ = 1) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : Fin N, i ≠ j → ‖⟪a i, a j⟫_𝕜‖ = c := Iff.rfl

/-- Bridge between `IsEquiangularSystem (Matrix.frameCol A)` and `Matrix.IsEquiangular A 1 c`. -/
theorem isEquiangularSystem_frameCol_iff (A : Matrix (Fin m) (Fin N) 𝕜) :
    IsEquiangularSystem (Matrix.frameCol A) ↔ ∃ c : ℝ, Matrix.IsEquiangular A 1 c := by
  rw [isEquiangularSystem_iff]
  simp only [Matrix.isEquiangular_iff, zero_lt_one, true_and]
  have hnorm_sq : (∀ j : Fin N, ‖Matrix.frameCol A j‖ = 1) ↔
      (∀ j : Fin N, ‖Matrix.frameCol A j‖ ^ 2 = 1) :=
    forall_congr' fun j ↦ ⟨fun h ↦ by rw [h, one_pow],
      fun h ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)⟩
  rw [hnorm_sq]
  tauto

/-- A system of vectors `a : Fin N → EuclideanSpace 𝕜 (Fin m)` is a tight frame if there exists
`lam > 0` such that `‖x‖ ^ 2 = lam * ∑ j, ‖⟪x, a j⟫_𝕜‖ ^ 2` for all `x`. -/
def IsTightFrameSystem (a : Fin N → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧
    ∀ x : EuclideanSpace 𝕜 (Fin m), ‖x‖ ^ 2 = lam * ∑ j : Fin N, ‖⟪x, a j⟫_𝕜‖ ^ 2

/-- Definitional equation for `IsTightFrameSystem`. -/
lemma isTightFrameSystem_def (a : Fin N → EuclideanSpace 𝕜 (Fin m)) :
    IsTightFrameSystem a =
      (∃ lam : ℝ, 0 < lam ∧
        ∀ x : EuclideanSpace 𝕜 (Fin m),
          ‖x‖ ^ 2 = lam * ∑ j : Fin N, ‖⟪x, a j⟫_𝕜‖ ^ 2) := by rfl

/-- Characterization of `IsTightFrameSystem`. -/
@[simp, grind =]
lemma isTightFrameSystem_iff {a : Fin N → EuclideanSpace 𝕜 (Fin m)} :
    IsTightFrameSystem a ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∀ x : EuclideanSpace 𝕜 (Fin m), ‖x‖ ^ 2 = lam * ∑ j : Fin N, ‖⟪x, a j⟫_𝕜‖ ^ 2 := Iff.rfl

private lemma tightFrame_tfae_fixed (a : Fin N → EuclideanSpace 𝕜 (Fin m)) {lam : ℝ}
    (hlam : 0 < lam) :
    List.TFAE [
      ∀ x : EuclideanSpace 𝕜 (Fin m), ‖x‖ ^ 2 = lam * ∑ j : Fin N, ‖⟪x, a j⟫_𝕜‖ ^ 2,
      ∀ x : EuclideanSpace 𝕜 (Fin m), x = lam • ∑ j : Fin N, ⟪a j, x⟫_𝕜 • a j,
      Matrix.of (fun i j ↦ a j i) * (Matrix.of (fun i j ↦ a j i))ᴴ =
        ((lam⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)
    ] := by
  let M : Matrix (Fin m) (Fin N) 𝕜 := Matrix.of fun i j ↦ a j i
  have hcol : Matrix.frameCol M = a := funext fun j ↦ PiLp.ext fun i ↦ by
    rw [Matrix.frameCol_apply]
    rfl
  tfae_have 3 → 2 := fun hM x ↦ by
    refine PiLp.ext fun i ↦ ?_
    have hmul := congrFun (congrArg (fun B : Matrix (Fin m) (Fin m) 𝕜 ↦ B *ᵥ x.ofLp) hM) i
    have hleft : ((M * Mᴴ) *ᵥ x.ofLp) i = (∑ j : Fin N, ⟪a j, x⟫_𝕜 • a j).ofLp i := by
      rw [Matrix.mulVec, dotProduct]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    change ((M * Mᴴ) *ᵥ x.ofLp) i =
        ((((lam⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) *ᵥ x.ofLp) i at hmul
    rw [hleft, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hmul
    have hlam_mul : ((lam : ℝ) : 𝕜) * ((lam⁻¹ : ℝ) : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hlam.ne', RCLike.ofReal_one]
    calc x.ofLp i
        = 1 * x.ofLp i := (one_mul _).symm
      _ = (((lam : ℝ) : 𝕜) * ((lam⁻¹ : ℝ) : 𝕜)) * x.ofLp i := by rw [hlam_mul]
      _ = ((lam : ℝ) : 𝕜) * (((lam⁻¹ : ℝ) : 𝕜) * x.ofLp i) := mul_assoc _ _ _
      _ = ((lam : ℝ) : 𝕜) * (∑ j : Fin N, ⟪a j, x⟫_𝕜 • a j).ofLp i := by rw [hmul]
      _ = (lam • ∑ j : Fin N, ⟪a j, x⟫_𝕜 • a j).ofLp i := by
          rw [WithLp.ofLp_smul, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
  tfae_have 2 → 1 := fun hrecon x ↦ by
    apply (RCLike.ofReal_inj (K := 𝕜)).mp
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
    conv_lhs => rhs; rw [hrecon x]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right, inner_sum]
    have hterm : ∀ j : Fin N,
        ⟪x, ⟪a j, x⟫_𝕜 • a j⟫_𝕜 = ((‖⟪x, a j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := fun j ↦ by
      rw [inner_smul_right, ← inner_conj_symm (a j) x, RCLike.conj_mul, RCLike.ofReal_pow]
    simp_rw [hterm, ← RCLike.ofReal_sum, ← RCLike.ofReal_mul]
  tfae_have 1 → 3 := fun hnorm ↦ by
    have htight : InnerProductSpace.IsTightFrame 𝕜 (Matrix.frameCol M) lam⁻¹ := by
      rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
      refine ⟨inv_pos.mpr hlam, le_rfl, fun x ↦ ?_⟩
      rw [hcol]
      refine ⟨Summable.of_finite, ?_, ?_⟩
      · rw [tsum_fintype]
        have hx := hnorm x
        have hsymm : (∑ j : Fin N, ‖⟪a j, x⟫_𝕜‖ ^ 2) = ∑ j : Fin N, ‖⟪x, a j⟫_𝕜‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]
        rw [hsymm, hx, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
      · rw [tsum_fintype]
        have hx := hnorm x
        have hsymm : (∑ j : Fin N, ‖⟪a j, x⟫_𝕜‖ ^ 2) = ∑ j : Fin N, ‖⟪x, a j⟫_𝕜‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]
        rw [hsymm, hx, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    exact ((Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix).mp htight).2
  tfae_finish

/-- Three-way `TFAE` characterization of tight frame systems in `EuclideanSpace 𝕜 (Fin m)`. -/
theorem isTightFrameSystem_tfae (a : Fin N → EuclideanSpace 𝕜 (Fin m)) :
    List.TFAE [
      ∃ lam : ℝ, 0 < lam ∧
        ∀ x : EuclideanSpace 𝕜 (Fin m), ‖x‖ ^ 2 = lam * ∑ j : Fin N, ‖⟪x, a j⟫_𝕜‖ ^ 2,
      ∃ lam : ℝ, 0 < lam ∧
        ∀ x : EuclideanSpace 𝕜 (Fin m), x = lam • ∑ j : Fin N, ⟪a j, x⟫_𝕜 • a j,
      ∃ lam : ℝ, 0 < lam ∧
        Matrix.of (fun i j ↦ a j i) * (Matrix.of (fun i j ↦ a j i))ᴴ =
          ((lam⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)
    ] := by
  tfae_have 1 → 2 := fun ⟨lam, hlam, h⟩ ↦ ⟨lam, hlam, ((tightFrame_tfae_fixed a hlam).out 1 2).mp h⟩
  tfae_have 2 → 3 := fun ⟨lam, hlam, h⟩ ↦ ⟨lam, hlam, ((tightFrame_tfae_fixed a hlam).out 2 3).mp h⟩
  tfae_have 3 → 1 := fun ⟨lam, hlam, h⟩ ↦ ⟨lam, hlam, ((tightFrame_tfae_fixed a hlam).out 3 1).mp h⟩
  tfae_finish

/-- Bridge between `IsTightFrameSystem (Matrix.frameCol A)` and `Matrix.IsTightFrameMatrix`. -/
theorem isTightFrameSystem_frameCol_iff (A : Matrix (Fin m) (Fin N) 𝕜) :
    IsTightFrameSystem (Matrix.frameCol A) ↔
      ∃ lam : ℝ, 0 < lam ∧ Matrix.IsTightFrameMatrix A lam⁻¹ := by
  rw [isTightFrameSystem_iff]
  have h13 := (isTightFrameSystem_tfae (Matrix.frameCol A)).out 1 3
  have hmat : Matrix.of (fun i j ↦ Matrix.frameCol A j i) = A :=
    Matrix.ext fun i j ↦ by rw [Matrix.of_apply, Matrix.frameCol_apply]
  rw [h13]
  simp only [hmat, Matrix.isTightFrameMatrix_iff]
  refine exists_congr fun lam ↦ ⟨fun ⟨hlam, hM⟩ ↦ ⟨hlam, inv_pos.mpr hlam, hM⟩,
    fun ⟨hlam, _, hM⟩ ↦ ⟨hlam, hM⟩⟩

/-- Bridge between `IsTightFrameSystem` and `InnerProductSpace.IsTightFrame`. -/
theorem isTightFrameSystem_iff_isTightFrame (a : Fin N → EuclideanSpace 𝕜 (Fin m)) :
    IsTightFrameSystem a ↔ ∃ lam : ℝ, 0 < lam ∧ InnerProductSpace.IsTightFrame 𝕜 a lam⁻¹ := by
  let M : Matrix (Fin m) (Fin N) 𝕜 := Matrix.of fun i j ↦ a j i
  have hcol : Matrix.frameCol M = a := funext fun j ↦ PiLp.ext fun i ↦ by
    rw [Matrix.frameCol_apply]
    rfl
  rw [← hcol, isTightFrameSystem_frameCol_iff]
  exact exists_congr fun lam ↦ and_congr_right fun _ ↦
    (Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix).symm

/-- Bridge between `IsTightFrameSystem (Matrix.frameCol A)` and
`InnerProductSpace.IsTightFrame 𝕜 (Matrix.frameCol A) lam⁻¹`. -/
theorem isTightFrameSystem_frameCol_iff_isTightFrame (A : Matrix (Fin m) (Fin N) 𝕜) :
    IsTightFrameSystem (Matrix.frameCol A) ↔
      ∃ lam : ℝ, 0 < lam ∧ InnerProductSpace.IsTightFrame 𝕜 (Matrix.frameCol A) lam⁻¹ :=
  isTightFrameSystem_iff_isTightFrame (Matrix.frameCol A)

/-- For `1 ≤ m` and `2 ≤ N`, the columns of `A : Matrix (Fin m) (Fin N) 𝕜` form both an
equiangular system and a tight frame system if and only if `A` is an
`((N : ℝ) / m, 1, coherence A)`-equiangular tight frame (`Matrix.IsETF`). -/
theorem isEquiangularSystem_and_isTightFrameSystem_iff_isETF {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (A : Matrix (Fin m) (Fin N) 𝕜) :
    IsEquiangularSystem (Matrix.frameCol A) ∧ IsTightFrameSystem (Matrix.frameCol A) ↔
      Matrix.IsETF A ((N : ℝ) / m) 1 (coherence A) := by
  constructor
  · rintro ⟨heq, htf⟩
    obtain ⟨c, hc_eq⟩ := (isEquiangularSystem_frameCol_iff A).mp heq
    obtain ⟨i₀, j₀, hij₀, hcoh₀⟩ := exists_ne_norm_inner_frameCol_eq_coherence (A := A) hN
    have hc_coh : c = coherence A := (hc_eq.norm_inner_frameCol_of_ne hij₀).symm.trans hcoh₀
    subst hc_coh
    obtain ⟨lam, _, htf_mat⟩ := (isTightFrameSystem_frameCol_iff A).mp htf
    have hETF : Matrix.IsETF A lam⁻¹ 1 (coherence A) := ⟨htf_mat, hc_eq⟩
    have hbound := hETF.card_mul_bound_eq_card_mul_sq_norm
    simp only [Fintype.card_fin, mul_one] at hbound
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hlam_eq : lam⁻¹ = (N : ℝ) / m := eq_div_of_mul_eq hm_ne (by linarith)
    rwa [← hlam_eq]
  · intro hETF
    refine ⟨(isEquiangularSystem_frameCol_iff A).mpr ⟨coherence A, hETF.isEquiangular⟩,
      (isTightFrameSystem_frameCol_iff A).mpr
        ⟨(m : ℝ) / N, div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr (by omega)), ?_⟩⟩
    simpa [inv_div] using hETF.isTightFrameMatrix

end EquiangularAndTightFrames

section WelchBound

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma trace_conjTranspose_mul_self_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) 𝕜) :
    (Mᴴ * M).trace = ∑ i : Fin m, ∑ j : Fin n, ((‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]

private lemma frobSq_sub_tight_eq {m N : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin N) 𝕜}
    (hA : HasL2NormalizedCols A) :
    (∑ i : Fin m, ∑ j : Fin m,
        ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2) =
      (N : ℝ) - (N : ℝ) ^ 2 / m +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 := by
  let α : ℝ := (N : ℝ) / m
  let C : Matrix (Fin m) (Fin m) 𝕜 :=
    A * Aᴴ - (α : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)
  have hCherm : Cᴴ = C := by
    simp only [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      RCLike.star_def, RCLike.conj_ofReal]
  have htr_frob : (C * C).trace =
      ((∑ i : Fin m, ∑ j : Fin m, ‖C i j‖ ^ 2 : ℝ) : 𝕜) := by
    nth_rw 1 [← hCherm]
    rw [trace_conjTranspose_mul_self_eq]
    simp only [RCLike.ofReal_sum]
  have htr_AA : (A * Aᴴ).trace = (N : 𝕜) := by
    rw [Matrix.trace_mul_comm A Aᴴ]
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [← Matrix.inner_frameCol_eq_conjTranspose_mul]
    have hdiag : ∀ j : Fin N, ⟪Matrix.frameCol A j, Matrix.frameCol A j⟫_𝕜 = (1 : 𝕜) := by
      intro j
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hA.norm_sq_frameCol j, RCLike.ofReal_one]
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htr_gram : ((A * Aᴴ) * (A * Aᴴ)).trace =
      (( (N : ℝ) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    have hassoc : ((A * Aᴴ) * (A * Aᴴ)).trace = ((Aᴴ * A) * (Aᴴ * A)).trace := by
      rw [Matrix.mul_assoc A Aᴴ (A * Aᴴ), Matrix.trace_mul_comm A (Aᴴ * (A * Aᴴ))]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hsum : ((Aᴴ * A) * (Aᴴ * A)).trace = ∑ i : Fin N, ∑ j : Fin N,
        ((‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      let G : Matrix (Fin N) (Fin N) 𝕜 := Aᴴ * A
      have hG : (G * G).trace = ∑ i : Fin N, ∑ j : Fin N, G i j * G j i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      change (G * G).trace = _
      rw [hG]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [G]
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul,
        ← Matrix.inner_frameCol_eq_conjTranspose_mul,
        ← inner_conj_symm (Matrix.frameCol A j) (Matrix.frameCol A i), RCLike.mul_conj,
        ← RCLike.ofReal_pow]
    rw [hsum]
    have hrow : ∀ i : Fin N,
        (∑ j : Fin N, ((‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) =
          1 + ∑ j ∈ Finset.univ.erase i,
            ((‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hA.norm_sq_frameCol i,
        RCLike.ofReal_one, norm_one, one_pow, RCLike.ofReal_one]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_sum]
  have hCC : C * C = (A * Aᴴ) * (A * Aᴴ) - (α : 𝕜) • (A * Aᴴ) -
      ((α : 𝕜) • (A * Aᴴ) - ((α : 𝕜) * (α : 𝕜)) • (1 : Matrix (Fin m) (Fin m) 𝕜)) := by
    simp only [C, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
  have htr_exp : (C * C).trace =
      (( (N : ℝ) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 -
        2 * α * N + α ^ 2 * m : ℝ) : 𝕜) := by
    rw [hCC, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, htr_gram,
      htr_AA]
    push_cast
    ring
  have hre : (∑ i : Fin m, ∑ j : Fin m, ‖C i j‖ ^ 2) =
      (N : ℝ) + (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) - 2 * α * N + α ^ 2 * m :=
    (RCLike.ofReal_inj (K := 𝕜)).mp (htr_frob.symm.trans htr_exp)
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have halg : (N : ℝ) - 2 * α * N + α ^ 2 * m = (N : ℝ) - (N : ℝ) ^ 2 / m := by
    dsimp [α]
    field_simp
    ring
  change (∑ i : Fin m, ∑ j : Fin m, ‖C i j‖ ^ 2) = _
  linarith

private lemma sum_sq_offDiag_le_coherence_sq {m N : ℕ} (hN : 2 ≤ N)
    (A : Matrix (Fin m) (Fin N) 𝕜) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) ≤
      (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2 := by
  calc (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, coherence A ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          exact sq_le_sq'
            (by linarith [norm_nonneg ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜,
              coherence_nonneg A])
            (norm_inner_frameCol_le_coherence hij)
    _ = (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2 := by
          have hcard : ∀ i : Fin N, ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
            intro i
            rw [card_erase_univ, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          simp only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]
          ring

/-- **Welch bound**: for `1 ≤ m` and `2 ≤ N`, any matrix `A : Matrix (Fin m) (Fin N) 𝕜` with
`ℓ₂`-normalized columns satisfies `√((N - m) / (m * (N - 1))) ≤ coherence A`. -/
theorem welch_bound {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A) :
    Real.sqrt (((N : ℝ) - m) / (m * (N - 1))) ≤ coherence A := by
  have hfrob := frobSq_sub_tight_eq hm hA
  have hoff := sum_sq_offDiag_le_coherence_sq hN A
  have hfrob_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hquad : 0 ≤ (N : ℝ) - (N : ℝ) ^ 2 / m + (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2 := by
    linarith
  have hsq_le : ((N : ℝ) - m) / (m * (N - 1)) ≤ coherence A ^ 2 := by
    rw [div_le_iff₀ (mul_pos hm_pos hN1_pos)]
    have hmul : (N : ℝ) * ((N : ℝ) - m) ≤
        (N : ℝ) * (coherence A ^ 2 * (m * ((N : ℝ) - 1))) := by
      have h1 : 0 ≤ (m : ℝ) * ((N : ℝ) - (N : ℝ) ^ 2 / m +
          (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2) := mul_nonneg hm_pos.le hquad
      have h2 : (m : ℝ) * ((N : ℝ) - (N : ℝ) ^ 2 / m +
          (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2) =
          (N : ℝ) * (coherence A ^ 2 * (m * ((N : ℝ) - 1))) - (N : ℝ) * ((N : ℝ) - m) := by
        field_simp
        ring
      linarith
    exact le_of_mul_le_mul_left hmul hN_pos
  calc Real.sqrt (((N : ℝ) - m) / (m * (N - 1)))
      ≤ Real.sqrt (coherence A ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = coherence A := Real.sqrt_sq (coherence_nonneg A)

private lemma isTightFrameMatrix_of_frobSq_zero {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {A : Matrix (Fin m) (Fin N) 𝕜}
    (hzero : (∑ i : Fin m, ∑ j : Fin m,
      ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2) = 0) :
    Matrix.IsTightFrameMatrix A ((N : ℝ) / m) := by
  let C : Matrix (Fin m) (Fin m) 𝕜 :=
    A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)
  change (∑ i : Fin m, ∑ j : Fin m, ‖C i j‖ ^ 2) = 0 at hzero
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at hzero
  have hC0 : C = 0 := by
    ext i j
    have hrow := hzero i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hrow
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hrow j (Finset.mem_univ j)))
  refine ⟨div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hm), sub_eq_zero.mp hC0⟩

/-- **Welch bound equality characterization**: for `1 ≤ m`, `2 ≤ N`, and `m ≤ N`, a column
`ℓ₂`-normalized matrix `A` attains the Welch bound if and only if `A` is an
`((N : ℝ) / m, 1, coherence A)`-equiangular tight frame. -/
theorem welch_bound_eq_iff {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) (hmN : m ≤ N)
    {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A) :
    coherence A = Real.sqrt (((N : ℝ) - m) / (m * (N - 1))) ↔
      Matrix.IsETF A ((N : ℝ) / m) 1 (coherence A) := by
  have hInonempty : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hJcard : 1 < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  constructor
  · intro heq
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hrad_nonneg : 0 ≤ ((N : ℝ) - m) / (m * (N - 1)) := by
      have hmN_real : (m : ℝ) ≤ N := by exact_mod_cast hmN
      exact div_nonneg (by linarith) (mul_pos hm_pos hN1_pos).le
    have hsq : coherence A ^ 2 = ((N : ℝ) - m) / (m * (N - 1)) := by
      rw [heq, Real.sq_sqrt hrad_nonneg]
    have hfrob := frobSq_sub_tight_eq hm hA
    have hoff := sum_sq_offDiag_le_coherence_sq hN A
    have hfrob_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hquad0 : (N : ℝ) - (N : ℝ) ^ 2 / m + (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2 = 0 := by
      rw [hsq]
      field_simp
      ring
    have hfrob0 : (∑ i : Fin m, ∑ j : Fin m,
        ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2) = 0 := by
      linarith
    have hoff_eq : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) =
        (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2 := by
      linarith
    have htight := isTightFrameMatrix_of_frobSq_zero hm (by omega) hfrob0
    refine ⟨htight, zero_lt_one, coherence_nonneg A, fun j ↦ hA.norm_sq_frameCol j,
      fun i j hij ↦ ?_⟩
    have hdiff0 : (∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
        (coherence A ^ 2 - ‖⟪Matrix.frameCol A u, Matrix.frameCol A v⟫_𝕜‖ ^ 2)) = 0 := by
      have hconst : (∑ u : Fin N, ∑ _v ∈ Finset.univ.erase u, coherence A ^ 2) =
          (N : ℝ) * ((N : ℝ) - 1) * coherence A ^ 2 := by
        have hcard : ∀ u : Fin N, ((Finset.univ.erase u).card : ℝ) = (N : ℝ) - 1 := by
          intro u
          rw [card_erase_univ, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]
        ring
      simp_rw [Finset.sum_sub_distrib, hconst, hoff_eq, sub_self]
    have hterm_nonneg : ∀ u : Fin N, ∀ v ∈ Finset.univ.erase u,
        0 ≤ coherence A ^ 2 - ‖⟪Matrix.frameCol A u, Matrix.frameCol A v⟫_𝕜‖ ^ 2 := by
      intro u v huv
      have huv_ne : u ≠ v := (Finset.mem_erase.mp huv).1.symm
      have hle := norm_inner_frameCol_le_coherence (A := A) huv_ne
      have hsq_le : ‖⟪Matrix.frameCol A u, Matrix.frameCol A v⟫_𝕜‖ ^ 2 ≤ coherence A ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ⟪Matrix.frameCol A u, Matrix.frameCol A v⟫_𝕜,
          coherence_nonneg A]) hle
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg (hterm_nonneg u)] at hdiff0
    have hrow := hdiff0 i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (hterm_nonneg i)] at hrow
    have hent := hrow j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hsq_eq : ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 = coherence A ^ 2 := by
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (coherence_nonneg A)).mp hsq_eq
  · intro hETF
    have hsq := hETF.coherence_sq_eq hJcard
    simp only [Fintype.card_fin, one_pow, one_mul] at hsq
    rw [← Real.sqrt_sq (coherence_nonneg A), hsq]

private lemma card_filter_lt (n s : ℕ) (hsn : s ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ k.1 < s).card = s := by
  trans (Finset.univ : Finset (Fin s)).card
  · refine Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun x _ ↦ ⟨⟨x.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩,
        Fin.ext rfl⟩)
  · exact Fintype.card_fin s

private lemma sorted_vec_l1_l2_ineq {n s : ℕ} (hs1 : 1 ≤ s) (hsn : (s : ℝ) < Real.sqrt n)
    {c : Fin n → ℝ} (hc_nonneg : ∀ k : Fin n, 0 ≤ c k) (hc_anti : Antitone c) :
    let M : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < s), c k
    (∑ k : Fin n, c k ^ 2) ≤ ((n : ℝ) / (s : ℝ) ^ 2) * M ^ 2 ∧
      ((∑ k : Fin n, c k ^ 2) = ((n : ℝ) / (s : ℝ) ^ 2) * M ^ 2 →
        ∀ k : Fin n, c k = M / s) := by
  intro M
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le hs_pos hsn.le
  have hn_pos : (0 : ℝ) < n := Real.sqrt_pos.mp hsqrt_pos
  have hs2_lt : (s : ℝ) ^ 2 < n := by
    calc (s : ℝ) ^ 2 < (Real.sqrt n) ^ 2 := sq_lt_sq' (by linarith) hsn
      _ = n := Real.sq_sqrt hn_pos.le
  have hs_lt_n : s < n := by
    have h1 : (s : ℝ) ≤ (s : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hs1) two_ne_zero
    exact Nat.cast_lt.mp (h1.trans_lt hs2_lt)
  let S_head : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 < s
  let S_tail : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ s ≤ k.1
  have htail_compl : S_tail = S_headᶜ := by
    ext k
    simp [S_tail, S_head]
  have hhead_card : S_head.card = s := card_filter_lt n s hs_lt_n.le
  have htail_card : S_tail.card = n - s := by
    rw [htail_compl, Finset.card_compl, Fintype.card_fin, hhead_card]
  let k₀ : Fin n := ⟨s - 1, by omega⟩
  let a : ℝ := c k₀
  have ha_nonneg : 0 ≤ a := hc_nonneg k₀
  have hhead_ge : ∀ k ∈ S_head, a ≤ c k := by
    intro k hk
    have hklt : k.1 < s := (Finset.mem_filter.mp hk).2
    exact hc_anti (show k ≤ k₀ from Fin.mk_le_mk.mpr (by omega))
  have htail_le : ∀ k ∈ S_tail, c k ≤ a := by
    intro k hk
    have hkle : s ≤ k.1 := (Finset.mem_filter.mp hk).2
    exact hc_anti (show k₀ ≤ k from Fin.mk_le_mk.mpr (by omega))
  have hM_ge : (s : ℝ) * a ≤ M := by
    calc (s : ℝ) * a = ∑ _k ∈ S_head, a := by
          rw [Finset.sum_const, hhead_card, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S_head, c k := Finset.sum_le_sum hhead_ge
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ hc_nonneg k
  have hhead_sq : (∑ k ∈ S_head, c k ^ 2) ≤
      M ^ 2 - 2 * ((s : ℝ) - 1) * a * M + (s : ℝ) * ((s : ℝ) - 1) * a ^ 2 := by
    have hcs : (∑ k ∈ S_head, (c k - a) ^ 2) ≤ (∑ k ∈ S_head, (c k - a)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun k hk ↦ sub_nonneg.mpr (hhead_ge k hk)
    have hlhs : (∑ k ∈ S_head, (c k - a) ^ 2) =
        (∑ k ∈ S_head, c k ^ 2) - 2 * a * M + (s : ℝ) * a ^ 2 := by
      have hexp : ∀ k : Fin n, (c k - a) ^ 2 = c k ^ 2 - 2 * a * c k + a ^ 2 := fun k ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, hhead_card, nsmul_eq_mul]
      change (∑ k ∈ S_head, c k ^ 2) - 2 * a * M + (s : ℝ) * a ^ 2 = _
      ring
    have hrhs : (∑ k ∈ S_head, (c k - a)) = M - (s : ℝ) * a := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hhead_card, nsmul_eq_mul]
    rw [hlhs, hrhs] at hcs
    linarith
  have htail_sq : (∑ k ∈ S_tail, c k ^ 2) ≤ ((n : ℝ) - s) * a ^ 2 := by
    calc (∑ k ∈ S_tail, c k ^ 2)
        ≤ ∑ _k ∈ S_tail, a ^ 2 := Finset.sum_le_sum fun k hk ↦
            sq_le_sq' (by linarith [hc_nonneg k, ha_nonneg]) (htail_le k hk)
      _ = ((n : ℝ) - s) * a ^ 2 := by
            rw [Finset.sum_const, htail_card, nsmul_eq_mul, Nat.cast_sub hs_lt_n.le]
  have htotal_sq : (∑ k : Fin n, c k ^ 2) ≤
      M ^ 2 - 2 * ((s : ℝ) - 1) * a * M + ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a ^ 2 := by
    have hsplit : (∑ k : Fin n, c k ^ 2) = (∑ k ∈ S_head, c k ^ 2) + (∑ k ∈ S_tail, c k ^ 2) := by
      rw [htail_compl, Finset.sum_add_sum_compl]
    linarith
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hfactor : ((n : ℝ) / (s : ℝ) ^ 2) * M ^ 2 -
      (M ^ 2 - 2 * ((s : ℝ) - 1) * a * M + ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a ^ 2) =
      ((M - (s : ℝ) * a) / (s : ℝ) ^ 2) *
        (((n : ℝ) - (s : ℝ) ^ 2) * M + (s : ℝ) * ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a) := by
    field_simp
    ring
  have hcoeff1 : 0 < (n : ℝ) - (s : ℝ) ^ 2 := by linarith
  have hcoeff2 : 0 < (n : ℝ) + (s : ℝ) ^ 2 - 2 * s := by
    have hs1_real : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    nlinarith
  have hprod_nonneg : 0 ≤ ((M - (s : ℝ) * a) / (s : ℝ) ^ 2) *
      (((n : ℝ) - (s : ℝ) ^ 2) * M + (s : ℝ) * ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a) := by
    have h1 : 0 ≤ (M - (s : ℝ) * a) / (s : ℝ) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ ((n : ℝ) - (s : ℝ) ^ 2) * M +
        (s : ℝ) * ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a := by
      nlinarith [mul_nonneg hcoeff1.le hM_nonneg,
        mul_nonneg (mul_nonneg hs_pos.le hcoeff2.le) ha_nonneg]
    exact mul_nonneg h1 h2
  have hineq : (∑ k : Fin n, c k ^ 2) ≤ ((n : ℝ) / (s : ℝ) ^ 2) * M ^ 2 := by linarith
  refine ⟨hineq, fun heq k ↦ ?_⟩
  have hprod0 : ((M - (s : ℝ) * a) / (s : ℝ) ^ 2) *
      (((n : ℝ) - (s : ℝ) ^ 2) * M + (s : ℝ) * ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a) = 0 := by
    linarith
  have hMa : M = (s : ℝ) * a := by
    rcases mul_eq_zero.mp hprod0 with hfac1 | hfac2
    · have hnum : M - (s : ℝ) * a = 0 :=
        (div_eq_zero_iff.mp hfac1).resolve_right (pow_ne_zero 2 hs_ne)
      linarith
    · have h1_nonneg : 0 ≤ ((n : ℝ) - (s : ℝ) ^ 2) * M := mul_nonneg hcoeff1.le hM_nonneg
      have h2_nonneg : 0 ≤ (s : ℝ) * ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a :=
        mul_nonneg (mul_nonneg hs_pos.le hcoeff2.le) ha_nonneg
      have hM0 : M = 0 := (mul_eq_zero.mp
        (by linarith : ((n : ℝ) - (s : ℝ) ^ 2) * M = 0)).resolve_left hcoeff1.ne'
      have ha0 : a = 0 := (mul_eq_zero.mp
        (by linarith : (s : ℝ) * ((n : ℝ) + (s : ℝ) ^ 2 - 2 * s) * a = 0)).resolve_left
        (mul_pos hs_pos hcoeff2).ne'
      rw [hM0, ha0, mul_zero]
  have ha_eq : a = M / s := by
    rw [hMa, mul_div_cancel_left₀ _ hs_ne]
  rw [← ha_eq]
  have hhead_eq : ∀ j ∈ S_head, c j = a := by
    intro j hj
    have hsum0 : (∑ u ∈ S_head, (c u - a)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hhead_card, nsmul_eq_mul]
      change M - (s : ℝ) * a = 0
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ sub_nonneg.mpr (hhead_ge u hu)] at hsum0
    linarith [hsum0 j hj]
  by_cases hk_head : k ∈ S_head
  · exact hhead_eq k hk_head
  · have hk_tail : k ∈ S_tail := htail_compl ▸ Finset.mem_compl.mpr hk_head
    have hhead_sq_eq : (∑ u ∈ S_head, c u ^ 2) = (s : ℝ) * a ^ 2 := by
      calc (∑ u ∈ S_head, c u ^ 2)
          = ∑ _u ∈ S_head, a ^ 2 := Finset.sum_congr rfl fun u hu ↦ by rw [hhead_eq u hu]
        _ = (s : ℝ) * a ^ 2 := by rw [Finset.sum_const, hhead_card, nsmul_eq_mul]
    have hsplit : (∑ u : Fin n, c u ^ 2) = (∑ u ∈ S_head, c u ^ 2) + (∑ u ∈ S_tail, c u ^ 2) := by
      rw [htail_compl, Finset.sum_add_sum_compl]
    have htot_a : ((n : ℝ) / (s : ℝ) ^ 2) * M ^ 2 = (n : ℝ) * a ^ 2 := by
      rw [hMa]
      field_simp
    have htail_sq_eq : (∑ u ∈ S_tail, c u ^ 2) = ((n : ℝ) - s) * a ^ 2 := by linarith
    have htail_diff0 : (∑ u ∈ S_tail, (a ^ 2 - c u ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, htail_card, nsmul_eq_mul,
        Nat.cast_sub hs_lt_n.le]
      linarith
    have htail_nonneg : ∀ u ∈ S_tail, 0 ≤ a ^ 2 - c u ^ 2 := fun u hu ↦ by
      have hsq_le : c u ^ 2 ≤ a ^ 2 :=
        sq_le_sq' (by linarith [hc_nonneg u, ha_nonneg]) (htail_le u hu)
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg htail_nonneg] at htail_diff0
    have hck_sq : c k ^ 2 = a ^ 2 := by linarith [htail_diff0 k hk_tail]
    exact (sq_eq_sq₀ (hc_nonneg k) ha_nonneg).mp hck_sq

private lemma nat_bounds_of_lt_sqrt_sub_one {N s : ℕ} (hs1 : 1 ≤ s)
    (hsN : (s : ℝ) < Real.sqrt ((N : ℝ) - 1)) : 2 ≤ N ∧ s ≤ N - 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) - 1) := lt_of_lt_of_le hs_pos hsN.le
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := Real.sqrt_pos.mp hsqrt_pos
  have hs2_lt : (s : ℝ) ^ 2 < (N : ℝ) - 1 := by
    calc (s : ℝ) ^ 2 < (Real.sqrt ((N : ℝ) - 1)) ^ 2 := sq_lt_sq' (by linarith) hsN
      _ = (N : ℝ) - 1 := Real.sq_sqrt hN1_pos.le
  have h1 : (s : ℝ) ≤ (s : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hs1) two_ne_zero
  have hs_real : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have h2 : (2 : ℝ) < N := by nlinarith
  have hN2 : 2 ≤ N := Nat.le_of_lt (Nat.cast_lt.mp h2)
  have h3 : (s : ℝ) ≤ (N : ℝ) - 1 := h1.trans hs2_lt.le
  rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)] at h3
  exact ⟨hN2, Nat.cast_le.mp h3⟩

private lemma row_sum_sq_offDiag_le_l1Coherence_sq {m N s : ℕ} (hs1 : 1 ≤ s)
    (hsN : (s : ℝ) < Real.sqrt ((N : ℝ) - 1)) (A : Matrix (Fin m) (Fin N) 𝕜) (i : Fin N) :
    (∑ j ∈ Finset.univ.erase i, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) ≤
      (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 ∧
      ((∑ j ∈ Finset.univ.erase i, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) =
        (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 →
        ∀ j : Fin N, i ≠ j →
          ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ = l1Coherence A s / s) := by
  obtain ⟨hN_ge2, hs_le_N1⟩ := nat_bounds_of_lt_sqrt_sub_one hs1 hsN
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
    linarith
  have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsn : (s : ℝ) < Real.sqrt ((N - 1 : ℕ) : ℝ) := by
    rw [hN1_cast]
    exact hsN
  let e : (Finset.univ.erase i) ≃ Fin (N - 1) :=
    (Finset.univ.erase i).equivFinOfCardEq (card_erase_univ i)
  let f : Fin (N - 1) → ℝ := fun k ↦ ‖⟪Matrix.frameCol A i, Matrix.frameCol A (e.symm k).1⟫_𝕜‖
  let p : Equiv.Perm (Fin (N - 1)) := Fin.revPerm.trans (Tuple.sort f)
  let q : Fin (N - 1) ≃ (Finset.univ.erase i) := p.trans e.symm
  let c : Fin (N - 1) → ℝ := fun k ↦ ‖⟪Matrix.frameCol A i, Matrix.frameCol A (q k).1⟫_𝕜‖
  have hc_nonneg : ∀ k : Fin (N - 1), 0 ≤ c k := fun _ ↦ norm_nonneg _
  have hc_anti : Antitone c := by
    intro k₁ k₂ hk
    exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hk)
  obtain ⟨hineq_c, heq_c⟩ := sorted_vec_l1_l2_ineq hs1 hsn hc_nonneg hc_anti
  let S_head : Finset (Fin (N - 1)) := Finset.univ.filter fun k : Fin (N - 1) ↦ k.1 < s
  let M : ℝ := ∑ k ∈ S_head, c k
  have hsum_sq : (∑ k : Fin (N - 1), c k ^ 2) =
      ∑ j ∈ Finset.univ.erase i, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 := by
    calc (∑ k : Fin (N - 1), c k ^ 2)
        = ∑ j : (Finset.univ.erase i),
            ‖⟪Matrix.frameCol A i, Matrix.frameCol A j.1⟫_𝕜‖ ^ 2 :=
          Fintype.sum_equiv q _ _ (fun _ ↦ rfl)
      _ = ∑ j ∈ Finset.univ.erase i,
            ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2 :=
          Finset.sum_coe_sort (Finset.univ.erase i)
            (fun j ↦ ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2)
  let emb : Fin (N - 1) ↪ Fin N :=
    ⟨fun k ↦ (q k).1, fun k₁ k₂ h ↦ q.injective (Subtype.ext h)⟩
  let S_i : Finset (Fin N) := S_head.map emb
  have hiS_i : i ∉ S_i := by
    intro hi
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_erase.mp (q k).2).1 hk
  have hS_i_card : S_i.card = s := by
    rw [Finset.card_map]
    exact card_filter_lt (N - 1) s hs_le_N1
  have hM_eq : M = ∑ j ∈ S_i, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := by
    symm
    exact Finset.sum_map S_head emb (fun j ↦ ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_le : M ≤ l1Coherence A s := by
    rw [hM_eq]
    exact sum_norm_inner_le_l1Coherence hs_le_N1 hiS_i hS_i_card
  have hcoeff_pos : 0 < (((N : ℝ) - 1) / (s : ℝ) ^ 2) := div_pos hN1_pos (sq_pos_of_pos hs_pos)
  have hM_sq_le : M ^ 2 ≤ l1Coherence A s ^ 2 :=
    sq_le_sq' (by linarith [l1Coherence_nonneg A s]) hM_le
  have hineq : (∑ j ∈ Finset.univ.erase i,
      ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) ≤
      (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
    rw [← hsum_sq, ← hN1_cast]
    exact hineq_c.trans (mul_le_mul_of_nonneg_left hM_sq_le (by rw [hN1_cast]; exact hcoeff_pos.le))
  refine ⟨hineq, fun heq j hij ↦ ?_⟩
  have hM_sq_eq : M ^ 2 = l1Coherence A s ^ 2 := by
    have h1 : (((N : ℝ) - 1) / (s : ℝ) ^ 2) * M ^ 2 ≤
        (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 :=
      mul_le_mul_of_nonneg_left hM_sq_le hcoeff_pos.le
    have h2 : (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 ≤
        (((N : ℝ) - 1) / (s : ℝ) ^ 2) * M ^ 2 := by
      rw [← heq, ← hsum_sq, ← hN1_cast]
      exact hineq_c
    exact mul_left_cancel₀ hcoeff_pos.ne' (le_antisymm h1 h2)
  have hM_eq_l1 : M = l1Coherence A s :=
    (sq_eq_sq₀ hM_nonneg (l1Coherence_nonneg A s)).mp hM_sq_eq
  have hsum_c_eq : (∑ k : Fin (N - 1), c k ^ 2) = (((N - 1 : ℕ) : ℝ) / (s : ℝ) ^ 2) * M ^ 2 := by
    rw [hsum_sq, hM_eq_l1, hN1_cast, heq]
  have hc_const := heq_c hsum_c_eq
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let k : Fin (N - 1) := q.symm ⟨j, hj_mem⟩
  have hqk : (q k).1 = j := congrArg Subtype.val (q.apply_symm_apply ⟨j, hj_mem⟩)
  have hck : ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ = c k := by
    dsimp [c]
    rw [hqk]
  rw [hck, hc_const k]
  exact congrArg (· / (s : ℝ)) hM_eq_l1

/-- **`ℓ₁`-Welch bound**: for `1 ≤ m`, `1 ≤ s`, and `(s : ℝ) < Real.sqrt ((N : ℝ) - 1)`, any
matrix `A : Matrix (Fin m) (Fin N) 𝕜` with `ℓ₂`-normalized columns satisfies
`(s : ℝ) * √((N - m) / (m * (N - 1))) ≤ l1Coherence A s`. -/
theorem l1Welch_bound {m N s : ℕ} (hm : 1 ≤ m) (hs1 : 1 ≤ s)
    (hsN : (s : ℝ) < Real.sqrt ((N : ℝ) - 1)) {A : Matrix (Fin m) (Fin N) 𝕜}
    (hA : HasL2NormalizedCols A) :
    (s : ℝ) * Real.sqrt (((N : ℝ) - m) / (m * (N - 1))) ≤ l1Coherence A s := by
  obtain ⟨hN_ge2, _⟩ := nat_bounds_of_lt_sqrt_sub_one hs1 hsN
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
    linarith
  have hfrob := frobSq_sub_tight_eq hm hA
  have hrow_le : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) ≤
        (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 :=
    fun i ↦ (row_sum_sq_offDiag_le_l1Coherence_sq hs1 hsN A i).1
  have hoff_le : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) ≤
      (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
    calc (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2)
        ≤ ∑ _i : Fin N, (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow_le i
      _ = (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hfrob_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hquad : 0 ≤ (N : ℝ) - (N : ℝ) ^ 2 / m +
      (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq_le : (s : ℝ) ^ 2 * (((N : ℝ) - m) / (m * (N - 1))) ≤ l1Coherence A s ^ 2 := by
    have hmul : (N : ℝ) * ((s : ℝ) ^ 2 * ((N : ℝ) - m)) ≤
        (N : ℝ) * (l1Coherence A s ^ 2 * (m * ((N : ℝ) - 1))) := by
      have h1 : 0 ≤ (m : ℝ) * (s : ℝ) ^ 2 * ((N : ℝ) - (N : ℝ) ^ 2 / m +
          (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2) :=
        mul_nonneg (mul_nonneg hm_pos.le (sq_nonneg _)) hquad
      have h2 : (m : ℝ) * (s : ℝ) ^ 2 * ((N : ℝ) - (N : ℝ) ^ 2 / m +
          (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2) =
          (N : ℝ) * (l1Coherence A s ^ 2 * (m * ((N : ℝ) - 1))) -
            (N : ℝ) * ((s : ℝ) ^ 2 * ((N : ℝ) - m)) := by
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
        ring
      linarith
    have hle1 : (s : ℝ) ^ 2 * ((N : ℝ) - m) ≤ l1Coherence A s ^ 2 * (m * ((N : ℝ) - 1)) :=
      le_of_mul_le_mul_left hmul hN_pos
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hm_pos hN1_pos)]
    exact hle1
  calc (s : ℝ) * Real.sqrt (((N : ℝ) - m) / (m * (N - 1)))
      = Real.sqrt ((s : ℝ) ^ 2) * Real.sqrt (((N : ℝ) - m) / (m * (N - 1))) := by
          rw [Real.sqrt_sq hs_pos.le]
    _ = Real.sqrt ((s : ℝ) ^ 2 * (((N : ℝ) - m) / (m * (N - 1)))) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
    _ ≤ Real.sqrt (l1Coherence A s ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = l1Coherence A s := Real.sqrt_sq (l1Coherence_nonneg A s)

/-- **`ℓ₁`-Welch bound equality characterization**: for `1 ≤ m`, `m ≤ N`, `1 ≤ s`, and
`(s : ℝ) < Real.sqrt ((N : ℝ) - 1)`, a column `ℓ₂`-normalized matrix `A` attains the `ℓ₁`-Welch
bound if and only if `A` is an `((N : ℝ) / m, 1, coherence A)`-equiangular tight frame. -/
theorem l1Welch_bound_eq_iff {m N s : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hs1 : 1 ≤ s)
    (hsN : (s : ℝ) < Real.sqrt ((N : ℝ) - 1)) {A : Matrix (Fin m) (Fin N) 𝕜}
    (hA : HasL2NormalizedCols A) :
    l1Coherence A s = (s : ℝ) * Real.sqrt (((N : ℝ) - m) / (m * (N - 1))) ↔
      Matrix.IsETF A ((N : ℝ) / m) 1 (coherence A) := by
  obtain ⟨hN_ge2, hs_le_N1⟩ := nat_bounds_of_lt_sqrt_sub_one hs1 hsN
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
    linarith
  constructor
  · intro heq
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hrad_nonneg : 0 ≤ ((N : ℝ) - m) / (m * (N - 1)) := by
      have hmN_real : (m : ℝ) ≤ N := by exact_mod_cast hmN
      exact div_nonneg (by linarith) (mul_pos hm_pos hN1_pos).le
    have hsq : l1Coherence A s ^ 2 = (s : ℝ) ^ 2 * (((N : ℝ) - m) / (m * (N - 1))) := by
      rw [heq, mul_pow, Real.sq_sqrt hrad_nonneg]
    have hfrob := frobSq_sub_tight_eq hm hA
    have hrow := fun i ↦ row_sum_sq_offDiag_le_l1Coherence_sq hs1 hsN A i
    have hoff_le : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) ≤
        (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
      calc (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2)
          ≤ ∑ _i : Fin N, (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ (hrow i).1
        _ = (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    have hfrob_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hquad0 : (N : ℝ) - (N : ℝ) ^ 2 / m +
        (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 = 0 := by
      rw [hsq]
      have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hN1_ne : (N : ℝ) - 1 ≠ 0 := hN1_pos.ne'
      field_simp
      ring
    have hfrob0 : (∑ i : Fin m, ∑ j : Fin m,
        ‖(A * Aᴴ - (((N : ℝ) / m : ℝ) : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜)) i j‖ ^ 2) = 0 := by
      linarith
    have hoff_eq : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2) =
        (N : ℝ) * (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
      linarith
    have hrow_diff0 : (∑ i : Fin N, ((((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 -
        ∑ j ∈ Finset.univ.erase i, ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hrow i).1] at hrow_diff0
    have hent_const : ∀ i j : Fin N, i ≠ j →
        ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ = l1Coherence A s / s := by
      intro i j hij
      have hi_eq : (∑ v ∈ Finset.univ.erase i,
          ‖⟪Matrix.frameCol A i, Matrix.frameCol A v⟫_𝕜‖ ^ 2) =
          (((N : ℝ) - 1) / (s : ℝ) ^ 2) * l1Coherence A s ^ 2 := by
        linarith [hrow_diff0 i (Finset.mem_univ i)]
      exact (hrow i).2 hi_eq j hij
    have hcoh_eq : coherence A = l1Coherence A s / s := by
      obtain ⟨i₀, j₀, hij₀, hcoh⟩ := exists_ne_norm_inner_frameCol_eq_coherence (A := A) hN_ge2
      rw [← hcoh, hent_const i₀ j₀ hij₀]
    have htight := isTightFrameMatrix_of_frobSq_zero hm (by omega) hfrob0
    refine ⟨htight, zero_lt_one, coherence_nonneg A, fun j ↦ hA.norm_sq_frameCol j,
      fun i j hij ↦ by rw [hent_const i j hij, hcoh_eq]⟩
  · intro hETF
    have hcoh : coherence A = Real.sqrt (((N : ℝ) - m) / (m * (N - 1))) :=
      (welch_bound_eq_iff hm hN_ge2 hmN hA).mpr hETF
    refine le_antisymm ?_ (l1Welch_bound hm hs1 hsN hA)
    calc l1Coherence A s
        ≤ (s : ℝ) * coherence A := l1Coherence_le_mul_coherence A hs_le_N1
      _ = (s : ℝ) * Real.sqrt (((N : ℝ) - m) / (m * (N - 1))) := by rw [hcoh]

/-- As `N → ∞`, the Welch coherence lower bound `√((N - m) / (m * (N - 1)))` converges to
`1 / √m`. -/
theorem tendsto_welch_lowerBound {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (((N : ℝ) - m) / (m * (N - 1))))
      Filter.atTop (nhds (1 / Real.sqrt m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - (m : ℝ) / N) Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ (m : ℝ) / N) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hdiv
  have hden : Filter.Tendsto (fun N : ℕ ↦ (m : ℝ) * (1 - 1 / (N : ℝ))) Filter.atTop (nhds m) := by
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / N) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    simpa using tendsto_const_nhds.mul hsub
  have hratio : Filter.Tendsto
      (fun N : ℕ ↦ ((1 : ℝ) - (m : ℝ) / N) / ((m : ℝ) * (1 - 1 / (N : ℝ))))
      Filter.atTop (nhds (1 / m)) :=
    hnum.div hden hm_pos.ne'
  have hrad : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - m) / (m * (N - 1)))
      Filter.atTop (nhds (1 / m)) := by
    refine hratio.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < N)).ne'
    field_simp
  have hsqrt : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (((N : ℝ) - m) / (m * (N - 1))))
      Filter.atTop (nhds (Real.sqrt (1 / m))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hrad
  simpa [one_div, Real.sqrt_inv] using hsqrt

end WelchBound

section CoherenceRecovery

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

private lemma norm_entry_le_sum_offDiag_of_mulVec_eq_zero {A : Matrix (Fin m) (Fin N) 𝕜}
    (hA : HasL2NormalizedCols A) {v : Fin N → 𝕜} (hv : A *ᵥ v = 0) (i : Fin N) :
    ‖v i‖ ≤ ∑ j ∈ Finset.univ.erase i,
      ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := by
  have hsum_vec : (∑ j : Fin N, v j • Matrix.frameCol A j) = 0 := by
    refine PiLp.ext fun k ↦ ?_
    have hk := congrFun hv k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      Matrix.frameCol_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
    rw [← hk]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) (A k j)
  have hsplit : v i • Matrix.frameCol A i =
      - ∑ j ∈ Finset.univ.erase i, v j • Matrix.frameCol A j := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ v j • Matrix.frameCol A j)
      (Finset.mem_univ i)
    rw [hsum_vec] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hinner : v i =
      - ∑ j ∈ Finset.univ.erase i, v j * ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜 := by
    have h1 := congrArg (fun x ↦ ⟪Matrix.frameCol A i, x⟫_𝕜) hsplit
    rw [inner_smul_right, inner_neg_right, inner_sum] at h1
    have hii : ⟪Matrix.frameCol A i, Matrix.frameCol A i⟫_𝕜 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hA.norm_sq_frameCol i, RCLike.ofReal_one]
    rw [hii, mul_one] at h1
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
  calc ‖v i‖
      = ‖∑ j ∈ Finset.univ.erase i, v j * ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := by
          rw [hinner, norm_neg]
    _ ≤ ∑ j ∈ Finset.univ.erase i,
          ‖v j * ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase i,
          ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _

/-- **Coherence-based null space property**: if `1 ≤ s ≤ N - 1`, `A` has `ℓ₂`-normalized
columns, and `l1Coherence A s + l1Coherence A (s - 1) < 1`, then `A` satisfies the null space
property of order `s`. -/
theorem hasNullSpaceProperty_of_l1Coherence_lt {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N - 1)
    {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A)
    (hmu : l1Coherence A s + l1Coherence A (s - 1) < 1) :
    HasNullSpaceProperty A s := by
  rw [hasNullSpaceProperty_def]
  intro S hScard
  rw [hasNullSpacePropertyRel_def]
  intro v hv0 hvne
  have hsub_univ : S ⊆ Finset.univ := Finset.subset_univ S
  have hdiff_card : s - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset hsub_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hdiff_card
  have hdisj : Disjoint S U :=
    Finset.disjoint_left.mpr fun x hxS hxU ↦ (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS
  let T : Finset (Fin N) := S ∪ U
  have hTcard : T.card = s := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  have hST : S ⊆ T := Finset.subset_union_left
  have hTcSc : Tᶜ ⊆ Sᶜ := Finset.compl_subset_compl.mpr hST
  have hrow : ∀ i ∈ T, ‖v i‖ ≤
      (∑ j ∈ T.erase i, ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) +
      (∑ j ∈ Tᶜ, ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) := by
    intro i hiT
    have hunion : Finset.univ.erase i = T.erase i ∪ Tᶜ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
      by_cases hjT : j ∈ T
      · simp [hjT]
      · have hji : j ≠ i := fun h ↦ hjT (h ▸ hiT)
        simp [hjT, hji]
    have hdisj_erase : Disjoint (T.erase i) Tᶜ :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_compl.mp hj2) (Finset.mem_of_mem_erase hj1)
    have hle := norm_entry_le_sum_offDiag_of_mulVec_eq_zero hA hv0 i
    rwa [hunion, Finset.sum_union hdisj_erase] at hle
  have hsum_T : (∑ i ∈ T, ‖v i‖) ≤
      (∑ i ∈ T, ∑ j ∈ T.erase i, ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) +
      (∑ i ∈ T, ∑ j ∈ Tᶜ, ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hrow
  have hterm1 : (∑ i ∈ T, ∑ j ∈ T.erase i,
        ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) ≤
      l1Coherence A (s - 1) * ∑ j ∈ T, ‖v j‖ := by
    have hswap : (∑ i ∈ T, ∑ j ∈ T.erase i,
          ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) =
        ∑ j ∈ T, ‖v j‖ * ∑ i ∈ T.erase j, ‖⟪Matrix.frameCol A j, Matrix.frameCol A i⟫_𝕜‖ := by
      have hite1 : (∑ i ∈ T, ∑ j ∈ T.erase i,
            ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) =
          ∑ i ∈ T, ∑ j ∈ T,
            if j ≠ i then ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp [Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
      have hite2 : (∑ j ∈ T, ‖v j‖ *
            ∑ i ∈ T.erase j, ‖⟪Matrix.frameCol A j, Matrix.frameCol A i⟫_𝕜‖) =
          ∑ j ∈ T, ∑ i ∈ T,
            if i ≠ j then ‖v j‖ * ‖⟪Matrix.frameCol A j, Matrix.frameCol A i⟫_𝕜‖ else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp [Finset.mem_erase, and_comm]) fun _ _ ↦ rfl
      rw [hite1, hite2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, norm_inner_symm]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hjT ↦ ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact sum_norm_inner_le_l1Coherence (by omega : s - 1 ≤ N - 1)
      (Finset.notMem_erase j T) (by rw [Finset.card_erase_of_mem hjT, hTcard])
  have hterm2 : (∑ i ∈ T, ∑ j ∈ Tᶜ, ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) ≤
      l1Coherence A s * ∑ j ∈ Tᶜ, ‖v j‖ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hjTc ↦ ?_
    have hsymm : (∑ i ∈ T, ‖v j‖ * ‖⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖) =
        ‖v j‖ * ∑ i ∈ T, ‖⟪Matrix.frameCol A j, Matrix.frameCol A i⟫_𝕜‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_inner_symm]
    rw [hsymm, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (sum_norm_inner_le_l1Coherence hsN (Finset.mem_compl.mp hjTc) hTcard) (norm_nonneg _)
  have hmain : (1 - l1Coherence A (s - 1)) * (∑ i ∈ T, ‖v i‖) ≤
      l1Coherence A s * (∑ j ∈ Tᶜ, ‖v j‖) := by
    linarith
  have h1_sub_pos : 0 < 1 - l1Coherence A (s - 1) := by
    linarith [l1Coherence_nonneg A s]
  have hTc_pos : 0 < ∑ j ∈ Tᶜ, ‖v j‖ := by
    by_contra hle0
    push Not at hle0
    have hTc0 : (∑ j ∈ Tᶜ, ‖v j‖) = 0 :=
      le_antisymm hle0 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hT0 : (∑ i ∈ T, ‖v i‖) = 0 := by
      have h1 : (1 - l1Coherence A (s - 1)) * (∑ i ∈ T, ‖v i‖) ≤ 0 := by
        simpa [hTc0] using hmain
      have h2 : (∑ i ∈ T, ‖v i‖) ≤ 0 := nonpos_of_mul_nonpos_right h1 h1_sub_pos
      exact le_antisymm h2 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hall0 : (∑ i : Fin N, ‖v i‖) = 0 := by
      rw [← Finset.sum_add_sum_compl T, hT0, hTc0, add_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _] at hall0
    exact hvne (funext fun i ↦ norm_eq_zero.mp (hall0 i (Finset.mem_univ i)))
  have hT_lt_Tc : (∑ i ∈ T, ‖v i‖) < ∑ j ∈ Tᶜ, ‖v j‖ := by
    have hstrict : l1Coherence A s * (∑ j ∈ Tᶜ, ‖v j‖) <
        (1 - l1Coherence A (s - 1)) * (∑ j ∈ Tᶜ, ‖v j‖) :=
      mul_lt_mul_of_pos_right (by linarith) hTc_pos
    exact lt_of_mul_lt_mul_left (hmain.trans_lt hstrict) h1_sub_pos.le
  have hS_le_T : vecL1Norm (restrictVec S v) ≤ ∑ i ∈ T, ‖v i‖ := by
    rw [vecL1Norm_def]
    have hsub_sum : (∑ i ∈ S, ‖v i‖) ≤ ∑ i ∈ T, ‖v i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ norm_nonneg _
    have hrest : (∑ i : Fin N, ‖restrictVec S v i‖) = ∑ i ∈ S, ‖v i‖ := by
      simp_rw [restrictVec_apply]
      have hite : ∀ i : Fin N, ‖if i ∈ S then v i else 0‖ = if i ∈ S then ‖v i‖ else 0 := by
        intro i
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  have hTc_le_Sc : (∑ j ∈ Tᶜ, ‖v j‖) ≤ vecL1Norm (restrictVec Sᶜ v) := by
    rw [vecL1Norm_def]
    have hsub_sum : (∑ j ∈ Tᶜ, ‖v j‖) ≤ ∑ j ∈ Sᶜ, ‖v j‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hTcSc fun _ _ _ ↦ norm_nonneg _
    have hrest : (∑ j : Fin N, ‖restrictVec Sᶜ v j‖) = ∑ j ∈ Sᶜ, ‖v j‖ := by
      simp_rw [restrictVec_apply]
      have hite : ∀ j : Fin N, ‖if j ∈ Sᶜ then v j else 0‖ = if j ∈ Sᶜ then ‖v j‖ else 0 := by
        intro j
        split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  exact hS_le_T.trans_lt (hT_lt_Tc.trans_le hTc_le_Sc)

/-- **Coherence-based sparse recovery**: if `1 ≤ s ≤ N - 1`, `A` has `ℓ₂`-normalized columns,
and `l1Coherence A s + l1Coherence A (s - 1) < 1`, then every `s`-sparse vector `x` is the unique
`ℓ₁`-minimizer of `A *ᵥ z = A *ᵥ x`. -/
theorem isUniqueL1Minimizer_of_l1Coherence_lt {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N - 1)
    {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A)
    (hmu : l1Coherence A s + l1Coherence A (s - 1) < 1)
    {x : Fin N → 𝕜} (hx : IsSparseVec s x) :
    IsUniqueL1Minimizer A x :=
  (hasNullSpaceProperty_iff_forall_isUniqueL1Minimizer A s).mp
    (hasNullSpaceProperty_of_l1Coherence_lt hs1 hsN hA hmu) x hx

/-- Mutual-coherence sufficient condition for the null space property: if `1 ≤ s ≤ N - 1`, `A` has
`ℓ₂`-normalized columns, and `(2 * (s : ℝ) - 1) * coherence A < 1`, then `A` satisfies the null
space property of order `s`. -/
theorem hasNullSpaceProperty_of_coherence_lt {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N - 1)
    {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A)
    (hmu : (2 * (s : ℝ) - 1) * coherence A < 1) :
    HasNullSpaceProperty A s := by
  have h1 : l1Coherence A s ≤ (s : ℝ) * coherence A :=
    l1Coherence_le_mul_coherence A hsN
  have h2 : l1Coherence A (s - 1) ≤ ((s : ℝ) - 1) * coherence A := by
    have hle := l1Coherence_le_mul_coherence A (by omega : s - 1 ≤ N - 1)
    rwa [Nat.cast_sub hs1, Nat.cast_one] at hle
  have hsum : l1Coherence A s + l1Coherence A (s - 1) < 1 := by
    linarith
  exact hasNullSpaceProperty_of_l1Coherence_lt hs1 hsN hA hsum

/-- Mutual-coherence sufficient condition for basis pursuit recovery: if `1 ≤ s ≤ N - 1`, `A` has
`ℓ₂`-normalized columns, and `(2 * (s : ℝ) - 1) * coherence A < 1`, then every `s`-sparse vector
`x` is the unique `ℓ₁`-minimizer of `A *ᵥ z = A *ᵥ x`. -/
theorem isUniqueL1Minimizer_of_coherence_lt {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ N - 1)
    {A : Matrix (Fin m) (Fin N) 𝕜} (hA : HasL2NormalizedCols A)
    (hmu : (2 * (s : ℝ) - 1) * coherence A < 1)
    {x : Fin N → 𝕜} (hx : IsSparseVec s x) :
    IsUniqueL1Minimizer A x :=
  (hasNullSpaceProperty_iff_forall_isUniqueL1Minimizer A s).mp
    (hasNullSpaceProperty_of_coherence_lt hs1 hsN hA hmu) x hx

end CoherenceRecovery

end Papers.arxiv_2405_06200
