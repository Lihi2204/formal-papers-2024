module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "A Note on
   Equivalent Conditions for Majorization", arXiv:2405.07787 (v1),
   https://arxiv.org/abs/2405.07787v1, DOI: https://doi.org/10.3934/math.2024419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic

/-!
# Preliminaries: Majorization, Doubly Stochastic Matrices, and $T$-Transforms

This module formalizes Section 2 of Roberto Bruno and Ugo Vaccaro,
*A Note on Equivalent Conditions for Majorization*, `arXiv:2405.07787v1`:

1. **Vector order and prefix-sum majorization (`Definition 2.1`)**: standing nonnegativity and
   nonincreasing-order predicates (`IsNonnegVec`, `IsOrderedNonnegVec`), prefix-sum majorization
   (`PrefixMajorizedBy`), and its equivalence with `TauCeti.prefixSum` and `TauCeti.MajorizedBy` on
   nonincreasingly ordered vectors (`prefixMajorizedBy_iff_majorizedBy_of_antitone`).
2. **Doubly stochastic matrices and $T$-transforms (`Definitions 2.2 and 2.3`)**: row-vector
   multiplication with doubly stochastic matrices (`doublyStochastic`), swap permutation matrices
   (`swapPermMatrix`), elementary $T$-transforms $\mathbf{T} = \lambda \mathbf{I} +
   (1 - \lambda)\mathbf{Q}$ (`tTransformMatrix`, `IsTTransformMatrix`), their row-vector action and
   identification with `TauCeti.robinHood`, and doubly stochasticity.
3. **Classical equivalence (`Theorem 2.1`)**: mutual equivalence of $\mathbf{x} \prec \mathbf{y}$,
   $\mathbf{x} = \mathbf{y}\mathbf{P}$ for a doubly stochastic matrix $\mathbf{P}$, and derivation
   of $\mathbf{x}$ from $\mathbf{y}$ by at most $n - 1$ $T$-transforms (`DerivedByTTransforms`,
   `theorem_equivalence_T`, `theorem_equivalence_T_majorizedBy`).

## Main declarations

* `Papers.arxiv_2405_07787.IsNonnegVec`, `Papers.arxiv_2405_07787.IsOrderedNonnegVec`,
  `Papers.arxiv_2405_07787.PrefixMajorizedBy`,
  `Papers.arxiv_2405_07787.prefixMajorizedBy_iff_prefixSum`,
  `Papers.arxiv_2405_07787.prefixMajorizedBy_iff_majorizedBy_of_antitone`
* `Papers.arxiv_2405_07787.swapPermMatrix`, `Papers.arxiv_2405_07787.tTransformMatrix`,
  `Papers.arxiv_2405_07787.IsTTransformMatrix`,
  `Papers.arxiv_2405_07787.DerivedByTTransforms`,
  `Papers.arxiv_2405_07787.theorem_equivalence_T`,
  `Papers.arxiv_2405_07787.theorem_equivalence_T_majorizedBy`

## Source correspondence

Read against `main.tex` (Section 2, lines 123–193):

* Standing hypotheses and Definition 2.1:
  `IsNonnegVec`, `IsOrderedNonnegVec`, `PrefixMajorizedBy`,
  `prefixMajorizedBy_iff_lt_sub_one`, `prefixMajorizedBy_iff_prefixSum`,
  `prefixMajorizedBy_iff_majorizedBy_of_antitone`.
* Definition 2.2:
  `mem_doublyStochastic_iff_nonneg_and_colSum_and_rowSum`,
  `exists_doublyStochastic_vecMul_iff_mulVec`.
* Definition 2.3:
  `swapPermMatrix`, `tTransformMatrix`, `IsTTransformMatrix`,
  `vecMul_tTransformMatrix_apply_left`, `vecMul_tTransformMatrix_apply_right`,
  `vecMul_tTransformMatrix_apply_of_ne`, `vecMul_tTransformMatrix_eq_robinHood`,
  `tTransformMatrix_mem_doublyStochastic`, `IsTTransformMatrix.mem_doublyStochastic`.
* Theorem 2.1:
  `DerivedByTTransforms`, `theorem_equivalence_T`, `theorem_equivalence_T_majorizedBy`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2405_07787

/-! ### Section 2 Preliminaries: prefix majorization and $T$-transforms -/

section Preliminaries

variable {n : ℕ}

/-- A vector `x : Fin n → ℝ` has nonnegative components (`x ∈ ℝ₊ⁿ`). -/
def IsNonnegVec (x : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ x i

/-- Definitional expansion of `IsNonnegVec`. -/
theorem isNonnegVec_def (x : Fin n → ℝ) : IsNonnegVec x ↔ ∀ i, 0 ≤ x i := by
  rfl

@[simp, grind =]
theorem isNonnegVec_iff {x : Fin n → ℝ} : IsNonnegVec x ↔ ∀ i, 0 ≤ x i := by
  rfl

/-- A vector `x : Fin n → ℝ` is ordered componentwise in nonincreasing order and has nonnegative
components (`x₁ ≥ x₂ ≥ ⋯ ≥ xₙ ≥ 0`). -/
def IsOrderedNonnegVec (x : Fin n → ℝ) : Prop :=
  Antitone x ∧ ∀ i, 0 ≤ x i

/-- Definitional expansion of `IsOrderedNonnegVec`. -/
theorem isOrderedNonnegVec_def (x : Fin n → ℝ) :
    IsOrderedNonnegVec x ↔ Antitone x ∧ ∀ i, 0 ≤ x i := by
  rfl

@[simp, grind =]
theorem isOrderedNonnegVec_iff {x : Fin n → ℝ} :
    IsOrderedNonnegVec x ↔ Antitone x ∧ ∀ i, 0 ≤ x i := by
  rfl

/-- An ordered nonnegative vector is antitone. -/
theorem IsOrderedNonnegVec.antitone {x : Fin n → ℝ} (hx : IsOrderedNonnegVec x) : Antitone x :=
  hx.1

/-- An ordered nonnegative vector has nonnegative entries. -/
theorem IsOrderedNonnegVec.isNonnegVec {x : Fin n → ℝ} (hx : IsOrderedNonnegVec x) :
    IsNonnegVec x :=
  hx.2

/-- Prefix-sum majorization on `Fin n → ℝ`: every prefix sum of `x` is at most the
corresponding prefix sum of `y`, and the total sums of `x` and `y` are equal. -/
def PrefixMajorizedBy (x y : Fin n → ℝ) : Prop :=
  (∀ k : Fin n, ∑ i ≤ k, x i ≤ ∑ i ≤ k, y i) ∧ ∑ i : Fin n, x i = ∑ i : Fin n, y i

/-- Definitional expansion of `PrefixMajorizedBy`. -/
theorem prefixMajorizedBy_def (x y : Fin n → ℝ) :
    PrefixMajorizedBy x y ↔
      (∀ k : Fin n, ∑ i ≤ k, x i ≤ ∑ i ≤ k, y i) ∧ ∑ i : Fin n, x i = ∑ i : Fin n, y i := by
  rfl

@[simp, grind =]
theorem prefixMajorizedBy_iff {x y : Fin n → ℝ} :
    PrefixMajorizedBy x y ↔
      (∀ k : Fin n, ∑ i ≤ k, x i ≤ ∑ i ≤ k, y i) ∧ ∑ i : Fin n, x i = ∑ i : Fin n, y i := by
  rfl

/-- Prefix-sum inequality extracted from `PrefixMajorizedBy`. -/
theorem PrefixMajorizedBy.sum_Iic_le {x y : Fin n → ℝ} (h : PrefixMajorizedBy x y) (k : Fin n) :
    ∑ i ≤ k, x i ≤ ∑ i ≤ k, y i :=
  h.1 k

/-- Total-sum equality extracted from `PrefixMajorizedBy`. -/
theorem PrefixMajorizedBy.sum_eq {x y : Fin n → ℝ} (h : PrefixMajorizedBy x y) :
    ∑ i : Fin n, x i = ∑ i : Fin n, y i :=
  h.2

/-- `PrefixMajorizedBy` is reflexive. -/
theorem PrefixMajorizedBy.refl (x : Fin n → ℝ) : PrefixMajorizedBy x x :=
  ⟨fun _ ↦ le_rfl, rfl⟩

/-- `PrefixMajorizedBy` is transitive. -/
@[trans]
theorem PrefixMajorizedBy.trans {x y z : Fin n → ℝ}
    (hxy : PrefixMajorizedBy x y) (hyz : PrefixMajorizedBy y z) :
    PrefixMajorizedBy x z :=
  ⟨fun k ↦ (hxy.1 k).trans (hyz.1 k), hxy.2.trans hyz.2⟩

/-- Equivalence of `PrefixMajorizedBy` with prefix inequalities for `k < n - 1` and equal total
sums. -/
theorem prefixMajorizedBy_iff_lt_sub_one {x y : Fin n → ℝ} :
    PrefixMajorizedBy x y ↔
      (∀ k : Fin n, k.val < n - 1 → ∑ i ≤ k, x i ≤ ∑ i ≤ k, y i) ∧
        ∑ i : Fin n, x i = ∑ i : Fin n, y i := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k _ ↦ h1 k, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ ?_, h2⟩⟩
  by_cases hk : k.val < n - 1
  · exact h1 k hk
  · have hIic : (Iic k : Finset (Fin n)) = univ := by
      ext i
      simp only [mem_Iic, mem_univ, iff_true, Fin.le_def]
      omega
    rw [hIic, h2]

private lemma prefixSum_succ_eq_sum_Iic (k : Fin n) (x : Fin n → ℝ) :
    TauCeti.prefixSum (k.val + 1) x = ∑ i ≤ k, x i := by
  rw [TauCeti.prefixSum_def]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
  omega

/-- Equivalence of `PrefixMajorizedBy` with `TauCeti.prefixSum` inequalities and equal total
sums. -/
theorem prefixMajorizedBy_iff_prefixSum {x y : Fin n → ℝ} :
    PrefixMajorizedBy x y ↔
      (∀ k : ℕ, TauCeti.prefixSum k x ≤ TauCeti.prefixSum k y) ∧
        ∑ i : Fin n, x i = ∑ i : Fin n, y i := by
  rw [prefixMajorizedBy_iff]
  refine and_congr_left fun hsum ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rcases lt_or_ge k n with hkn | hnk
      · have hk := h ⟨k - 1, by omega⟩
        rw [← prefixSum_succ_eq_sum_Iic, ← prefixSum_succ_eq_sum_Iic] at hk
        simpa [Nat.sub_add_cancel hkpos] using hk
      · rw [TauCeti.prefixSum_of_le hnk, TauCeti.prefixSum_of_le hnk, hsum]
  · simpa only [← prefixSum_succ_eq_sum_Iic] using h (k.val + 1)

/-- For antitone vectors `x` and `y`, `PrefixMajorizedBy x y` is equivalent to
`TauCeti.MajorizedBy x y`. -/
theorem prefixMajorizedBy_iff_majorizedBy_of_antitone {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) :
    PrefixMajorizedBy x y ↔ TauCeti.MajorizedBy x y := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hx,
    TauCeti.decSort_eq_self_of_antitone hy,
    prefixMajorizedBy_iff]

/-- For ordered nonnegative vectors `x` and `y`, `PrefixMajorizedBy x y` is equivalent to
`TauCeti.MajorizedBy x y`. -/
theorem prefixMajorizedBy_iff_majorizedBy_of_isOrderedNonnegVec {x y : Fin n → ℝ}
    (hx : IsOrderedNonnegVec x) (hy : IsOrderedNonnegVec y) :
    PrefixMajorizedBy x y ↔ TauCeti.MajorizedBy x y :=
  prefixMajorizedBy_iff_majorizedBy_of_antitone hx.antitone hy.antitone

/-- Characterization of doubly stochastic matrices by entrywise nonnegativity, unit column sums,
and unit row sums. -/
theorem mem_doublyStochastic_iff_nonneg_and_colSum_and_rowSum
    {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ doublyStochastic ℝ (Fin n) ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ j, ∑ i, P i j = 1) ∧ ∀ i, ∑ j, P i j = 1 := by
  rw [mem_doublyStochastic_iff_sum]
  tauto

/-- Equivalence between row-vector multiplication and column-vector multiplication by doubly
stochastic matrices via transposition. -/
theorem exists_doublyStochastic_vecMul_iff_mulVec (x y : Fin n → ℝ) :
    (∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P) ↔
      ∃ D ∈ doublyStochastic ℝ (Fin n), x = D *ᵥ y := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨Pᵀ, transpose_mem_doublyStochastic_iff.mpr hP, (mulVec_transpose P y).symm⟩
  · rintro ⟨D, hD, rfl⟩
    refine ⟨Dᵀ, transpose_mem_doublyStochastic_iff.mpr hD, ?_⟩
    rw [← mulVec_transpose, transpose_transpose]

/-- The permutation matrix associated with swapping coordinates `i` and `j`. -/
noncomputable def swapPermMatrix (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (Equiv.swap i j).permMatrix ℝ

/-- Definitional expansion of `swapPermMatrix`. -/
theorem swapPermMatrix_def (i j : Fin n) :
    swapPermMatrix i j = (Equiv.swap i j).permMatrix ℝ := by
  rfl

/-- Explicit entry formula for `swapPermMatrix i j`. -/
theorem swapPermMatrix_apply (i j l m : Fin n) :
    swapPermMatrix i j l m = if Equiv.swap i j l = m then 1 else 0 := by
  simp [swapPermMatrix]

/-- Diagonal entry of `swapPermMatrix i j` outside `{i, j}` equals `1`. -/
theorem swapPermMatrix_apply_diag_of_ne {i j l : Fin n} (hli : l ≠ i) (hlj : l ≠ j) :
    swapPermMatrix i j l l = 1 := by
  rw [swapPermMatrix_apply, Equiv.swap_apply_of_ne_of_ne hli hlj]
  simp

/-- Off-diagonal entry `(j, i)` of `swapPermMatrix i j` equals `1`. -/
theorem swapPermMatrix_apply_right_left (i j : Fin n) :
    swapPermMatrix i j j i = 1 := by
  rw [swapPermMatrix_apply, Equiv.swap_apply_right]
  simp

/-- Off-diagonal entry `(i, j)` of `swapPermMatrix i j` equals `1`. -/
theorem swapPermMatrix_apply_left_right (i j : Fin n) :
    swapPermMatrix i j i j = 1 := by
  rw [swapPermMatrix_apply, Equiv.swap_apply_left]
  simp

/-- Entries `(l, m)` of `swapPermMatrix i j` with `Equiv.swap i j l ≠ m` vanish. -/
theorem swapPermMatrix_apply_eq_zero {i j l m : Fin n} (h : Equiv.swap i j l ≠ m) :
    swapPermMatrix i j l m = 0 := by
  rw [swapPermMatrix_apply]
  simp [h]

/-- `swapPermMatrix i j` is symmetric. -/
@[simp, grind =]
theorem transpose_swapPermMatrix (i j : Fin n) :
    (swapPermMatrix i j)ᵀ = swapPermMatrix i j := by
  ext l m
  simp only [transpose_apply, swapPermMatrix_apply]
  have h : (Equiv.swap i j m = l) ↔ (Equiv.swap i j l = m) :=
    ⟨fun hml ↦ by rw [← hml, Equiv.swap_apply_self],
      fun hlm ↦ by rw [← hlm, Equiv.swap_apply_self]⟩
  simp [h]

/-- Row-vector multiplication by `swapPermMatrix i j` swaps coordinates `i` and `j`. -/
@[simp, grind =]
theorem vecMul_swapPermMatrix (x : Fin n → ℝ) (i j : Fin n) :
    x ᵥ* swapPermMatrix i j = x ∘ Equiv.swap i j := by
  rw [← mulVec_transpose, transpose_swapPermMatrix, swapPermMatrix, permMatrix_mulVec]

/-- Every `swapPermMatrix i j` is doubly stochastic. -/
@[simp]
theorem swapPermMatrix_mem_doublyStochastic (i j : Fin n) :
    swapPermMatrix i j ∈ doublyStochastic ℝ (Fin n) :=
  permMatrix_mem_doublyStochastic

/-- The $T$-transform matrix `t • 1 + (1 - t) • swapPermMatrix i j` mixing the identity matrix
with the transposition matrix for `(i, j)`. -/
noncomputable def tTransformMatrix (i j : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  t • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - t) • swapPermMatrix i j

/-- Definitional expansion of `tTransformMatrix`. -/
theorem tTransformMatrix_def (i j : Fin n) (t : ℝ) :
    tTransformMatrix i j t =
      t • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - t) • swapPermMatrix i j := by
  rfl

/-- A matrix `T` is a $T$-transform matrix if `T = tTransformMatrix i j t` for some distinct
indices `i ≠ j` and parameter `t ∈ [0, 1)`. -/
def IsTTransformMatrix (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (i j : Fin n) (t : ℝ), i ≠ j ∧ 0 ≤ t ∧ t < 1 ∧ T = tTransformMatrix i j t

/-- Definitional expansion of `IsTTransformMatrix`. -/
theorem isTTransformMatrix_def (T : Matrix (Fin n) (Fin n) ℝ) :
    IsTTransformMatrix T ↔
      ∃ (i j : Fin n) (t : ℝ), i ≠ j ∧ 0 ≤ t ∧ t < 1 ∧ T = tTransformMatrix i j t := by
  rfl

@[simp, grind =]
theorem isTTransformMatrix_iff {T : Matrix (Fin n) (Fin n) ℝ} :
    IsTTransformMatrix T ↔
      ∃ (i j : Fin n) (t : ℝ), i ≠ j ∧ 0 ≤ t ∧ t < 1 ∧ T = tTransformMatrix i j t := by
  rfl

/-- Row-vector multiplication by `tTransformMatrix i j t` forms the convex combination of `x` and
`x ∘ Equiv.swap i j`. -/
theorem vecMul_tTransformMatrix (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    x ᵥ* tTransformMatrix i j t = t • x + (1 - t) • (x ∘ Equiv.swap i j) := by
  rw [tTransformMatrix, vecMul_add, vecMul_smul, vecMul_smul, vecMul_one, vecMul_swapPermMatrix]

/-- Evaluation of `x ᵥ* tTransformMatrix i j t` at index `i`. -/
@[simp, grind =]
theorem vecMul_tTransformMatrix_apply_left (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    (x ᵥ* tTransformMatrix i j t) i = t * x i + (1 - t) * x j := by
  simp [vecMul_tTransformMatrix]

/-- Evaluation of `x ᵥ* tTransformMatrix i j t` at index `j`. -/
@[simp, grind =]
theorem vecMul_tTransformMatrix_apply_right (x : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    (x ᵥ* tTransformMatrix i j t) j = t * x j + (1 - t) * x i := by
  simp [vecMul_tTransformMatrix]

/-- Evaluation of `x ᵥ* tTransformMatrix i j t` at any index `k ∉ {i, j}`. -/
@[simp, grind =]
theorem vecMul_tTransformMatrix_apply_of_ne (x : Fin n → ℝ) {i j k : Fin n} (t : ℝ)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (x ᵥ* tTransformMatrix i j t) k = x k := by
  rw [vecMul_tTransformMatrix]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hki hkj]
  ring

/-- For distinct indices `i ≠ j`, row-vector multiplication by `tTransformMatrix i j t` coincides
with `TauCeti.robinHood x i j ((1 - t) * (x i - x j))`. -/
theorem vecMul_tTransformMatrix_eq_robinHood (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (t : ℝ) :
    x ᵥ* tTransformMatrix i j t = TauCeti.robinHood x i j ((1 - t) * (x i - x j)) := by
  ext k
  by_cases hki : k = i
  · subst hki
    rw [vecMul_tTransformMatrix_apply_left, TauCeti.robinHood_apply_left x hij]
    ring
  · by_cases hkj : k = j
    · subst hkj
      rw [vecMul_tTransformMatrix_apply_right, TauCeti.robinHood_apply_right x hij]
      ring
    · rw [vecMul_tTransformMatrix_apply_of_ne x t hki hkj,
        TauCeti.robinHood_apply_of_ne x hki hkj]

/-- For `t ∈ [0, 1]`, `tTransformMatrix i j t` is doubly stochastic. -/
theorem tTransformMatrix_mem_doublyStochastic (i j : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tTransformMatrix i j t ∈ doublyStochastic ℝ (Fin n) :=
  convex_doublyStochastic (Submonoid.one_mem _) (swapPermMatrix_mem_doublyStochastic i j)
    ht0 (sub_nonneg.mpr ht1) (by ring)

/-- Every $T$-transform matrix is doubly stochastic. -/
theorem IsTTransformMatrix.mem_doublyStochastic {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsTTransformMatrix T) :
    T ∈ doublyStochastic ℝ (Fin n) := by
  rcases hT with ⟨i, j, t, _, ht0, ht1, rfl⟩
  exact tTransformMatrix_mem_doublyStochastic i j ht0 ht1.le

/-- Successive right multiplication of a row vector `y` by a list of matrices equals
`y ᵥ* L.prod`. -/
theorem vecMul_list_prod (y : Fin n → ℝ) (L : List (Matrix (Fin n) (Fin n) ℝ)) :
    y ᵥ* L.prod = L.foldl (fun v M ↦ v ᵥ* M) y := by
  induction L generalizing y with
  | nil => simp
  | cons M L ih =>
    rw [List.prod_cons, List.foldl_cons, ← vecMul_vecMul, ih]

/-- A vector `x` can be derived from `y` by successive applications of at most `bound`
$T$-transforms. -/
def DerivedByTTransforms (y x : Fin n → ℝ) (bound : ℕ) : Prop :=
  ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
    L.length ≤ bound ∧ (∀ T ∈ L, IsTTransformMatrix T) ∧ x = y ᵥ* L.prod

/-- Definitional expansion of `DerivedByTTransforms`. -/
theorem derivedByTTransforms_def (y x : Fin n → ℝ) (bound : ℕ) :
    DerivedByTTransforms y x bound ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length ≤ bound ∧ (∀ T ∈ L, IsTTransformMatrix T) ∧ x = y ᵥ* L.prod := by
  rfl

@[simp, grind =]
theorem derivedByTTransforms_iff {y x : Fin n → ℝ} {bound : ℕ} :
    DerivedByTTransforms y x bound ↔
      ∃ L : List (Matrix (Fin n) (Fin n) ℝ),
        L.length ≤ bound ∧ (∀ T ∈ L, IsTTransformMatrix T) ∧ x = y ᵥ* L.prod := by
  rfl

/-- Reflexivity of `DerivedByTTransforms` with `0` transforms. -/
theorem DerivedByTTransforms.refl (y : Fin n → ℝ) : DerivedByTTransforms y y 0 :=
  ⟨[], le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩

/-- Monotonicity of `DerivedByTTransforms` in the step bound. -/
theorem DerivedByTTransforms.mono {y x : Fin n → ℝ} {b₁ b₂ : ℕ}
    (h : DerivedByTTransforms y x b₁) (hb : b₁ ≤ b₂) :
    DerivedByTTransforms y x b₂ := by
  rcases h with ⟨L, hlen, hT, hx⟩
  exact ⟨L, hlen.trans hb, hT, hx⟩

/-- Transitivity of `DerivedByTTransforms` with additive step bounds. -/
theorem DerivedByTTransforms.trans {u v w : Fin n → ℝ} {b₁ b₂ : ℕ}
    (h₁ : DerivedByTTransforms u v b₁) (h₂ : DerivedByTTransforms v w b₂) :
    DerivedByTTransforms u w (b₁ + b₂) := by
  rcases h₁ with ⟨L₁, hlen₁, hT₁, rfl⟩
  rcases h₂ with ⟨L₂, hlen₂, hT₂, rfl⟩
  refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hlen₁ hlen₂
  · intro T hT
    rcases List.mem_append.mp hT with hM₁ | hM₂
    · exact hT₁ T hM₁
    · exact hT₂ T hM₂
  · rw [List.prod_append, ← vecMul_vecMul]

/-- Every vector derived from `y` by $T$-transforms is of the form `y ᵥ* P` for a doubly
stochastic matrix `P`. -/
theorem DerivedByTTransforms.exists_doublyStochastic {y x : Fin n → ℝ} {bound : ℕ}
    (h : DerivedByTTransforms y x bound) :
    ∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P := by
  rcases h with ⟨L, _, hT, rfl⟩
  refine ⟨L.prod, Submonoid.list_prod_mem _ fun T hTL ↦ (hT T hTL).mem_doublyStochastic, rfl⟩

private lemma derivedByTTransforms_one_of_isAntitoneRobinHoodStep {u v : Fin n → ℝ}
    (h : TauCeti.IsAntitoneRobinHoodStep u v) :
    DerivedByTTransforms u v 1 := by
  rcases eq_or_ne v u with rfl | hne
  · exact (DerivedByTTransforms.refl v).mono (Nat.zero_le 1)
  · rcases TauCeti.isAntitoneRobinHoodStep_iff.mp h with ⟨_, _, i, j, δ, hij, hδ0, hδle, hv⟩
    have hδne : δ ≠ 0 := by
      intro h0
      apply hne
      rw [hv, h0]
      ext k
      by_cases hki : k = i
      · subst hki; simp [TauCeti.robinHood_apply_left u hij.ne]
      · by_cases hkj : k = j
        · subst hkj; simp [TauCeti.robinHood_apply_right u hij.ne]
        · simp [TauCeti.robinHood_apply_of_ne u hki hkj]
    have hδpos : 0 < δ := lt_of_le_of_ne hδ0 hδne.symm
    have hdiff_pos : 0 < u i - u j := lt_of_lt_of_le hδpos hδle
    set t : ℝ := 1 - δ / (u i - u j)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (div_le_one_of_le₀ hδle hdiff_pos.le)
    have ht1 : t < 1 := sub_lt_self 1 (div_pos hδpos hdiff_pos)
    have htd : (1 - t) * (u i - u j) = δ := by
      dsimp [t]
      rw [sub_sub_cancel, div_mul_cancel₀ _ hdiff_pos.ne']
    refine ⟨[tTransformMatrix i j t], le_rfl, ?_, ?_⟩
    · intro T hT
      simp only [List.mem_singleton] at hT
      exact ⟨i, j, t, hij.ne, ht0, ht1, hT⟩
    · rw [List.prod_singleton, vecMul_tTransformMatrix_eq_robinHood u hij.ne t, htd, hv]

private lemma derivedByTTransforms_of_antitone_chain :
    ∀ (m : ℕ) (u : Fin (m + 1) → Fin n → ℝ),
      (∀ k : Fin m, TauCeti.IsAntitoneRobinHoodStep (u k.castSucc) (u k.succ)) →
      DerivedByTTransforms (u 0) (u (Fin.last m)) m := by
  intro m
  induction m with
  | zero =>
    intro u _
    exact DerivedByTTransforms.refl (u 0)
  | succ m ih =>
    intro u hstep
    have hinit : DerivedByTTransforms (u 0) (u (Fin.castSucc (Fin.last m))) m :=
      ih (fun k ↦ u k.castSucc) (fun k ↦ hstep k.castSucc)
    have hlast :
        DerivedByTTransforms (u (Fin.castSucc (Fin.last m))) (u (Fin.last (m + 1))) 1 := by
      simpa only [Fin.succ_last] using
        derivedByTTransforms_one_of_isAntitoneRobinHoodStep (hstep (Fin.last m))
    exact hinit.trans hlast

/-- If `x` and `y` are antitone and `TauCeti.MajorizedBy x y`, then `x` can be derived from `y`
by at most `n - 1` $T$-transforms. -/
theorem MajorizedBy.derivedByTTransforms_of_antitone {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hxy : TauCeti.MajorizedBy x y) :
    DerivedByTTransforms y x (n - 1) := by
  obtain ⟨m, u, hmn, hmlt, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy hx hy hxy
  have hchain := derivedByTTransforms_of_antitone_chain m u hustep
  rw [hu0, hulast] at hchain
  refine hchain.mono ?_
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · omega
  · have := hmlt hnpos
    omega

/-- **Equivalence of majorization, doubly stochastic multiplication, and $T$-transforms**
(stated with `PrefixMajorizedBy` on antitone vectors `x, y : Fin n → ℝ`):
`(1) PrefixMajorizedBy x y`, `(2) ∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P`, and
`(3) DerivedByTTransforms y x (n - 1)` are mutually equivalent. -/
theorem theorem_equivalence_T {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y) :
    (PrefixMajorizedBy x y ↔ ∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P) ∧
      ((∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P) ↔ DerivedByTTransforms y x (n - 1)) ∧
      (PrefixMajorizedBy x y ↔ DerivedByTTransforms y x (n - 1)) := by
  have h12 : PrefixMajorizedBy x y ↔ ∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P := by
    rw [prefixMajorizedBy_iff_majorizedBy_of_antitone hx hy,
      exists_doublyStochastic_vecMul_iff_mulVec,
      TauCeti.majorizedBy_iff_exists_doublyStochastic]
  have h13 : PrefixMajorizedBy x y ↔ DerivedByTTransforms y x (n - 1) := by
    refine ⟨fun h ↦ ?_, fun h ↦ h12.mpr h.exists_doublyStochastic⟩
    exact MajorizedBy.derivedByTTransforms_of_antitone hx hy
      ((prefixMajorizedBy_iff_majorizedBy_of_antitone hx hy).mp h)
  exact ⟨h12, h12.symm.trans h13, h13⟩

/-- **Equivalence of majorization, doubly stochastic multiplication, and $T$-transforms**
(stated with `TauCeti.MajorizedBy` on antitone vectors `x, y : Fin n → ℝ`). -/
theorem theorem_equivalence_T_majorizedBy {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y) :
    (TauCeti.MajorizedBy x y ↔ ∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P) ∧
      ((∃ P ∈ doublyStochastic ℝ (Fin n), x = y ᵥ* P) ↔ DerivedByTTransforms y x (n - 1)) ∧
      (TauCeti.MajorizedBy x y ↔ DerivedByTTransforms y x (n - 1)) := by
  simpa only [← prefixMajorizedBy_iff_majorizedBy_of_antitone hx hy] using
    theorem_equivalence_T hx hy

end Preliminaries

end Papers.arxiv_2405_07787
