module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas El Hachimi, Khalide Jbilou, Ahmed
   Ratnani, "Non-negative Einstein tensor factorization for unmixing hyperspectral images",
   arXiv:2406.11471 (v1), https://arxiv.org/abs/2406.11471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.11471/README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2406_11471.Preliminaries
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Non-Negative Einstein Tensor Factorization and Cone-Simplex Geometry

This module formalizes exact non-negative Einstein tensor factorization (ENTF), the Einstein
non-negative rank, cone and simplex geometry for mode-split tensors, slice $\ell_1$-normalization,
affine dimension formulas, exactness for rank at most two, minimal-rank factor properties, and
algebraic properties of the Einstein non-negative rank under standard Lean axioms for
`arXiv:2406.11471v1`.

## Main declarations

- `Papers.«arxiv-2406.11471».IsExactENTF`, `Papers.«arxiv-2406.11471».einsteinNonnegRank`:
  exact size-`r` non-negative Einstein tensor factorization and Einstein non-negative rank, with
  attainment and sharp upper and lower rank bounds.
- `Papers.«arxiv-2406.11471».einsteinContractRight`, `Papers.«arxiv-2406.11471».tensorOnesSum`,
  `Papers.«arxiv-2406.11471».tensorCone`, `Papers.«arxiv-2406.11471».tensorIm`,
  `Papers.«arxiv-2406.11471».tensorImSubmodule`, `Papers.«arxiv-2406.11471».unitSimplex`,
  `Papers.«arxiv-2406.11471».tensorConv`, `Papers.«arxiv-2406.11471».tensorAff`: right mode-group
  contraction, entry sum, and the five geometric spaces associated with a mode-split tensor.
- `Papers.«arxiv-2406.11471».tensorL1Norm`, `Papers.«arxiv-2406.11471».sliceNormDiag`,
  `Papers.«arxiv-2406.11471».thetaTensor`: $\ell_1$ norm, diagonal right-slice normalizer, simplex
  rescaling operator, and cone / convex-hull inclusion equivalences.
- `Papers.«arxiv-2406.11471».finrank_vectorSpan_tensorConv_thetaTensor`,
  `Papers.«arxiv-2406.11471».finrank_vectorSpan_tensorIm_inter_unitSimplex`,
  `Papers.«arxiv-2406.11471».einsteinNonnegRank_eq_of_einsteinRank_eq_two`: affine dimension
  formulas and equality of Einstein rank and Einstein non-negative rank in the rank-`2` case.
- `Papers.«arxiv-2406.11471».einsteinRank_left_eq_of_isExactENTF`,
  `Papers.«arxiv-2406.11471».tensorIm_left_eq_of_isExactENTF`,
  `Papers.«arxiv-2406.11471».einsteinNonnegRank_einsteinTranspose`,
  `Papers.«arxiv-2406.11471».einsteinNonnegRank_add_le`,
  `Papers.«arxiv-2406.11471».einsteinNonnegRank_eq_einsteinRank_of_le_two`,
  `Papers.«arxiv-2406.11471».einsteinNonnegRank_eq_einsteinRank_of_nonnegRank_le_two_or_min_eq`:
  minimal-rank factor invariance and properties of the Einstein non-negative rank.

## Source correspondence

- Section 3, Definitions 3.1–3.2 and rank bounds (lines 290–310): `IsExactENTF`,
  `isExactENTF_iff_sum_tensorOuterProd`, `einsteinNonnegRank`, `einsteinRank_le_einsteinNonnegRank`,
  `einsteinNonnegRank_le_min`.
- Section 3, Definition 3.3 and cone / simplex characterizations (lines 312–378):
  `tensorCone`, `tensorIm`, `tensorConv`, `unitSimplex`, `tensorAff`,
  `exists_isExactENTF_iff_tensorCone_subset`, `sliceNormDiag`, `thetaTensor`,
  `tensorCone_subset_iff_tensorConv_thetaTensor_subset`.
- Section 3, Lemma 3.4 and Theorem 3.5 (lines 381–396):
  `finrank_vectorSpan_tensorConv_thetaTensor`, `finrank_vectorSpan_tensorIm_inter_unitSimplex`,
  `einsteinNonnegRank_eq_of_einsteinRank_eq_two`.
- Section 3, Lemma 3.6 and Theorem 3.8 (lines 398–415, 428–461):
  `einsteinRank_left_eq_of_isExactENTF`, `tensorIm_left_eq_of_isExactENTF`,
  `einsteinNonnegRank_einsteinTranspose`, `einsteinNonnegRank_add_le`,
  `einsteinNonnegRank_eq_einsteinRank_of_nonnegRank_le_two_or_min_eq`.
-/

@[expose] public section
open scoped Matrix

namespace Papers.arxiv_2406_11471

/-! ### 1. Exact ENTF and Einstein Non-Negative Rank -/

section ExactENTF
variable {N M r : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Exact non-negative Einstein tensor factorization (ENTF) of size `r`: non-negative factors
`X : Tensor (Fin.append I ![r])` and `Y : Tensor (Fin.append ![r] J)` with `A = X *_1 Y`. -/
def IsExactENTF (A : Tensor (Fin.append I J)) (X : Tensor (Fin.append I ![r]))
    (Y : Tensor (Fin.append ![r] J)) : Prop :=
  0 ≤ X ∧ 0 ≤ Y ∧ A = einsteinProd X Y

theorem isExactENTF_def (A : Tensor (Fin.append I J)) (X : Tensor (Fin.append I ![r]))
    (Y : Tensor (Fin.append ![r] J)) :
    IsExactENTF A X Y = (0 ≤ X ∧ 0 ≤ Y ∧ A = einsteinProd X Y) := rfl
@[simp, grind =] theorem isExactENTF_iff {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} :
    IsExactENTF A X Y ↔ 0 ≤ X ∧ 0 ≤ Y ∧ A = einsteinProd X Y := Iff.rfl
theorem IsExactENTF.nonneg_left {A : Tensor (Fin.append I J)} {X : Tensor (Fin.append I ![r])}
    {Y : Tensor (Fin.append ![r] J)} (h : IsExactENTF A X Y) : 0 ≤ X := h.1
theorem IsExactENTF.nonneg_right {A : Tensor (Fin.append I J)} {X : Tensor (Fin.append I ![r])}
    {Y : Tensor (Fin.append ![r] J)} (h : IsExactENTF A X Y) : 0 ≤ Y := h.2.1
theorem IsExactENTF.eq_einsteinProd {A : Tensor (Fin.append I J)} {X : Tensor (Fin.append I ![r])}
    {Y : Tensor (Fin.append ![r] J)} (h : IsExactENTF A X Y) : A = einsteinProd X Y := h.2.2
theorem IsExactENTF.nonneg {A : Tensor (Fin.append I J)} {X : Tensor (Fin.append I ![r])}
    {Y : Tensor (Fin.append ![r] J)} (h : IsExactENTF A X Y) : 0 ≤ A :=
  h.2.2 ▸ einsteinProd_nonneg h.1 h.2.1

/-- Characterization of an exact size-`r` ENTF as a sum of `r` outer products of corresponding
non-negative slices of `X` and `Y`. -/
theorem isExactENTF_iff_sum_tensorOuterProd {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} :
    IsExactENTF A X Y ↔ 0 ≤ X ∧ 0 ≤ Y ∧
      A = ∑ k : Fin r, tensorOuterProd (rightSlice X ((singleIdxEquiv r).symm k))
        (leftSlice Y ((singleIdxEquiv r).symm k)) := by
  rw [isExactENTF_iff, einsteinProd_eq_sum_tensorOuterProd]

/-- Einstein transpose of an exact size-`r` ENTF swaps the two non-negative factors in reverse
order. -/
theorem IsExactENTF.einsteinTranspose {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} (h : IsExactENTF A X Y) :
    IsExactENTF (einsteinTranspose A) (einsteinTranspose Y) (einsteinTranspose X) :=
  ⟨einsteinTranspose_nonneg_iff.mpr h.2.1, einsteinTranspose_nonneg_iff.mpr h.1,
    by rw [h.2.2, einsteinTranspose_einsteinProd]⟩

/-- Einstein non-negative rank `\mathrm{rank}_+(A)` of a mode-split tensor `A`, defined as the
smallest factorization size `r` admitting an exact `r`-ENTF. -/
noncomputable def einsteinNonnegRank (A : Tensor (Fin.append I J)) : ℕ :=
  sInf {r : ℕ | ∃ (X : Tensor (Fin.append I ![r])) (Y : Tensor (Fin.append ![r] J)),
    IsExactENTF A X Y}

theorem einsteinNonnegRank_def (A : Tensor (Fin.append I J)) :
    einsteinNonnegRank A = sInf {r : ℕ | ∃ (X : Tensor (Fin.append I ![r]))
      (Y : Tensor (Fin.append ![r] J)), IsExactENTF A X Y} := rfl

/-- Every non-negative tensor `A : Tensor (Fin.append I J)` admits an exact ENTF of size
`∏ k : Fin N, I k` via the left lexicographical identity factorization. -/
theorem exists_isExactENTF_left_card {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) :
    ∃ (X : Tensor (Fin.append I ![∏ k : Fin N, I k]))
      (Y : Tensor (Fin.append ![∏ k : Fin N, I k] J)), IsExactENTF A X Y := by
  let c := ∏ k : Fin N, I k
  let X : Tensor (Fin.append I ![c]) := fun idx ↦
    let p := splitIdxEquiv I ![c] idx; if lexIdxEquiv I p.1 = singleIdxEquiv c p.2 then 1 else 0
  let Y : Tensor (Fin.append ![c] J) := fun idx ↦
    let p := splitIdxEquiv ![c] J idx; A (joinIdx ((lexIdxEquiv I).symm (singleIdxEquiv c p.1)) p.2)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro _ _
    dsimp only [X]; split_ifs <;> norm_num
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro m j; exact hA _
  · refine tensor_ext_joinIdx fun i j ↦ ?_
    rw [einsteinProd_apply_joinIdx, ← (singleIdxEquiv c).symm.sum_comp]
    have hterm : ∀ k : Fin c,
        X (joinIdx i ((singleIdxEquiv c).symm k)) * Y (joinIdx ((singleIdxEquiv c).symm k) j) =
        if lexIdxEquiv I i = k then A (joinIdx ((lexIdxEquiv I).symm k) j) else 0 := by
      intro k; dsimp only [X, Y]
      rw [splitIdxEquiv_joinIdx, splitIdxEquiv_joinIdx, Equiv.apply_symm_apply]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp

/-- Every non-negative tensor `A : Tensor (Fin.append I J)` admits an exact ENTF of size
`∏ k : Fin M, J k` via the right lexicographical identity factorization. -/
theorem exists_isExactENTF_right_card {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) :
    ∃ (X : Tensor (Fin.append I ![∏ k : Fin M, J k]))
      (Y : Tensor (Fin.append ![∏ k : Fin M, J k] J)), IsExactENTF A X Y := by
  obtain ⟨X', Y', hXY'⟩ := exists_isExactENTF_left_card (einsteinTranspose_nonneg_iff.mpr hA)
  exact ⟨einsteinTranspose Y', einsteinTranspose X', by simpa using hXY'.einsteinTranspose⟩

/-- Any exact `r`-ENTF of `A` bounds `einsteinNonnegRank A` from above by `r`. -/
theorem einsteinNonnegRank_le_of_isExactENTF {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)} (h : IsExactENTF A X Y) :
    einsteinNonnegRank A ≤ r := Nat.sInf_le ⟨X, Y, h⟩

/-- Every non-negative tensor `A` admits an exact ENTF achieving `r = einsteinNonnegRank A`. -/
theorem exists_isExactENTF_einsteinNonnegRank {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) :
    ∃ (X : Tensor (Fin.append I ![einsteinNonnegRank A]))
      (Y : Tensor (Fin.append ![einsteinNonnegRank A] J)), IsExactENTF A X Y := by
  let S : Set ℕ := {r : ℕ | ∃ (X : Tensor (Fin.append I ![r]))
    (Y : Tensor (Fin.append ![r] J)), IsExactENTF A X Y}
  exact Nat.sInf_mem (s := S) ⟨∏ k : Fin N, I k, exists_isExactENTF_left_card hA⟩

@[simp] theorem einsteinNonnegRank_zero :
    einsteinNonnegRank (0 : Tensor (Fin.append I J)) = 0 :=
  Nat.eq_zero_of_le_zero <| einsteinNonnegRank_le_of_isExactENTF (r := 0)
    (X := 0) (Y := 0) ⟨le_rfl, le_rfl, by simp⟩

theorem einsteinNonnegRank_eq_zero_iff {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) :
    einsteinNonnegRank A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ einsteinNonnegRank_zero⟩
  obtain ⟨X, Y, _, _, hEq⟩ := exists_isExactENTF_einsteinNonnegRank hA
  have hempty : IsEmpty (MultiIdx ![einsteinNonnegRank A]) := ⟨fun m ↦ (h0 ▸ m 0).elim0⟩
  exact tensor_ext_joinIdx fun i j ↦
    (congrFun hEq (joinIdx i j)).trans (by rw [einsteinProd_apply_joinIdx]; simp)

/-- The Einstein rank of a non-negative tensor never exceeds its Einstein non-negative rank:
`\mathrm{rank}(A) ≤ \mathrm{rank}_+(A)`. -/
theorem einsteinRank_le_einsteinNonnegRank {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) :
    einsteinRank A ≤ einsteinNonnegRank A := by
  obtain ⟨X, Y, _, _, hEq⟩ := exists_isExactENTF_einsteinNonnegRank hA
  calc
    einsteinRank A = einsteinRank (einsteinProd X Y) := congrArg einsteinRank hEq
    _ ≤ einsteinRank X := einsteinRank_einsteinProd_le_left X Y
    _ ≤ min (∏ a : Fin N, I a) (∏ b : Fin 1, ![einsteinNonnegRank A] b) := einsteinRank_le_min X
    _ ≤ ∏ b : Fin 1, ![einsteinNonnegRank A] b := min_le_right _ _
    _ = einsteinNonnegRank A := by simp

/-- The Einstein non-negative rank of a non-negative tensor is bounded above by
`min (∏ a, I a) (∏ b, J b)`. -/
theorem einsteinNonnegRank_le_min {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) :
    einsteinNonnegRank A ≤ min (∏ a : Fin N, I a) (∏ b : Fin M, J b) := by
  obtain ⟨_, _, hL⟩ := exists_isExactENTF_left_card hA
  obtain ⟨_, _, hR⟩ := exists_isExactENTF_right_card hA
  exact le_min (einsteinNonnegRank_le_of_isExactENTF hL) (einsteinNonnegRank_le_of_isExactENTF hR)
end ExactENTF

/-! ### 2. Geometric Spaces and Cone / Simplex Inclusion Characterizations -/

section GeometricSpaces
variable {d N M K : ℕ} {D : Fin d → ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ} {L : Fin K → ℕ}

/-- Right mode-group Einstein contraction `A *_M Y : Tensor I` of `A : Tensor (Fin.append I J)`
with `Y : Tensor J`. -/
def einsteinContractRight (A : Tensor (Fin.append I J)) (Y : Tensor J) : Tensor I :=
  fun i ↦ ∑ j : MultiIdx J, A (joinIdx i j) * Y j

theorem einsteinContractRight_def (A : Tensor (Fin.append I J)) (Y : Tensor J) :
    einsteinContractRight A Y = fun i ↦ ∑ j : MultiIdx J, A (joinIdx i j) * Y j := rfl
@[simp, grind =] theorem einsteinContractRight_apply (A : Tensor (Fin.append I J)) (Y : Tensor J)
    (i : MultiIdx I) :
    einsteinContractRight A Y i = ∑ j : MultiIdx J, A (joinIdx i j) * Y j := rfl
theorem einsteinContractRight_eq_mulVec (A : Tensor (Fin.append I J)) (Y : Tensor J) :
    einsteinContractRight A Y = (unfoldMat A).mulVec Y := rfl
theorem unfoldMat_mulVec_eq_einsteinContractRight (A : Tensor (Fin.append I J)) (Y : Tensor J) :
    (unfoldMat A).mulVec Y = einsteinContractRight A Y := rfl

/-- Bundled linear map `Y ↦ einsteinContractRight A Y`. -/
def einsteinContractRightLin (A : Tensor (Fin.append I J)) : Tensor J →ₗ[ℝ] Tensor I :=
  (unfoldMat A).mulVecLin

@[simp] theorem einsteinContractRightLin_apply (A : Tensor (Fin.append I J)) (Y : Tensor J) :
    einsteinContractRightLin A Y = einsteinContractRight A Y := rfl
@[simp] theorem einsteinContractRight_zero_left (Y : Tensor J) :
    einsteinContractRight (0 : Tensor (Fin.append I J)) Y = 0 := by ext; simp
@[simp] theorem einsteinContractRight_zero_right (A : Tensor (Fin.append I J)) :
    einsteinContractRight A 0 = 0 := by ext; simp
theorem einsteinContractRight_add_left (A₁ A₂ : Tensor (Fin.append I J)) (Y : Tensor J) :
    einsteinContractRight (A₁ + A₂) Y =
      einsteinContractRight A₁ Y + einsteinContractRight A₂ Y := by
  ext; simp [add_mul, Finset.sum_add_distrib]
theorem einsteinContractRight_add_right (A : Tensor (Fin.append I J)) (Y₁ Y₂ : Tensor J) :
    einsteinContractRight A (Y₁ + Y₂) =
      einsteinContractRight A Y₁ + einsteinContractRight A Y₂ :=
  (einsteinContractRightLin A).map_add Y₁ Y₂
theorem einsteinContractRight_sub_right (A : Tensor (Fin.append I J)) (Y₁ Y₂ : Tensor J) :
    einsteinContractRight A (Y₁ - Y₂) =
      einsteinContractRight A Y₁ - einsteinContractRight A Y₂ :=
  (einsteinContractRightLin A).map_sub Y₁ Y₂
@[simp] theorem einsteinContractRight_smul_left (c : ℝ) (A : Tensor (Fin.append I J))
    (Y : Tensor J) :
    einsteinContractRight (c • A) Y = c • einsteinContractRight A Y := by
  ext; simp [mul_assoc, Finset.mul_sum]
@[simp] theorem einsteinContractRight_smul_right (A : Tensor (Fin.append I J)) (c : ℝ)
    (Y : Tensor J) :
    einsteinContractRight A (c • Y) = c • einsteinContractRight A Y :=
  (einsteinContractRightLin A).map_smul c Y
theorem einsteinContractRight_nonneg {A : Tensor (Fin.append I J)} {Y : Tensor J}
    (hA : 0 ≤ A) (hY : 0 ≤ Y) : 0 ≤ einsteinContractRight A Y :=
  fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA (joinIdx i j)) (hY j)

/-- Associativity between `einsteinProd` and `einsteinContractRight`. -/
theorem einsteinContractRight_einsteinProd (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) (Z : Tensor L) :
    einsteinContractRight (einsteinProd A B) Z =
      einsteinContractRight A (einsteinContractRight B Z) := by
  rw [einsteinContractRight_eq_mulVec, unfoldMat_einsteinProd, ← Matrix.mulVec_mulVec]; rfl

theorem rightSlice_einsteinProd (A : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L))
    (l : MultiIdx L) :
    rightSlice (einsteinProd A B) l = einsteinContractRight A (rightSlice B l) := by ext i; simp
theorem einsteinContractRight_eq_sum_rightSlice (A : Tensor (Fin.append I J)) (Y : Tensor J) :
    einsteinContractRight A Y = ∑ j : MultiIdx J, Y j • rightSlice A j := by
  ext i; simp [Finset.sum_apply, mul_comm]
theorem einsteinContractRight_single [DecidableEq (MultiIdx J)] (A : Tensor (Fin.append I J))
    (j : MultiIdx J) (c : ℝ) :
    einsteinContractRight A (Pi.single j c) = c • rightSlice A j := by
  ext i; simp [Pi.single_apply, mul_comm]

/-- Sum of all entries of a tensor `Y : Tensor J`, equal to `\mathbf{1}_J *_M Y`. -/
def tensorOnesSum (Y : Tensor J) : ℝ := ∑ j : MultiIdx J, Y j

theorem tensorOnesSum_def (Y : Tensor J) : tensorOnesSum Y = ∑ j : MultiIdx J, Y j := rfl
theorem tensorOnesSum_eq_tensorInner_one (Y : Tensor J) :
    tensorOnesSum Y = tensorInner (1 : Tensor J) Y := by simp [tensorOnesSum_def, tensorInner_def]
theorem einsteinContractRight_ones_tensorOuterProd (Y : Tensor J) :
    einsteinContractRight (tensorOuterProd (1 : Tensor I) (1 : Tensor J)) Y =
      tensorOnesSum Y • (1 : Tensor I) := by ext i; simp [tensorOnesSum_def]

/-- Bundled linear functional summing all entries of `Tensor J`. -/
def tensorOnesSumLin (J : Fin M → ℕ) : Tensor J →ₗ[ℝ] ℝ where
  toFun := tensorOnesSum
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c _ := by simp [tensorOnesSum_def, Finset.mul_sum]

@[simp] theorem tensorOnesSumLin_apply (Y : Tensor J) :
    tensorOnesSumLin J Y = tensorOnesSum Y := rfl
@[simp] theorem tensorOnesSum_zero : tensorOnesSum (0 : Tensor J) = 0 := by simp [tensorOnesSum_def]
theorem tensorOnesSum_add (Y₁ Y₂ : Tensor J) :
    tensorOnesSum (Y₁ + Y₂) = tensorOnesSum Y₁ + tensorOnesSum Y₂ :=
  (tensorOnesSumLin J).map_add Y₁ Y₂
theorem tensorOnesSum_sub (Y₁ Y₂ : Tensor J) :
    tensorOnesSum (Y₁ - Y₂) = tensorOnesSum Y₁ - tensorOnesSum Y₂ :=
  (tensorOnesSumLin J).map_sub Y₁ Y₂
@[simp] theorem tensorOnesSum_smul (c : ℝ) (Y : Tensor J) :
    tensorOnesSum (c • Y) = c * tensorOnesSum Y := (tensorOnesSumLin J).map_smul c Y
theorem tensorOnesSum_nonneg {Y : Tensor J} (hY : 0 ≤ Y) : 0 ≤ tensorOnesSum Y :=
  Finset.sum_nonneg fun j _ ↦ hY j
theorem tensorOnesSum_einsteinContractRight (A : Tensor (Fin.append I J)) (Y : Tensor J) :
    tensorOnesSum (einsteinContractRight A Y) =
      ∑ j : MultiIdx J, tensorOnesSum (rightSlice A j) * Y j := by
  simp only [tensorOnesSum_def, einsteinContractRight_apply, rightSlice_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Convex cone `\mathrm{cone}(A) = \{A *_M Y \mid Y ≥ 0\} ⊆ Tensor I` generated by `A`. -/
def tensorCone (A : Tensor (Fin.append I J)) : Set (Tensor I) :=
  {X | ∃ Y : Tensor J, 0 ≤ Y ∧ X = einsteinContractRight A Y}

theorem tensorCone_def (A : Tensor (Fin.append I J)) :
    tensorCone A = {X | ∃ Y : Tensor J, 0 ≤ Y ∧ X = einsteinContractRight A Y} := rfl
@[simp, grind =] theorem mem_tensorCone_iff {A : Tensor (Fin.append I J)} {X : Tensor I} :
    X ∈ tensorCone A ↔ ∃ Y : Tensor J, 0 ≤ Y ∧ X = einsteinContractRight A Y := Iff.rfl
theorem zero_mem_tensorCone (A : Tensor (Fin.append I J)) : (0 : Tensor I) ∈ tensorCone A :=
  ⟨0, le_rfl, by simp⟩
theorem rightSlice_mem_tensorCone (A : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice A j ∈ tensorCone A := by
  classical
  refine ⟨Pi.single j 1, fun j' ↦ ?_, by simp [einsteinContractRight_single]⟩
  by_cases h : j' = j <;> simp [h]
theorem add_mem_tensorCone {A : Tensor (Fin.append I J)} {X₁ X₂ : Tensor I}
    (h₁ : X₁ ∈ tensorCone A) (h₂ : X₂ ∈ tensorCone A) : X₁ + X₂ ∈ tensorCone A := by
  rcases h₁ with ⟨Y₁, hY₁, rfl⟩; rcases h₂ with ⟨Y₂, hY₂, rfl⟩
  exact ⟨Y₁ + Y₂, add_nonneg hY₁ hY₂, (einsteinContractRight_add_right A Y₁ Y₂).symm⟩
theorem smul_mem_tensorCone {A : Tensor (Fin.append I J)} {c : ℝ} (hc : 0 ≤ c) {X : Tensor I}
    (hX : X ∈ tensorCone A) : c • X ∈ tensorCone A := by
  rcases hX with ⟨Y, hY, rfl⟩
  exact ⟨c • Y, smul_nonneg hc hY, (einsteinContractRight_smul_right A c Y).symm⟩
theorem convex_tensorCone (A : Tensor (Fin.append I J)) : Convex ℝ (tensorCone A) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ add_mem_tensorCone (smul_mem_tensorCone ha h₁)
    (smul_mem_tensorCone hb h₂)

/-- Linear image `\mathrm{Im}(A) = \{A *_M Y \mid Y : Tensor J\} ⊆ Tensor I` of `A`. -/
def tensorIm (A : Tensor (Fin.append I J)) : Set (Tensor I) :=
  {X | ∃ Y : Tensor J, X = einsteinContractRight A Y}

theorem tensorIm_def (A : Tensor (Fin.append I J)) :
    tensorIm A = {X | ∃ Y : Tensor J, X = einsteinContractRight A Y} := rfl
@[simp, grind =] theorem mem_tensorIm_iff {A : Tensor (Fin.append I J)} {X : Tensor I} :
    X ∈ tensorIm A ↔ ∃ Y : Tensor J, X = einsteinContractRight A Y := Iff.rfl

/-- Submodule of `Tensor I` spanned by the image of `A` under right contraction. -/
def tensorImSubmodule (A : Tensor (Fin.append I J)) : Submodule ℝ (Tensor I) :=
  LinearMap.range (unfoldMat A).mulVecLin

theorem tensorImSubmodule_def (A : Tensor (Fin.append I J)) :
    tensorImSubmodule A = LinearMap.range (unfoldMat A).mulVecLin := rfl
@[simp] theorem coe_tensorImSubmodule (A : Tensor (Fin.append I J)) :
    (tensorImSubmodule A : Set (Tensor I)) = tensorIm A := by
  ext X; simp only [tensorImSubmodule_def, SetLike.mem_coe, LinearMap.mem_range,
    Matrix.mulVecLin_apply, unfoldMat_mulVec_eq_einsteinContractRight, mem_tensorIm_iff, eq_comm]
@[simp] theorem mem_tensorImSubmodule_iff {A : Tensor (Fin.append I J)} {X : Tensor I} :
    X ∈ tensorImSubmodule A ↔ X ∈ tensorIm A := by rw [← SetLike.mem_coe, coe_tensorImSubmodule]
@[simp] theorem finrank_tensorImSubmodule (A : Tensor (Fin.append I J)) :
    Module.finrank ℝ (tensorImSubmodule A) = einsteinRank A := by
  rw [einsteinRank_def, Matrix.rank, tensorImSubmodule_def]
theorem rightSlice_mem_tensorIm (A : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice A j ∈ tensorIm A := let ⟨Y, _, hY⟩ := rightSlice_mem_tensorCone A j; ⟨Y, hY⟩
theorem tensorCone_subset_tensorIm (A : Tensor (Fin.append I J)) :
    tensorCone A ⊆ tensorIm A := fun _ ⟨Y, _, hY⟩ ↦ ⟨Y, hY⟩
theorem tensorImSubmodule_eq_span_range_rightSlice (A : Tensor (Fin.append I J)) :
    tensorImSubmodule A = Submodule.span ℝ (Set.range (rightSlice A)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨j, h⟩ ↦
    h ▸ mem_tensorImSubmodule_iff.mpr (rightSlice_mem_tensorIm A j))
  rintro X ⟨Y, rfl⟩; change einsteinContractRight A Y ∈ _
  rw [einsteinContractRight_eq_sum_rightSlice]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Unit simplex `Δ_I = \{X ≥ 0 \mid \mathbf{1}_I *_N X = 1\}` in `Tensor I`. -/
def unitSimplex (I : Fin N → ℕ) : Set (Tensor I) := {X | 0 ≤ X ∧ tensorOnesSum X = 1}

theorem unitSimplex_def (I : Fin N → ℕ) : unitSimplex I = {X | 0 ≤ X ∧ tensorOnesSum X = 1} := rfl
@[simp, grind =] theorem mem_unitSimplex_iff {X : Tensor I} :
    X ∈ unitSimplex I ↔ 0 ≤ X ∧ tensorOnesSum X = 1 := Iff.rfl
theorem ne_zero_of_mem_unitSimplex {X : Tensor I} (hX : X ∈ unitSimplex I) : X ≠ 0 := by
  intro h0; have := hX.2; simp [h0] at this
theorem single_one_mem_unitSimplex [DecidableEq (MultiIdx I)] (i : MultiIdx I) :
    Pi.single i (1 : ℝ) ∈ unitSimplex I := by
  refine ⟨fun i' ↦ ?_, by simp [tensorOnesSum_def]⟩; by_cases h : i' = i <;> simp [h]
theorem convex_unitSimplex (I : Fin N → ℕ) : Convex ℝ (unitSimplex I) := by
  rintro X₁ ⟨h₁, hs₁⟩ X₂ ⟨h₂, hs₂⟩ a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha h₁) (smul_nonneg hb h₂), ?_⟩
  rw [tensorOnesSum_add, tensorOnesSum_smul, tensorOnesSum_smul, hs₁, hs₂, mul_one, mul_one, hab]

/-- Convex hull `\mathrm{conv}(A) = \{A *_M Y \mid Y ∈ Δ_J\} ⊆ Tensor I` of the right slices of
`A`. -/
def tensorConv (A : Tensor (Fin.append I J)) : Set (Tensor I) :=
  {X | ∃ Y ∈ unitSimplex J, X = einsteinContractRight A Y}

theorem tensorConv_def (A : Tensor (Fin.append I J)) :
    tensorConv A = {X | ∃ Y ∈ unitSimplex J, X = einsteinContractRight A Y} := rfl
@[simp, grind =] theorem mem_tensorConv_iff {A : Tensor (Fin.append I J)} {X : Tensor I} :
    X ∈ tensorConv A ↔ ∃ Y ∈ unitSimplex J, X = einsteinContractRight A Y := Iff.rfl
theorem rightSlice_mem_tensorConv (A : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice A j ∈ tensorConv A := by
  classical
  exact ⟨Pi.single j 1, single_one_mem_unitSimplex j, by simp [einsteinContractRight_single]⟩
theorem tensorConv_subset_tensorCone (A : Tensor (Fin.append I J)) :
    tensorConv A ⊆ tensorCone A := fun _ ⟨Y, hY, hEq⟩ ↦ ⟨Y, hY.1, hEq⟩
theorem convex_tensorConv (A : Tensor (Fin.append I J)) : Convex ℝ (tensorConv A) := by
  rintro _ ⟨Y₁, hY₁, rfl⟩ _ ⟨Y₂, hY₂, rfl⟩ a b ha hb hab
  refine ⟨a • Y₁ + b • Y₂, convex_unitSimplex J hY₁ hY₂ ha hb hab, ?_⟩
  rw [einsteinContractRight_add_right, einsteinContractRight_smul_right,
    einsteinContractRight_smul_right]

/-- Identification of `tensorConv A` with the Euclidean convex hull of the right slices of `A`. -/
theorem tensorConv_eq_convexHull_range_rightSlice (A : Tensor (Fin.append I J)) :
    tensorConv A = convexHull ℝ (Set.range (rightSlice A)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨Y, ⟨hY₀, hY₁⟩, rfl⟩; rw [einsteinContractRight_eq_sum_rightSlice]
    exact (convex_convexHull ℝ (Set.range (rightSlice A))).sum_mem
      (fun j _ ↦ hY₀ j) hY₁ (fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩)
  · exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact rightSlice_mem_tensorConv A j)
      (convex_tensorConv A)

/-- Affine hull `\mathrm{aff}(A) = \{A *_M Y \mid \mathbf{1}_J *_M Y = 1\} ⊆ Tensor I` of the
right slices of `A`. -/
def tensorAff (A : Tensor (Fin.append I J)) : Set (Tensor I) :=
  {X | ∃ Y : Tensor J, tensorOnesSum Y = 1 ∧ X = einsteinContractRight A Y}

theorem tensorAff_def (A : Tensor (Fin.append I J)) :
    tensorAff A = {X | ∃ Y : Tensor J, tensorOnesSum Y = 1 ∧ X = einsteinContractRight A Y} := rfl
@[simp, grind =] theorem mem_tensorAff_iff {A : Tensor (Fin.append I J)} {X : Tensor I} :
    X ∈ tensorAff A ↔ ∃ Y : Tensor J, tensorOnesSum Y = 1 ∧ X = einsteinContractRight A Y := Iff.rfl
theorem rightSlice_mem_tensorAff (A : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice A j ∈ tensorAff A :=
  let ⟨Y, hY, hEq⟩ := rightSlice_mem_tensorConv A j; ⟨Y, hY.2, hEq⟩
theorem tensorConv_subset_tensorAff (A : Tensor (Fin.append I J)) :
    tensorConv A ⊆ tensorAff A := fun _ ⟨Y, hY, hEq⟩ ↦ ⟨Y, hY.2, hEq⟩

/-- Identification of `tensorAff A` with the affine span of the right slices of `A`. -/
theorem tensorAff_eq_affineSpan_range_rightSlice (A : Tensor (Fin.append I J)) :
    tensorAff A = (affineSpan ℝ (Set.range (rightSlice A)) : Set (Tensor I)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨Y, hY₁, rfl⟩
    have hcomb : Finset.univ.affineCombination ℝ (rightSlice A) Y = einsteinContractRight A Y := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hY₁,
        einsteinContractRight_eq_sum_rightSlice]
    exact hcomb ▸ affineCombination_mem_affineSpan hY₁ (rightSlice A)
  · let S : AffineSubspace ℝ (Tensor I) :=
      { carrier := tensorAff A
        smul_vsub_vadd_mem' := by
          rintro c _ _ _ ⟨Y₁, h₁, rfl⟩ ⟨Y₂, h₂, rfl⟩ ⟨Y₃, h₃, rfl⟩
          refine ⟨c • (Y₁ - Y₂) + Y₃, ?_, ?_⟩
          · rw [tensorOnesSum_add, tensorOnesSum_smul, tensorOnesSum_sub, h₁, h₂, h₃]; ring
          · simp [vsub_eq_sub, vadd_eq_add, einsteinContractRight_add_right,
              einsteinContractRight_sub_right] }
    exact (affineSpan_le (Q := S)).mpr fun _ ⟨j, h⟩ ↦ h ▸ rightSlice_mem_tensorAff A j

/-- Geometric cone characterization of exact ENTF: for `0 ≤ X`, `A` admits a non-negative right
factor `Y` with `A = X *_1 Y` if and only if `\mathrm{cone}(A) ⊆ \mathrm{cone}(X)`. -/
theorem exists_isExactENTF_iff_tensorCone_subset {r : ℕ} (A : Tensor (Fin.append I J))
    {X : Tensor (Fin.append I ![r])} (hX : 0 ≤ X) :
    (∃ Y : Tensor (Fin.append ![r] J), IsExactENTF A X Y) ↔ tensorCone A ⊆ tensorCone X := by
  constructor
  · rintro ⟨Y, _, hY, rfl⟩ _ ⟨Z, hZ, rfl⟩
    exact ⟨einsteinContractRight Y Z, einsteinContractRight_nonneg hY hZ,
      einsteinContractRight_einsteinProd X Y Z⟩
  · intro hsub
    choose y hy0 hyEq using fun j ↦ hsub (rightSlice_mem_tensorCone A j)
    let Y : Tensor (Fin.append ![r] J) := fun idx ↦
      let p := splitIdxEquiv ![r] J idx; y p.2 p.1
    have hYslice : ∀ j : MultiIdx J, rightSlice Y j = y j := by
      intro j; ext m; dsimp only [rightSlice_def, Y]; rw [splitIdxEquiv_joinIdx]
    refine ⟨Y, hX, nonneg_iff_forall_rightSlice.mpr fun j ↦ (hYslice j).symm ▸ hy0 j, ?_⟩
    exact tensor_eq_iff_forall_rightSlice.mpr fun j ↦ by rw [rightSlice_einsteinProd, hYslice, hyEq]

/-! ### 3. Slice $\ell_1$-Normalization and Simplex Convex-Hull Equivalence -/

/-- Entrywise $\ell_1$ norm `‖Z‖₁ = ∑ idx, |Z idx|` of a real tensor `Z : Tensor D`. -/
def tensorL1Norm (Z : Tensor D) : ℝ := ∑ idx : MultiIdx D, |Z idx|

theorem tensorL1Norm_def (Z : Tensor D) : tensorL1Norm Z = ∑ idx : MultiIdx D, |Z idx| := rfl
@[simp] theorem tensorL1Norm_zero : tensorL1Norm (0 : Tensor D) = 0 := by simp [tensorL1Norm_def]
theorem tensorL1Norm_nonneg (Z : Tensor D) : 0 ≤ tensorL1Norm Z :=
  Finset.sum_nonneg fun idx _ ↦ abs_nonneg (Z idx)
theorem tensorL1Norm_eq_zero_iff {Z : Tensor D} : tensorL1Norm Z = 0 ↔ Z = 0 := by
  rw [tensorL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun idx _ ↦ abs_nonneg (Z idx))]
  simp [funext_iff]
theorem tensorL1Norm_pos_iff {Z : Tensor D} : 0 < tensorL1Norm Z ↔ Z ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, tensorL1Norm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨tensorL1Norm_nonneg Z, h⟩⟩
theorem tensorL1Norm_smul (c : ℝ) (Z : Tensor D) :
    tensorL1Norm (c • Z) = |c| * tensorL1Norm Z := by
  simp [tensorL1Norm_def, abs_mul, Finset.mul_sum]
theorem tensorL1Norm_eq_tensorOnesSum {Z : Tensor D} (hZ : 0 ≤ Z) :
    tensorL1Norm Z = tensorOnesSum Z :=
  Finset.sum_congr rfl fun idx _ ↦ abs_of_nonneg (hZ idx)

/-- Diagonal right-slice $\ell_1$-normalizer `D_A : Tensor (Fin.append J J)` with diagonal entry
`(‖A(:, j)‖₁)⁻¹` at `(j, j)` and `0` off-diagonal. -/
noncomputable def sliceNormDiag (A : Tensor (Fin.append I J)) : Tensor (Fin.append J J) :=
  fun idx ↦ let p := splitIdxEquiv J J idx
    if p.1 = p.2 then (tensorL1Norm (rightSlice A p.1))⁻¹ else 0

theorem sliceNormDiag_def (A : Tensor (Fin.append I J)) :
    sliceNormDiag A = fun idx ↦ let p := splitIdxEquiv J J idx
      if p.1 = p.2 then (tensorL1Norm (rightSlice A p.1))⁻¹ else 0 := rfl
@[simp, grind =] theorem sliceNormDiag_apply_joinIdx (A : Tensor (Fin.append I J))
    (j₁ j₂ : MultiIdx J) : sliceNormDiag A (joinIdx j₁ j₂) =
      if j₁ = j₂ then (tensorL1Norm (rightSlice A j₁))⁻¹ else 0 := by rw [sliceNormDiag_def]; simp
theorem unfoldMat_sliceNormDiag (A : Tensor (Fin.append I J)) :
    unfoldMat (sliceNormDiag A) = Matrix.diagonal (fun j ↦ (tensorL1Norm (rightSlice A j))⁻¹) := by
  classical ext j₁ j₂; simp [Matrix.diagonal_apply]
theorem isModeDiagonalTensor_sliceNormDiag (A : Tensor (Fin.append I J)) :
    IsModeDiagonalTensor (sliceNormDiag A) :=
  isModeDiagonalTensor_self_iff.mpr fun _ _ hne ↦ by simp [hne]
theorem sliceNormDiag_nonneg (A : Tensor (Fin.append I J)) : 0 ≤ sliceNormDiag A := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]; intro j₁ j₂; rw [sliceNormDiag_apply_joinIdx]
  split_ifs
  · exact inv_nonneg.mpr (tensorL1Norm_nonneg _)
  · exact le_rfl
theorem isInvertibleTensor_sliceNormDiag {A : Tensor (Fin.append I J)}
    (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0) : IsInvertibleTensor (sliceNormDiag A) := by
  rw [isInvertibleTensor_iff_isUnit_unfoldMat, Matrix.isUnit_iff_isUnit_det,
    unfoldMat_sliceNormDiag]
  classical
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ inv_ne_zero (ne_of_gt (tensorL1Norm_pos_iff.mpr (hAs j)))

theorem einsteinInv_sliceNormDiag_nonneg {A : Tensor (Fin.append I J)}
    (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0) : 0 ≤ einsteinInv (sliceNormDiag A) := by
  classical
  have hmul : Matrix.diagonal (fun j ↦ (tensorL1Norm (rightSlice A j))⁻¹) *
      Matrix.diagonal (fun j ↦ tensorL1Norm (rightSlice A j)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact inv_mul_cancel₀ (ne_of_gt (tensorL1Norm_pos_iff.mpr (hAs j)))
  have hinv : (unfoldMat (sliceNormDiag A))⁻¹ =
      Matrix.diagonal (fun j ↦ tensorL1Norm (rightSlice A j)) := by
    rw [unfoldMat_sliceNormDiag]; exact Matrix.inv_eq_right_inv hmul
  rw [einsteinInv_def, unfoldMat_symm_nonneg_iff, hinv]
  intro j₁ j₂; rw [Matrix.diagonal_apply]
  split_ifs
  · exact tensorL1Norm_nonneg _
  · exact le_rfl

/-- Simplex-normalized tensor `θ(A) = A *_M D_A` scaling each right slice of `A` by the reciprocal
of its $\ell_1$ norm. -/
noncomputable def thetaTensor (A : Tensor (Fin.append I J)) : Tensor (Fin.append I J) :=
  einsteinProd A (sliceNormDiag A)

theorem thetaTensor_def (A : Tensor (Fin.append I J)) :
    thetaTensor A = einsteinProd A (sliceNormDiag A) := rfl
@[simp] theorem rightSlice_thetaTensor (A : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice (thetaTensor A) j = (tensorL1Norm (rightSlice A j))⁻¹ • rightSlice A j := by
  ext i; rw [thetaTensor_def, rightSlice_apply, einsteinProd_apply_joinIdx]; simp [mul_comm]
theorem thetaTensor_nonneg {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) : 0 ≤ thetaTensor A :=
  einsteinProd_nonneg hA (sliceNormDiag_nonneg A)

/-- Every non-zero right slice of a non-negative tensor `A` maps under `thetaTensor` into the unit
simplex `unitSimplex I`. -/
theorem rightSlice_thetaTensor_mem_unitSimplex {A : Tensor (Fin.append I J)} (hA : 0 ≤ A)
    {j : MultiIdx J} (hj : rightSlice A j ≠ 0) :
    rightSlice (thetaTensor A) j ∈ unitSimplex I := by
  have hslice : 0 ≤ rightSlice A j := nonneg_iff_forall_rightSlice.mp hA j
  have hpos : 0 < tensorL1Norm (rightSlice A j) := tensorL1Norm_pos_iff.mpr hj
  rw [mem_unitSimplex_iff, rightSlice_thetaTensor]
  refine ⟨smul_nonneg (inv_nonneg.mpr hpos.le) hslice, ?_⟩
  rw [tensorOnesSum_smul, ← tensorL1Norm_eq_tensorOnesSum hslice, inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Slice normalization preserves the Einstein rank whenever all right slices of `A` are
non-zero. -/
theorem einsteinRank_thetaTensor {A : Tensor (Fin.append I J)}
    (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0) :
    einsteinRank (thetaTensor A) = einsteinRank A := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isInvertibleTensor_iff_isUnit_unfoldMat.mp (isInvertibleTensor_sliceNormDiag hAs))
  rw [thetaTensor_def, einsteinRank_def, einsteinRank_def, unfoldMat_einsteinProd]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet

/-- Bi-implication rescaling `A = X *_1 Y` to `θ(A) = θ(X) *_1 (D_X⁻¹ *_1 Y *_M D_A)` when the
right slices of `A` and `X` are non-zero. -/
theorem eq_einsteinProd_iff_thetaTensor_eq {r : ℕ} {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0)
    (hXs : ∀ k : MultiIdx ![r], rightSlice X k ≠ 0) :
    A = einsteinProd X Y ↔
      thetaTensor A = einsteinProd (thetaTensor X)
        (einsteinProd (einsteinProd (einsteinInv (sliceNormDiag X)) Y) (sliceNormDiag A)) := by
  have hDA := isInvertibleTensor_sliceNormDiag hAs
  have hDX := isInvertibleTensor_sliceNormDiag hXs
  have hcancel : einsteinProd (thetaTensor X)
      (einsteinProd (einsteinInv (sliceNormDiag X)) Y) = einsteinProd X Y := by
    rw [thetaTensor_def, einsteinProd_assoc, ← einsteinProd_assoc (sliceNormDiag X),
      einsteinProd_einsteinInv hDX, einsteinId_einsteinProd]
  rw [← einsteinProd_assoc (thetaTensor X), hcancel, thetaTensor_def]
  refine ⟨fun hEq ↦ by rw [hEq], fun hθ ↦ ?_⟩
  have hmul := congrArg (fun Z ↦ einsteinProd Z (einsteinInv (sliceNormDiag A))) hθ
  simpa only [einsteinProd_assoc, einsteinProd_einsteinInv hDA, einsteinProd_einsteinId] using hmul

/-- Rescaled simplex factorization induced by an exact ENTF when all right slices of `A` and `X`
are non-zero: `θ(A) = θ(X) *_1 Y'` where `Y' = D_X⁻¹ *_1 Y *_M D_A` has all right slices in
`unitSimplex ![r]`, so every right slice of `θ(A)` lies in `tensorConv (thetaTensor X)`. -/
theorem thetaTensor_eq_einsteinProd_of_isExactENTF {r : ℕ} {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0)
    (hXs : ∀ k : MultiIdx ![r], rightSlice X k ≠ 0) :
    let Y' := einsteinProd (einsteinProd (einsteinInv (sliceNormDiag X)) Y) (sliceNormDiag A)
    thetaTensor A = einsteinProd (thetaTensor X) Y' ∧
      (∀ j : MultiIdx J, rightSlice Y' j ∈ unitSimplex ![r]) ∧
      (∀ j : MultiIdx J, rightSlice (thetaTensor A) j ∈ tensorConv (thetaTensor X)) := by
  intro Y'
  have hA : 0 ≤ A := hXY.nonneg
  have hθEq : thetaTensor A = einsteinProd (thetaTensor X) Y' :=
    (eq_einsteinProd_iff_thetaTensor_eq hAs hXs).mp hXY.eq_einsteinProd
  have hY'0 : 0 ≤ Y' := einsteinProd_nonneg
    (einsteinProd_nonneg (einsteinInv_sliceNormDiag_nonneg hXs) hXY.nonneg_right)
    (sliceNormDiag_nonneg A)
  have hY's : ∀ j : MultiIdx J, rightSlice Y' j ∈ unitSimplex ![r] := by
    intro j
    refine ⟨nonneg_iff_forall_rightSlice.mp hY'0 j, ?_⟩
    have hsliceEq := congrArg (fun Z ↦ tensorOnesSum (rightSlice Z j)) hθEq
    have honesX : ∀ k : MultiIdx ![r], tensorOnesSum (rightSlice (thetaTensor X) k) = 1 :=
      fun k ↦ (rightSlice_thetaTensor_mem_unitSimplex hXY.nonneg_left (hXs k)).2
    rw [(rightSlice_thetaTensor_mem_unitSimplex hA (hAs j)).2, rightSlice_einsteinProd,
      tensorOnesSum_einsteinContractRight] at hsliceEq
    rw [tensorOnesSum_def, hsliceEq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [honesX k, one_mul]
  exact ⟨hθEq, hY's, fun j ↦ ⟨rightSlice Y' j, hY's j, by rw [hθEq, rightSlice_einsteinProd]⟩⟩

/-- Cone inclusion equals simplex convex-hull inclusion under `thetaTensor` whenever `A` and `X`
are non-negative with non-vanishing right slices:
`\mathrm{cone}(A) ⊆ \mathrm{cone}(X) ↔ \mathrm{conv}(θ(A)) ⊆ \mathrm{conv}(θ(X))`. -/
theorem tensorCone_subset_iff_tensorConv_thetaTensor_subset {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I L)} (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0) (hXs : ∀ k : MultiIdx L, rightSlice X k ≠ 0) :
    tensorCone A ⊆ tensorCone X ↔
      tensorConv (thetaTensor A) ⊆ tensorConv (thetaTensor X) := by
  constructor
  · intro hcone; rw [tensorConv_eq_convexHull_range_rightSlice]
    refine convexHull_min ?_ (convex_tensorConv (thetaTensor X)); rintro _ ⟨j, rfl⟩
    have hmemA : rightSlice (thetaTensor A) j ∈ tensorCone A :=
      rightSlice_thetaTensor A j ▸ smul_mem_tensorCone (inv_nonneg.mpr (tensorL1Norm_nonneg _))
        (rightSlice_mem_tensorCone A j)
    rcases hcone hmemA with ⟨y, hy0, hyEq⟩
    let y' : Tensor L := fun k ↦ tensorL1Norm (rightSlice X k) * y k
    have hy'0 : 0 ≤ y' := fun k ↦ mul_nonneg (tensorL1Norm_nonneg _) (hy0 k)
    have hcon : rightSlice (thetaTensor A) j = einsteinContractRight (thetaTensor X) y' := by
      rw [hyEq, einsteinContractRight_eq_sum_rightSlice, einsteinContractRight_eq_sum_rightSlice]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : tensorL1Norm (rightSlice X k) ≠ 0 := ne_of_gt (tensorL1Norm_pos_iff.mpr (hXs k))
      rw [rightSlice_thetaTensor, smul_smul]; congr 1
      change y k = tensorL1Norm (rightSlice X k) * y k * (tensorL1Norm (rightSlice X k))⁻¹
      rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
    have hy'1 : tensorOnesSum y' = 1 := by
      have hsum := congrArg tensorOnesSum hcon
      have honesX : ∀ k : MultiIdx L, tensorOnesSum (rightSlice (thetaTensor X) k) = 1 :=
        fun k ↦ (rightSlice_thetaTensor_mem_unitSimplex hX (hXs k)).2
      rw [(rightSlice_thetaTensor_mem_unitSimplex hA (hAs j)).2,
        tensorOnesSum_einsteinContractRight] at hsum
      rw [tensorOnesSum_def, hsum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [honesX k, one_mul]
    exact ⟨y', ⟨hy'0, hy'1⟩, hcon⟩
  · intro hconv; rintro _ ⟨z, hz0, rfl⟩; rw [einsteinContractRight_eq_sum_rightSlice]
    have hslice_mem : ∀ j : MultiIdx J, rightSlice A j ∈ tensorCone X := by
      intro j
      rcases tensorConv_subset_tensorCone (thetaTensor X)
        (hconv (rightSlice_mem_tensorConv (thetaTensor A) j)) with ⟨w, hw0, hwEq⟩
      have hθcone : rightSlice (thetaTensor A) j ∈ tensorCone X := by
        refine ⟨fun k ↦ (tensorL1Norm (rightSlice X k))⁻¹ * w k,
          fun k ↦ mul_nonneg (inv_nonneg.mpr (tensorL1Norm_nonneg _)) (hw0 k), ?_⟩
        rw [hwEq, einsteinContractRight_eq_sum_rightSlice, einsteinContractRight_eq_sum_rightSlice]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [rightSlice_thetaTensor, smul_smul, mul_comm]
      have hne : tensorL1Norm (rightSlice A j) ≠ 0 := ne_of_gt (tensorL1Norm_pos_iff.mpr (hAs j))
      have hscale : rightSlice A j =
          tensorL1Norm (rightSlice A j) • rightSlice (thetaTensor A) j := by
        rw [rightSlice_thetaTensor, smul_smul, mul_inv_cancel₀ hne, one_smul]
      exact hscale ▸ smul_mem_tensorCone (tensorL1Norm_nonneg _) hθcone
    exact Finset.sum_induction (fun j ↦ z j • rightSlice A j) (· ∈ tensorCone X)
      (fun _ _ ↦ add_mem_tensorCone) (zero_mem_tensorCone X)
      (fun j _ ↦ smul_mem_tensorCone (hz0 j) (hslice_mem j))

/-- Convex-hull characterization of exact ENTF when `A` and `X` are non-negative with
non-vanishing right slices. -/
theorem exists_isExactENTF_iff_tensorConv_thetaTensor_subset {r : ℕ}
    {A : Tensor (Fin.append I J)} {X : Tensor (Fin.append I ![r])} (hA : 0 ≤ A) (hX : 0 ≤ X)
    (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0) (hXs : ∀ k : MultiIdx ![r], rightSlice X k ≠ 0) :
    (∃ Y : Tensor (Fin.append ![r] J), IsExactENTF A X Y) ↔
      tensorConv (thetaTensor A) ⊆ tensorConv (thetaTensor X) :=
  (exists_isExactENTF_iff_tensorCone_subset A hX).trans
    (tensorCone_subset_iff_tensorConv_thetaTensor_subset hA hX hAs hXs)

end GeometricSpaces

/-! ### 4. Affine Dimension Formulas and Rank-2 Exactness -/

section AffineDimAndRankTwo
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

private def normalizedSlices (A : Tensor (Fin.append I J)) : Set (Tensor I) :=
  {u | ∃ j : MultiIdx J, rightSlice A j ≠ 0 ∧
    u = (tensorL1Norm (rightSlice A j))⁻¹ • rightSlice A j}

private theorem normalizedSlices_subset_tensorIm_inter_unitSimplex {A : Tensor (Fin.append I J)}
    (hA : 0 ≤ A) : normalizedSlices A ⊆ tensorIm A ∩ unitSimplex I := by
  rintro _ ⟨j, hj, rfl⟩
  refine ⟨mem_tensorImSubmodule_iff.mp (Submodule.smul_mem _ _
    (mem_tensorImSubmodule_iff.mpr (rightSlice_mem_tensorIm A j))), ?_⟩
  rw [← rightSlice_thetaTensor]; exact rightSlice_thetaTensor_mem_unitSimplex hA hj

private theorem tensorImSubmodule_le_span_normalizedSlices (A : Tensor (Fin.append I J)) :
    tensorImSubmodule A ≤ Submodule.span ℝ (normalizedSlices A) := by
  rw [tensorImSubmodule_eq_span_range_rightSlice, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  by_cases hj : rightSlice A j = 0
  · rw [hj]; exact Submodule.zero_mem _
  · have hne : tensorL1Norm (rightSlice A j) ≠ 0 := ne_of_gt (tensorL1Norm_pos_iff.mpr hj)
    have hscale : rightSlice A j =
        tensorL1Norm (rightSlice A j) • ((tensorL1Norm (rightSlice A j))⁻¹ • rightSlice A j) := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [hscale]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

private theorem exists_rightSlice_ne_zero_of_rank_pos {A : Tensor (Fin.append I J)}
    (hr : 1 ≤ einsteinRank A) : ∃ j : MultiIdx J, rightSlice A j ≠ 0 := by
  by_contra h; push Not at h
  have hA0 : A = 0 := tensor_eq_iff_forall_rightSlice.mpr fun j ↦ by simp [h j]
  rw [hA0, einsteinRank_zero] at hr; omega

private theorem vectorSpan_normalizedSlices_and_finrank {A : Tensor (Fin.append I J)}
    (hA : 0 ≤ A) (hr : 1 ≤ einsteinRank A) :
    let K : Submodule ℝ (Tensor I) := tensorImSubmodule A ⊓ LinearMap.ker (tensorOnesSumLin I)
    vectorSpan ℝ (normalizedSlices A) = K ∧
      vectorSpan ℝ (tensorIm A ∩ unitSimplex I) = K ∧
      Module.finrank ℝ K = einsteinRank A - 1 := by
  intro K
  obtain ⟨j₀, hj₀⟩ := exists_rightSlice_ne_zero_of_rank_pos hr
  let u₀ : Tensor I := (tensorL1Norm (rightSlice A j₀))⁻¹ • rightSlice A j₀
  have hu₀_norm : u₀ ∈ normalizedSlices A := ⟨j₀, hj₀, rfl⟩
  have hu₀_both := normalizedSlices_subset_tensorIm_inter_unitSimplex hA hu₀_norm
  have hu₀_im : u₀ ∈ tensorImSubmodule A := mem_tensorImSubmodule_iff.mpr hu₀_both.1
  have hu₀_one : tensorOnesSumLin I u₀ = 1 := hu₀_both.2.2
  have hv_le_K : vectorSpan ℝ (tensorIm A ∩ unitSimplex I) ≤ K := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨Submodule.sub_mem _ (mem_tensorImSubmodule_iff.mpr hx.1)
      (mem_tensorImSubmodule_iff.mpr hy.1), ?_⟩
    change tensorOnesSumLin I (x - y) = 0
    rw [map_sub, tensorOnesSumLin_apply, tensorOnesSumLin_apply, hx.2.2, hy.2.2, sub_self]
  have hK_le_v : K ≤ vectorSpan ℝ (normalizedSlices A) := by
    let π : Tensor I →ₗ[ℝ] Tensor I := LinearMap.id - (tensorOnesSumLin I).smulRight u₀
    have hπ_norm : normalizedSlices A ⊆ (vectorSpan ℝ (normalizedSlices A)).comap π := by
      intro u hu
      have hu_one : tensorOnesSumLin I u = 1 :=
        (normalizedSlices_subset_tensorIm_inter_unitSimplex hA hu).2.2
      change u - tensorOnesSumLin I u • u₀ ∈ vectorSpan ℝ (normalizedSlices A)
      rw [hu_one, one_smul]; exact vsub_mem_vectorSpan ℝ hu hu₀_norm
    have hspan : Submodule.span ℝ (normalizedSlices A) ≤
        (vectorSpan ℝ (normalizedSlices A)).comap π := Submodule.span_le.mpr hπ_norm
    rintro z ⟨hz_im, hz_ker⟩
    have hπz : π z ∈ vectorSpan ℝ (normalizedSlices A) :=
      hspan (tensorImSubmodule_le_span_normalizedSlices A hz_im)
    change z - tensorOnesSumLin I z • u₀ ∈ _ at hπz
    have hz0 : tensorOnesSumLin I z = 0 := hz_ker
    simpa [hz0] using hπz
  have hmono : vectorSpan ℝ (normalizedSlices A) ≤ vectorSpan ℝ (tensorIm A ∩ unitSimplex I) :=
    vectorSpan_mono ℝ (normalizedSlices_subset_tensorIm_inter_unitSimplex hA)
  have hEq1 : vectorSpan ℝ (normalizedSlices A) = K := le_antisymm (hmono.trans hv_le_K) hK_le_v
  have hEq2 : vectorSpan ℝ (tensorIm A ∩ unitSimplex I) = K :=
    le_antisymm hv_le_K (hK_le_v.trans hmono)
  let f : tensorImSubmodule A →ₗ[ℝ] ℝ := (tensorOnesSumLin I).domRestrict (tensorImSubmodule A)
  have hrange : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]; intro c; refine ⟨c • ⟨u₀, hu₀_im⟩, ?_⟩
    change tensorOnesSumLin I (c • u₀) = c; rw [map_smul, hu₀_one, smul_eq_mul, mul_one]
  have hker_map : Submodule.map (tensorImSubmodule A).subtype (LinearMap.ker f) = K := by
    ext z; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, K,
      Submodule.mem_inf]
    exact ⟨fun ⟨⟨w, hw⟩, hw0, hweq⟩ ↦ hweq ▸ ⟨hw, hw0⟩, fun ⟨hz1, hz2⟩ ↦ ⟨⟨z, hz1⟩, hz2, rfl⟩⟩
  have hker_finrank : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ K := by
    rw [← hker_map]
    exact ((LinearMap.ker f).equivMapOfInjective _ Subtype.val_injective).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, hker_finrank, finrank_tensorImSubmodule] at hrn
  exact ⟨hEq1, hEq2, by omega⟩

/-- The affine direction space of `\mathrm{Im}(A) ∩ Δ_I` has dimension `\mathrm{rank}(A) - 1`
for every non-negative tensor `A` with `1 ≤ einsteinRank A`. -/
theorem finrank_vectorSpan_tensorIm_inter_unitSimplex {A : Tensor (Fin.append I J)}
    (hA : 0 ≤ A) (hr : 1 ≤ einsteinRank A) :
    Module.finrank ℝ (vectorSpan ℝ (tensorIm A ∩ unitSimplex I)) = einsteinRank A - 1 := by
  obtain ⟨_, hEq2, hfr⟩ := vectorSpan_normalizedSlices_and_finrank hA hr; rw [hEq2, hfr]

/-- The affine direction space of `\mathrm{conv}(θ(A))` has dimension `\mathrm{rank}(A) - 1`
whenever `0 ≤ A`, `1 ≤ einsteinRank A`, and all right slices of `A` are non-zero. -/
theorem finrank_vectorSpan_tensorConv_thetaTensor {A : Tensor (Fin.append I J)}
    (hA : 0 ≤ A) (hr : 1 ≤ einsteinRank A) (hAs : ∀ j : MultiIdx J, rightSlice A j ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (tensorConv (thetaTensor A))) = einsteinRank A - 1 := by
  obtain ⟨hEq1, hEq2, hfr⟩ := vectorSpan_normalizedSlices_and_finrank hA hr
  have hsub1 : normalizedSlices A ⊆ tensorConv (thetaTensor A) := fun _ ⟨j, _, h⟩ ↦
    h ▸ (rightSlice_thetaTensor A j ▸ rightSlice_mem_tensorConv (thetaTensor A) j)
  have hsub2 : tensorConv (thetaTensor A) ⊆ tensorIm A ∩ unitSimplex I := by
    rintro _ ⟨Y, hY, rfl⟩
    refine ⟨⟨einsteinContractRight (sliceNormDiag A) Y,
      by rw [thetaTensor_def, einsteinContractRight_einsteinProd]⟩, ?_⟩
    rw [einsteinContractRight_eq_sum_rightSlice]
    exact (convex_unitSimplex I).sum_mem (fun j _ ↦ hY.1 j) hY.2
      (fun j _ ↦ rightSlice_thetaTensor_mem_unitSimplex hA (hAs j))
  have hEq : vectorSpan ℝ (tensorConv (thetaTensor A)) =
      tensorImSubmodule A ⊓ LinearMap.ker (tensorOnesSumLin I) :=
    le_antisymm ((vectorSpan_mono ℝ hsub2).trans hEq2.le)
      (hEq1.symm.le.trans (vectorSpan_mono ℝ hsub1))
  rw [hEq, hfr]

/-- Every non-negative tensor `A` of Einstein rank `2` has Einstein non-negative rank `2`:
`\mathrm{rank}_+(A) = \mathrm{rank}(A)`. -/
theorem einsteinNonnegRank_eq_of_einsteinRank_eq_two {A : Tensor (Fin.append I J)}
    (hA : 0 ≤ A) (hr : einsteinRank A = 2) :
    einsteinNonnegRank A = einsteinRank A := by
  classical
  have hr1 : 1 ≤ einsteinRank A := by omega
  let K : Submodule ℝ (Tensor I) := tensorImSubmodule A ⊓ LinearMap.ker (tensorOnesSumLin I)
  obtain ⟨hEq1, _, hfr⟩ := vectorSpan_normalizedSlices_and_finrank hA hr1
  have hEq1K : vectorSpan ℝ (normalizedSlices A) = K := hEq1
  have hfrK : Module.finrank ℝ K = 1 := by
    have : Module.finrank ℝ K = einsteinRank A - 1 := hfr; omega
  obtain ⟨d, _, hd_span⟩ := finrank_eq_one_iff'.mp hfrK
  let S : Finset (MultiIdx J) := Finset.univ.filter fun j ↦ rightSlice A j ≠ 0
  obtain ⟨j₀, hj₀_ne⟩ := exists_rightSlice_ne_zero_of_rank_pos hr1
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ne⟩
  let v : MultiIdx J → Tensor I := fun j ↦ (tensorL1Norm (rightSlice A j))⁻¹ • rightSlice A j
  let u₀ : Tensor I := v j₀
  have hv_diff_mem : ∀ j ∈ S, v j - u₀ ∈ K := fun j hj ↦ hEq1K ▸
    vsub_mem_vectorSpan ℝ ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩ ⟨j₀, hj₀_ne, rfl⟩
  let coord : (j : MultiIdx J) → j ∈ S → ℝ :=
    fun j hj ↦ Classical.choose (hd_span ⟨v j - u₀, hv_diff_mem j hj⟩)
  let t : MultiIdx J → ℝ := fun j ↦ if hj : j ∈ S then coord j hj else 0
  have ht_eq : ∀ j ∈ S, v j = u₀ + t j • (d : Tensor I) := by
    intro j hj
    have hval : coord j hj • (d : Tensor I) = v j - u₀ :=
      congrArg Subtype.val (Classical.choose_spec (hd_span ⟨v j - u₀, hv_diff_mem j hj⟩))
    have htj : t j = coord j hj := by simp [t, hj]
    rw [htj, hval, add_sub_cancel]
  let tImg : Finset ℝ := S.image t
  have htImg_ne : tImg.Nonempty := Finset.Nonempty.image ⟨j₀, hj₀S⟩ t
  let tmin : ℝ := tImg.min' htImg_ne
  let tmax : ℝ := tImg.max' htImg_ne
  obtain ⟨jmin, hjminS, hjminEq⟩ := Finset.mem_image.mp (Finset.min'_mem tImg htImg_ne)
  obtain ⟨jmax, hjmaxS, hjmaxEq⟩ := Finset.mem_image.mp (Finset.max'_mem tImg htImg_ne)
  have ht_le : ∀ j ∈ S, tmin ≤ t j ∧ t j ≤ tmax := fun j hj ↦
    ⟨Finset.min'_le tImg (t j) (Finset.mem_image_of_mem t hj),
      Finset.le_max' tImg (t j) (Finset.mem_image_of_mem t hj)⟩
  have hlt : tmin < tmax := by
    refine lt_of_le_of_ne (hjminEq.symm.trans_le (ht_le jmin hjminS).2) fun heq ↦ ?_
    have hall_eq : normalizedSlices A ⊆ {u₀} := by
      rintro _ ⟨j, hj_ne, rfl⟩
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
      have htj : t j = tmin := le_antisymm ((ht_le j hjS).2.trans_eq heq.symm) (ht_le j hjS).1
      have htj₀ : t j₀ = tmin := le_antisymm ((ht_le j₀ hj₀S).2.trans_eq heq.symm) (ht_le j₀ hj₀S).1
      have hvj : v j = u₀ + tmin • (d : Tensor I) := htj ▸ ht_eq j hjS
      have hvj₀ : u₀ = u₀ + tmin • (d : Tensor I) := htj₀ ▸ ht_eq j₀ hj₀S
      exact Set.mem_singleton_iff.mpr (hvj.trans hvj₀.symm)
    have hbot : vectorSpan ℝ (normalizedSlices A) ≤ ⊥ := by simpa using vectorSpan_mono ℝ hall_eq
    have hfr0 : Module.finrank ℝ K = 0 := by rw [← hEq1K, le_bot_iff.mp hbot, finrank_bot]
    omega
  have hpos_diff : 0 < tmax - tmin := sub_pos.mpr hlt
  let x₁ : Tensor I := v jmin
  let x₂ : Tensor I := v jmax
  have hx₁_nonneg : 0 ≤ x₁ := smul_nonneg (inv_nonneg.mpr (tensorL1Norm_nonneg _))
    (nonneg_iff_forall_rightSlice.mp hA jmin)
  have hx₂_nonneg : 0 ≤ x₂ := smul_nonneg (inv_nonneg.mpr (tensorL1Norm_nonneg _))
    (nonneg_iff_forall_rightSlice.mp hA jmax)
  let w₁ : MultiIdx J → ℝ := fun j ↦
    if j ∈ S then tensorL1Norm (rightSlice A j) * ((tmax - t j) / (tmax - tmin)) else 0
  let w₂ : MultiIdx J → ℝ := fun j ↦
    if j ∈ S then tensorL1Norm (rightSlice A j) * ((t j - tmin) / (tmax - tmin)) else 0
  let X : Tensor (Fin.append I ![2]) := fun idx ↦
    let p := splitIdxEquiv I ![2] idx; if (singleIdxEquiv 2 p.2 : ℕ) = 0 then x₁ p.1 else x₂ p.1
  let Y : Tensor (Fin.append ![2] J) := fun idx ↦
    let p := splitIdxEquiv ![2] J idx; if (singleIdxEquiv 2 p.1 : ℕ) = 0 then w₁ p.2 else w₂ p.2
  have hENTF : IsExactENTF A X Y := by
    refine ⟨?_, ?_, ?_⟩
    · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro i m; dsimp only [X]; split_ifs
      · exact hx₁_nonneg _
      · exact hx₂_nonneg _
    · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro m j
      dsimp only [Y]; rw [splitIdxEquiv_joinIdx]; split_ifs
      · dsimp only [w₁]; split_ifs with hj
        · exact mul_nonneg (tensorL1Norm_nonneg _)
            (div_nonneg (sub_nonneg.mpr (ht_le j hj).2) hpos_diff.le)
        · exact le_rfl
      · dsimp only [w₂]; split_ifs with hj
        · exact mul_nonneg (tensorL1Norm_nonneg _)
            (div_nonneg (sub_nonneg.mpr (ht_le j hj).1) hpos_diff.le)
        · exact le_rfl
    · refine tensor_ext_joinIdx fun i j ↦ ?_
      rw [einsteinProd_apply_joinIdx, ← (singleIdxEquiv 2).symm.sum_comp, Fin.sum_univ_two]
      have hXY : X (joinIdx i ((singleIdxEquiv 2).symm 0)) *
            Y (joinIdx ((singleIdxEquiv 2).symm 0) j) +
          X (joinIdx i ((singleIdxEquiv 2).symm 1)) *
            Y (joinIdx ((singleIdxEquiv 2).symm 1) j) = x₁ i * w₁ j + x₂ i * w₂ j := by
        dsimp only [X, Y]; simp
      rw [hXY]
      by_cases hj : j ∈ S
      · have hnorm_ne : tensorL1Norm (rightSlice A j) ≠ 0 :=
          ne_of_gt (tensorL1Norm_pos_iff.mpr (Finset.mem_filter.mp hj).2)
        have hx₁_eq : x₁ i = u₀ i + tmin * (d : Tensor I) i := by
          simpa [x₁, hjminEq] using congrFun (ht_eq jmin hjminS) i
        have hx₂_eq : x₂ i = u₀ i + tmax * (d : Tensor I) i := by
          simpa [x₂, hjmaxEq] using congrFun (ht_eq jmax hjmaxS) i
        have hvj_eq : v j i = u₀ i + t j * (d : Tensor I) i := congrFun (ht_eq j hj) i
        have hA_eq : A (joinIdx i j) = tensorL1Norm (rightSlice A j) * v j i := by
          change rightSlice A j i =
            tensorL1Norm (rightSlice A j) * ((tensorL1Norm (rightSlice A j))⁻¹ * rightSlice A j i)
          rw [← mul_assoc, mul_inv_cancel₀ hnorm_ne, one_mul]
        have hdiff_ne : tmax - tmin ≠ 0 := ne_of_gt hpos_diff
        have hw₁_eq : w₁ j = tensorL1Norm (rightSlice A j) * ((tmax - t j) / (tmax - tmin)) := by
          simp [w₁, hj]
        have hw₂_eq : w₂ j = tensorL1Norm (rightSlice A j) * ((t j - tmin) / (tmax - tmin)) := by
          simp [w₂, hj]
        rw [hA_eq, hvj_eq, hx₁_eq, hx₂_eq, hw₁_eq, hw₂_eq]; field_simp [hdiff_ne]; ring
      · have hj_zero : rightSlice A j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        have hA0 : A (joinIdx i j) = 0 := congrFun hj_zero i
        simp [w₁, w₂, hj, hA0]
  have hle2 : einsteinNonnegRank A ≤ 2 := einsteinNonnegRank_le_of_isExactENTF hENTF
  have hge2 : 2 ≤ einsteinNonnegRank A := hr ▸ einsteinRank_le_einsteinNonnegRank hA
  omega
end AffineDimAndRankTwo

/-! ### 5. Minimal-Rank ENTF Factor Invariance and Non-Negative Rank Properties -/

section MinimalRankAndProperties
variable {N M r : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- In an exact ENTF `A = X *_1 Y` of size `r = einsteinRank A`, the left factor `X` has Einstein
rank equal to `einsteinRank A`. -/
theorem einsteinRank_left_eq_of_isExactENTF {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (hr : r = einsteinRank A) :
    einsteinRank X = einsteinRank A := by
  have hle1 : einsteinRank A ≤ einsteinRank X :=
    hXY.eq_einsteinProd ▸ einsteinRank_einsteinProd_le_left X Y
  have hle2 : einsteinRank X ≤ einsteinRank A :=
    (einsteinRank_le_min X).trans ((min_le_right _ _).trans_eq (by simp [hr]))
  exact le_antisymm hle2 hle1

/-- In an exact ENTF `A = X *_1 Y` of size `r = einsteinRank A`, the image submodule of `X`
coincides with the image submodule of `A`. -/
theorem tensorImSubmodule_left_eq_of_isExactENTF {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (hr : r = einsteinRank A) :
    tensorImSubmodule X = tensorImSubmodule A := by
  have hle : tensorImSubmodule A ≤ tensorImSubmodule X := by
    intro u hu; rcases mem_tensorImSubmodule_iff.mp hu with ⟨Z, rfl⟩
    rw [mem_tensorImSubmodule_iff, hXY.eq_einsteinProd, einsteinContractRight_einsteinProd]
    exact ⟨einsteinContractRight Y Z, rfl⟩
  have hfr : Module.finrank ℝ (tensorImSubmodule A) = Module.finrank ℝ (tensorImSubmodule X) := by
    rw [finrank_tensorImSubmodule, finrank_tensorImSubmodule,
      einsteinRank_left_eq_of_isExactENTF hXY hr]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-- In an exact ENTF `A = X *_1 Y` of size `r = einsteinRank A`, the image set `\mathrm{Im}(X)`
coincides with `\mathrm{Im}(A)`. -/
theorem tensorIm_left_eq_of_isExactENTF {A : Tensor (Fin.append I J)}
    {X : Tensor (Fin.append I ![r])} {Y : Tensor (Fin.append ![r] J)}
    (hXY : IsExactENTF A X Y) (hr : r = einsteinRank A) :
    tensorIm X = tensorIm A := by
  rw [← coe_tensorImSubmodule, ← coe_tensorImSubmodule,
    tensorImSubmodule_left_eq_of_isExactENTF hXY hr]

/-- The Einstein non-negative rank is invariant under Einstein transposition:
`\mathrm{rank}_+(A^T) = \mathrm{rank}_+(A)`. -/
theorem einsteinNonnegRank_einsteinTranspose {A : Tensor (Fin.append I J)} (hA : 0 ≤ A) :
    einsteinNonnegRank (einsteinTranspose A) = einsteinNonnegRank A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_, _, hXY⟩ := exists_isExactENTF_einsteinNonnegRank hA
    exact einsteinNonnegRank_le_of_isExactENTF hXY.einsteinTranspose
  · obtain ⟨_, _, hXY'⟩ :=
      exists_isExactENTF_einsteinNonnegRank (einsteinTranspose_nonneg_iff.mpr hA)
    have htr := hXY'.einsteinTranspose; rw [einsteinTranspose_einsteinTranspose] at htr
    exact einsteinNonnegRank_le_of_isExactENTF htr

/-- Subadditivity of the Einstein non-negative rank on non-negative tensors:
`\mathrm{rank}_+(A + B) ≤ \mathrm{rank}_+(A) + \mathrm{rank}_+(B)`. -/
theorem einsteinNonnegRank_add_le {A B : Tensor (Fin.append I J)} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    einsteinNonnegRank (A + B) ≤ einsteinNonnegRank A + einsteinNonnegRank B := by
  let rA := einsteinNonnegRank A; let rB := einsteinNonnegRank B
  obtain ⟨X, Y, hX, hY, hEqA⟩ := exists_isExactENTF_einsteinNonnegRank hA
  obtain ⟨Z, W, hZ, hW, hEqB⟩ := exists_isExactENTF_einsteinNonnegRank hB
  let XZ : Tensor (Fin.append I ![rA + rB]) := fun idx ↦
    let p := splitIdxEquiv I ![rA + rB] idx
    Fin.addCases (fun k : Fin rA ↦ X (joinIdx p.1 ((singleIdxEquiv rA).symm k)))
      (fun k : Fin rB ↦ Z (joinIdx p.1 ((singleIdxEquiv rB).symm k)))
      (singleIdxEquiv (rA + rB) p.2)
  let YW : Tensor (Fin.append ![rA + rB] J) := fun idx ↦
    let p := splitIdxEquiv ![rA + rB] J idx
    Fin.addCases (fun k : Fin rA ↦ Y (joinIdx ((singleIdxEquiv rA).symm k) p.2))
      (fun k : Fin rB ↦ W (joinIdx ((singleIdxEquiv rB).symm k) p.2))
      (singleIdxEquiv (rA + rB) p.1)
  refine einsteinNonnegRank_le_of_isExactENTF (X := XZ) (Y := YW) ⟨?_, ?_, ?_⟩
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro i m; dsimp only [XZ]
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_)
      (singleIdxEquiv (rA + rB) (splitIdxEquiv I ![rA + rB] (joinIdx i m)).2)
    · rw [Fin.addCases_left]; exact tensor_nonneg_iff.mp hX _
    · rw [Fin.addCases_right]; exact tensor_nonneg_iff.mp hZ _
  · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro m j; dsimp only [YW]
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_)
      (singleIdxEquiv (rA + rB) (splitIdxEquiv ![rA + rB] J (joinIdx m j)).1)
    · rw [Fin.addCases_left]; exact tensor_nonneg_iff.mp hY _
    · rw [Fin.addCases_right]; exact tensor_nonneg_iff.mp hW _
  · refine tensor_ext_joinIdx fun i j ↦ ?_
    have hsum : einsteinProd XZ YW (joinIdx i j) =
        einsteinProd X Y (joinIdx i j) + einsteinProd Z W (joinIdx i j) := by
      rw [einsteinProd_apply_joinIdx, einsteinProd_apply_joinIdx, einsteinProd_apply_joinIdx,
        ← (singleIdxEquiv (rA + rB)).symm.sum_comp, Fin.sum_univ_add,
        ← (singleIdxEquiv rA).symm.sum_comp, ← (singleIdxEquiv rB).symm.sum_comp]
      congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only [XZ, YW]
        rw [splitIdxEquiv_joinIdx, splitIdxEquiv_joinIdx, Equiv.apply_symm_apply,
          Fin.addCases_left, Fin.addCases_left]
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only [XZ, YW]
        rw [splitIdxEquiv_joinIdx, splitIdxEquiv_joinIdx, Equiv.apply_symm_apply,
          Fin.addCases_right, Fin.addCases_right]
    rw [Pi.add_apply, hsum, congrFun hEqA (joinIdx i j), congrFun hEqB (joinIdx i j)]

/-- Every non-negative tensor `A` of Einstein rank `1` has Einstein non-negative rank `1`. -/
theorem einsteinNonnegRank_eq_of_einsteinRank_eq_one {A : Tensor (Fin.append I J)}
    (hA : 0 ≤ A) (hr : einsteinRank A = 1) :
    einsteinNonnegRank A = einsteinRank A := by
  obtain ⟨j₀, hj₀⟩ := exists_rightSlice_ne_zero_of_rank_pos (A := A) (by omega)
  let u : Tensor I := rightSlice A j₀
  have hu0 : 0 ≤ u := nonneg_iff_forall_rightSlice.mp hA j₀
  have hu_im : u ∈ tensorImSubmodule A :=
    mem_tensorImSubmodule_iff.mpr (rightSlice_mem_tensorIm A j₀)
  have hspan : Submodule.span ℝ ({u} : Set (Tensor I)) = tensorImSubmodule A := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_im)) ?_
    rw [finrank_span_singleton hj₀, finrank_tensorImSubmodule, hr]
  have hex_i₀ : ∃ i₀ : MultiIdx I, 0 < u i₀ := by
    by_contra h; push Not at h; exact hj₀ (funext fun i ↦ le_antisymm (h i) (hu0 i))
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hmem : ∀ j : MultiIdx J, ∃ c : ℝ, c • u = rightSlice A j := fun j ↦
    Submodule.mem_span_singleton.mp (hspan.symm ▸ mem_tensorImSubmodule_iff.mpr
      (rightSlice_mem_tensorIm A j))
  choose c hc using hmem
  have hc0 : ∀ j : MultiIdx J, 0 ≤ c j := by
    intro j; have hval : c j * u i₀ = rightSlice A j i₀ := congrFun (hc j) i₀
    exact nonneg_of_mul_nonneg_left (hval.symm ▸ nonneg_iff_forall_rightSlice.mp hA j i₀) hi₀
  let X : Tensor (Fin.append I ![1]) := fun idx ↦ u (splitIdxEquiv I ![1] idx).1
  let Y : Tensor (Fin.append ![1] J) := fun idx ↦ c (splitIdxEquiv ![1] J idx).2
  have hENTF : IsExactENTF A X Y := by
    refine ⟨?_, ?_, ?_⟩
    · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro _ _; exact hu0 _
    · rw [tensor_nonneg_iff, forall_multiIdx_append]; intro _ _; exact hc0 _
    · refine tensor_ext_joinIdx fun i j ↦ ?_
      rw [einsteinProd_apply_joinIdx, ← (singleIdxEquiv 1).symm.sum_comp, Fin.sum_univ_one]
      dsimp only [X, Y]; rw [splitIdxEquiv_joinIdx, splitIdxEquiv_joinIdx, mul_comm]
      exact (congrFun (hc j) i).symm
  have hle1 : einsteinNonnegRank A ≤ 1 := einsteinNonnegRank_le_of_isExactENTF hENTF
  have hge1 : 1 ≤ einsteinNonnegRank A := hr ▸ einsteinRank_le_einsteinNonnegRank hA
  omega

/-- Whenever `0 ≤ A` and `einsteinRank A ≤ 2`, the Einstein non-negative rank equals the Einstein
rank (`0`, `1`, or `2`). -/
theorem einsteinNonnegRank_eq_einsteinRank_of_le_two {A : Tensor (Fin.append I J)}
    (hA : 0 ≤ A) (hr : einsteinRank A ≤ 2) :
    einsteinNonnegRank A = einsteinRank A := by
  interval_cases h : einsteinRank A
  · rw [(einsteinRank_eq_zero_iff.mp h), einsteinNonnegRank_zero]
  · rw [← h]; exact einsteinNonnegRank_eq_of_einsteinRank_eq_one hA h
  · rw [← h]; exact einsteinNonnegRank_eq_of_einsteinRank_eq_two hA h

/-- Equality `\mathrm{rank}_+(A) = \mathrm{rank}(A)` holds whenever `0 ≤ A` and either
`einsteinNonnegRank A ≤ 2` or `min (∏ a, I a) (∏ b, J b) = einsteinRank A`. -/
theorem einsteinNonnegRank_eq_einsteinRank_of_nonnegRank_le_two_or_min_eq
    {A : Tensor (Fin.append I J)} (hA : 0 ≤ A)
    (h : einsteinNonnegRank A ≤ 2 ∨ min (∏ a : Fin N, I a) (∏ b : Fin M, J b) = einsteinRank A) :
    einsteinNonnegRank A = einsteinRank A := by
  rcases h with hle2 | hmin
  · exact einsteinNonnegRank_eq_einsteinRank_of_le_two hA
      ((einsteinRank_le_einsteinNonnegRank hA).trans hle2)
  · exact le_antisymm (hmin ▸ einsteinNonnegRank_le_min hA) (einsteinRank_le_einsteinNonnegRank hA)
end MinimalRankAndProperties
end Papers.arxiv_2406_11471
