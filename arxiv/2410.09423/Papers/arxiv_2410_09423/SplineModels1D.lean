module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Levin,
"Behaviour Preserving Extensions of Univariate and Bivariate Functions",
arXiv:2410.09423v1, https://arxiv.org/abs/2410.09423 (published in Advances in Quantum
Chemistry, Vol. 68, Academic Press, 2014, pp. 19-42).
Original paper copyright (c) 2014, 2024 David Levin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.CardinalSpline
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Shift-Series Model Reflection and Univariate Model-Spline Bases (`arXiv:2410.09423`, Section 5)

Formalization of Section 5 (Propositions 5.1–5.2 and arbitrary-dimension remark) and the
univariate model-spline basis theory of Section 5.1 of David Levin, *"Behaviour Preserving
Extensions of Univariate and Bivariate Functions"* (`extension8.tex`,
`arXiv:2410.09423v1`), building on `PaperLib.NumericalAnalysis.Approximation.CardinalSpline`.

## Main declarations (`namespace Papers.arxiv_2410_09423`)

- **Propositions 5.1–5.2 & Remark (lines 668–718)**: `prop1_bivariate`, `prop2_bivariate`,
  `prop1_prop2_bivariate_iff`, `prop1_anyDim`, `prop2_anyDim`, `prop1_prop2_anyDim_iff`,
  `prop1_univariate`, `prop2_univariate`, `prop1_prop2_univariate_iff`,
  `prop1_prop2_cardinalCubic_iff`, `prop1_prop2_cardinalBicubic_iff`.
- **Univariate model-splines (Eq. (31), Eq. (32), lines 734–813)**:
  `SatisfiesSplineRecurrence1D`, `SatisfiesSplineRecurrence1DOn`, `univariateModelStencil`,
  `univariateModelWeights`, `satisfiesSplineRecurrence1D_iff_satisfiesSeqModel`,
  `forwardModelSeq1D`, `forwardModelSeq1D_init`, `forwardModelSeq1D_recurrence`,
  `eq_forwardModelSeq1D_of_recurrence`, `splineSeqSpace1D`, `splineSeqSpace1DEquiv`,
  `finrank_splineSeqSpace1D`, `biInfiniteModelSeq1D`,
  `satisfiesSplineRecurrence1D_biInfiniteModelSeq1D`, `stdBasisVec`, `modelSplineCoeff1D`,
  `modelSplineBasis1D`, `modelSplineSpan1D`, `contDiff_modelSplineBasis1D`,
  `contDiff_of_mem_modelSplineSpan1D`, `modelSplineBasis1D_satisfies_on_Icc`,
  `mem_modelSplineSpan1D_satisfies_on_Icc`, `mem_modelSplineSpan1D_translate_satisfies_on_Icc`,
  `globalModelSplineBasis1D`, `globalModelSplineBasis1D_eq_modelSplineBasis1D_on_Icc`,
  `satisfiesFunModel1D_globalModelSplineBasis1D`,
  `satisfiesFunModel1D_of_mem_span_globalModelSplineBasis1D`,
  `satisfiesFunModel1D_translate_globalModelSplineBasis1D`,
  `satisfiesFunModel1D_of_mem_shiftAugSpan_global1D`, `eq_zero_of_sum_Icc_cardinalCubic_eq_zero`,
  `cubicSplineEvalOnIcc`, `cubicSplineEvalOnIcc_eq_shiftSeries1D`, `injective_cubicSplineEvalOnIcc`,
  `shiftSeries1D_cardinalCubic_satisfies_on_Icc_iff`, `modelSplineSpace1DOnIcc`,
  `linearIndependent_modelSplineBasis1D_on_Icc`, `linearIndependent_modelSplineBasis1D`,
  `span_modelSplineBasis1D_on_Icc_eq`, `finrank_modelSplineSpace1DOnIcc`,
  `finrank_modelSplineSpan1D`, `splineLeastSquaresObj1D`, `exists_isMinOn_splineLeastSquares1D`,
  `existsUnique_isMinOn_splineLeastSquares1D`,
  `existsUnique_isMinOn_splineLeastSquares1D_sampleGrid`.

## Source correspondence

Corresponds to `extension8.tex` (Section 5 and Section 5.1
univariate model-splines, lines 661–813). Section 5.1 bivariate index-range notes are
formalized in `SplineModels2D.lean`.
-/

public section

namespace Papers.arxiv_2410_09423

open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma exists_quadratic_proj_min_spline {ι E : Type*} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] (M : Submodule ℝ E) (T : E →ₗ[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    ∃ xStar ∈ M, ∀ x ∈ M, ‖T x - b‖ ^ 2 = ‖T (x - xStar)‖ ^ 2 + ‖T xStar - b‖ ^ 2 := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.map T M
  have hComplete : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let yStar : EuclideanSpace ℝ ι := W.starProjection b
  have hyStar : yStar ∈ W := W.starProjection_apply_mem b
  obtain ⟨xStar, hxStarMem, hxStarEq⟩ := Submodule.mem_map.mp hyStar
  refine ⟨xStar, hxStarMem, fun x hx ↦ ?_⟩
  have hOrth : ⟪T (x - xStar), T xStar - b⟫_ℝ = 0 := by
    have hProj := W.starProjection_inner_eq_zero b (T (x - xStar))
      (by rw [map_sub]; exact W.sub_mem (Submodule.mem_map_of_mem hx) (hxStarEq ▸ hyStar))
    rw [show T xStar - b = -(b - yStar) by rw [hxStarEq]; abel, inner_neg_right, real_inner_comm,
      hProj, neg_zero]
  rw [show T x - b = T (x - xStar) + (T xStar - b) by rw [map_sub]; abel]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ hOrth

private lemma quadratic_proj_existsUnique_spline {ι E : Type*} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] (M : Submodule ℝ E) (T : E →ₗ[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι)
    {J : E → ℝ} (hJ : ∀ x, J x = ‖T x - b‖ ^ 2) (hKer : ∀ δ ∈ M, T δ = 0 → δ = 0) :
    ∃! xStar ∈ M, IsMinOn J (M : Set E) xStar := by
  obtain ⟨xStar, hxStar, hMin⟩ := exists_quadratic_proj_min_spline M T b
  refine ⟨xStar, ⟨hxStar, isMinOn_iff.mpr fun x hx ↦ ?_⟩, fun x ⟨hxM, hxMin⟩ ↦ ?_⟩
  · rw [hJ xStar, hJ x, hMin x hx]; exact le_add_of_nonneg_left (sq_nonneg _)
  · have hle : J x ≤ J xStar := isMinOn_iff.mp hxMin xStar hxStar
    rw [hJ x, hJ xStar, hMin x hxM] at hle
    exact sub_eq_zero.mp (hKer (x - xStar) (M.sub_mem hxM hxStar)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖T (x - xStar)‖]))))

private lemma contDiff_shiftSeries1D_cardinalCubic (c : ℤ → ℝ) :
    ContDiff ℝ 2 (CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic c) := by
  rw [contDiff_iff_contDiffAt]; intro x₀; let a : ℤ := ⌊x₀⌋ - 1; let b : ℤ := ⌊x₀⌋ + 2
  have hmem : x₀ ∈ Set.Ioo (a : ℝ) (b : ℝ) := ⟨by
    have : (a : ℝ) = (⌊x₀⌋ : ℝ) - 1 := by dsimp [a]; push_cast; ring
    linarith [Int.floor_le x₀], by
    have : (b : ℝ) = (⌊x₀⌋ : ℝ) + 2 := by dsimp [b]; push_cast; ring
    linarith [Int.lt_floor_add_one x₀]⟩
  have hloc : CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic c =ᶠ[nhds x₀]
      fun x ↦ ∑ i ∈ Finset.Icc (a - 1) (b + 1),
        c i * CardinalSpline.cardinalCubic (x - (i : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
    exact CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum_Icc c (Set.Ioo_subset_Icc_self hx)
  exact (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
    (CardinalSpline.contDiff_cardinalCubic.contDiffAt.comp x₀
      (contDiffAt_id.sub contDiffAt_const))).congr_of_eventuallyEq hloc

/-! ### 1. Propositions 5.1, 5.2, Any-Dimension Remark, and Cubic/Bicubic Specializations -/

section ModelReflection

/-- **Proposition 5.1**: compactly supported 2D shift series preserve `(K, p)`.
-/
theorem prop1_bivariate (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : HasCompactSupport φ) {c : ℤ × ℤ → ℝ} (hc : CardinalSpline.SatisfiesSeqModel K p c) :
    CardinalSpline.SatisfiesFunModel2D K p (CardinalSpline.shiftSeries2D φ c) :=
  CardinalSpline.satisfiesFunModel2D_shiftSeries2D hφ hc
/-- **Proposition 5.2**: shift independence reflects 2D model satisfaction. -/
theorem prop2_bivariate (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : HasCompactSupport φ) (hind : CardinalSpline.HasLinearlyIndependentShifts2D φ)
    {c : ℤ × ℤ → ℝ} (hf : CardinalSpline.SatisfiesFunModel2D K p
      (CardinalSpline.shiftSeries2D φ c)) : CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesSeqModel_of_satisfiesFunModel2D hφ hind hf
/-- **Combined Propositions 5.1 and 5.2 equivalence (2D)**. -/
theorem prop1_prop2_bivariate_iff (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : HasCompactSupport φ) (hind : CardinalSpline.HasLinearlyIndependentShifts2D φ)
    (c : ℤ × ℤ → ℝ) : CardinalSpline.SatisfiesFunModel2D K p (CardinalSpline.shiftSeries2D φ c) ↔
      CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesFunModel2D_shiftSeries2D_iff hφ hind K p c
/-- **Remark (Proposition 5.1 in arbitrary dimension)** on `ι → ℝ`. -/
theorem prop1_anyDim {ι : Type*} [Finite ι] (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ)
    {φ : (ι → ℝ) → ℝ} (hφ : HasCompactSupport φ) {c : (ι → ℤ) → ℝ}
    (hc : CardinalSpline.SatisfiesSeqModel K p c) :
    CardinalSpline.SatisfiesFunModel K p (CardinalSpline.shiftSeries φ c) :=
  CardinalSpline.satisfiesFunModel_shiftSeries hφ hc
/-- **Remark (Proposition 5.2 in arbitrary dimension)** on `ι → ℝ`. -/
theorem prop2_anyDim {ι : Type*} [Finite ι] (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ)
    {φ : (ι → ℝ) → ℝ} (hφ : HasCompactSupport φ)
    (hind : CardinalSpline.HasLinearlyIndependentShifts φ) {c : (ι → ℤ) → ℝ}
    (hf : CardinalSpline.SatisfiesFunModel K p (CardinalSpline.shiftSeries φ c)) :
    CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesSeqModel_of_satisfiesFunModel hφ hind hf
/-- **Combined Propositions 5.1 and 5.2 equivalence in arbitrary dimension**. -/
theorem prop1_prop2_anyDim_iff {ι : Type*} [Finite ι] (K : Finset (ι → ℤ)) (p : (ι → ℤ) → ℝ)
    {φ : (ι → ℝ) → ℝ} (hφ : HasCompactSupport φ)
    (hind : CardinalSpline.HasLinearlyIndependentShifts φ) (c : (ι → ℤ) → ℝ) :
    CardinalSpline.SatisfiesFunModel K p (CardinalSpline.shiftSeries φ c) ↔
      CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesFunModel_shiftSeries_iff hφ hind K p c
/-- **Univariate Proposition 5.1**: forward model preservation for 1D integer-shift series. -/
theorem prop1_univariate (K : Finset ℤ) (p : ℤ → ℝ) {φ : ℝ → ℝ} (hφ : HasCompactSupport φ)
    {c : ℤ → ℝ} (hc : CardinalSpline.SatisfiesSeqModel K p c) :
    CardinalSpline.SatisfiesFunModel1D K p (CardinalSpline.shiftSeries1D φ c) :=
  CardinalSpline.satisfiesFunModel1D_shiftSeries1D hφ hc
/-- **Univariate Proposition 5.2**: converse model reflection for 1D integer-shift series. -/
theorem prop2_univariate (K : Finset ℤ) (p : ℤ → ℝ) {φ : ℝ → ℝ} (hφ : HasCompactSupport φ)
    (hind : CardinalSpline.HasLinearlyIndependentShifts1D φ) {c : ℤ → ℝ}
    (hf : CardinalSpline.SatisfiesFunModel1D K p (CardinalSpline.shiftSeries1D φ c)) :
    CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesSeqModel_of_satisfiesFunModel1D hφ hind hf
/-- **Combined Propositions 5.1 and 5.2 equivalence (1D)**. -/
theorem prop1_prop2_univariate_iff (K : Finset ℤ) (p : ℤ → ℝ) {φ : ℝ → ℝ}
    (hφ : HasCompactSupport φ) (hind : CardinalSpline.HasLinearlyIndependentShifts1D φ)
    (c : ℤ → ℝ) : CardinalSpline.SatisfiesFunModel1D K p (CardinalSpline.shiftSeries1D φ c) ↔
      CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesFunModel1D_shiftSeries1D_iff hφ hind K p c
/-- **Cardinal cubic B-spline specialization** of Propositions 5.1 and 5.2. -/
theorem prop1_prop2_cardinalCubic_iff (K : Finset ℤ) (p : ℤ → ℝ) (c : ℤ → ℝ) :
    CardinalSpline.SatisfiesFunModel1D K p
        (CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic c) ↔
      CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesFunModel1D_shiftSeries1D_cardinalCubic_iff K p c
/-- **Cardinal bicubic B-spline specialization** of Propositions 5.1 and 5.2. -/
theorem prop1_prop2_cardinalBicubic_iff (K : Finset (ℤ × ℤ)) (p : ℤ × ℤ → ℝ) (c : ℤ × ℤ → ℝ) :
    CardinalSpline.SatisfiesFunModel2D K p
        (CardinalSpline.shiftSeries2D CardinalSpline.cardinalBicubic c) ↔
      CardinalSpline.SatisfiesSeqModel K p c :=
  CardinalSpline.satisfiesFunModel2D_shiftSeries2D_cardinalBicubic_iff K p c

end ModelReflection

/-! ### 2. Section 5.1: Univariate Model-Spline Basis Functions -/

section UnivariateSplines

/-- Univariate model recurrence `c (i + m + 1) = ∑ k : Fin m, p k * c (i + k + 1)` on `ℤ`
(Eq. (31)). -/
@[expose]
def SatisfiesSplineRecurrence1D (m : ℕ) (p : Fin m → ℝ) (c : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ))
theorem satisfiesSplineRecurrence1D_def (m : ℕ) (p : Fin m → ℝ) (c : ℤ → ℝ) :
    SatisfiesSplineRecurrence1D m p c =
      ∀ i : ℤ, c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ)) := rfl
@[simp, grind =] theorem satisfiesSplineRecurrence1D_iff (m : ℕ) (p : Fin m → ℝ) (c : ℤ → ℝ) :
    SatisfiesSplineRecurrence1D m p c ↔
      ∀ i : ℤ, c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ)) := Iff.rfl
/-- Restricted univariate model recurrence on `i ∈ Finset.Icc a b`. -/
@[expose]
def SatisfiesSplineRecurrence1DOn (m : ℕ) (p : Fin m → ℝ) (a b : ℤ) (c : ℤ → ℝ) : Prop :=
  ∀ i ∈ Finset.Icc a b,
    c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ))
theorem satisfiesSplineRecurrence1DOn_def (m : ℕ) (p : Fin m → ℝ) (a b : ℤ) (c : ℤ → ℝ) :
    SatisfiesSplineRecurrence1DOn m p a b c = ∀ i ∈ Finset.Icc a b,
      c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ)) := rfl
@[simp, grind =] theorem satisfiesSplineRecurrence1DOn_iff (m : ℕ) (p : Fin m → ℝ) (a b : ℤ)
    (c : ℤ → ℝ) : SatisfiesSplineRecurrence1DOn m p a b c ↔ ∀ i ∈ Finset.Icc a b,
      c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ)) := Iff.rfl
/-- Stencil `Finset.Icc 1 (m + 1)` corresponding to the univariate order-`m` model. -/
@[expose]
def univariateModelStencil (m : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) ((m : ℤ) + 1)
theorem univariateModelStencil_def (m : ℕ) :
    univariateModelStencil m = Finset.Icc (1 : ℤ) ((m : ℤ) + 1) := rfl
@[simp, grind =] theorem mem_univariateModelStencil_iff (m : ℕ) (s : ℤ) :
    s ∈ univariateModelStencil m ↔ 1 ≤ s ∧ s ≤ (m : ℤ) + 1 := Finset.mem_Icc
/-- Model weights on `ℤ` matching `univariateModelStencil m`: `p k` at `k + 1` and `-1` at `m + 1`.
-/
@[expose]
def univariateModelWeights (m : ℕ) (p : Fin m → ℝ) (s : ℤ) : ℝ :=
  if h : 1 ≤ s ∧ s ≤ (m : ℤ) then p ⟨(s - 1).toNat, by omega⟩
  else if s = (m : ℤ) + 1 then -1 else 0
theorem univariateModelWeights_def (m : ℕ) (p : Fin m → ℝ) (s : ℤ) :
    univariateModelWeights m p s = if h : 1 ≤ s ∧ s ≤ (m : ℤ) then p ⟨(s - 1).toNat, by omega⟩
      else if s = (m : ℤ) + 1 then -1 else 0 := rfl
@[simp, grind =] theorem univariateModelWeights_succ_coe (m : ℕ) (p : Fin m → ℝ) (k : Fin m) :
    univariateModelWeights m p ((k.val : ℤ) + 1) = p k := by
  have hk : 1 ≤ (k.val : ℤ) + 1 ∧ (k.val : ℤ) + 1 ≤ (m : ℤ) := by
    have := k.isLt; omega
  rw [univariateModelWeights_def, dite_eq_left hk]; congr 1; exact Fin.ext (by dsimp; omega)
@[simp, grind =] theorem univariateModelWeights_last (m : ℕ) (p : Fin m → ℝ) :
    univariateModelWeights m p ((m : ℤ) + 1) = -1 := by
  rw [univariateModelWeights_def, dite_eq_right (by omega), ite_eq_left rfl]

/-- Stencil sum identity relating `univariateModelStencil` to the recurrence residual. -/
theorem sum_univariateModelStencil_eq (m : ℕ) (p : Fin m → ℝ) (c : ℤ → ℝ) (i : ℤ) :
    ∑ s ∈ univariateModelStencil m, univariateModelWeights m p s * c (i + s) =
      (∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ))) - c (i + (m : ℤ) + 1) := by
  have hsplit : univariateModelStencil m = insert ((m : ℤ) + 1) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
    ext s; simp only [mem_univariateModelStencil_iff, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), univariateModelWeights_last]
  have heq : ∑ s ∈ Finset.Icc (1 : ℤ) (m : ℤ), univariateModelWeights m p s * c (i + s) =
      ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ)) :=
    (Finset.sum_bij (fun k _ ↦ ((k.val + 1 : ℕ) : ℤ))
      (fun k _ ↦ Finset.mem_Icc.mpr (by have := k.isLt; omega))
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun s hs ↦ by have hs' := Finset.mem_Icc.mp hs; exact ⟨⟨(s - 1).toNat, by omega⟩,
        Finset.mem_univ _, by dsimp; omega⟩)
      (fun k _ ↦ by simp [univariateModelWeights_succ_coe])).symm
  rw [heq, ← add_assoc]; ring

/-- Equivalence between `SatisfiesSplineRecurrence1D` and `CardinalSpline.SatisfiesSeqModel`. -/
theorem satisfiesSplineRecurrence1D_iff_satisfiesSeqModel (m : ℕ) (p : Fin m → ℝ) (c : ℤ → ℝ) :
    SatisfiesSplineRecurrence1D m p c ↔ CardinalSpline.SatisfiesSeqModel
      (univariateModelStencil m) (univariateModelWeights m p) c := by
  rw [satisfiesSplineRecurrence1D_iff, CardinalSpline.satisfiesSeqModel_iff]
  refine ⟨fun hc i ↦ ?_, fun hs i ↦ ?_⟩
  · rw [sum_univariateModelStencil_eq, ← hc i, sub_self]
  · have h := hs i; rw [sum_univariateModelStencil_eq, sub_eq_zero] at h; exact h.symm

private lemma sum_univariateModelStencil_sub_one (m : ℕ) (p : Fin m → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ∑ s ∈ univariateModelStencil m, univariateModelWeights m p s * f (x - 1 + (s : ℝ)) =
      (∑ k : Fin m, p k * f (x + (k.val : ℝ))) - f (x + (m : ℝ)) := by
  have h := sum_univariateModelStencil_eq m p (fun j : ℤ ↦ f (x - 1 + (j : ℝ))) 0
  simp only [zero_add] at h
  rw [h, show x - 1 + (((m : ℤ) + 1 : ℤ) : ℝ) = x + (m : ℝ) by push_cast; ring]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show x - 1 + (((k.val + 1 : ℕ) : ℤ) : ℝ) = x + (k.val : ℝ) by push_cast; ring]

private lemma shiftSeries1D_sub_one (φ : ℝ → ℝ) (c : ℤ → ℝ) (x : ℝ) :
    CardinalSpline.shiftSeries1D φ c (x - 1) =
      CardinalSpline.shiftSeries1D φ (fun j ↦ c (j - 1)) x := by
  simp only [CardinalSpline.shiftSeries1D_apply]
  symm; rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  exact tsum_congr fun i ↦ by dsimp; rw [add_sub_cancel_right]; congr 2; push_cast; ring

/-- Forward sequence generator on `ℤ` starting from `m` initial values `v` at `r, ..., r + m - 1`
(and `0` for `i < r`). -/
@[expose]
def forwardModelSeq1D (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (v : Fin m → ℝ) (i : ℤ) : ℝ :=
  if i < r then 0
  else if hn : (i - r).toNat < m then v ⟨(i - r).toNat, hn⟩
  else ∑ k : Fin m, p k * forwardModelSeq1D m p r v (i - (m : ℤ) + (k.val : ℤ))
termination_by (i - r).toNat
decreasing_by have := k.isLt; omega
/-- `forwardModelSeq1D` vanishes strictly left of `r`. -/
theorem forwardModelSeq1D_lt (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (v : Fin m → ℝ) {i : ℤ}
    (hi : i < r) : forwardModelSeq1D m p r v i = 0 := by
  conv_lhs => rw [forwardModelSeq1D]; exact ite_eq_left hi
@[simp, grind =] theorem forwardModelSeq1D_init (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (v : Fin m → ℝ)
    (j : Fin m) : forwardModelSeq1D m p r v (r + (j.val : ℤ)) = v j := by
  conv_lhs => rw [forwardModelSeq1D]
  rw [ite_eq_right (by omega), dite_eq_left (by have := j.isLt; omega)]
  congr 1; exact Fin.ext (by dsimp; omega)
/-- One-step prediction formula for `forwardModelSeq1D` at `r + n` with `m ≤ n`. -/
theorem forwardModelSeq1D_step (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (v : Fin m → ℝ) {n : ℕ}
    (hn : m ≤ n) : forwardModelSeq1D m p r v (r + (n : ℤ)) =
      ∑ k : Fin m, p k * forwardModelSeq1D m p r v (r + ((n - m : ℕ) : ℤ) + (k.val : ℤ)) := by
  conv_lhs => rw [forwardModelSeq1D]
  rw [ite_eq_right (by omega), dite_eq_right (by omega)]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; omega

private lemma forwardModelSeq1D_linear_nat (m : ℕ) (p : Fin m → ℝ) (r : ℤ) :
    ∀ n : ℕ, ∀ i : ℤ, r ≤ i → (i - r).toNat = n →
      (∀ v₁ v₂ : Fin m → ℝ, forwardModelSeq1D m p r (v₁ + v₂) i =
        forwardModelSeq1D m p r v₁ i + forwardModelSeq1D m p r v₂ i) ∧
      (∀ (a : ℝ) (v : Fin m → ℝ),
        forwardModelSeq1D m p r (a • v) i = a * forwardModelSeq1D m p r v i) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i hi hin; rcases lt_or_ge n m with hnm | hnm
    · let j : Fin m := ⟨n, hnm⟩; rw [show i = r + (j.val : ℤ) by dsimp [j]; omega]
      exact ⟨fun _ _ ↦ by simp only [forwardModelSeq1D_init, Pi.add_apply],
        fun _ _ ↦ by simp only [forwardModelSeq1D_init, Pi.smul_apply, smul_eq_mul]⟩
    · rw [show i = r + (n : ℤ) by omega]; constructor
      · intro v₁ v₂; simp only [forwardModelSeq1D_step m p r _ hnm, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          have hlt : n - m + k.val < n := by have := k.isLt; omega
          rw [(ih _ hlt (r + ((n - m : ℕ) : ℤ) + (k.val : ℤ)) (by omega) (by omega)).1 v₁ v₂,
            mul_add]
      · intro a v; simp only [forwardModelSeq1D_step m p r _ hnm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          have hlt : n - m + k.val < n := by have := k.isLt; omega
          rw [(ih _ hlt (r + ((n - m : ℕ) : ℤ) + (k.val : ℤ)) (by omega) (by omega)).2 a v]; ring

/-- Additivity of `forwardModelSeq1D` in the initial vector. -/
theorem forwardModelSeq1D_add (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (v₁ v₂ : Fin m → ℝ) (i : ℤ) :
    forwardModelSeq1D m p r (v₁ + v₂) i =
      forwardModelSeq1D m p r v₁ i + forwardModelSeq1D m p r v₂ i := by
  rcases lt_or_ge i r with hi | hi
  · simp [forwardModelSeq1D_lt m p r _ hi]
  · exact (forwardModelSeq1D_linear_nat m p r _ i hi rfl).1 v₁ v₂
/-- Scalar homogeneity of `forwardModelSeq1D` in the initial vector. -/
theorem forwardModelSeq1D_smul (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (a : ℝ) (v : Fin m → ℝ)
    (i : ℤ) : forwardModelSeq1D m p r (a • v) i = a * forwardModelSeq1D m p r v i := by
  rcases lt_or_ge i r with hi | hi
  · simp [forwardModelSeq1D_lt m p r _ hi]
  · exact (forwardModelSeq1D_linear_nat m p r _ i hi rfl).2 a v
@[simp, grind =] theorem forwardModelSeq1D_zero (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (i : ℤ) :
    forwardModelSeq1D m p r 0 i = 0 := by simpa using forwardModelSeq1D_smul m p r 0 0 i
/-- `forwardModelSeq1D` satisfies the univariate recurrence for every `i ≥ r - 1`. -/
theorem forwardModelSeq1D_recurrence (m : ℕ) (p : Fin m → ℝ) (r : ℤ) (v : Fin m → ℝ) {i : ℤ}
    (hi : r - 1 ≤ i) : forwardModelSeq1D m p r v (i + (m : ℤ) + 1) =
      ∑ k : Fin m, p k * forwardModelSeq1D m p r v (i + ((k.val + 1 : ℕ) : ℤ)) := by
  let q : ℕ := (i + 1 - r).toNat
  rw [show i + (m : ℤ) + 1 = r + ((q + m : ℕ) : ℤ) by omega,
    forwardModelSeq1D_step m p r v (n := q + m) (Nat.le_add_left m q)]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; omega

private lemma forwardModelSeq1D_finset_sum {α : Type*} (s : Finset α) (m : ℕ) (p : Fin m → ℝ)
    (r : ℤ) (c : α → Fin m → ℝ) (i : ℤ) :
    forwardModelSeq1D m p r (∑ j ∈ s, c j) i = ∑ j ∈ s, forwardModelSeq1D m p r (c j) i := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, forwardModelSeq1D_add, ih]

private lemma eq_forwardModelSeq1D_upto (m : ℕ) (p : Fin m → ℝ) (r : ℤ) {c : ℤ → ℝ} (M : ℕ)
    (hc : ∀ i : ℤ, r - 1 ≤ i → i + (m : ℤ) + 1 ≤ r + (M : ℤ) →
      c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ))) :
    ∀ n : ℕ, n ≤ M →
      forwardModelSeq1D m p r (fun j ↦ c (r + (j.val : ℤ))) (r + (n : ℤ)) = c (r + (n : ℤ)) := by
  intro n hn; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n m with hnm | hnm
    · simpa using forwardModelSeq1D_init m p r (fun j ↦ c (r + (j.val : ℤ))) ⟨n, hnm⟩
    · rw [forwardModelSeq1D_step m p r _ hnm]
      have hrec := hc (r + ((n - m : ℕ) : ℤ) - 1) (by omega) (by omega)
      rw [show r + ((n - m : ℕ) : ℤ) - 1 + (m : ℤ) + 1 = r + (n : ℤ) by omega] at hrec; rw [hrec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlt : n - m + k.val < n := by have := k.isLt; omega
      rw [show r + ((n - m : ℕ) : ℤ) + (k.val : ℤ) = r + ((n - m + k.val : ℕ) : ℤ) by omega,
        show r + ((n - m : ℕ) : ℤ) - 1 + ((k.val + 1 : ℕ) : ℤ) =
          r + ((n - m + k.val : ℕ) : ℤ) by omega, ih (n - m + k.val) hlt (by omega)]

/-- Any sequence satisfying the recurrence for all `i ≥ r - 1` agrees with `forwardModelSeq1D`
for all `i ≥ r`. -/
theorem eq_forwardModelSeq1D_of_recurrence (m : ℕ) (p : Fin m → ℝ) (r : ℤ) {c : ℤ → ℝ}
    (hc : ∀ i : ℤ, r - 1 ≤ i →
      c (i + (m : ℤ) + 1) = ∑ k : Fin m, p k * c (i + ((k.val + 1 : ℕ) : ℤ))) :
    ∀ i : ℤ, r ≤ i → forwardModelSeq1D m p r (fun j ↦ c (r + (j.val : ℤ))) i = c i := by
  intro i hi; rw [show i = r + ((i - r).toNat : ℤ) by omega]
  exact eq_forwardModelSeq1D_upto m p r (i - r).toNat (fun j hj _ ↦ hc j hj) _ le_rfl
/-- Any sequence satisfying the restricted recurrence on `Finset.Icc (-2) (N - m)` agrees with
`forwardModelSeq1D m p (-1)` on `Finset.Icc (-1) (N + 1)`. -/
theorem eq_forwardModelSeq1D_on_Icc (m N : ℕ) (p : Fin m → ℝ) {c : ℤ → ℝ}
    (hc : SatisfiesSplineRecurrence1DOn m p (-2) ((N : ℤ) - (m : ℤ)) c) :
    ∀ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
      c i = forwardModelSeq1D m p (-1) (fun j ↦ c (-1 + (j.val : ℤ))) i := by
  intro i hi; simp only [Finset.mem_Icc] at hi
  rw [show i = -1 + ((i + 1).toNat : ℤ) by omega]
  exact (eq_forwardModelSeq1D_upto m p (-1) (N + 2)
    (fun j hj1 hj2 ↦ hc j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) _ (by omega)).symm

/-- Zero-extension of a function on `Finset.Icc a b` to `ℤ`. -/
@[expose]
def extendZeroIcc1D (a b : ℤ) (c : Finset.Icc a b → ℝ) (i : ℤ) : ℝ :=
  if h : i ∈ Finset.Icc a b then c ⟨i, h⟩ else 0
@[simp, grind =] theorem extendZeroIcc1D_of_mem {a b : ℤ} (c : Finset.Icc a b → ℝ) {i : ℤ}
    (hi : i ∈ Finset.Icc a b) : extendZeroIcc1D a b c i = c ⟨i, hi⟩ := dite_eq_left hi
/-- Restriction of `c : ℤ → ℝ` to `Finset.Icc a b → ℝ`. -/
@[expose]
def restrictIcc1D (a b : ℤ) (c : ℤ → ℝ) : Finset.Icc a b → ℝ := fun i ↦ c i.1
@[simp, grind =] theorem restrictIcc1D_apply (a b : ℤ) (c : ℤ → ℝ) (i : Finset.Icc a b) :
    restrictIcc1D a b c i = c i.1 := rfl
private lemma extendZeroIcc1D_add (a b : ℤ) (c₁ c₂ : Finset.Icc a b → ℝ) (i : ℤ) :
    extendZeroIcc1D a b (c₁ + c₂) i = extendZeroIcc1D a b c₁ i + extendZeroIcc1D a b c₂ i := by
  dsimp [extendZeroIcc1D]; split_ifs <;> [rfl; ring]
private lemma extendZeroIcc1D_smul (a b : ℤ) (r : ℝ) (c : Finset.Icc a b → ℝ) (i : ℤ) :
    extendZeroIcc1D a b (r • c) i = r * extendZeroIcc1D a b c i := by
  dsimp [extendZeroIcc1D]; split_ifs <;> [rfl; ring]

/-- Space of finite coefficient sequences on `Finset.Icc (-1) (N + 1)` satisfying the univariate
recurrence on `Finset.Icc (-2) (N - m)`. -/
@[expose]
def splineSeqSpace1D (m N : ℕ) (p : Fin m → ℝ) :
    Submodule ℝ (Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) → ℝ) where
  carrier := {c | SatisfiesSplineRecurrence1DOn m p (-2) ((N : ℤ) - (m : ℤ))
    (extendZeroIcc1D (-1) ((N : ℤ) + 1) c)}
  zero_mem' _ _ := by simp [extendZeroIcc1D]
  add_mem' {c₁ c₂} hc₁ hc₂ i hi := by
    simp only [Set.mem_ofPred_eq, satisfiesSplineRecurrence1DOn_iff] at hc₁ hc₂
    simp only [extendZeroIcc1D_add, mul_add, Finset.sum_add_distrib, hc₁ i hi, hc₂ i hi]
  smul_mem' r c hc i hi := by
    simp only [Set.mem_ofPred_eq, satisfiesSplineRecurrence1DOn_iff] at hc
    simp only [extendZeroIcc1D_smul, hc i hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem mem_splineSeqSpace1D_iff (m N : ℕ) (p : Fin m → ℝ)
    (c : Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) → ℝ) :
    c ∈ splineSeqSpace1D m N p ↔ SatisfiesSplineRecurrence1DOn m p (-2) ((N : ℤ) - (m : ℤ))
      (extendZeroIcc1D (-1) ((N : ℤ) + 1) c) := Iff.rfl

/-- Explicit `LinearEquiv` between `splineSeqSpace1D m N p` and `Fin m → ℝ` when `m ≤ N + 3`. -/
@[expose]
def splineSeqSpace1DEquiv (m N : ℕ) (p : Fin m → ℝ) (hm : m ≤ N + 3) :
    splineSeqSpace1D m N p ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun c j := c.1 ⟨-1 + (j.val : ℤ), by simp only [Finset.mem_Icc]; have := j.isLt; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨restrictIcc1D (-1) ((N : ℤ) + 1) (forwardModelSeq1D m p (-1) v), by
    rw [mem_splineSeqSpace1D_iff, satisfiesSplineRecurrence1DOn_iff]; intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [extendZeroIcc1D_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), restrictIcc1D_apply,
      forwardModelSeq1D_recurrence m p (-1) v (by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by have hk := k.isLt; rw [extendZeroIcc1D_of_mem _
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), restrictIcc1D_apply]⟩
  left_inv c := by
    ext ⟨i, hi⟩; change forwardModelSeq1D m p (-1) (fun j ↦ c.1 ⟨-1 + (j.val : ℤ),
      by simp only [Finset.mem_Icc]; have := j.isLt; omega⟩) i = c.1 ⟨i, hi⟩
    have h1 := eq_forwardModelSeq1D_on_Icc m N p c.2 i hi
    rw [extendZeroIcc1D_of_mem _ hi] at h1; rw [h1]; congr 1; ext j
    exact (extendZeroIcc1D_of_mem c.1 (Finset.mem_Icc.mpr
      ⟨by omega, by have := j.isLt; omega⟩)).symm
  right_inv v := by ext j; exact forwardModelSeq1D_init m p (-1) v j
/-- Dimension formula `Module.finrank ℝ (splineSeqSpace1D m N p) = m` when `m ≤ N + 3`. -/
theorem finrank_splineSeqSpace1D (m N : ℕ) (p : Fin m → ℝ) (hm : m ≤ N + 3) :
    Module.finrank ℝ (splineSeqSpace1D m N p) = m := by
  rw [(splineSeqSpace1DEquiv m N p hm).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Bi-infinite sequence extending `forwardModelSeq1D` backward for `i < r` when `p ⟨0, hm⟩ ≠ 0`. -/
@[expose]
noncomputable def biInfiniteModelSeq1D (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) (r : ℤ)
    (v : Fin m → ℝ) (i : ℤ) : ℝ :=
  if r ≤ i then forwardModelSeq1D m p r v i
  else (p ⟨0, hm⟩)⁻¹ * (biInfiniteModelSeq1D m hm p r v (i + (m : ℤ)) - ∑ k : Fin m,
    if k = ⟨0, hm⟩ then 0 else p k * biInfiniteModelSeq1D m hm p r v (i + (k.val : ℤ)))
termination_by (r - i).toNat
decreasing_by
  · omega
  · have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ ‹k ≠ ⟨0, hm⟩› (Fin.ext h); omega
/-- `biInfiniteModelSeq1D` agrees identically with `forwardModelSeq1D` on `r ≤ i`. -/
theorem biInfiniteModelSeq1D_eq_forward (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) (r : ℤ)
    (v : Fin m → ℝ) {i : ℤ} (hi : r ≤ i) :
    biInfiniteModelSeq1D m hm p r v i = forwardModelSeq1D m p r v i := by
  conv_lhs => rw [biInfiniteModelSeq1D]; exact ite_eq_left hi

private lemma biInfiniteModelSeq1D_lt (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) (r : ℤ)
    (v : Fin m → ℝ) {i : ℤ} (hi : i < r) : biInfiniteModelSeq1D m hm p r v i = (p ⟨0, hm⟩)⁻¹ *
      (biInfiniteModelSeq1D m hm p r v (i + (m : ℤ)) - ∑ k ∈ Finset.univ.erase ⟨0, hm⟩,
        p k * biInfiniteModelSeq1D m hm p r v (i + (k.val : ℤ))) := by
  conv_lhs => rw [biInfiniteModelSeq1D, ite_eq_right (not_le.mpr hi)]
  congr 2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩), ite_eq_left rfl,
    zero_add]
  exact Finset.sum_congr rfl fun _ hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)

/-- When `p ⟨0, hm⟩ ≠ 0`, `biInfiniteModelSeq1D` satisfies `SatisfiesSplineRecurrence1D m p` on all
of `ℤ`. -/
theorem satisfiesSplineRecurrence1D_biInfiniteModelSeq1D (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ)
    (hp0 : p ⟨0, hm⟩ ≠ 0) (r : ℤ) (v : Fin m → ℝ) :
    SatisfiesSplineRecurrence1D m p (biInfiniteModelSeq1D m hm p r v) := by
  intro i; rcases le_or_gt r (i + 1) with hi | hi
  · rw [biInfiniteModelSeq1D_eq_forward m hm p r v (by omega)]
    rw [show (∑ k : Fin m, p k * biInfiniteModelSeq1D m hm p r v (i + ((k.val + 1 : ℕ) : ℤ))) =
        ∑ k : Fin m, p k * forwardModelSeq1D m p r v (i + ((k.val + 1 : ℕ) : ℤ)) from
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [biInfiniteModelSeq1D_eq_forward m hm p r v (by omega)]]
    exact forwardModelSeq1D_recurrence m p r v (by omega)
  · have hmul := congrArg (p ⟨0, hm⟩ * ·) (biInfiniteModelSeq1D_lt m hm p r v hi)
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul] at hmul
    have hsplit : ∑ k : Fin m, p k * biInfiniteModelSeq1D m hm p r v (i + ((k.val + 1 : ℕ) : ℤ)) =
        p ⟨0, hm⟩ * biInfiniteModelSeq1D m hm p r v (i + 1) + ∑ k ∈ Finset.univ.erase ⟨0, hm⟩,
          p k * biInfiniteModelSeq1D m hm p r v (i + ((k.val + 1 : ℕ) : ℤ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩)]
      simp only [zero_add, Nat.cast_one]
    have hsum : ∑ k ∈ Finset.univ.erase ⟨0, hm⟩,
          p k * biInfiniteModelSeq1D m hm p r v (i + 1 + (k.val : ℤ)) =
        ∑ k ∈ Finset.univ.erase ⟨0, hm⟩,
          p k * biInfiniteModelSeq1D m hm p r v (i + ((k.val + 1 : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by congr 2; push_cast; ring
    rw [show i + 1 + (m : ℤ) = i + (m : ℤ) + 1 by ring, hsum] at hmul; rw [hsplit]; linarith

/-- `j`-th standard basis vector in `Fin m → ℝ`. -/
@[expose]
def stdBasisVec (m : ℕ) (j : Fin m) : Fin m → ℝ := Pi.single j 1
@[simp, grind =] theorem stdBasisVec_apply (m : ℕ) (j k : Fin m) :
    stdBasisVec m j k = if k = j then 1 else 0 := by simp [stdBasisVec, Pi.single_apply]
/-- `j`-th forward model-spline coefficient sequence starting at `r = -1`. -/
@[expose]
def modelSplineCoeff1D (m : ℕ) (p : Fin m → ℝ) (j : Fin m) : ℤ → ℝ :=
  forwardModelSeq1D m p (-1) (stdBasisVec m j)
theorem modelSplineCoeff1D_def (m : ℕ) (p : Fin m → ℝ) (j : Fin m) :
    modelSplineCoeff1D m p j = forwardModelSeq1D m p (-1) (stdBasisVec m j) := rfl
/-- `j`-th univariate model-spline basis function on `[0, N]` (Eq. (32)). -/
@[expose]
noncomputable def modelSplineBasis1D (m N : ℕ) (p : Fin m → ℝ) (j : Fin m) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
    modelSplineCoeff1D m p j i * CardinalSpline.cardinalCubic (x - (i : ℝ))
theorem modelSplineBasis1D_def (m N : ℕ) (p : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    modelSplineBasis1D m N p j x = ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
      modelSplineCoeff1D m p j i * CardinalSpline.cardinalCubic (x - (i : ℝ)) := rfl
/-- On `[0, N]`, `modelSplineBasis1D m N p j` agrees with `shiftSeries1D cardinalCubic`. -/
theorem modelSplineBasis1D_eq_shiftSeries1D (m N : ℕ) (p : Fin m → ℝ) (j : Fin m) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (N : ℝ)) : modelSplineBasis1D m N p j x =
      CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic (modelSplineCoeff1D m p j) x := by
  rw [modelSplineBasis1D_def, CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum N _ hx]
/-- Subspace `span {S_j}_{j=1}^m ⊆ (ℝ → ℝ)` of univariate model-splines for `(m, N, p)`. -/
@[expose]
noncomputable def modelSplineSpan1D (m N : ℕ) (p : Fin m → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (modelSplineBasis1D m N p))
/-- Global `C^2` regularity of `modelSplineBasis1D` (`Remark 2`). -/
theorem contDiff_modelSplineBasis1D (m N : ℕ) (p : Fin m → ℝ) (j : Fin m) :
    ContDiff ℝ 2 (modelSplineBasis1D m N p j) := by
  rw [show modelSplineBasis1D m N p j = fun x : ℝ ↦ ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
      modelSplineCoeff1D m p j i * CardinalSpline.cardinalCubic (x - (i : ℝ)) from
    funext (modelSplineBasis1D_def m N p j)]
  exact ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (CardinalSpline.contDiff_cardinalCubic.comp (contDiff_id.sub contDiff_const))
/-- Every function in `modelSplineSpan1D m N p` is globally `C^2`. -/
theorem contDiff_of_mem_modelSplineSpan1D (m N : ℕ) (p : Fin m → ℝ) {g : ℝ → ℝ}
    (hg : g ∈ modelSplineSpan1D m N p) : ContDiff ℝ 2 g := by
  refine Submodule.span_induction ?_ contDiff_const (fun _ _ _ _ h1 h2 ↦ h1.add h2)
    (fun _ _ _ h ↦ contDiff_const.mul h) hg
  rintro _ ⟨j, rfl⟩; exact contDiff_modelSplineBasis1D m N p j

/-- Each `modelSplineBasis1D m N p j` satisfies the continuous model on `[0, N - m]`. -/
theorem modelSplineBasis1D_satisfies_on_Icc {m N : ℕ} (hm : m ≤ N) (p : Fin m → ℝ) (j : Fin m)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) ((N - m : ℕ) : ℝ)) :
    modelSplineBasis1D m N p j (x + (m : ℝ)) =
      ∑ k : Fin m, p k * modelSplineBasis1D m N p j (x + (k.val : ℝ)) := by
  have hx0 : 0 ≤ x := hx.1
  have hxNm : x ≤ (N : ℝ) - (m : ℝ) := by have := hx.2; rwa [Nat.cast_sub hm] at this
  rw [modelSplineBasis1D_eq_shiftSeries1D m N p j ⟨by positivity, by linarith⟩]
  have hsumK : ∑ k : Fin m, p k * modelSplineBasis1D m N p j (x + (k.val : ℝ)) =
      ∑ k : Fin m, p k * CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
        (modelSplineCoeff1D m p j) (x + (k.val : ℝ)) := Finset.sum_congr rfl fun k _ ↦ by
    have hkR : (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast k.isLt.le
    rw [modelSplineBasis1D_eq_shiftSeries1D m N p j ⟨by positivity, by linarith⟩]
  have hzero : CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
      (fun i ↦ ∑ s ∈ univariateModelStencil m,
        univariateModelWeights m p s * modelSplineCoeff1D m p j (i + s)) (x - 1) = 0 := by
    rw [CardinalSpline.shiftSeries1D_apply, show (fun i : ℤ ↦ (∑ s ∈ univariateModelStencil m,
        univariateModelWeights m p s * modelSplineCoeff1D m p j (i + s)) *
        CardinalSpline.cardinalCubic ((x - 1) - (i : ℝ))) = fun _ ↦ 0 from funext fun i ↦ by
      rcases le_or_gt (-2 : ℤ) i with hi2 | hi2
      · rw [sum_univariateModelStencil_eq, modelSplineCoeff1D_def,
          forwardModelSeq1D_recurrence m p (-1) (stdBasisVec m j) (i := i) (by omega),
          sub_self, zero_mul]
      · have hi3 : (i : ℝ) ≤ -3 := by exact_mod_cast (by omega : i ≤ -3)
        rw [CardinalSpline.cardinalCubic_of_two_le (by linarith), mul_zero], tsum_zero]
  have hfun := sum_univariateModelStencil_sub_one m p
    (CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic (modelSplineCoeff1D m p j)) x
  rw [CardinalSpline.sum_shiftSeries1D_eq_shiftSeries1D
    CardinalSpline.hasCompactSupport_cardinalCubic, hzero] at hfun
  rw [hsumK]; exact (sub_eq_zero.mp hfun.symm).symm

/-- Every function in `modelSplineSpan1D m N p` satisfies the continuous model on `[0, N - m]`. -/
theorem mem_modelSplineSpan1D_satisfies_on_Icc {m N : ℕ} (hm : m ≤ N) (p : Fin m → ℝ)
    {g : ℝ → ℝ} (hg : g ∈ modelSplineSpan1D m N p) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((N - m : ℕ) : ℝ)) :
    g (x + (m : ℝ)) = ∑ k : Fin m, p k * g (x + (k.val : ℝ)) := by
  refine Submodule.span_induction (p := fun f _ ↦
      f (x + (m : ℝ)) = ∑ k : Fin m, p k * f (x + (k.val : ℝ))) ?_ (by simp) ?_ ?_ hg
  · rintro _ ⟨j, rfl⟩; exact modelSplineBasis1D_satisfies_on_Icc hm p j hx
  · intro _ _ _ _ hf₁ hf₂; simp only [Pi.add_apply, hf₁, hf₂, mul_add, Finset.sum_add_distrib]
  · intro _ _ _ hf; simp only [Pi.smul_apply, smul_eq_mul, hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Shifted-interval model satisfaction for translates of functions in `modelSplineSpan1D`. -/
theorem mem_modelSplineSpan1D_translate_satisfies_on_Icc {m N : ℕ} (hm : m ≤ N) (p : Fin m → ℝ)
    {g : ℝ → ℝ} (hg : g ∈ modelSplineSpan1D m N p) (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc t (t + ((N - m : ℕ) : ℝ))) :
    g (x - t + (m : ℝ)) = ∑ k : Fin m, p k * g (x - t + (k.val : ℝ)) :=
  mem_modelSplineSpan1D_satisfies_on_Icc hm p hg ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Global bi-infinite model-spline basis function generated by `biInfiniteModelSeq1D`. -/
@[expose]
noncomputable def globalModelSplineBasis1D (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) (j : Fin m)
    (x : ℝ) : ℝ := CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
  (biInfiniteModelSeq1D m hm p (-1) (stdBasisVec m j)) x
theorem globalModelSplineBasis1D_def (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    globalModelSplineBasis1D m hm p j x = CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
      (biInfiniteModelSeq1D m hm p (-1) (stdBasisVec m j)) x := rfl
/-- Global `C^2` regularity of `globalModelSplineBasis1D`. -/
theorem contDiff_globalModelSplineBasis1D (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ) (j : Fin m) :
    ContDiff ℝ 2 (globalModelSplineBasis1D m hm p j) := by
  rw [show globalModelSplineBasis1D m hm p j = CardinalSpline.shiftSeries1D
      CardinalSpline.cardinalCubic (biInfiniteModelSeq1D m hm p (-1) (stdBasisVec m j)) from
    funext (globalModelSplineBasis1D_def m hm p j)]
  exact contDiff_shiftSeries1D_cardinalCubic _
/-- On `[0, N]`, `globalModelSplineBasis1D` agrees identically with `modelSplineBasis1D`. -/
theorem globalModelSplineBasis1D_eq_modelSplineBasis1D_on_Icc (m N : ℕ) (hm : 0 < m)
    (p : Fin m → ℝ) (j : Fin m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (N : ℝ)) :
    globalModelSplineBasis1D m hm p j x = modelSplineBasis1D m N p j x := by
  rw [globalModelSplineBasis1D_def, CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum N _ hx,
    modelSplineBasis1D_def]
  exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [biInfiniteModelSeq1D_eq_forward m hm p (-1) (stdBasisVec m j) (Finset.mem_Icc.mp hi).1,
      modelSplineCoeff1D_def]
/-- When `p ⟨0, hm⟩ ≠ 0`, `globalModelSplineBasis1D` satisfies the model globally on `ℝ`. -/
theorem satisfiesFunModel1D_globalModelSplineBasis1D (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ)
    (hp0 : p ⟨0, hm⟩ ≠ 0) (j : Fin m) :
    CardinalSpline.SatisfiesFunModel1D (univariateModelStencil m) (univariateModelWeights m p)
      (globalModelSplineBasis1D m hm p j) := by
  rw [show globalModelSplineBasis1D m hm p j = CardinalSpline.shiftSeries1D
      CardinalSpline.cardinalCubic (biInfiniteModelSeq1D m hm p (-1) (stdBasisVec m j)) from
    funext (globalModelSplineBasis1D_def m hm p j)]
  exact prop1_univariate (univariateModelStencil m) (univariateModelWeights m p)
    CardinalSpline.hasCompactSupport_cardinalCubic
    ((satisfiesSplineRecurrence1D_iff_satisfiesSeqModel m p _).mp
      (satisfiesSplineRecurrence1D_biInfiniteModelSeq1D m hm p hp0 (-1) (stdBasisVec m j)))
/-- Every `g` in `span {globalModelSplineBasis1D}` satisfies the model globally on `ℝ`. -/
theorem satisfiesFunModel1D_of_mem_span_globalModelSplineBasis1D (m : ℕ) (hm : 0 < m)
    (p : Fin m → ℝ) (hp0 : p ⟨0, hm⟩ ≠ 0) {g : ℝ → ℝ}
    (hg : g ∈ Submodule.span ℝ (Set.range (globalModelSplineBasis1D m hm p))) :
    CardinalSpline.SatisfiesFunModel1D (univariateModelStencil m) (univariateModelWeights m p) g ∧
      ∀ x : ℝ, g (x + (m : ℝ)) = ∑ k : Fin m, p k * g (x + (k.val : ℝ)) := by
  have hmem : CardinalSpline.SatisfiesFunModel1D (univariateModelStencil m)
      (univariateModelWeights m p) g := by
    refine Submodule.span_induction ?_ (CardinalSpline.satisfiesFunModel1D_zero _ _)
      (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun r _ _ h ↦ h.smul r) hg
    rintro _ ⟨j, rfl⟩; exact satisfiesFunModel1D_globalModelSplineBasis1D m hm p hp0 j
  refine ⟨hmem, fun x ↦ ?_⟩
  have hx := (CardinalSpline.satisfiesFunModel1D_iff _ _ _).mp hmem (x - 1)
  rw [sum_univariateModelStencil_sub_one, sub_eq_zero] at hx; exact hx.symm
/-- **Shift-augmentation property (Remark 1)**: any real translate `x ↦ g (x - t)` of a global
model-spline satisfies the exact same model on all of `ℝ`. -/
theorem satisfiesFunModel1D_translate_globalModelSplineBasis1D (m : ℕ) (hm : 0 < m)
    (p : Fin m → ℝ) (hp0 : p ⟨0, hm⟩ ≠ 0) {g : ℝ → ℝ}
    (hg : g ∈ Submodule.span ℝ (Set.range (globalModelSplineBasis1D m hm p))) (t : ℝ) :
    CardinalSpline.SatisfiesFunModel1D (univariateModelStencil m) (univariateModelWeights m p)
      (fun x ↦ g (x - t)) :=
  (satisfiesFunModel1D_of_mem_span_globalModelSplineBasis1D m hm p hp0 hg).1.translate t
/-- **Shift-augmented span (Remark 1)**: any function in the span of all real translates of
`globalModelSplineBasis1D` satisfies the model on all of `ℝ`. -/
theorem satisfiesFunModel1D_of_mem_shiftAugSpan_global1D (m : ℕ) (hm : 0 < m) (p : Fin m → ℝ)
    (hp0 : p ⟨0, hm⟩ ≠ 0) {g : ℝ → ℝ} (hg : g ∈ Submodule.span ℝ (Set.range
      fun jt : Fin m × ℝ ↦ fun x ↦ globalModelSplineBasis1D m hm p jt.1 (x - jt.2))) :
    CardinalSpline.SatisfiesFunModel1D (univariateModelStencil m) (univariateModelWeights m p)
      g := by
  refine Submodule.span_induction ?_ (CardinalSpline.satisfiesFunModel1D_zero _ _)
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun r _ _ h ↦ h.smul r) hg
  rintro _ ⟨⟨j, t⟩, rfl⟩
  exact (satisfiesFunModel1D_globalModelSplineBasis1D m hm p hp0 j).translate t

private lemma blocks_vanish_of_four_evals {N : ℕ} (hN : 1 ≤ N) (c : ℤ → ℝ)
    (h4 : ∀ n : ℕ, n < N → ∀ k : Fin 4, ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
      c i * CardinalSpline.cardinalCubic (((n : ℝ) + ((k.val + 1 : ℕ) : ℝ) / 5) - (i : ℝ)) = 0) :
    ∀ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1), c i = 0 := by
  have hvan : ∀ n : ℕ, n < N →
      c ((n : ℤ) - 1) = 0 ∧ c (n : ℤ) = 0 ∧ c ((n : ℤ) + 1) = 0 ∧ c ((n : ℤ) + 2) = 0 := by
    intro n hn
    have hpt : ∀ (k : Fin 4) (t : ℝ), t = ((k.val + 1 : ℕ) : ℝ) / 5 → t ∈ Set.Ioo (0 : ℝ) 1 →
        c ((n : ℤ) - 1) * ((1 - t) ^ 3 / 6) + c (n : ℤ) * ((4 - 6 * t ^ 2 + 3 * t ^ 3) / 6) +
          c ((n : ℤ) + 1) * ((4 - 6 * (t - 1) ^ 2 - 3 * (t - 1) ^ 3) / 6) +
          c ((n : ℤ) + 2) * (t ^ 3 / 6) = 0 := fun k t ht hk ↦ by
      have hxN : (n : ℝ) + t ∈ Set.Icc (0 : ℝ) (N : ℝ) := by
        have : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
        exact ⟨by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [hk.1],
          by linarith [hk.2]⟩
      have hxIcc : (n : ℝ) + t ∈ Set.Icc ((n : ℤ) : ℝ) (((n : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have h4i : Finset.Icc ((n : ℤ) - 1) ((n : ℤ) + 2) =
          {(n : ℤ) - 1, (n : ℤ), (n : ℤ) + 1, (n : ℤ) + 2} := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hsum := h4 n hn k
      rw [← ht, ← CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum N c hxN,
        CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum_Icc c hxIcc,
        show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, h4i, Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp), Finset.sum_pair (by omega),
        show (n : ℝ) + t - (((n : ℤ) - 1 : ℤ) : ℝ) = t + 1 by push_cast; ring,
        show (n : ℝ) + t - ((n : ℤ) : ℝ) = t by push_cast; ring,
        show (n : ℝ) + t - (((n : ℤ) + 1 : ℤ) : ℝ) = t - 1 by push_cast; ring,
        show (n : ℝ) + t - (((n : ℤ) + 2 : ℤ) : ℝ) = t - 2 by push_cast; ring,
        CardinalSpline.cardinalCubic_of_Ico_one (by linarith [hk.1]) (by linarith [hk.2]),
        CardinalSpline.cardinalCubic_of_Ico_zero hk.1.le hk.2,
        CardinalSpline.cardinalCubic_of_Ico_neg_one (by linarith [hk.1]) (by linarith [hk.2]),
        CardinalSpline.cardinalCubic_of_Ico_neg_two (by linarith [hk.1]) (by linarith [hk.2])]
          at hsum
      linarith
    have ha := hpt 0 (1 / 5) (by norm_num) (by norm_num)
    have hb := hpt 1 (2 / 5) (by norm_num) (by norm_num)
    have hc := hpt 2 (3 / 5) (by norm_num) (by norm_num)
    have hd := hpt 3 (4 / 5) (by norm_num) (by norm_num)
    norm_num at ha hb hc hd; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  intro i hi; rw [Finset.mem_Icc] at hi
  rcases eq_or_lt_of_le hi.1 with rfl | _
  · exact (hvan 0 hN).1
  · rcases le_or_gt i ((N : ℤ) - 1) with _ | _
    · have h := (hvan i.toNat (by omega)).2.1; rwa [show (i.toNat : ℤ) = i by omega] at h
    · have h := hvan (N - 1) (by omega)
      rw [show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega] at h
      rcases eq_or_lt_of_le (show (N : ℤ) ≤ i by omega) with rfl | _
      · rw [show (N : ℤ) = (N : ℤ) - 1 + 1 by ring]; exact h.2.2.1
      · rw [show i = (N : ℤ) - 1 + 2 by omega]; exact h.2.2.2

/-- **Local injectivity of cardinal cubic B-spline expansions on `[0, N]`** (`1 ≤ N`). -/
theorem eq_zero_of_sum_Icc_cardinalCubic_eq_zero {N : ℕ} (hN : 1 ≤ N) (c : ℤ → ℝ)
    (hc : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
      c i * CardinalSpline.cardinalCubic (x - (i : ℝ)) = 0) :
    ∀ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1), c i = 0 :=
  blocks_vanish_of_four_evals hN c fun n hn k ↦ hc _ ⟨by positivity, by
    have hn1 : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
    have hk4 : ((k.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : k.val + 1 ≤ 4)
    linarith⟩

/-- Linear evaluation map sending finite B-spline coefficients on `Finset.Icc (-1) (N + 1)` to
cubic splines restricted to `[0, N]`. -/
@[expose]
noncomputable def cubicSplineEvalOnIcc (N : ℕ) :
    (Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) → ℝ) →ₗ[ℝ] (Set.Icc (0 : ℝ) (N : ℝ) → ℝ) where
  toFun c x := ∑ i : Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
    c i * CardinalSpline.cardinalCubic (x.1 - (i.1 : ℝ))
  map_add' _ _ := by ext; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- On `[0, N]`, `cubicSplineEvalOnIcc N c` agrees with `shiftSeries1D cardinalCubic` of the
zero-extended coefficient sequence `extendZeroIcc1D (-1) (N + 1) c`. -/
theorem cubicSplineEvalOnIcc_eq_shiftSeries1D (N : ℕ)
    (c : Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) → ℝ) (x : Set.Icc (0 : ℝ) (N : ℝ)) :
    cubicSplineEvalOnIcc N c x = CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
      (extendZeroIcc1D (-1) ((N : ℤ) + 1) c) x.1 := by
  simp only [cubicSplineEvalOnIcc, LinearMap.coe_mk, AddHom.coe_mk]
  rw [CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum N _ x.2,
    ← Finset.sum_coe_sort (Finset.Icc (-1 : ℤ) ((N : ℤ) + 1))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [extendZeroIcc1D_of_mem _ i.2]
/-- Injectivity of `cubicSplineEvalOnIcc N` for `1 ≤ N`. -/
theorem injective_cubicSplineEvalOnIcc {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (cubicSplineEvalOnIcc N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro c hc
  have hz := eq_zero_of_sum_Icc_cardinalCubic_eq_zero hN (extendZeroIcc1D (-1) ((N : ℤ) + 1) c)
    fun x hx ↦ by
      have hx0 := congrFun hc ⟨x, hx⟩
      simp only [cubicSplineEvalOnIcc, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hx0
      rw [← Finset.sum_coe_sort (Finset.Icc (-1 : ℤ) ((N : ℤ) + 1))]
      exact (Finset.sum_congr rfl fun i _ ↦ by rw [extendZeroIcc1D_of_mem _ i.2]).trans hx0
  ext ⟨i, hi⟩; simpa [extendZeroIcc1D_of_mem _ hi] using hz i hi

/-- **Local continuous-to-discrete model equivalence on `[0, N]`** (`m + 1 ≤ N`): for any finite
coefficient vector `c : Finset.Icc (-1) (N + 1) → ℝ`, its cardinal cubic spline
`shiftSeries1D cardinalCubic (extendZeroIcc1D (-1) (N + 1) c)` satisfies the order-`m` continuous
model on `[0, N - m]` if and only if `c ∈ splineSeqSpace1D m N p`. -/
theorem shiftSeries1D_cardinalCubic_satisfies_on_Icc_iff {m N : ℕ} (hmN : m + 1 ≤ N)
    (p : Fin m → ℝ) (c : Finset.Icc (-1 : ℤ) ((N : ℤ) + 1) → ℝ) :
    (∀ x ∈ Set.Icc (0 : ℝ) ((N - m : ℕ) : ℝ),
      CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
        (extendZeroIcc1D (-1) ((N : ℤ) + 1) c) (x + (m : ℝ)) =
        ∑ k : Fin m, p k * CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
          (extendZeroIcc1D (-1) ((N : ℤ) + 1) c) (x + (k.val : ℝ))) ↔
      c ∈ splineSeqSpace1D m N p := by
  let cExt : ℤ → ℝ := extendZeroIcc1D (-1) ((N : ℤ) + 1) c
  let r : ℤ → ℝ := fun i ↦
    ∑ s ∈ univariateModelStencil m, univariateModelWeights m p s * cExt (i + s)
  have hres : ∀ x ∈ Set.Icc (0 : ℝ) ((N - m : ℕ) : ℝ),
      (∑ k : Fin m, p k * CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
        cExt (x + (k.val : ℝ))) - CardinalSpline.shiftSeries1D CardinalSpline.cardinalCubic
          cExt (x + (m : ℝ)) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (((N - m : ℕ) : ℤ) + 1),
        r (j - 1) * CardinalSpline.cardinalCubic (x - (j : ℝ)) := fun x hx ↦ by
    rw [← sum_univariateModelStencil_sub_one,
      CardinalSpline.sum_shiftSeries1D_eq_shiftSeries1D
        CardinalSpline.hasCompactSupport_cardinalCubic,
      shiftSeries1D_sub_one,
      CardinalSpline.shiftSeries1D_cardinalCubic_eq_sum (N - m) _ hx]
  rw [mem_splineSeqSpace1D_iff, satisfiesSplineRecurrence1DOn_iff]
  refine ⟨fun hg i hi ↦ ?_, fun hc x hx ↦ ?_⟩
  · have hzero := eq_zero_of_sum_Icc_cardinalCubic_eq_zero (N := N - m) (by omega)
      (fun j ↦ r (j - 1)) (fun x hx ↦ by rw [← hres x hx, hg x hx, sub_self]) (i + 1)
      (Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hi; omega))
    dsimp only [r, cExt] at hzero
    rw [add_sub_cancel_right, sum_univariateModelStencil_eq, sub_eq_zero] at hzero
    exact hzero.symm
  · have hsum0 : ∑ j ∈ Finset.Icc (-1 : ℤ) (((N - m : ℕ) : ℤ) + 1),
        r (j - 1) * CardinalSpline.cardinalCubic (x - (j : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj' : j - 1 ∈ Finset.Icc (-2 : ℤ) ((N : ℤ) - (m : ℤ)) :=
          Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega)
        dsimp only [r, cExt]
        rw [sum_univariateModelStencil_eq, hc (j - 1) hj', sub_self, zero_mul]
    exact (sub_eq_zero.mp ((hres x hx).trans hsum0)).symm

/-- Space of all cubic splines on `[0, N]` whose `[-1, N + 1]` B-spline coefficients satisfy
the univariate model recurrence. -/
@[expose]
noncomputable def modelSplineSpace1DOnIcc (m N : ℕ) (p : Fin m → ℝ) :
    Submodule ℝ (Set.Icc (0 : ℝ) (N : ℝ) → ℝ) :=
  Submodule.map (cubicSplineEvalOnIcc N) (splineSeqSpace1D m N p)

private lemma modelSplineBasis1D_eq_cubicSplineEval (m N : ℕ) (p : Fin m → ℝ) (j : Fin m)
    (x : Set.Icc (0 : ℝ) (N : ℝ)) : modelSplineBasis1D m N p j x.1 =
      cubicSplineEvalOnIcc N (restrictIcc1D (-1) ((N : ℤ) + 1) (modelSplineCoeff1D m p j)) x := by
  rw [modelSplineBasis1D_def]
  simp only [cubicSplineEvalOnIcc, LinearMap.coe_mk, AddHom.coe_mk, restrictIcc1D_apply]
  exact (Finset.sum_coe_sort (Finset.Icc (-1 : ℤ) ((N : ℤ) + 1)) fun i ↦
    modelSplineCoeff1D m p j i * CardinalSpline.cardinalCubic (x.1 - (i : ℝ))).symm

/-- **Linear independence of `{S_j}_{j=1}^m` restricted to `[0, N]`** (`1 ≤ N`, `m ≤ N + 3`). -/
theorem linearIndependent_modelSplineBasis1D_on_Icc {m N : ℕ} (hN : 1 ≤ N) (hm : m ≤ N + 3)
    (p : Fin m → ℝ) : LinearIndependent ℝ
      (fun (j : Fin m) (x : Set.Icc (0 : ℝ) (N : ℝ)) ↦ modelSplineBasis1D m N p j x.1) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha j₀ ↦ ?_
  have hsum : cubicSplineEvalOnIcc N (∑ j : Fin m,
      a j • restrictIcc1D (-1) ((N : ℤ) + 1) (modelSplineCoeff1D m p j)) = 0 := by
    rw [map_sum]; ext x
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hx := congrFun ha x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [modelSplineBasis1D_eq_cubicSplineEval]).trans hx
  have heval := congrFun (injective_cubicSplineEvalOnIcc hN (hsum.trans (map_zero _).symm))
    ⟨-1 + (j₀.val : ℤ), by simp only [Finset.mem_Icc]; have := j₀.isLt; omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictIcc1D_apply,
    modelSplineCoeff1D_def, forwardModelSeq1D_init, stdBasisVec_apply, Pi.zero_apply] at heval
  simpa using heval
/-- **Global linear independence of `{S_j}_{j=1}^m`** on `ℝ` (`1 ≤ N`, `m ≤ N + 3`). -/
theorem linearIndependent_modelSplineBasis1D {m N : ℕ} (hN : 1 ≤ N) (hm : m ≤ N + 3)
    (p : Fin m → ℝ) : LinearIndependent ℝ (modelSplineBasis1D m N p) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
  refine Fintype.linearIndependent_iff.mp (linearIndependent_modelSplineBasis1D_on_Icc hN hm p) a ?_
  ext x; simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun ha x.1

/-- The restricted model-spline basis spans the exact space `modelSplineSpace1DOnIcc m N p`. -/
theorem span_modelSplineBasis1D_on_Icc_eq {m N : ℕ} (hm : m ≤ N + 3) (p : Fin m → ℝ) :
    Submodule.span ℝ (Set.range (fun (j : Fin m) (x : Set.Icc (0 : ℝ) (N : ℝ)) ↦
        modelSplineBasis1D m N p j x.1)) = modelSplineSpace1DOnIcc m N p := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    refine Submodule.mem_map.mpr
      ⟨restrictIcc1D (-1) ((N : ℤ) + 1) (modelSplineCoeff1D m p j), ?_, ?_⟩
    · rw [mem_splineSeqSpace1D_iff, satisfiesSplineRecurrence1DOn_iff]; intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [extendZeroIcc1D_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), restrictIcc1D_apply,
        modelSplineCoeff1D_def, forwardModelSeq1D_recurrence m p (-1) (stdBasisVec m j) (by omega)]
      exact Finset.sum_congr rfl fun k _ ↦ by have hk := k.isLt; rw [extendZeroIcc1D_of_mem _
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), restrictIcc1D_apply]
    · ext x; exact (modelSplineBasis1D_eq_cubicSplineEval m N p j x).symm
  · rintro _ ⟨c, hc, rfl⟩
    let v : Fin m → ℝ := fun j ↦
      c ⟨-1 + (j.val : ℤ), by simp only [Finset.mem_Icc]; have := j.isLt; omega⟩
    have hc_eq : c = ∑ j : Fin m,
        v j • restrictIcc1D (-1) ((N : ℤ) + 1) (modelSplineCoeff1D m p j) := by
      ext ⟨i, hi⟩; have heq := eq_forwardModelSeq1D_on_Icc m N p hc i hi
      rw [extendZeroIcc1D_of_mem _ hi] at heq
      have hv : (fun j : Fin m ↦ extendZeroIcc1D (-1) ((N : ℤ) + 1) c (-1 + (j.val : ℤ))) = v :=
        funext fun j ↦ extendZeroIcc1D_of_mem c
          (Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)
      have hlin : ∑ j : Fin m, v j * forwardModelSeq1D m p (-1) (stdBasisVec m j) i =
          forwardModelSeq1D m p (-1) (∑ j : Fin m, v j • stdBasisVec m j) i := by
        simpa only [forwardModelSeq1D_smul] using (forwardModelSeq1D_finset_sum Finset.univ m p (-1)
          (fun j ↦ v j • stdBasisVec m j) i).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictIcc1D_apply,
        modelSplineCoeff1D_def]
      rw [hlin, show (∑ j : Fin m, v j • stdBasisVec m j) = v from by ext j; simp, ← hv, ← heq]
    rw [hc_eq, map_sum]; simp_rw [map_smul]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hj : cubicSplineEvalOnIcc N (restrictIcc1D (-1) ((N : ℤ) + 1)
        (modelSplineCoeff1D m p j)) ∈ Submodule.span ℝ (Set.range (fun (j : Fin m)
          (x : Set.Icc (0 : ℝ) (N : ℝ)) ↦ modelSplineBasis1D m N p j x.1)) :=
      Submodule.subset_span ⟨j, by ext x; exact modelSplineBasis1D_eq_cubicSplineEval m N p j x⟩
    exact hj
/-- **Exact dimension `m`** of `modelSplineSpace1DOnIcc m N p` (`1 ≤ N`, `m ≤ N + 3`). -/
theorem finrank_modelSplineSpace1DOnIcc {m N : ℕ} (hN : 1 ≤ N) (hm : m ≤ N + 3)
    (p : Fin m → ℝ) : Module.finrank ℝ (modelSplineSpace1DOnIcc m N p) = m := by
  rw [← span_modelSplineBasis1D_on_Icc_eq hm p,
    finrank_span_eq_card (linearIndependent_modelSplineBasis1D_on_Icc hN hm p), Fintype.card_fin]
/-- **Exact dimension `m`** of `modelSplineSpan1D m N p` (`1 ≤ N`, `m ≤ N + 3`). -/
theorem finrank_modelSplineSpan1D {m N : ℕ} (hN : 1 ≤ N) (hm : m ≤ N + 3) (p : Fin m → ℝ) :
    Module.finrank ℝ (modelSplineSpan1D m N p) = m := by
  rw [modelSplineSpan1D, finrank_span_eq_card (linearIndependent_modelSplineBasis1D hN hm p),
    Fintype.card_fin]

/-- Least-squares data error objective for fitting values `vals` at sample points `pts`. -/
@[expose]
def splineLeastSquaresObj1D {ι : Type*} [Fintype ι] (pts vals : ι → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i : ι, (g (pts i) - vals i) ^ 2
theorem splineLeastSquaresObj1D_def {ι : Type*} [Fintype ι] (pts vals : ι → ℝ) (g : ℝ → ℝ) :
    splineLeastSquaresObj1D pts vals g = ∑ i : ι, (g (pts i) - vals i) ^ 2 := rfl
private noncomputable def splineEvalMap1D {ι : Type*} (pts : ι → ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun g := WithLp.toLp 2 fun i ↦ g (pts i)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
private lemma norm_sq_splineEvalMap1D_sub {ι : Type*} [Fintype ι] (pts vals : ι → ℝ)
    (g : ℝ → ℝ) :
    ‖splineEvalMap1D pts g - WithLp.toLp 2 vals‖ ^ 2 = splineLeastSquaresObj1D pts vals g := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [splineEvalMap1D, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs]
/-- **Existence of a least-squares best approximant in `span {S_j}_{j=1}^m`**. -/
theorem exists_isMinOn_splineLeastSquares1D {ι : Type*} [Fintype ι] (m N : ℕ) (p : Fin m → ℝ)
    (pts vals : ι → ℝ) : ∃ gStar ∈ modelSplineSpan1D m N p,
      IsMinOn (splineLeastSquaresObj1D pts vals) (modelSplineSpan1D m N p : Set (ℝ → ℝ)) gStar ∧
        ∀ g ∈ modelSplineSpan1D m N p, splineLeastSquaresObj1D pts vals g =
          splineLeastSquaresObj1D pts (fun _ ↦ 0) (g - gStar) +
            splineLeastSquaresObj1D pts vals gStar := by
  obtain ⟨gStar, hgStar, hMin⟩ := exists_quadratic_proj_min_spline (modelSplineSpan1D m N p)
    (splineEvalMap1D pts) (WithLp.toLp 2 vals)
  refine ⟨gStar, hgStar, isMinOn_iff.mpr fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rw [← norm_sq_splineEvalMap1D_sub, ← norm_sq_splineEvalMap1D_sub, hMin g hg]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have h0 : WithLp.toLp 2 (fun _ : ι ↦ (0 : ℝ)) = 0 := by ext; rfl
    have h3 := norm_sq_splineEvalMap1D_sub pts (fun _ ↦ 0) (g - gStar); rw [h0, sub_zero] at h3
    rw [← norm_sq_splineEvalMap1D_sub pts vals g, ← norm_sq_splineEvalMap1D_sub pts vals gStar,
      ← h3]
    exact hMin g hg
/-- **Unique least-squares best approximant in `span {S_j}_{j=1}^m`** under unisolvence. -/
theorem existsUnique_isMinOn_splineLeastSquares1D {ι : Type*} [Fintype ι] (m N : ℕ)
    (p : Fin m → ℝ) (pts vals : ι → ℝ)
    (hinj : ∀ g ∈ modelSplineSpan1D m N p, (∀ i : ι, g (pts i) = 0) → g = 0) :
    ∃! gStar ∈ modelSplineSpan1D m N p,
      IsMinOn (splineLeastSquaresObj1D pts vals) (modelSplineSpan1D m N p : Set (ℝ → ℝ))
        gStar := by
  refine quadratic_proj_existsUnique_spline (modelSplineSpan1D m N p) (splineEvalMap1D pts)
    (WithLp.toLp 2 vals) (fun g ↦ (norm_sq_splineEvalMap1D_sub pts vals g).symm) fun δ hδ h0 ↦
      hinj δ hδ fun i ↦ ?_
  simpa [splineEvalMap1D] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h0
/-- **Concrete unisolvent least-squares uniqueness on `[0, N]`** (`1 ≤ N`) on the `4N`-point
grid `(n, k) ↦ n + (k + 1) / 5`. -/
theorem existsUnique_isMinOn_splineLeastSquares1D_sampleGrid {m N : ℕ} (hN : 1 ≤ N)
    (p : Fin m → ℝ) (vals : Fin N × Fin 4 → ℝ) :
    let pts : Fin N × Fin 4 → ℝ := fun nk ↦ (nk.1.val : ℝ) + ((nk.2.val + 1 : ℕ) : ℝ) / 5
    (∀ nk, pts nk ∈ Set.Icc (0 : ℝ) (N : ℝ)) ∧ ∃! gStar ∈ modelSplineSpan1D m N p,
      IsMinOn (splineLeastSquaresObj1D pts vals) (modelSplineSpan1D m N p : Set (ℝ → ℝ)) gStar := by
  intro pts
  refine ⟨fun ⟨n, k⟩ ↦ ⟨by positivity, ?_⟩,
    existsUnique_isMinOn_splineLeastSquares1D m N p pts vals fun g hg hzero ↦ ?_⟩
  · have hn1 : (n.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast n.isLt
    have hk4 : ((k.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : k.val + 1 ≤ 4)
    dsimp [pts]; linarith
  · have hcoeff : ∃ c : ℤ → ℝ, ∀ x : ℝ, g x = ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
        c i * CardinalSpline.cardinalCubic (x - (i : ℝ)) := by
      refine Submodule.span_induction (p := fun f _ ↦ ∃ c : ℤ → ℝ, ∀ x : ℝ,
          f x = ∑ i ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) + 1),
            c i * CardinalSpline.cardinalCubic (x - (i : ℝ))) ?_ ⟨0, by simp⟩ ?_ ?_ hg
      · rintro _ ⟨j, rfl⟩; exact ⟨modelSplineCoeff1D m p j, fun _ ↦ rfl⟩
      · rintro _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, fun x ↦ by
          simp only [Pi.add_apply, hc₁ x, hc₂ x, add_mul, Finset.sum_add_distrib]⟩
      · rintro a _ _ ⟨c, hc⟩
        exact ⟨a • c, fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, hc x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
    obtain ⟨c, hc⟩ := hcoeff
    have hIcc := blocks_vanish_of_four_evals hN c fun n hn k ↦ by
      rw [← hc]; exact hzero (⟨n, hn⟩, k)
    ext x; rw [hc x, Pi.zero_apply]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hIcc i hi, zero_mul]

end UnivariateSplines

end Papers.arxiv_2410_09423
