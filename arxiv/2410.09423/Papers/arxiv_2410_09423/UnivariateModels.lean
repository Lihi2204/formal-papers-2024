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

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.Separable
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Algebra.LinearRecurrence.ClosedForm

/-!
# Behaviour Preserving Extensions: Univariate Models (`arXiv:2410.09423`)

Formalization of the univariate theory from Sections 2, 3.1, 3.2, and 5.2 of David Levin,
*"Behaviour Preserving Extensions of Univariate and Bivariate Functions"*
(`extension8.tex`, `arXiv:2410.09423v1`).

## Main declarations (`namespace Papers.arxiv_2410_09423`)

- **Linear prediction models**: `gridPoint`, `meshStep`, `gridPoint_meshStep_zero`,
  `gridPoint_meshStep_natCast`, `constVariation`, `linearVariation`, `rationalVariation`,
  `predResidual`, `SatisfiesVaryingModel`, `leastSquaresObj1D`, `tikhonovObj1D`,
  `exists_isMinOn_leastSquaresObj1D`, `existsUnique_isMinOn_tikhonovObj1D`.
- **Constant-coefficient Prony models & exponential sums**: `SatisfiesConstStrideModel`,
  `satisfiesVaryingModel_constVariation_iff_constStride`,
  `re_satisfiesConstStrideModel_of_real`, `im_satisfiesConstStrideModel_of_real`,
  `pronyCharPoly`, `pronyCharPoly_eq_neg_charPoly`, `pronyCharPoly_natDegree_eq`,
  `pronyCharPoly_coeff_zero`, `isRoot_zero_pronyCharPoly_iff`,
  `pronyCharPoly_roots_card_of_separable`, `pronyCharPoly_roots_ne_zero`,
  `satisfiesConstStrideModel_iff_exists_unique_zpow_sum`,
  `satisfiesConstStrideModel_iff_exists_zpow_sum`, `expSumExtension`,
  `contDiff_expSumExtension`, `contDiff_re_expSumExtension`, `contDiff_im_expSumExtension`,
  `expSumExtension_grid_eq`, `expSumExtension_unitStep_grid_eq`,
  `expSumExtension_grid_satisfies_model`, `re_expSumExtension_grid_satisfies_model`,
  `im_expSumExtension_grid_satisfies_model`.
- **Variational approximation-extension**: `dataError1D`, `smoothness1D`,
  `smoothness1D_poly_eq_zero`, `smoothness1D_eq_zero_iff_exists_polynomial`, `variationalObj1D`,
  `extendFromIcc`, `restrictToIcc`, `variationalObjOnIcc`,
  `variationalObjOnIcc_eq_variationalObj1D_of_subset`, `modelSubmodule1D`,
  `restrictToIcc_mem_modelSubmodule1D`, `exists_isMinOn_variationalObjOnIcc`,
  `existsUnique_isMinOn_variationalObjOnIcc_of_smoothOrder`,
  `existsUnique_isMinOn_variationalObjOnIcc_of_forwardModel`.
- **Model blending & witnesses**: `blendedP`, `blendedQ`, `blendedCoeff_eval`,
  `blendedCoeff_at_left`, `blendedCoeff_at_right`, `predResidual_blended_at_left`,
  `predResidual_blended_at_right`, `predResidual_blended_zero_eight_at_zero`,
  `predResidual_blended_zero_eight_at_eight`, `existsUnique_isMinOn_blended_variational`,
  `witnessParams`, `witnessSeq`, `witness_prony_and_expSum`,
  `witness_tikhonov_variational_blended`.

## Source correspondence (`extension8.tex`)

- **Section 2.1 (lines 152–198)**: `gridPoint`, `meshStep`, `predResidual` (Eq. (1)),
  `leastSquaresObj1D` (Eq. (2)), `tikhonovObj1D` (Eq. (3)), minimizers.
- **Section 3.1 (lines 203–270)**: `SatisfiesConstStrideModel`
  (Eq. (4)), `pronyCharPoly` (Eq. (5)),
  `satisfiesConstStrideModel_iff_exists_unique_zpow_sum` (Eq. (6)),
  `expSumExtension_grid_eq` (Eq. (7)), `expSumExtension` (Eq. (8)).
- **Section 3.2 (lines 321–388)**: `dataError1D` (Eq. (10)),
  `smoothness1D` (Eq. (11)), `variationalObj1D` (Eq. (12)), existence/uniqueness.
- **Section 5.2 (lines 887–915)**: `blendedP`, `blendedQ`, endpoint agreement, unique solvability.
-/

public section

open Finset Function Polynomial
open scoped fwdDiff InnerProductSpace

namespace Papers.arxiv_2410_09423

/-! ### Private Hilbert-space quadratic projection helpers -/

private lemma exists_quadratic_proj_min {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (M : Submodule ℝ E) (T : E →ₗ[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    ∃ xStar ∈ M, ∀ x ∈ M, ‖T x - b‖ ^ 2 = ‖T (x - xStar)‖ ^ 2 + ‖T xStar - b‖ ^ 2 := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.map T M
  have hComplete : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let yStar : EuclideanSpace ℝ ι := W.starProjection b
  have hyStar : yStar ∈ W := W.starProjection_apply_mem b
  obtain ⟨xStar, hxStarMem, hxStarEq⟩ := Submodule.mem_map.mp hyStar
  refine ⟨xStar, hxStarMem, fun x hx ↦ ?_⟩
  have hDiffMem : T (x - xStar) ∈ W := by
    rw [map_sub]; exact W.sub_mem (Submodule.mem_map_of_mem hx) (hxStarEq ▸ hyStar)
  have hOrth : ⟪T (x - xStar), T xStar - b⟫_ℝ = 0 := by
    have hProj := W.starProjection_inner_eq_zero b (T (x - xStar)) hDiffMem
    have hEq : T xStar - b = -(b - yStar) := by rw [hxStarEq]; abel
    rw [hEq, inner_neg_right, real_inner_comm, hProj, neg_zero]
  have hDecomp : T x - b = T (x - xStar) + (T xStar - b) := by rw [map_sub]; abel
  rw [hDecomp]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ hOrth

private lemma quadratic_proj_existsUnique {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (M : Submodule ℝ E) (T : E →ₗ[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι)
    {J : E → ℝ} (hJ : ∀ x, J x = ‖T x - b‖ ^ 2) (hKer : ∀ δ ∈ M, T δ = 0 → δ = 0) :
    ∃! xStar ∈ M, IsMinOn J (M : Set E) xStar := by
  obtain ⟨xStar, hxStar, hMin⟩ := exists_quadratic_proj_min M T b
  refine ⟨xStar, ⟨hxStar, isMinOn_iff.mpr fun x hx ↦ ?_⟩, fun x ⟨hxM, hxMin⟩ ↦ ?_⟩
  · rw [hJ xStar, hJ x, hMin x hx]; exact le_add_of_nonneg_left (sq_nonneg _)
  · have hle : J x ≤ J xStar := isMinOn_iff.mp hxMin xStar hxStar
    rw [hJ x, hJ xStar, hMin x hxM] at hle
    have hsq : ‖T (x - xStar)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T (x - xStar)‖]
    exact sub_eq_zero.mp (hKer (x - xStar) (M.sub_mem hxM hxStar)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))

/-! ### Grid points, linear prediction models, least squares, and Tikhonov -/

section LinearPredictionModels

/-- Equidistant grid node `x_i = a + i * h` indexed by `i : ℤ`. -/
@[expose]
def gridPoint (a h : ℝ) (i : ℤ) : ℝ := a + (i : ℝ) * h
/-- Definitional formula for `gridPoint`. -/
theorem gridPoint_def (a h : ℝ) (i : ℤ) : gridPoint a h i = a + (i : ℝ) * h := rfl
/-- Evaluating `gridPoint` at index `0` returns the left endpoint `a`. -/
@[simp, grind =] theorem gridPoint_zero (a h : ℝ) : gridPoint a h 0 = a := by simp [gridPoint]
/-- Advancing the integer grid index by `1` adds the mesh step `h`. -/
theorem gridPoint_succ (a h : ℝ) (i : ℤ) : gridPoint a h (i + 1) = gridPoint a h i + h := by
  simp only [gridPoint, Int.cast_add, Int.cast_one]; ring
/-- Shifting the integer grid index by `j` adds `j * h`. -/
theorem gridPoint_add (a h : ℝ) (i j : ℤ) :
    gridPoint a h (i + j) = gridPoint a h i + (j : ℝ) * h := by
  simp only [gridPoint, Int.cast_add]; ring

/-- Uniform mesh step `h = (b - a) / N` partitioning `[a, b]` into `N` subintervals. -/
@[expose]
noncomputable def meshStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)
/-- Definitional formula for `meshStep`. -/
theorem meshStep_def (a b : ℝ) (N : ℕ) : meshStep a b N = (b - a) / (N : ℝ) := rfl
/-- The `0`-th grid node for `meshStep a b N` is `a`. -/
theorem gridPoint_meshStep_zero (a b : ℝ) (N : ℕ) : gridPoint a (meshStep a b N) 0 = a :=
  gridPoint_zero a _
/-- For `N ≠ 0`, the `N`-th grid node for `meshStep a b N` equals the right endpoint `b`. -/
theorem gridPoint_meshStep_natCast {a b : ℝ} {N : ℕ} (hN : N ≠ 0) :
    gridPoint a (meshStep a b N) (N : ℤ) = b := by
  simp only [gridPoint, meshStep, Int.cast_natCast]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hNR]; ring

/-- Constant-coefficient variation profile `u ≡ 0`. -/
@[expose]
def constVariation : ℝ → ℝ := 0
/-- Evaluates `constVariation` to `0`. -/
@[simp, grind =] theorem constVariation_apply (x : ℝ) : constVariation x = 0 := rfl
/-- Linearly varying coefficient profile `u(x) = x`. -/
@[expose]
def linearVariation : ℝ → ℝ := id
/-- Evaluates `linearVariation` at `x` to `x`. -/
@[simp, grind =] theorem linearVariation_apply (x : ℝ) : linearVariation x = x := rfl
/-- Rational coefficient variation profile `u(x) = 1 / (x + α)`. -/
@[expose]
noncomputable def rationalVariation (α : ℝ) : ℝ → ℝ := fun x ↦ 1 / (x + α)
/-- Evaluates `rationalVariation α` at `x`. -/
@[simp, grind =]
theorem rationalVariation_apply (α x : ℝ) : rationalVariation α x = 1 / (x + α) := rfl

section PredDefs

variable (a h : ℝ) (u : ℝ → ℝ) (m n : ℕ)

/-- Linear prediction residual at index `i` for order `m`, stride `n`, coefficient vectors
`p q : Fin m → ℝ`, leading variation `qLead`, and variation profile `u`. -/
@[expose]
def predResidual (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 + qLead * u (gridPoint a h i)) * f i -
    ∑ k : Fin m, (p k + q k * u (gridPoint a h i)) * f (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ))
/-- Definitional formula for `predResidual`. -/
theorem predResidual_def (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    predResidual a h u m n p q qLead f i = (1 + qLead * u (gridPoint a h i)) * f i -
      ∑ k : Fin m, (p k + q k * u (gridPoint a h i)) * f (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) :=
  rfl
/-- For `u = constVariation`, `predResidual` reduces to the constant-coefficient residual. -/
@[simp, grind =]
theorem predResidual_constVariation (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    predResidual a h constVariation m n p q qLead f i =
      f i - ∑ k : Fin m, p k * f (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) := by simp [predResidual]

/-- Sequence `f : ℤ → ℝ` satisfies the varying-coefficient linear prediction model if
`predResidual` vanishes at every integer index `i`. -/
@[expose]
def SatisfiesVaryingModel (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, predResidual a h u m n p q qLead f i = 0
/-- Definitional unfolding of `SatisfiesVaryingModel`. -/
theorem satisfiesVaryingModel_def (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) :
    SatisfiesVaryingModel a h u m n p q qLead f ↔
      ∀ i : ℤ, predResidual a h u m n p q qLead f i = 0 := Iff.rfl
/-- Simplification characterization of `SatisfiesVaryingModel`. -/
@[simp, grind =]
theorem satisfiesVaryingModel_iff {a h : ℝ} {u : ℝ → ℝ} {m n : ℕ} {p q : Fin m → ℝ}
    {qLead : ℝ} {f : ℤ → ℝ} :
    SatisfiesVaryingModel a h u m n p q qLead f ↔
      ∀ i : ℤ, (1 + qLead * u (gridPoint a h i)) * f i =
        ∑ k : Fin m,
          (p k + q k * u (gridPoint a h i)) * f (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) := by
  simp only [SatisfiesVaryingModel, predResidual, sub_eq_zero]

/-- Least-squares model-extraction objective over indices `m * n ≤ i ≤ N`. -/
@[expose]
def leastSquaresObj1D (N : ℕ) (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ), (predResidual a h u m n p q qLead f i) ^ 2
/-- Definitional formula for `leastSquaresObj1D`. -/
theorem leastSquaresObj1D_def (N : ℕ) (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) :
    leastSquaresObj1D a h u m n N p q qLead f =
      ∑ i ∈ Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ), (predResidual a h u m n p q qLead f i) ^ 2 := rfl
/-- `leastSquaresObj1D` is always nonnegative. -/
theorem leastSquaresObj1D_nonneg (N : ℕ) (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) :
    0 ≤ leastSquaresObj1D a h u m n N p q qLead f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end PredDefs

/-- Tikhonov-regularized model-extraction objective
`leastSquaresObj1D + ν ∑ p_k^2 + μ (∑ q_k^2 + qLead^2)`. -/
@[expose]
def tikhonovObj1D (ν μ a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (p q : Fin m → ℝ) (qLead : ℝ)
    (f : ℤ → ℝ) : ℝ :=
  leastSquaresObj1D a h u m n N p q qLead f +
    ν * (∑ k : Fin m, (p k) ^ 2) + μ * ((∑ k : Fin m, (q k) ^ 2) + qLead ^ 2)
/-- Definitional formula for `tikhonovObj1D`. -/
theorem tikhonovObj1D_def (ν μ a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (p q : Fin m → ℝ) (qLead : ℝ)
    (f : ℤ → ℝ) :
    tikhonovObj1D ν μ a h u m n N p q qLead f = leastSquaresObj1D a h u m n N p q qLead f +
      ν * (∑ k : Fin m, (p k) ^ 2) + μ * ((∑ k : Fin m, (q k) ^ 2) + qLead ^ 2) := rfl
/-- At `ν = 0, μ = 0`, `tikhonovObj1D` reduces to `leastSquaresObj1D`. -/
@[simp, grind =]
theorem tikhonovObj1D_zero_reg (a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (p q : Fin m → ℝ) (qLead : ℝ)
    (f : ℤ → ℝ) :
    tikhonovObj1D 0 0 a h u m n N p q qLead f = leastSquaresObj1D a h u m n N p q qLead f := by
  simp [tikhonovObj1D]
/-- For `0 ≤ ν` and `0 ≤ μ`, `tikhonovObj1D` is nonnegative. -/
theorem tikhonovObj1D_nonneg {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (a h : ℝ) (u : ℝ → ℝ)
    (m n N : ℕ) (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) :
    0 ≤ tikhonovObj1D ν μ a h u m n N p q qLead f := by
  rw [tikhonovObj1D]
  exact add_nonneg (add_nonneg (leastSquaresObj1D_nonneg ..)
    (mul_nonneg hν (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg hμ (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)))

private noncomputable def predParamMap (a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (f : ℤ → ℝ) :
    ((Fin m → ℝ) × (Fin m → ℝ) × ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ)) where
  toFun θ := WithLp.toLp 2 fun i ↦ -(θ.2.2 * u (gridPoint a h i.1) * f i.1) + ∑ k : Fin m,
    (θ.1 k + θ.2.1 k * u (gridPoint a h i.1)) * f (i.1 - ((m - k.val : ℕ) : ℤ) * (n : ℤ))
  map_add' θ₁ θ₂ := by
    ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply]
    have hsum : ∑ k : Fin m, ((θ₁.1 k + θ₂.1 k) + (θ₁.2.1 k + θ₂.2.1 k) * u (gridPoint a h i.1)) *
          f (i.1 - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) =
        ∑ k : Fin m, (θ₁.1 k + θ₁.2.1 k * u (gridPoint a h i.1)) *
          f (i.1 - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) +
        ∑ k : Fin m, (θ₂.1 k + θ₂.2.1 k * u (gridPoint a h i.1)) *
          f (i.1 - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring
  map_smul' c θ := by
    ext i; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      PiLp.smul_apply, mul_add, Finset.mul_sum]
    have hsum : ∑ k : Fin m, (c * θ.1 k + c * θ.2.1 k * u (gridPoint a h i.1)) *
          f (i.1 - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) =
        ∑ k : Fin m, c * ((θ.1 k + θ.2.1 k * u (gridPoint a h i.1)) *
          f (i.1 - ((m - k.val : ℕ) : ℤ) * (n : ℤ))) := Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring

private lemma norm_sq_predParamMap_sub (a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (f : ℤ → ℝ)
    (θ : (Fin m → ℝ) × (Fin m → ℝ) × ℝ) :
    ‖predParamMap a h u m n N f θ - WithLp.toLp 2 (fun i : Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ) ↦
        f i.1)‖ ^ 2 = leastSquaresObj1D a h u m n N θ.1 θ.2.1 θ.2.2 f := by
  rw [EuclideanSpace.norm_sq_eq, leastSquaresObj1D,
    ← Finset.sum_coe_sort (Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hDiff : (predParamMap a h u m n N f θ -
      WithLp.toLp 2 (fun j : Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ) ↦ f j.1)) i =
      -predResidual a h u m n θ.1 θ.2.1 θ.2.2 f i.1 := by
    simp only [PiLp.sub_apply, predParamMap, LinearMap.coe_mk, AddHom.coe_mk, predResidual]; ring
  rw [hDiff, neg_sq]

/-- Unconditional existence of a global minimizer for the unregularized least-squares
model-extraction objective `leastSquaresObj1D`. -/
theorem exists_isMinOn_leastSquaresObj1D (a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (f : ℤ → ℝ) :
    ∃ θ : (Fin m → ℝ) × (Fin m → ℝ) × ℝ,
      IsMinOn (fun x ↦ leastSquaresObj1D a h u m n N x.1 x.2.1 x.2.2 f) Set.univ θ := by
  obtain ⟨θStar, _, hMin⟩ := exists_quadratic_proj_min
    (⊤ : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ) × ℝ)) (predParamMap a h u m n N f)
    (WithLp.toLp 2 fun i ↦ f i.1)
  refine ⟨θStar, isMinOn_univ_iff.mpr fun θ ↦ ?_⟩
  rw [← norm_sq_predParamMap_sub, ← norm_sq_predParamMap_sub, hMin θ Submodule.mem_top]
  exact le_add_of_nonneg_left (sq_nonneg _)

private noncomputable def tikhonovParamMap (ν μ a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (f : ℤ → ℝ) :
    ((Fin m → ℝ) × (Fin m → ℝ) × ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ) ⊕ Fin m ⊕ Fin m ⊕ Fin 1) where
  toFun θ := WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl i => predParamMap a h u m n N f θ i
    | Sum.inr (Sum.inl k) => Real.sqrt ν * θ.1 k
    | Sum.inr (Sum.inr (Sum.inl k)) => Real.sqrt μ * θ.2.1 k
    | Sum.inr (Sum.inr (Sum.inr _)) => Real.sqrt μ * θ.2.2
  map_add' θ₁ θ₂ := by ext idx; rcases idx with i | k | k | _ <;> simp [map_add, mul_add]
  map_smul' c θ := by
    ext idx; rcases idx with i | k | k | _ <;> simp [map_smul, smul_eq_mul, mul_left_comm]

/-- Unconditional existence and global uniqueness of the Tikhonov-regularized model-extraction
minimizer for `tikhonovObj1D` whenever `0 < ν` and `0 < μ`. -/
theorem existsUnique_isMinOn_tikhonovObj1D {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (a h : ℝ) (u : ℝ → ℝ) (m n N : ℕ) (f : ℤ → ℝ) :
    ∃! θ : (Fin m → ℝ) × (Fin m → ℝ) × ℝ,
      IsMinOn (fun x ↦ tikhonovObj1D ν μ a h u m n N x.1 x.2.1 x.2.2 f) Set.univ θ := by
  let b : EuclideanSpace ℝ (Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ) ⊕ Fin m ⊕ Fin m ⊕ Fin 1) :=
    WithLp.toLp 2 fun idx ↦ match idx with | Sum.inl i => f i.1 | Sum.inr _ => 0
  have hNorm (θ : (Fin m → ℝ) × (Fin m → ℝ) × ℝ) :
      tikhonovObj1D ν μ a h u m n N θ.1 θ.2.1 θ.2.2 f =
        ‖tikhonovParamMap ν μ a h u m n N f θ - b‖ ^ 2 := by
    symm
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fin.sum_univ_one]
    have h1 : ∑ i : Finset.Icc ((m * n : ℕ) : ℤ) (N : ℤ),
        ‖(tikhonovParamMap ν μ a h u m n N f θ - b) (Sum.inl i)‖ ^ 2 =
          leastSquaresObj1D a h u m n N θ.1 θ.2.1 θ.2.2 f := by
      rw [← norm_sq_predParamMap_sub a h u m n N f θ, EuclideanSpace.norm_sq_eq]; rfl
    have h2 : ∑ k : Fin m, ‖(tikhonovParamMap ν μ a h u m n N f θ - b) (Sum.inr (Sum.inl k))‖ ^ 2 =
        ν * ∑ k : Fin m, (θ.1 k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [tikhonovParamMap, b, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hν.le]
    have h3 : ∑ k : Fin m,
        ‖(tikhonovParamMap ν μ a h u m n N f θ - b) (Sum.inr (Sum.inr (Sum.inl k)))‖ ^ 2 =
          μ * ∑ k : Fin m, (θ.2.1 k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [tikhonovParamMap, b, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hμ.le]
    have h4 : ‖(tikhonovParamMap ν μ a h u m n N f θ - b) (Sum.inr (Sum.inr (Sum.inr 0)))‖ ^ 2 =
        μ * θ.2.2 ^ 2 := by
      simp [tikhonovParamMap, b, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hμ.le]
    rw [h1, h2, h3, h4, tikhonovObj1D]; ring
  obtain ⟨θStar, hMin, hUniq⟩ := quadratic_proj_existsUnique
    (⊤ : Submodule ℝ ((Fin m → ℝ) × (Fin m → ℝ) × ℝ)) (tikhonovParamMap ν μ a h u m n N f) b hNorm
    fun δ _ hδ ↦ by
      refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) ?_)
      · have hk := congrArg (fun v ↦ v (Sum.inr (Sum.inl k))) hδ
        simp only [tikhonovParamMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr hν).ne'
      · have hk := congrArg (fun v ↦ v (Sum.inr (Sum.inr (Sum.inl k)))) hδ
        simp only [tikhonovParamMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr hμ).ne'
      · have hk := congrArg (fun v ↦ v (Sum.inr (Sum.inr (Sum.inr 0)))) hδ
        simp only [tikhonovParamMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr hμ).ne'
  refine ⟨θStar, isMinOn_univ_iff.mpr fun θ ↦ hMin.2 Submodule.mem_top, fun θ hθ ↦ ?_⟩
  exact hUniq θ ⟨Submodule.mem_top, isMinOn_iff.mpr fun x _ ↦ isMinOn_univ_iff.mp hθ x⟩

end LinearPredictionModels

/-! ### Constant-coefficient stride-`n` Prony models and exponential sums -/

section PronyModels

section RingProny

variable {R : Type*} [CommRing R]

/-- Constant-coefficient stride-`n` linear prediction model of order `m` over `R`:
`g i = ∑ k : Fin m, p k * g (i - (m - k) * n)` for all `i : ℤ`. -/
@[expose]
def SatisfiesConstStrideModel (m n : ℕ) (p : Fin m → R) (g : ℤ → R) : Prop :=
  ∀ i : ℤ, g i = ∑ k : Fin m, p k * g (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ))
/-- Definitional unfolding of `SatisfiesConstStrideModel`. -/
theorem satisfiesConstStrideModel_def (m n : ℕ) (p : Fin m → R) (g : ℤ → R) :
    SatisfiesConstStrideModel m n p g ↔
      ∀ i : ℤ, g i = ∑ k : Fin m, p k * g (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) := Iff.rfl
/-- Simplification characterization of `SatisfiesConstStrideModel`. -/
@[simp, grind =]
theorem satisfiesConstStrideModel_iff {m n : ℕ} {p : Fin m → R} {g : ℤ → R} :
    SatisfiesConstStrideModel m n p g ↔
      ∀ i : ℤ, g i = ∑ k : Fin m, p k * g (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) := Iff.rfl

/-- Characteristic polynomial `p(λ) = ∑_{k=0}^{m-1} p_k λ^k - λ^m` of an order-`m` model. -/
@[expose]
noncomputable def pronyCharPoly (m : ℕ) (p : Fin m → R) : R[X] :=
  (∑ k : Fin m, Polynomial.C (p k) * Polynomial.X ^ k.val) - Polynomial.X ^ m
/-- Definitional formula for `pronyCharPoly`. -/
theorem pronyCharPoly_def (m : ℕ) (p : Fin m → R) :
    pronyCharPoly m p =
      (∑ k : Fin m, Polynomial.C (p k) * Polynomial.X ^ k.val) - Polynomial.X ^ m := rfl
/-- `pronyCharPoly m p` equals `-(LinearRecurrence.mk m p).charPoly`. -/
theorem pronyCharPoly_eq_neg_charPoly (m : ℕ) (p : Fin m → R) :
    pronyCharPoly m p = -(LinearRecurrence.mk m p).charPoly := by
  simp only [pronyCharPoly, LinearRecurrence.charPoly, neg_sub, ← C_mul_X_pow_eq_monomial, C_1,
    one_mul]
/-- Over a nontrivial ring, `(pronyCharPoly m p).natDegree = m`. -/
theorem pronyCharPoly_natDegree_eq [Nontrivial R] (m : ℕ) (p : Fin m → R) :
    (pronyCharPoly m p).natDegree = m := by
  rw [pronyCharPoly_eq_neg_charPoly, Polynomial.natDegree_neg]
  exact Polynomial.natDegree_eq_of_degree_eq_some (LinearRecurrence.mk m p).charPoly_degree_eq_order
/-- Over a nontrivial ring, `pronyCharPoly m p` is nonzero. -/
theorem pronyCharPoly_ne_zero [Nontrivial R] (m : ℕ) (p : Fin m → R) : pronyCharPoly m p ≠ 0 := by
  rw [pronyCharPoly_eq_neg_charPoly, neg_ne_zero]
  exact (LinearRecurrence.mk m p).charPoly_monic.ne_zero
/-- Explicit constant term of `pronyCharPoly m p`. -/
theorem pronyCharPoly_coeff_zero (m : ℕ) (p : Fin m → R) :
    (pronyCharPoly m p).coeff 0 = if h : 0 < m then p ⟨0, h⟩ else -1 := by
  rw [pronyCharPoly, coeff_sub, finsetSum_coeff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hXm : (Polynomial.X ^ m : R[X]).coeff 0 = 0 := by
      rw [coeff_X_pow]; exact ite_eq_right fun h ↦ absurd h.symm hm.ne'
    have hsum : (∑ k : Fin m, (Polynomial.C (p k) * Polynomial.X ^ k.val).coeff 0) = p ⟨0, hm⟩ := by
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro k _ hk
        rw [coeff_C_mul_X_pow]; exact ite_eq_right fun h0k ↦ absurd (Fin.ext h0k.symm) hk
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum, hXm, sub_zero, dite_eq_left hm]
/-- `0` is a root of `pronyCharPoly m p` iff its constant term vanishes. -/
theorem isRoot_zero_pronyCharPoly_iff (m : ℕ) (p : Fin m → R) :
    (pronyCharPoly m p).IsRoot 0 ↔ (pronyCharPoly m p).coeff 0 = 0 := by
  rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
/-- `pronyCharPoly m p` is separable iff `(LinearRecurrence.mk m p).charPoly` is separable. -/
theorem pronyCharPoly_separable_iff (m : ℕ) (p : Fin m → R) :
    (pronyCharPoly m p).Separable ↔ (LinearRecurrence.mk m p).charPoly.Separable := by
  rw [pronyCharPoly_eq_neg_charPoly]; simp only [Polynomial.Separable, derivative_neg]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg_left.neg_right, fun h ↦ h.neg_left.neg_right⟩
/-- When `(pronyCharPoly m p).coeff 0 ≠ 0`, every root of `pronyCharPoly m p` is nonzero. -/
theorem pronyCharPoly_roots_ne_zero [IsDomain R] [DecidableEq R] {m : ℕ} {p : Fin m → R}
    (h0 : (pronyCharPoly m p).coeff 0 ≠ 0) :
    ∀ lam ∈ (pronyCharPoly m p).roots.toFinset, lam ≠ 0 := by
  intro lam hlam hlam0; subst hlam0
  exact h0 ((isRoot_zero_pronyCharPoly_iff m p).mp
    ((Polynomial.mem_roots (pronyCharPoly_ne_zero m p)).mp (Multiset.mem_toFinset.mp hlam)))

end RingProny

/-- Equivalence between `SatisfiesVaryingModel` at `u = constVariation` and
`SatisfiesConstStrideModel`. -/
theorem satisfiesVaryingModel_constVariation_iff_constStride (a h : ℝ) (m n : ℕ)
    (p q : Fin m → ℝ) (qLead : ℝ) (f : ℤ → ℝ) :
    SatisfiesVaryingModel a h constVariation m n p q qLead f ↔
      SatisfiesConstStrideModel m n p f := by
  simp only [SatisfiesVaryingModel, predResidual_constVariation, sub_eq_zero,
    SatisfiesConstStrideModel]

/-- Real part of a complex solution to a real-coefficient stride-`n` model solves the real model. -/
theorem re_satisfiesConstStrideModel_of_real {m n : ℕ} {p : Fin m → ℝ} {g : ℤ → ℂ}
    (hg : SatisfiesConstStrideModel m n (fun k ↦ (p k : ℂ)) g) :
    SatisfiesConstStrideModel m n p (fun i ↦ (g i).re) := fun i ↦ by
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using congrArg Complex.re (hg i)

/-- Imaginary part of a complex solution to a real-coefficient stride-`n` model solves it. -/
theorem im_satisfiesConstStrideModel_of_real {m n : ℕ} {p : Fin m → ℝ} {g : ℤ → ℂ}
    (hg : SatisfiesConstStrideModel m n (fun k ↦ (p k : ℂ)) g) :
    SatisfiesConstStrideModel m n p (fun i ↦ (g i).im) := fun i ↦ by
  simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] using congrArg Complex.im (hg i)

/-- When `pronyCharPoly m p` is separable over `ℂ`, it has `m` distinct complex roots. -/
theorem pronyCharPoly_roots_card_of_separable {m : ℕ} {p : Fin m → ℂ}
    (hsep : (pronyCharPoly m p).Separable) : (pronyCharPoly m p).roots.toFinset.card = m := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    ← (IsAlgClosed.splits (pronyCharPoly m p)).natDegree_eq_card_roots, pronyCharPoly_natDegree_eq]

private lemma zpow_sum_satisfies_recurrence {m : ℕ} {p : Fin m → ℂ}
    (h0 : (pronyCharPoly m p).coeff 0 ≠ 0) (c : ℂ → ℂ) (r : ℤ) :
    (∑ lam ∈ (pronyCharPoly m p).roots.toFinset, c lam * lam ^ (r + (m : ℤ))) =
      ∑ k : Fin m,
        p k * ∑ lam ∈ (pronyCharPoly m p).roots.toFinset, c lam * lam ^ (r + (k.val : ℤ)) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  have hlam0 : lam ≠ 0 := pronyCharPoly_roots_ne_zero h0 lam hlam
  have hroot : (pronyCharPoly m p).eval lam = 0 :=
    (Polynomial.mem_roots (pronyCharPoly_ne_zero m p)).mp (Multiset.mem_toFinset.mp hlam)
  simp only [pronyCharPoly, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    sub_eq_zero] at hroot
  rw [zpow_add₀ hlam0, zpow_natCast, ← hroot, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [zpow_add₀ hlam0, zpow_natCast]; ring

private lemma eq_zero_of_recurrence_zero_nat {m : ℕ} {p : Fin m → ℂ}
    (h0 : (pronyCharPoly m p).coeff 0 ≠ 0) {d : ℤ → ℂ}
    (hdPos : ∀ r : ℕ, d (r : ℤ) = 0)
    (hdRec : ∀ r : ℤ, d (r + (m : ℤ)) = ∑ k : Fin m, p k * d (r + (k.val : ℤ))) :
    ∀ r : ℤ, d r = 0 := by
  intro r; rcases le_or_gt (0 : ℤ) r with hr | _
  · lift r to ℕ using hr; exact hdPos r
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hdRec r
    · have hp0 : p ⟨0, hm⟩ ≠ 0 := by
        have hc := pronyCharPoly_coeff_zero m p; rw [dite_eq_left hm] at hc; rwa [← hc]
      have hneg : ∀ s : ℕ, d (-(s : ℤ)) = 0 := fun s ↦ by
        induction s using Nat.strong_induction_on with
        | ind s ih =>
          rcases Nat.eq_zero_or_pos s with rfl | _
          · simpa using hdPos 0
          · have evalTerm : ∀ k : ℕ, 0 < k → k ≤ m → d (-(s : ℤ) + (k : ℤ)) = 0 := fun k _ _ ↦ by
              rcases le_or_gt s k with _ | _
              · have hEq : -(s : ℤ) + (k : ℤ) = ((k - s : ℕ) : ℤ) := by omega
                rw [hEq]; exact hdPos (k - s)
              · have hEq : -(s : ℤ) + (k : ℤ) = -(((s - k : ℕ) : ℤ)) := by omega
                rw [hEq]; exact ih (s - k) (by omega)
            have hrec := hdRec (-(s : ℤ))
            have hsum : (∑ k : Fin m, p k * d (-(s : ℤ) + (k.val : ℤ))) =
                p ⟨0, hm⟩ * d (-(s : ℤ)) := by
              rw [Finset.sum_eq_single ⟨0, hm⟩]
              · simp
              · intro k _ hk
                rw [evalTerm k.val (Nat.pos_of_ne_zero fun hv ↦ hk (Fin.ext hv)) k.isLt.le,
                  mul_zero]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            rw [evalTerm m hm le_rfl, hsum] at hrec
            exact (mul_eq_zero.mp hrec.symm).resolve_left hp0
      have hnegEq : r = -((-r).toNat : ℤ) := by omega
      rw [hnegEq]; exact hneg (-r).toNat

private lemma zpow_sum_coeff_unique {m : ℕ} {p : Fin m → ℂ}
    (h0 : (pronyCharPoly m p).coeff 0 ≠ 0) (c₁ c₂ : (pronyCharPoly m p).roots.toFinset → ℂ)
    (hEq : ∀ r : ℕ, (∑ lam : (pronyCharPoly m p).roots.toFinset, c₁ lam * (lam : ℂ) ^ r) =
      ∑ lam : (pronyCharPoly m p).roots.toFinset, c₂ lam * (lam : ℂ) ^ r) : c₁ = c₂ := by
  classical
  let s := (pronyCharPoly m p).roots.toFinset
  have hNat : ∀ r : ℕ,
      ∑ lam ∈ s, (Polynomial.C (if hlam : lam ∈ s then c₁ ⟨lam, hlam⟩ else 0)).eval (r : ℂ) *
          lam ^ r =
        ∑ lam ∈ s, (Polynomial.C (if hlam : lam ∈ s then c₂ ⟨lam, hlam⟩ else 0)).eval (r : ℂ) *
          lam ^ r := fun r ↦ by
    have hside (c : s → ℂ) :
        ∑ lam ∈ s, (Polynomial.C (if hlam : lam ∈ s then c ⟨lam, hlam⟩ else 0)).eval (r : ℂ) *
            lam ^ r = ∑ lam : s, c lam * (lam : ℂ) ^ r := by
      rw [← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun lam _ ↦ by simp only [eval_C]; rw [dite_eq_left lam.2]
    rw [hside c₁, hside c₂, hEq r]
  have hPoly := (TauCeti.sum_eval_mul_pow_eq_iff (pronyCharPoly_roots_ne_zero h0)).mp hNat
  ext ⟨lam, hlam⟩
  have hC := congrArg (fun Q : ℂ[X] ↦ Q.coeff 0) (hPoly lam hlam)
  simp only [coeff_C, ite_true] at hC; rwa [dite_eq_left hlam, dite_eq_left hlam] at hC

/-- **Prony representation theorem (unique coefficients).**
Assume positive stride `0 < n`, nonzero constant term `(pronyCharPoly m p).coeff 0 ≠ 0`, and
simple roots `(pronyCharPoly m p).Separable`. Then `g : ℤ → ℂ` satisfies
`SatisfiesConstStrideModel m n p g` iff on each residue class `i : Fin n`, there exists a
unique coefficient function `c` on the characteristic roots such that
`g (r * n + i) = ∑ λ, c λ * λ ^ r` for all `r : ℤ`. -/
theorem satisfiesConstStrideModel_iff_exists_unique_zpow_sum {m n : ℕ} (hn : 0 < n)
    {p : Fin m → ℂ} (h0 : (pronyCharPoly m p).coeff 0 ≠ 0)
    (hsep : (pronyCharPoly m p).Separable) (g : ℤ → ℂ) :
    SatisfiesConstStrideModel m n p g ↔
      ∀ i : Fin n, ∃! c : (pronyCharPoly m p).roots.toFinset → ℂ,
        ∀ r : ℤ, g (r * (n : ℤ) + (i.val : ℤ)) =
          ∑ lam : (pronyCharPoly m p).roots.toFinset, c lam * (lam : ℂ) ^ r := by
  classical
  let E : LinearRecurrence ℂ := LinearRecurrence.mk m p
  have hE0 : E.charPoly.coeff 0 ≠ 0 := by
    rw [pronyCharPoly_eq_neg_charPoly m p, coeff_neg, neg_ne_zero] at h0; exact h0
  have hEroots : E.charPoly.roots = (pronyCharPoly m p).roots := by
    rw [pronyCharPoly_eq_neg_charPoly m p, Polynomial.roots_neg]
  have hEsep : E.charPoly.Separable := (pronyCharPoly_separable_iff m p).mp hsep
  constructor
  · intro hg i
    let u : ℤ → ℂ := fun r ↦ g (r * (n : ℤ) + (i.val : ℤ))
    have huRec : ∀ r : ℤ, u (r + (m : ℤ)) = ∑ k : Fin m, p k * u (r + (k.val : ℤ)) := fun r ↦ by
      refine (hg ((r + (m : ℤ)) * (n : ℤ) + (i.val : ℤ))).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hsub : ((m - k.val : ℕ) : ℤ) = (m : ℤ) - (k.val : ℤ) := Int.ofNat_sub k.isLt.le
      have hidx : (r + (m : ℤ)) * (n : ℤ) + (i.val : ℤ) - ((m - k.val : ℕ) : ℤ) * (n : ℤ) =
          (r + (k.val : ℤ)) * (n : ℤ) + (i.val : ℤ) := by rw [hsub]; ring
      rw [hidx]
    have huSol : E.IsSolution (fun r : ℕ ↦ u (r : ℤ)) := fun r ↦ by
      simpa only [E, Int.cast_natCast, Nat.cast_add] using huRec (r : ℤ)
    obtain ⟨P, hPdeg, hPeq⟩ := E.exists_eq_sum_eval_mul_pow
      (IsAlgClosed.splits E.charPoly) hE0 huSol
    have hPconst : ∀ θ ∈ (pronyCharPoly m p).roots.toFinset, ∃ a : ℂ, P θ = Polynomial.C a := by
      intro θ hθ
      have hdeg1 : (P θ).degree < (1 : ℕ) := lt_of_lt_of_le
        (hPdeg θ (hEroots ▸ Multiset.mem_toFinset.mp hθ))
        (by exact_mod_cast Polynomial.rootMultiplicity_le_one_of_separable hEsep θ)
      have hle0 : (P θ).natDegree ≤ 0 := by
        by_cases hPz : P θ = 0
        · simp [hPz]
        · exact (Nat.lt_one_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt hPz).mpr hdeg1)).le
      exact ⟨(P θ).coeff 0, Polynomial.eq_C_of_natDegree_le_zero hle0⟩
    choose a ha using hPconst
    let c : (pronyCharPoly m p).roots.toFinset → ℂ := fun lam ↦ a lam.1 lam.2
    let cExt : ℂ → ℂ :=
      fun lam ↦ if hlam : lam ∈ (pronyCharPoly m p).roots.toFinset then a lam hlam else 0
    refine ⟨c, fun r ↦ ?_, fun c' hc' ↦ zpow_sum_coeff_unique h0 c' c fun r ↦ ?_⟩
    · let v : ℤ → ℂ := fun t ↦ ∑ lam ∈ (pronyCharPoly m p).roots.toFinset, cExt lam * lam ^ t
      have hvEq : ∀ t : ℤ, u t = v t := fun t ↦ sub_eq_zero.mp
        (eq_zero_of_recurrence_zero_nat h0 (d := fun t ↦ u t - v t) (fun s ↦ by
          rw [sub_eq_zero, hPeq s, hEroots]
          refine Finset.sum_congr rfl fun lam hlam ↦ ?_
          rw [ha lam hlam, eval_C, zpow_natCast]; dsimp only [cExt]; rw [dite_eq_left hlam])
        (fun s ↦ by
          have hvRec := zpow_sum_satisfies_recurrence h0 cExt s
          have hSum : ∑ k : Fin m, p k * (u (s + (k.val : ℤ)) - v (s + (k.val : ℤ))) =
              (∑ k : Fin m, p k * u (s + (k.val : ℤ))) -
                ∑ k : Fin m, p k * v (s + (k.val : ℤ)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [hSum, ← huRec s, ← hvRec]) t)
      have hfin : v r = ∑ lam : (pronyCharPoly m p).roots.toFinset, c lam * (lam : ℂ) ^ r := by
        dsimp only [v]; rw [← Finset.sum_coe_sort (pronyCharPoly m p).roots.toFinset]
        exact Finset.sum_congr rfl fun lam _ ↦ by dsimp only [c, cExt]; rw [dite_eq_left lam.2]
      exact (hvEq r).trans hfin
    · have h2 : u (r : ℤ) =
          ∑ lam : (pronyCharPoly m p).roots.toFinset, c lam * (lam : ℂ) ^ r := by
        rw [hPeq r, hEroots, ← Finset.sum_coe_sort (pronyCharPoly m p).roots.toFinset]
        exact Finset.sum_congr rfl fun lam _ ↦ by rw [ha lam.1 lam.2, eval_C]
      simpa only [zpow_natCast] using (hc' (r : ℤ)).symm.trans h2
  · intro h i'
    have hnPos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    let r : ℤ := i' / (n : ℤ); let remNat : ℕ := (i' % (n : ℤ)).toNat
    have hremNonneg : 0 ≤ i' % (n : ℤ) := Int.emod_nonneg i' (Int.natCast_ne_zero.mpr hn.ne')
    have hremLt : remNat < n := by
      have hlt : i' % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i' hnPos
      dsimp only [remNat]; omega
    let rem : Fin n := ⟨remNat, hremLt⟩
    have hi'Eq : i' = r * (n : ℤ) + (rem.val : ℤ) := by
      have hdiv : (i' / (n : ℤ)) * (n : ℤ) + i' % (n : ℤ) = i' := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod i' (n : ℤ)
      have hremEq : (rem.val : ℤ) = i' % (n : ℤ) := by dsimp only [rem, remNat]; omega
      dsimp only [r]; linarith
    obtain ⟨c, hc, _⟩ := h rem
    let cExt : ℂ → ℂ :=
      fun lam ↦ if hlam : lam ∈ (pronyCharPoly m p).roots.toFinset then c ⟨lam, hlam⟩ else 0
    have hcExt : ∀ t : ℤ, g (t * (n : ℤ) + (rem.val : ℤ)) =
        ∑ lam ∈ (pronyCharPoly m p).roots.toFinset, cExt lam * lam ^ t := fun t ↦ by
      rw [hc t, ← Finset.sum_coe_sort (pronyCharPoly m p).roots.toFinset]
      exact Finset.sum_congr rfl fun lam _ ↦ by dsimp only [cExt]; rw [dite_eq_left lam.2]
    have hStep := zpow_sum_satisfies_recurrence h0 cExt (r - (m : ℤ))
    have hLeft : (r - (m : ℤ)) + (m : ℤ) = r := by ring
    rw [hLeft, ← hcExt r] at hStep; rw [hi'Eq, hStep]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : ((m - k.val : ℕ) : ℤ) = (m : ℤ) - (k.val : ℤ) := Int.ofNat_sub k.isLt.le
    have hidx : (r * (n : ℤ) + (rem.val : ℤ)) - ((m - k.val : ℕ) : ℤ) * (n : ℤ) =
        (r - (m : ℤ) + (k.val : ℤ)) * (n : ℤ) + (rem.val : ℤ) := by rw [hsub]; ring
    rw [hidx, hcExt (r - (m : ℤ) + (k.val : ℤ))]

/-- Existential Prony representation: under positive stride, nonzero characteristic constant term,
and simple roots, `g` solves the constant-coefficient stride-`n` model iff on each residue class
`i : Fin n` it is a finite linear combination of `r`-th powers of the characteristic roots. -/
theorem satisfiesConstStrideModel_iff_exists_zpow_sum {m n : ℕ} (hn : 0 < n)
    {p : Fin m → ℂ} (h0 : (pronyCharPoly m p).coeff 0 ≠ 0)
    (hsep : (pronyCharPoly m p).Separable) (g : ℤ → ℂ) :
    SatisfiesConstStrideModel m n p g ↔
      ∀ i : Fin n, ∃ c : ℂ → ℂ,
        ∀ r : ℤ, g (r * (n : ℤ) + (i.val : ℤ)) =
          ∑ lam ∈ (pronyCharPoly m p).roots.toFinset, c lam * lam ^ r := by
  classical
  rw [satisfiesConstStrideModel_iff_exists_unique_zpow_sum hn h0 hsep]
  constructor
  · intro h i; obtain ⟨c, hc, _⟩ := h i
    refine ⟨fun lam ↦ if hlam : lam ∈ (pronyCharPoly m p).roots.toFinset then c ⟨lam, hlam⟩ else 0,
      fun r ↦ ?_⟩
    rw [hc r, ← Finset.sum_coe_sort (pronyCharPoly m p).roots.toFinset]
    exact Finset.sum_congr rfl fun lam _ ↦ by dsimp only; rw [dite_eq_left lam.2]
  · intro h i; obtain ⟨c, hc⟩ := h i
    let cSub : (pronyCharPoly m p).roots.toFinset → ℂ := fun lam ↦ c lam.1
    refine ⟨cSub, fun r ↦ ?_, fun c' hc' ↦ zpow_sum_coeff_unique h0 c' cSub fun r ↦ ?_⟩
    · rw [hc r, ← Finset.sum_coe_sort (pronyCharPoly m p).roots.toFinset]
    · have h2 := hc (r : ℤ)
      rw [← Finset.sum_coe_sort (pronyCharPoly m p).roots.toFinset] at h2
      simpa only [zpow_natCast] using (hc' (r : ℤ)).symm.trans h2

/-- Continuous exponential-sum extension `g(x) = ∑ j, cTilde j * exp (μ j * x)`. -/
@[expose]
noncomputable def expSumExtension {m : ℕ} (cTilde μ : Fin m → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin m, cTilde j * Complex.exp (μ j * (x : ℂ))
/-- Definitional formula for `expSumExtension`. -/
theorem expSumExtension_def {m : ℕ} (cTilde μ : Fin m → ℂ) (x : ℝ) :
    expSumExtension cTilde μ x = ∑ j : Fin m, cTilde j * Complex.exp (μ j * (x : ℂ)) := rfl
/-- `expSumExtension` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_expSumExtension {m : ℕ} (cTilde μ : Fin m → ℂ) :
    ContDiff ℝ ⊤ (expSumExtension cTilde μ) := by
  have hterm : ∀ j : Fin m,
      ContDiff ℝ ⊤ (fun x : ℝ ↦ cTilde j * Complex.exp (μ j * (x : ℂ))) := fun j ↦
    contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact ContDiff.sum fun j _ ↦ hterm j
/-- The real part of `expSumExtension` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_re_expSumExtension {m : ℕ} (cTilde μ : Fin m → ℂ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ (expSumExtension cTilde μ x).re) :=
  Complex.reCLM.contDiff.comp (contDiff_expSumExtension cTilde μ)
/-- The imaginary part of `expSumExtension` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_im_expSumExtension {m : ℕ} (cTilde μ : Fin m → ℂ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ (expSumExtension cTilde μ x).im) :=
  Complex.imCLM.contDiff.comp (contDiff_expSumExtension cTilde μ)

/-- Grid evaluation identity: at `x = gridPoint a h (r * n + i)` with coarse step `d = n * h`,
`expSumExtension cTilde μ x` expands in `r`-th powers of `exp (μ j * d)`. -/
theorem expSumExtension_grid_eq {m : ℕ} (cTilde μ : Fin m → ℂ) (a h : ℝ) (n : ℕ) (r i : ℤ) :
    expSumExtension cTilde μ (gridPoint a h (r * (n : ℤ) + i)) =
      ∑ j : Fin m, (cTilde j * Complex.exp (μ j * ((a : ℂ) + (i : ℂ) * (h : ℂ)))) *
        (Complex.exp (μ j * (((n : ℝ) * h : ℝ) : ℂ))) ^ r := by
  simp only [expSumExtension, gridPoint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : μ j * ((a + ((r * (n : ℤ) + i : ℤ) : ℝ) * h : ℝ) : ℂ) =
      μ j * ((a : ℂ) + (i : ℂ) * (h : ℂ)) + (r : ℂ) * (μ j * (((n : ℝ) * h : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul]; ring

/-- Unit-coarse-step (`n * h = 1`) specialization of `expSumExtension_grid_eq`. -/
theorem expSumExtension_unitStep_grid_eq {m : ℕ} (cTilde μ : Fin m → ℂ) {a h : ℝ} {n : ℕ}
    (hd : (n : ℝ) * h = 1) (r i : ℤ) :
    expSumExtension cTilde μ (a + (r : ℝ) + (i : ℝ) * h) =
      ∑ j : Fin m, (cTilde j * Complex.exp (μ j * ((a : ℂ) + (i : ℂ) * (h : ℂ)))) *
        (Complex.exp (μ j)) ^ r := by
  have hgrid : gridPoint a h (r * (n : ℤ) + i) = a + (r : ℝ) + (i : ℝ) * h := by
    simp only [gridPoint, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    calc a + ((r : ℝ) * (n : ℝ) + (i : ℝ)) * h
        = a + (r : ℝ) * ((n : ℝ) * h) + (i : ℝ) * h := by ring
      _ = a + (r : ℝ) + (i : ℝ) * h := by rw [hd, mul_one]
  rw [← hgrid, expSumExtension_grid_eq]; simp [hd]

/-- If every characteristic base `exp (μ j * (n * h))` is a root of `pronyCharPoly m p`, then
sampling `expSumExtension cTilde μ` on `gridPoint a h` satisfies
`SatisfiesConstStrideModel m n p`. -/
theorem expSumExtension_grid_satisfies_model {m n : ℕ} (cTilde μ : Fin m → ℂ) (a h : ℝ)
    (p : Fin m → ℂ)
    (hroots : ∀ j : Fin m,
      (pronyCharPoly m p).IsRoot (Complex.exp (μ j * (((n : ℝ) * h : ℝ) : ℂ)))) :
    SatisfiesConstStrideModel m n p (fun i ↦ expSumExtension cTilde μ (gridPoint a h i)) := by
  intro i; simp only [expSumExtension, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hroot := hroots j
  simp only [pronyCharPoly, Polynomial.IsRoot.def, eval_sub, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, sub_eq_zero] at hroot
  set lam := Complex.exp (μ j * (((n : ℝ) * h : ℝ) : ℂ))
  have hne : lam ≠ 0 := Complex.exp_ne_zero _
  have hShift : ∀ k : Fin m,
      Complex.exp (μ j * (gridPoint a h (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) : ℂ)) =
        Complex.exp (μ j * (gridPoint a h i : ℂ)) * lam ^ (-(m : ℤ) + (k.val : ℤ)) := fun k ↦ by
    have hsub : ((m - k.val : ℕ) : ℤ) = (m : ℤ) - (k.val : ℤ) := Int.ofNat_sub k.isLt.le
    have hexp : μ j * (gridPoint a h (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) : ℂ) =
        μ j * (gridPoint a h i : ℂ) +
          ((-(m : ℤ) + (k.val : ℤ) : ℤ) : ℂ) * (μ j * (((n : ℝ) * h : ℝ) : ℂ)) := by
      simp only [gridPoint]; rw [hsub]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul]
  have hMain : Complex.exp (μ j * (gridPoint a h i : ℂ)) =
      Complex.exp (μ j * (gridPoint a h i : ℂ)) * lam ^ (-(m : ℤ)) * lam ^ m := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one]
  calc cTilde j * Complex.exp (μ j * (gridPoint a h i : ℂ))
      = cTilde j * (Complex.exp (μ j * (gridPoint a h i : ℂ)) *
          lam ^ (-(m : ℤ)) * lam ^ m) := by rw [← hMain]
    _ = cTilde j * Complex.exp (μ j * (gridPoint a h i : ℂ)) * lam ^ (-(m : ℤ)) *
          ∑ k : Fin m, p k * lam ^ k.val := by rw [← hroot]; ring
    _ = ∑ k : Fin m, p k * (cTilde j *
          Complex.exp (μ j * (gridPoint a h (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) : ℂ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hShift k, zpow_add₀ hne, zpow_natCast]; ring

/-- Real-part smooth basis functions satisfy the real stride-`n` model when `p` is real. -/
theorem re_expSumExtension_grid_satisfies_model {m n : ℕ} (cTilde μ : Fin m → ℂ) (a h : ℝ)
    (p : Fin m → ℝ)
    (hroots : ∀ j : Fin m, (pronyCharPoly m (fun k ↦ (p k : ℂ))).IsRoot
      (Complex.exp (μ j * (((n : ℝ) * h : ℝ) : ℂ)))) :
    SatisfiesConstStrideModel m n p (fun i ↦ (expSumExtension cTilde μ (gridPoint a h i)).re) :=
  re_satisfiesConstStrideModel_of_real
    (expSumExtension_grid_satisfies_model cTilde μ a h (fun k ↦ (p k : ℂ)) hroots)

/-- Imaginary-part smooth basis functions satisfy the real stride-`n` model when `p` is real. -/
theorem im_expSumExtension_grid_satisfies_model {m n : ℕ} (cTilde μ : Fin m → ℂ) (a h : ℝ)
    (p : Fin m → ℝ)
    (hroots : ∀ j : Fin m, (pronyCharPoly m (fun k ↦ (p k : ℂ))).IsRoot
      (Complex.exp (μ j * (((n : ℝ) * h : ℝ) : ℂ)))) :
    SatisfiesConstStrideModel m n p (fun i ↦ (expSumExtension cTilde μ (gridPoint a h i)).im) :=
  im_satisfiesConstStrideModel_of_real
    (expSumExtension_grid_satisfies_model cTilde μ a h (fun k ↦ (p k : ℂ)) hroots)

end PronyModels

/-! ### Univariate variational approximation-extension -/

section VariationalExtension

/-- Data-fidelity functional `E(g) = ∑_{i=0}^N (f_i - g_i)^2`. -/
@[expose]
def dataError1D (N : ℕ) (f g : ℤ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (0 : ℤ) (N : ℤ), (f i - g i) ^ 2
/-- Definitional formula for `dataError1D`. -/
theorem dataError1D_def (N : ℕ) (f g : ℤ → ℝ) :
    dataError1D N f g = ∑ i ∈ Finset.Icc (0 : ℤ) (N : ℤ), (f i - g i) ^ 2 := rfl
/-- `dataError1D` is always nonnegative. -/
theorem dataError1D_nonneg (N : ℕ) (f g : ℤ → ℝ) : 0 ≤ dataError1D N f g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `dataError1D N f g = 0` iff `f` and `g` agree on `Finset.Icc 0 N`. -/
theorem dataError1D_eq_zero_iff (N : ℕ) (f g : ℤ → ℝ) :
    dataError1D N f g = 0 ↔ ∀ i ∈ Finset.Icc (0 : ℤ) (N : ℤ), f i = g i := by
  rw [dataError1D, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]

/-- `p`-th order forward-difference smoothness functional
`S_p(g) = ∑_{n₀ ≤ i ≤ n₁ - p} (Δ^p g_i)^2`. -/
@[expose]
def smoothness1D (p : ℕ) (n₀ n₁ : ℤ) (g : ℤ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc n₀ (n₁ - (p : ℤ)), (Δ_[(1 : ℤ)]^[p] g i) ^ 2
/-- Definitional formula for `smoothness1D`. -/
theorem smoothness1D_def (p : ℕ) (n₀ n₁ : ℤ) (g : ℤ → ℝ) :
    smoothness1D p n₀ n₁ g = ∑ i ∈ Finset.Icc n₀ (n₁ - (p : ℤ)), (Δ_[(1 : ℤ)]^[p] g i) ^ 2 := rfl
/-- `smoothness1D` is always nonnegative. -/
theorem smoothness1D_nonneg (p : ℕ) (n₀ n₁ : ℤ) (g : ℤ → ℝ) : 0 ≤ smoothness1D p n₀ n₁ g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `smoothness1D p n₀ n₁ g = 0` iff `(Δ^p g)_i = 0` for all `i ∈ [n₀, n₁ - p]`. -/
theorem smoothness1D_eq_zero_iff (p : ℕ) (n₀ n₁ : ℤ) (g : ℤ → ℝ) :
    smoothness1D p n₀ n₁ g = 0 ↔
      ∀ i ∈ Finset.Icc n₀ (n₁ - (p : ℤ)), Δ_[(1 : ℤ)]^[p] g i = 0 := by
  rw [smoothness1D, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff]

private lemma fwdDiff_iter_intCast_eq (p : ℕ) (f : ℝ → ℝ) (i : ℤ) :
    Δ_[(1 : ℤ)]^[p] (fun t : ℤ ↦ f (t : ℝ)) i = Δ_[(1 : ℝ)]^[p] f (i : ℝ) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]

/-- Every polynomial of degree strictly less than `p` has vanishing `smoothness1D p`. -/
theorem smoothness1D_poly_eq_zero {p : ℕ} (n₀ n₁ : ℤ) {P : ℝ[X]}
    (hP : P.degree < (p : WithBot ℕ)) :
    smoothness1D p n₀ n₁ (fun i : ℤ ↦ P.eval (i : ℝ)) = 0 := by
  rw [smoothness1D_eq_zero_iff]; intro i _
  rw [fwdDiff_iter_intCast_eq p P.eval i]
  rcases eq_or_ne P 0 with rfl | hPz
  · simp [fwdDiff_iter_eq_sum_shift]
  · exact congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      ((Polynomial.natDegree_lt_iff_degree_lt hPz).mpr hP)) (i : ℝ)

private lemma prod_sub_nat_eq_descFactorial (m j : ℕ) :
    ∏ r ∈ Finset.range j, ((m : ℝ) - (r : ℝ)) = (m.descFactorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    rcases lt_or_ge j m with hjm | hmj
    · rw [← Nat.cast_sub hjm.le, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hmj), Nat.cast_zero]
      rcases hmj.eq_or_lt with rfl | hmjl
      · simp
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hmjl]

private lemma fwdDiff_iter_congr_Icc {p : ℕ} {n₀ n₁ : ℤ} {g₁ g₂ : ℤ → ℝ}
    (hEq : ∀ i ∈ Finset.Icc n₀ n₁, g₁ i = g₂ i) {i : ℤ}
    (hi : i ∈ Finset.Icc n₀ (n₁ - (p : ℤ))) :
    Δ_[(1 : ℤ)]^[p] g₁ i = Δ_[(1 : ℤ)]^[p] g₂ i := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkLe : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hiMem : i + k • (1 : ℤ) ∈ Finset.Icc n₀ n₁ := by
    rw [Finset.mem_Icc] at hi ⊢; simp only [nsmul_eq_mul, mul_one]; omega
  rw [hEq _ hiMem]

private lemma eq_zero_of_fwdDiff_iter_eq_zero_right {p : ℕ} {n₀ n₁ : ℤ} {d : ℤ → ℝ}
    (hInit : ∀ m : ℕ, m < p → d (n₀ + (m : ℤ)) = 0)
    (hDiff : ∀ i ∈ Finset.Icc n₀ (n₁ - (p : ℤ)), Δ_[(1 : ℤ)]^[p] d i = 0)
    (m : ℕ) (hm : n₀ + (m : ℤ) ≤ n₁) : d (n₀ + (m : ℤ)) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m p with hmp | _
    · exact hInit m hmp
    · let i : ℤ := n₀ + ((m - p : ℕ) : ℤ)
      have hd0 := hDiff i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ] at hd0
      have hPrev : ∑ k ∈ Finset.range p,
          ((-1 : ℤ) ^ (p - k) * ↑(p.choose k)) • d (i + k • (1 : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkp : k < p := Finset.mem_range.mp hk
        have hidx : i + k • (1 : ℤ) = n₀ + ((m - p + k : ℕ) : ℤ) := by
          simp only [i, nsmul_eq_mul, mul_one]; omega
        rw [hidx, ih (m - p + k) (by omega) (by omega), smul_zero]
      have hLast : i + p • (1 : ℤ) = n₀ + (m : ℤ) := by simp only [i, nsmul_eq_mul, mul_one]; omega
      rw [hPrev, zero_add] at hd0
      simpa only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul,
        hLast] using hd0

/-- Kernel characterization of `smoothness1D`: `smoothness1D p n₀ n₁ g = 0` iff `g` agrees on
`Finset.Icc n₀ n₁` with a polynomial `P` of degree strictly less than `p`. -/
theorem smoothness1D_eq_zero_iff_exists_polynomial (p : ℕ) (n₀ n₁ : ℤ) (g : ℤ → ℝ) :
    smoothness1D p n₀ n₁ g = 0 ↔
      ∃ P : ℝ[X], P.degree < (p : WithBot ℕ) ∧
        ∀ i ∈ Finset.Icc n₀ n₁, g i = P.eval (i : ℝ) := by
  constructor
  · intro hg; rw [smoothness1D_eq_zero_iff] at hg
    rcases lt_or_ge n₁ n₀ with _ | _
    · refine ⟨0, by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe p, fun i hi ↦ ?_⟩
      exfalso; rw [Finset.mem_Icc] at hi; omega
    · let L : ℕ := (n₁ - n₀).toNat + 1; let K : ℕ := min p L
      let term : ℕ → ℝ[X] := fun j ↦
        Polynomial.C (Δ_[(1 : ℤ)]^[j] g n₀ / (Nat.factorial j : ℝ)) *
          (∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C ((n₀ + (r : ℤ) : ℤ) : ℝ)))
      let P : ℝ[X] := ∑ j ∈ Finset.range K, term j
      have hDegTerm : ∀ j ∈ Finset.range K, (term j).degree < (p : WithBot ℕ) := fun j hj ↦ by
        have hjp : j < p := lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left _ _)
        have hProdDeg : (∏ r ∈ Finset.range j,
            (Polynomial.X - Polynomial.C ((n₀ + (r : ℤ) : ℤ) : ℝ))).degree ≤ (j : WithBot ℕ) := by
          refine (Polynomial.degree_prod_le _ _).trans_eq ?_
          rw [Finset.sum_congr rfl fun r _ ↦ Polynomial.degree_X_sub_C _]; simp
        exact (Polynomial.degree_mul_le _ _).trans_lt
          (((add_le_add Polynomial.degree_C_le hProdDeg).trans_eq (zero_add _)).trans_lt
            (Nat.cast_lt.mpr hjp))
      have hPDeg : P.degree < (p : WithBot ℕ) := by
        rcases Nat.eq_zero_or_pos K with hK0 | _
        · have hPz : P = 0 := by simp [P, hK0]
          rw [hPz, Polynomial.degree_zero]; exact WithBot.bot_lt_coe p
        · exact (Polynomial.degree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr hDegTerm)
      have hPEval : ∀ m : ℕ, P.eval ((n₀ + (m : ℤ) : ℤ) : ℝ) =
          ∑ j ∈ Finset.range K, (m.choose j : ℝ) * Δ_[(1 : ℤ)]^[j] g n₀ := fun m ↦ by
        simp only [P, term, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hProd : ∏ r ∈ Finset.range j,
            (((n₀ + (m : ℤ) : ℤ) : ℝ) - ((n₀ + (r : ℤ) : ℤ) : ℝ)) = (m.descFactorial j : ℝ) := by
          rw [← prod_sub_nat_eq_descFactorial m j]
          exact Finset.prod_congr rfl fun r _ ↦ by push_cast; ring
        rw [hProd, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        have hfact : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [hfact]
      have hInit : ∀ m : ℕ, m < K → g (n₀ + (m : ℤ)) = P.eval ((n₀ + (m : ℤ) : ℤ) : ℝ) := by
        intro m hm
        have hShift := shift_eq_sum_fwdDiff_iter (1 : ℤ) g m n₀
        simp only [nsmul_eq_mul, mul_one] at hShift; rw [hPEval m, hShift]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hm)) fun j _ hjNot ↦ ?_
        have hmlt : m < j :=
          Nat.lt_of_not_ge (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hjNot)
        simp [Nat.choose_eq_zero_of_lt hmlt]
      refine ⟨P, hPDeg, fun i hi ↦ ?_⟩
      rw [Finset.mem_Icc] at hi
      lift (i - n₀) to ℕ using (by linarith) with m hm
      have hiEq : i = n₀ + (m : ℤ) := by omega
      have hmBound : m < L := by dsimp [L]; omega
      rw [hiEq]
      rcases lt_or_ge m K with hmK | hKm
      · exact hInit m hmK
      · have hKp : K = p :=
          (min_choice p L).resolve_right (Nat.ne_of_lt (lt_of_le_of_lt hKm hmBound))
        have hPZero :=
          (smoothness1D_eq_zero_iff p n₀ n₁ _).mp (smoothness1D_poly_eq_zero n₀ n₁ hPDeg)
        refine sub_eq_zero.mp (eq_zero_of_fwdDiff_iter_eq_zero_right (p := p) (n₀ := n₀) (n₁ := n₁)
          (d := fun z ↦ g z - P.eval (z : ℝ))
          (fun t ht ↦ sub_eq_zero.mpr (hInit t (hKp ▸ ht))) (fun t ht ↦ ?_) m (by omega))
        change Δ_[(1 : ℤ)]^[p] (g - fun z : ℤ ↦ P.eval (z : ℝ)) t = 0
        have hneg : Δ_[(1 : ℤ)]^[p] (-(fun z : ℤ ↦ P.eval (z : ℝ))) =
            -(Δ_[(1 : ℤ)]^[p] (fun z : ℤ ↦ P.eval (z : ℝ))) := by
          simpa only [neg_one_smul] using
            fwdDiff_iter_const_smul (1 : ℤ) (-1 : ℝ) (fun z : ℤ ↦ P.eval (z : ℝ)) p
        rw [sub_eq_add_neg, fwdDiff_iter_add, hneg, Pi.add_apply, Pi.neg_apply,
          ← sub_eq_add_neg, hg t ht, hPZero t ht, sub_self]
  · rintro ⟨P, hPDeg, hEq⟩
    have hPZero := (smoothness1D_eq_zero_iff p n₀ n₁ _).mp (smoothness1D_poly_eq_zero n₀ n₁ hPDeg)
    rw [smoothness1D_eq_zero_iff]
    exact fun i hi ↦ by rw [fwdDiff_iter_congr_Icc hEq hi, hPZero i hi]

/-- Combined variational approximation-extension functional `F_p(g) = S_p(g) + μ E(g)`. -/
@[expose]
def variationalObj1D (p : ℕ) (μ : ℝ) (N : ℕ) (n₀ n₁ : ℤ) (f g : ℤ → ℝ) : ℝ :=
  smoothness1D p n₀ n₁ g + μ * dataError1D N f g
/-- Definitional formula for `variationalObj1D`. -/
theorem variationalObj1D_def (p : ℕ) (μ : ℝ) (N : ℕ) (n₀ n₁ : ℤ) (f g : ℤ → ℝ) :
    variationalObj1D p μ N n₀ n₁ f g = smoothness1D p n₀ n₁ g + μ * dataError1D N f g := rfl
/-- For `0 ≤ μ`, `variationalObj1D` is nonnegative. -/
theorem variationalObj1D_nonneg (p : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) (n₀ n₁ : ℤ) (f g : ℤ → ℝ) :
    0 ≤ variationalObj1D p μ N n₀ n₁ f g :=
  add_nonneg (smoothness1D_nonneg p n₀ n₁ g) (mul_nonneg hμ (dataError1D_nonneg N f g))

/-- Zero-extension of a finite grid vector `v : Finset.Icc n₀ n₁ → ℝ` to `ℤ → ℝ`. -/
@[expose]
def extendFromIcc (n₀ n₁ : ℤ) (v : Finset.Icc n₀ n₁ → ℝ) (i : ℤ) : ℝ :=
  if hi : i ∈ Finset.Icc n₀ n₁ then v ⟨i, hi⟩ else 0
/-- Definitional formula for `extendFromIcc`. -/
theorem extendFromIcc_def (n₀ n₁ : ℤ) (v : Finset.Icc n₀ n₁ → ℝ) (i : ℤ) :
    extendFromIcc n₀ n₁ v i = if hi : i ∈ Finset.Icc n₀ n₁ then v ⟨i, hi⟩ else 0 := rfl
/-- Evaluating `extendFromIcc` at an index in `[n₀, n₁]`. -/
@[simp, grind =]
theorem extendFromIcc_of_mem {n₀ n₁ : ℤ} (v : Finset.Icc n₀ n₁ → ℝ) {i : ℤ}
    (hi : i ∈ Finset.Icc n₀ n₁) : extendFromIcc n₀ n₁ v i = v ⟨i, hi⟩ := dite_eq_left hi
/-- Evaluating `extendFromIcc` outside `[n₀, n₁]` yields `0`. -/
@[simp, grind =]
theorem extendFromIcc_of_notMem {n₀ n₁ : ℤ} (v : Finset.Icc n₀ n₁ → ℝ) {i : ℤ}
    (hi : i ∉ Finset.Icc n₀ n₁) : extendFromIcc n₀ n₁ v i = 0 := dite_eq_right hi

private lemma extendFromIcc_add (n₀ n₁ : ℤ) (u v : Finset.Icc n₀ n₁ → ℝ) :
    extendFromIcc n₀ n₁ (u + v) = extendFromIcc n₀ n₁ u + extendFromIcc n₀ n₁ v := by
  ext i; by_cases hi : i ∈ Finset.Icc n₀ n₁ <;> simp [hi]
private lemma extendFromIcc_smul (n₀ n₁ : ℤ) (c : ℝ) (v : Finset.Icc n₀ n₁ → ℝ) :
    extendFromIcc n₀ n₁ (c • v) = c • extendFromIcc n₀ n₁ v := by
  ext i; by_cases hi : i ∈ Finset.Icc n₀ n₁ <;> simp [hi]

/-- Restriction of a sequence `g : ℤ → ℝ` to the finite grid `Finset.Icc n₀ n₁`. -/
@[expose]
def restrictToIcc (n₀ n₁ : ℤ) (g : ℤ → ℝ) : Finset.Icc n₀ n₁ → ℝ := fun i ↦ g i.1
/-- Evaluates `restrictToIcc`. -/
@[simp, grind =]
theorem restrictToIcc_apply (n₀ n₁ : ℤ) (g : ℤ → ℝ) (i : Finset.Icc n₀ n₁) :
    restrictToIcc n₀ n₁ g i = g i.1 := rfl
/-- Restriction followed by zero-extension agrees with `g` on `[n₀, n₁]`. -/
theorem extendFromIcc_restrictToIcc_of_mem {n₀ n₁ : ℤ} (g : ℤ → ℝ) {i : ℤ}
    (hi : i ∈ Finset.Icc n₀ n₁) :
    extendFromIcc n₀ n₁ (restrictToIcc n₀ n₁ g) i = g i := by simp [hi]

/-- Variational objective `F_p` evaluated on finite grid vectors `v : Finset.Icc n₀ n₁ → ℝ`. -/
@[expose]
def variationalObjOnIcc (p : ℕ) (μ : ℝ) (N : ℕ) (n₀ n₁ : ℤ) (f : ℤ → ℝ)
    (v : Finset.Icc n₀ n₁ → ℝ) : ℝ :=
  variationalObj1D p μ N n₀ n₁ f (extendFromIcc n₀ n₁ v)
/-- Definitional formula for `variationalObjOnIcc`. -/
theorem variationalObjOnIcc_def (p : ℕ) (μ : ℝ) (N : ℕ) (n₀ n₁ : ℤ) (f : ℤ → ℝ)
    (v : Finset.Icc n₀ n₁ → ℝ) :
    variationalObjOnIcc p μ N n₀ n₁ f v = variationalObj1D p μ N n₀ n₁ f (extendFromIcc n₀ n₁ v) :=
  rfl

/-- Whenever `[0, N] ⊆ [n₀, n₁]`, `variationalObjOnIcc` on the restriction of `g` agrees with
`variationalObj1D` on `g`. -/
theorem variationalObjOnIcc_eq_variationalObj1D_of_subset (p : ℕ) (μ : ℝ) (N : ℕ) {n₀ n₁ : ℤ}
    (hn₀ : n₀ ≤ 0) (hn₁ : (N : ℤ) ≤ n₁) (f g : ℤ → ℝ) :
    variationalObjOnIcc p μ N n₀ n₁ f (restrictToIcc n₀ n₁ g) =
      variationalObj1D p μ N n₀ n₁ f g := by
  simp only [variationalObjOnIcc, variationalObj1D]
  have hS : smoothness1D p n₀ n₁ (extendFromIcc n₀ n₁ (restrictToIcc n₀ n₁ g)) =
      smoothness1D p n₀ n₁ g := Finset.sum_congr rfl fun i hi ↦ by
    rw [fwdDiff_iter_congr_Icc (fun j hj ↦ extendFromIcc_restrictToIcc_of_mem g hj) hi]
  have hE : dataError1D N f (extendFromIcc n₀ n₁ (restrictToIcc n₀ n₁ g)) = dataError1D N f g :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [extendFromIcc_restrictToIcc_of_mem g (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  rw [hS, hE]

/-- Linear subspace of finite sequences on `[n₀, n₁]` satisfying the linear prediction model
at every interior/forward index `i ∈ [n₀ + m * n, n₁]`. -/
@[expose]
def modelSubmodule1D (a h : ℝ) (u : ℝ → ℝ) (m n : ℕ) (p q : Fin m → ℝ) (qLead : ℝ)
    (n₀ n₁ : ℤ) : Submodule ℝ (Finset.Icc n₀ n₁ → ℝ) where
  carrier := { v | ∀ i ∈ Finset.Icc (n₀ + ((m * n : ℕ) : ℤ)) n₁,
    predResidual a h u m n p q qLead (extendFromIcc n₀ n₁ v) i = 0 }
  zero_mem' i _ := by
    have hzero : extendFromIcc n₀ n₁ 0 = 0 := by
      ext t; by_cases ht : t ∈ Finset.Icc n₀ n₁ <;> simp [ht]
    rw [hzero]; simp [predResidual]
  add_mem' {v₁ v₂} hv₁ hv₂ i hi := by
    rw [extendFromIcc_add]
    have hres : predResidual a h u m n p q qLead (extendFromIcc n₀ n₁ v₁ + extendFromIcc n₀ n₁ v₂)
        i = predResidual a h u m n p q qLead (extendFromIcc n₀ n₁ v₁) i +
          predResidual a h u m n p q qLead (extendFromIcc n₀ n₁ v₂) i := by
      simp only [predResidual, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    rw [hres, hv₁ i hi, hv₂ i hi, add_zero]
  smul_mem' c v hv i hi := by
    rw [extendFromIcc_smul]
    have hsum : ∑ k : Fin m, (p k + q k * u (gridPoint a h i)) *
          (c * extendFromIcc n₀ n₁ v (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ))) =
        c * ∑ k : Fin m, (p k + q k * u (gridPoint a h i)) *
          extendFromIcc n₀ n₁ v (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hres : predResidual a h u m n p q qLead (c • extendFromIcc n₀ n₁ v) i =
        c * predResidual a h u m n p q qLead (extendFromIcc n₀ n₁ v) i := by
      simp only [predResidual, Pi.smul_apply, smul_eq_mul, hsum]; ring
    rw [hres, hv i hi, mul_zero]

/-- Membership characterization for `modelSubmodule1D`. -/
@[simp, grind =]
theorem mem_modelSubmodule1D_iff {a h : ℝ} {u : ℝ → ℝ} {m n : ℕ} {p q : Fin m → ℝ}
    {qLead : ℝ} {n₀ n₁ : ℤ} {v : Finset.Icc n₀ n₁ → ℝ} :
    v ∈ modelSubmodule1D a h u m n p q qLead n₀ n₁ ↔
      ∀ i ∈ Finset.Icc (n₀ + ((m * n : ℕ) : ℤ)) n₁,
        predResidual a h u m n p q qLead (extendFromIcc n₀ n₁ v) i = 0 := Iff.rfl

/-- Every full-line solution of `SatisfiesVaryingModel` restricts into `modelSubmodule1D`. -/
theorem restrictToIcc_mem_modelSubmodule1D {a h : ℝ} {u : ℝ → ℝ} {m n : ℕ} {p q : Fin m → ℝ}
    {qLead : ℝ} (n₀ n₁ : ℤ) {g : ℤ → ℝ} (hg : SatisfiesVaryingModel a h u m n p q qLead g) :
    restrictToIcc n₀ n₁ g ∈ modelSubmodule1D a h u m n p q qLead n₀ n₁ := by
  rw [mem_modelSubmodule1D_iff]; intro i hi; rw [Finset.mem_Icc] at hi
  have hiMem : i ∈ Finset.Icc n₀ n₁ := Finset.mem_Icc.mpr ⟨by omega, hi.2⟩
  have hterm : ∑ k : Fin m, (p k + q k * u (gridPoint a h i)) *
        extendFromIcc n₀ n₁ (restrictToIcc n₀ n₁ g) (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) =
      ∑ k : Fin m, (p k + q k * u (gridPoint a h i)) *
        g (i - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : ((m - k.val : ℕ) : ℤ) * (n : ℤ) ≤ ((m * n : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right n (Nat.sub_le m k.val)
    have hnn : 0 ≤ ((m - k.val : ℕ) : ℤ) * (n : ℤ) := by positivity
    rw [extendFromIcc_restrictToIcc_of_mem g (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  simpa only [predResidual, extendFromIcc_restrictToIcc_of_mem g hiMem, hterm] using hg i

private noncomputable def variationalMap (p : ℕ) (μ : ℝ) (N : ℕ) (n₀ n₁ : ℤ) :
    (Finset.Icc n₀ n₁ → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Finset.Icc n₀ (n₁ - (p : ℤ)) ⊕ Finset.Icc (0 : ℤ) (N : ℤ)) where
  toFun v := WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl i => Δ_[(1 : ℤ)]^[p] (extendFromIcc n₀ n₁ v) i.1
    | Sum.inr i => Real.sqrt μ * extendFromIcc n₀ n₁ v i.1
  map_add' v₁ v₂ := by
    ext idx; rcases idx with i | i
    · change Δ_[(1 : ℤ)]^[p] (extendFromIcc n₀ n₁ (v₁ + v₂)) i.1 =
        Δ_[(1 : ℤ)]^[p] (extendFromIcc n₀ n₁ v₁) i.1 + Δ_[(1 : ℤ)]^[p] (extendFromIcc n₀ n₁ v₂) i.1
      rw [extendFromIcc_add, fwdDiff_iter_add, Pi.add_apply]
    · change Real.sqrt μ * extendFromIcc n₀ n₁ (v₁ + v₂) i.1 =
        Real.sqrt μ * extendFromIcc n₀ n₁ v₁ i.1 + Real.sqrt μ * extendFromIcc n₀ n₁ v₂ i.1
      rw [extendFromIcc_add, Pi.add_apply]; ring
  map_smul' c v := by
    ext idx; rcases idx with i | i
    · change Δ_[(1 : ℤ)]^[p] (extendFromIcc n₀ n₁ (c • v)) i.1 =
        c * Δ_[(1 : ℤ)]^[p] (extendFromIcc n₀ n₁ v) i.1
      rw [extendFromIcc_smul, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
    · change Real.sqrt μ * extendFromIcc n₀ n₁ (c • v) i.1 =
        c * (Real.sqrt μ * extendFromIcc n₀ n₁ v i.1)
      rw [extendFromIcc_smul, Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def variationalTargetVec (p : ℕ) (μ : ℝ) (N : ℕ) (n₀ n₁ : ℤ) (f : ℤ → ℝ) :
    EuclideanSpace ℝ (Finset.Icc n₀ (n₁ - (p : ℤ)) ⊕ Finset.Icc (0 : ℤ) (N : ℤ)) :=
  WithLp.toLp 2 fun idx ↦ match idx with | Sum.inl _ => 0 | Sum.inr i => Real.sqrt μ * f i.1

private lemma norm_sq_variationalMap_sub (p : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) (n₀ n₁ : ℤ)
    (f : ℤ → ℝ) (v : Finset.Icc n₀ n₁ → ℝ) :
    ‖variationalMap p μ N n₀ n₁ v - variationalTargetVec p μ N n₀ n₁ f‖ ^ 2 =
      variationalObjOnIcc p μ N n₀ n₁ f v := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have h1 : ∑ i : Finset.Icc n₀ (n₁ - (p : ℤ)),
      ‖(variationalMap p μ N n₀ n₁ v - variationalTargetVec p μ N n₀ n₁ f) (Sum.inl i)‖ ^ 2 =
        smoothness1D p n₀ n₁ (extendFromIcc n₀ n₁ v) := by
    rw [smoothness1D, ← Finset.sum_coe_sort (Finset.Icc n₀ (n₁ - (p : ℤ)))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [variationalMap, variationalTargetVec]
  have h2 : ∑ i : Finset.Icc (0 : ℤ) (N : ℤ),
      ‖(variationalMap p μ N n₀ n₁ v - variationalTargetVec p μ N n₀ n₁ f) (Sum.inr i)‖ ^ 2 =
        μ * dataError1D N f (extendFromIcc n₀ n₁ v) := by
    rw [dataError1D, ← Finset.sum_coe_sort (Finset.Icc (0 : ℤ) (N : ℤ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, variationalMap, variationalTargetVec, LinearMap.coe_mk,
      AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
    have hsq : (Real.sqrt μ * extendFromIcc n₀ n₁ v i.1 - Real.sqrt μ * f i.1) ^ 2 =
        (Real.sqrt μ) ^ 2 * (f i.1 - extendFromIcc n₀ n₁ v i.1) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt hμ]
  rw [h1, h2, variationalObjOnIcc, variationalObj1D]

private lemma variationalMap_data_zero {p : ℕ} {μ : ℝ} (hμ : 0 < μ) {N : ℕ} {n₀ n₁ : ℤ}
    {δ : Finset.Icc n₀ n₁ → ℝ} (hδ : variationalMap p μ N n₀ n₁ δ = 0) :
    ∀ i ∈ Finset.Icc (0 : ℤ) (N : ℤ), extendFromIcc n₀ n₁ δ i = 0 := fun i hi ↦ by
  have hval := congrArg (fun w ↦ w (Sum.inr ⟨i, hi⟩)) hδ
  simp only [variationalMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply] at hval
  exact (mul_eq_zero.mp hval).resolve_left (Real.sqrt_pos.mpr hμ).ne'

/-- Unconditional existence of a global minimizer for `variationalObjOnIcc` over any linear
model subspace `M : Submodule ℝ (Finset.Icc n₀ n₁ → ℝ)` and any `0 ≤ μ`. -/
theorem exists_isMinOn_variationalObjOnIcc (p : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) (n₀ n₁ : ℤ)
    (f : ℤ → ℝ) (M : Submodule ℝ (Finset.Icc n₀ n₁ → ℝ)) :
    ∃ g ∈ M, IsMinOn (variationalObjOnIcc p μ N n₀ n₁ f) (M : Set (Finset.Icc n₀ n₁ → ℝ)) g := by
  obtain ⟨gStar, hgStar, hMin⟩ := exists_quadratic_proj_min M (variationalMap p μ N n₀ n₁)
    (variationalTargetVec p μ N n₀ n₁ f)
  refine ⟨gStar, hgStar, isMinOn_iff.mpr fun v hv ↦ ?_⟩
  rw [← norm_sq_variationalMap_sub p hμ, ← norm_sq_variationalMap_sub p hμ, hMin v hv]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma variationalMap_ker_of_smoothOrder {p : ℕ} {μ : ℝ} (hμ : 0 < μ) {N : ℕ}
    {n₀ n₁ : ℤ} (hn₀ : n₀ ≤ 0) (hn₁ : (N : ℤ) ≤ n₁) (hpN : p ≤ N + 1)
    {δ : Finset.Icc n₀ n₁ → ℝ} (hδ : variationalMap p μ N n₀ n₁ δ = 0) : δ = 0 := by
  have hData := variationalMap_data_zero hμ hδ
  have hDiff : ∀ i ∈ Finset.Icc n₀ (n₁ - (p : ℤ)),
      Δ_[(1 : ℤ)]^[p] (extendFromIcc n₀ n₁ δ) i = 0 := fun i hi ↦ by
    simpa [variationalMap] using congrArg (fun w ↦ w (Sum.inl ⟨i, hi⟩)) hδ
  have hNonneg : ∀ t : ℕ, (t : ℤ) ≤ n₁ → extendFromIcc n₀ n₁ δ (t : ℤ) = 0 := fun t ht ↦ by
    have hInit : ∀ m : ℕ, m < p → extendFromIcc n₀ n₁ δ (0 + (m : ℤ)) = 0 := fun m hm ↦ by
      simpa only [zero_add] using
        hData (m : ℤ) (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg m, by omega⟩)
    simpa only [zero_add] using eq_zero_of_fwdDiff_iter_eq_zero_right (p := p) (n₀ := 0) (n₁ := n₁)
      hInit (fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi; exact hDiff i (Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩))
      t (by omega)
  have hNeg : ∀ s : ℕ, n₀ ≤ -((s + 1 : ℕ) : ℤ) →
      extendFromIcc n₀ n₁ δ (-((s + 1 : ℕ) : ℤ)) = 0 := by
    intro s hs
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      rcases Nat.eq_zero_or_pos p with rfl | _
      · exact hDiff _ (Finset.mem_Icc.mpr ⟨hs, by omega⟩)
      · let i : ℤ := -((s + 1 : ℕ) : ℤ)
        have hd0 := hDiff i (Finset.mem_Icc.mpr ⟨hs, by omega⟩)
        have h0Mem : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
        rw [fwdDiff_iter_eq_sum_shift, ← Finset.add_sum_erase (Finset.range (p + 1)) _ h0Mem] at hd0
        have hRest : ∑ k ∈ (Finset.range (p + 1)).erase 0, ((-1 : ℤ) ^ (p - k) * ↑(p.choose k)) •
              extendFromIcc n₀ n₁ δ (i + k • (1 : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          obtain ⟨hk0, hkr⟩ := Finset.mem_erase.mp hk
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
          have hSum : i + k • (1 : ℤ) = (k : ℤ) - (s : ℤ) - 1 := by
            simp only [i, nsmul_eq_mul, mul_one]; omega
          have hVal : extendFromIcc n₀ n₁ δ (i + k • (1 : ℤ)) = 0 := by
            rw [hSum]
            rcases le_or_gt (0 : ℤ) ((k : ℤ) - (s : ℤ) - 1) with hpos | _
            · exact hData _ (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)
            · have hs'Eq : (k : ℤ) - (s : ℤ) - 1 = -(((s - k) + 1 : ℕ) : ℤ) := by omega
              rw [hs'Eq]; exact ih (s - k) (by omega) (by omega)
          rw [hVal, smul_zero]
        rw [hRest, add_zero] at hd0
        have hsign : ((-1 : ℝ) ^ p) * extendFromIcc n₀ n₁ δ i = 0 := by
          simpa only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_smul,
            add_zero, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hd0
        exact (mul_eq_zero.mp hsign).resolve_left (pow_ne_zero p (by norm_num))
  ext ⟨i, hi⟩
  have hi' := Finset.mem_Icc.mp hi; rw [← extendFromIcc_of_mem δ hi, Pi.zero_apply]
  rcases le_or_gt (0 : ℤ) i with hnn | _
  · lift i to ℕ using hnn; exact hNonneg i hi'.2
  · have hnegEq : i = -((((-i).toNat - 1) + 1 : ℕ) : ℤ) := by omega
    rw [hnegEq]; exact hNeg ((-i).toNat - 1) (by omega)

/-- Global uniqueness and existence of the variational minimizer on any linear subspace
`M : Submodule ℝ (Finset.Icc n₀ n₁ → ℝ)` when `0 < μ`, `n₀ ≤ 0 ≤ N ≤ n₁`, and `p ≤ N + 1`. -/
theorem existsUnique_isMinOn_variationalObjOnIcc_of_smoothOrder {p : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {N : ℕ} {n₀ n₁ : ℤ} (hn₀ : n₀ ≤ 0) (hn₁ : (N : ℤ) ≤ n₁) (hpN : p ≤ N + 1)
    (f : ℤ → ℝ) (M : Submodule ℝ (Finset.Icc n₀ n₁ → ℝ)) :
    ∃! g ∈ M, IsMinOn (variationalObjOnIcc p μ N n₀ n₁ f) (M : Set (Finset.Icc n₀ n₁ → ℝ)) g :=
  quadratic_proj_existsUnique M (variationalMap p μ N n₀ n₁) (variationalTargetVec p μ N n₀ n₁ f)
    (fun v ↦ (norm_sq_variationalMap_sub p hμ.le N n₀ n₁ f v).symm)
    (fun _ _ hδ ↦ variationalMap_ker_of_smoothOrder hμ hn₀ hn₁ hpN hδ)

/-- Global uniqueness and existence of the variational minimizer on `modelSubmodule1D` for
forward extension from `[0, N]` to `[0, n₁]` (arbitrary smoothing order `p : ℕ`) when `0 < μ`,
`0 < n`, `m * n ≤ N + 1`, and `1 + qLead * u (x_i) ≠ 0` for `N < i ≤ n₁`. -/
theorem existsUnique_isMinOn_variationalObjOnIcc_of_forwardModel (p : ℕ) {μ : ℝ} (hμ : 0 < μ)
    {N : ℕ} (n₁ : ℤ) (a h : ℝ) (u : ℝ → ℝ) {m n : ℕ} (hn : 0 < n) (hmn : m * n ≤ N + 1)
    (pCoeff qCoeff : Fin m → ℝ) (qLead : ℝ)
    (hLead : ∀ i ∈ Finset.Icc ((N : ℤ) + 1) n₁, 1 + qLead * u (gridPoint a h i) ≠ 0)
    (f : ℤ → ℝ) :
    ∃! g ∈ modelSubmodule1D a h u m n pCoeff qCoeff qLead 0 n₁,
      IsMinOn (variationalObjOnIcc p μ N 0 n₁ f)
        (modelSubmodule1D a h u m n pCoeff qCoeff qLead 0 n₁ : Set (Finset.Icc (0 : ℤ) n₁ → ℝ))
        g := by
  let M := modelSubmodule1D a h u m n pCoeff qCoeff qLead 0 n₁
  refine quadratic_proj_existsUnique M (variationalMap p μ N 0 n₁)
    (variationalTargetVec p μ N 0 n₁ f)
    (fun v ↦ (norm_sq_variationalMap_sub p hμ.le N 0 n₁ f v).symm) fun δ hδM hδ ↦ ?_
  have hData := variationalMap_data_zero hμ hδ
  have hExtZero : ∀ t : ℕ, (t : ℤ) ≤ n₁ → extendFromIcc 0 n₁ δ (t : ℤ) = 0 := fun t ht ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases le_or_gt t N with _ | _
      · exact hData (t : ℤ) (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg t, by omega⟩)
      · have hModel := (mem_modelSubmodule1D_iff.mp hδM) (t : ℤ) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)
        have hSumZero : ∑ k : Fin m, (pCoeff k + qCoeff k * u (gridPoint a h (t : ℤ))) *
              extendFromIcc 0 n₁ δ ((t : ℤ) - ((m - k.val : ℕ) : ℤ) * (n : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hlagpos : 1 ≤ (m - k.val) * n := Nat.mul_pos (Nat.sub_pos_of_lt k.isLt) hn
          have hlagle : (m - k.val) * n ≤ m * n := Nat.mul_le_mul_right n (Nat.sub_le m k.val)
          have hIdxEq : (t : ℤ) - ((m - k.val : ℕ) : ℤ) * (n : ℤ) =
              ((t - (m - k.val) * n : ℕ) : ℤ) := by omega
          rw [hIdxEq, ih (t - (m - k.val) * n) (by omega) (by omega), mul_zero]
        rw [predResidual, hSumZero, sub_zero] at hModel
        exact (mul_eq_zero.mp hModel).resolve_left
          (hLead (t : ℤ) (Finset.mem_Icc.mpr ⟨by omega, ht⟩))
  ext ⟨i, hi⟩
  have hi' := Finset.mem_Icc.mp hi; rw [← extendFromIcc_of_mem δ hi, Pi.zero_apply]
  lift i to ℕ using hi'.1; exact hExtZero i hi'.2

end VariationalExtension

/-! ### Model blending and linear interpolation between two models -/

section ModelBlending

/-- Constant part `(c * p₁ k - a * p₂ k) / (c - a)` of linear blending between `p₁, p₂`. -/
@[expose]
noncomputable def blendedP (a c : ℝ) {m : ℕ} (p₁ p₂ : Fin m → ℝ) (k : Fin m) : ℝ :=
  (c * p₁ k - a * p₂ k) / (c - a)
/-- Definitional formula for `blendedP`. -/
theorem blendedP_def (a c : ℝ) {m : ℕ} (p₁ p₂ : Fin m → ℝ) (k : Fin m) :
    blendedP a c p₁ p₂ k = (c * p₁ k - a * p₂ k) / (c - a) := rfl
/-- Linear slope `(p₂ k - p₁ k) / (c - a)` of linear blending between `p₁, p₂`. -/
@[expose]
noncomputable def blendedQ (a c : ℝ) {m : ℕ} (p₁ p₂ : Fin m → ℝ) (k : Fin m) : ℝ :=
  (p₂ k - p₁ k) / (c - a)
/-- Definitional formula for `blendedQ`. -/
theorem blendedQ_def (a c : ℝ) {m : ℕ} (p₁ p₂ : Fin m → ℝ) (k : Fin m) :
    blendedQ a c p₁ p₂ k = (p₂ k - p₁ k) / (c - a) := rfl

/-- Affine-combination formula for the blended model coefficients at any `x : ℝ`. -/
theorem blendedCoeff_eval {a c : ℝ} (hac : a ≠ c) {m : ℕ} (p₁ p₂ : Fin m → ℝ)
    (k : Fin m) (x : ℝ) :
    blendedP a c p₁ p₂ k + blendedQ a c p₁ p₂ k * x =
      ((c - x) / (c - a)) * p₁ k + ((x - a) / (c - a)) * p₂ k := by
  have hne : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  simp only [blendedP, blendedQ]; field_simp [hne]; ring

/-- At `x = a`, the blended coefficient reduces identically to `p₁ k`. -/
@[simp, grind =]
theorem blendedCoeff_at_left {a c : ℝ} (hac : a ≠ c) {m : ℕ} (p₁ p₂ : Fin m → ℝ) (k : Fin m) :
    blendedP a c p₁ p₂ k + blendedQ a c p₁ p₂ k * a = p₁ k := by
  have hne : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  rw [blendedCoeff_eval hac p₁ p₂ k a]; field_simp [hne]; ring

/-- At `x = c`, the blended coefficient reduces identically to `p₂ k`. -/
@[simp, grind =]
theorem blendedCoeff_at_right {a c : ℝ} (hac : a ≠ c) {m : ℕ} (p₁ p₂ : Fin m → ℝ) (k : Fin m) :
    blendedP a c p₁ p₂ k + blendedQ a c p₁ p₂ k * c = p₂ k := by
  have hne : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  rw [blendedCoeff_eval hac p₁ p₂ k c]; field_simp [hne]; ring

/-- At any grid point `x_i = a`, the blended `linearVariation` prediction residual agrees
identically with the constant-coefficient residual of `p₁`. -/
theorem predResidual_blended_at_left {a c : ℝ} (hac : a ≠ c) (a' h : ℝ) (m n : ℕ)
    (p₁ p₂ : Fin m → ℝ) (f : ℤ → ℝ) {i : ℤ} (hi : gridPoint a' h i = a) :
    predResidual a' h linearVariation m n (blendedP a c p₁ p₂) (blendedQ a c p₁ p₂) 0 f i =
      predResidual a' h constVariation m n p₁ 0 0 f i := by
  simp only [predResidual, linearVariation_apply, constVariation_apply, Pi.zero_apply, zero_mul,
    add_zero, one_mul, hi]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [blendedCoeff_at_left hac]

/-- At any grid point `x_i = c`, the blended `linearVariation` prediction residual agrees
identically with the constant-coefficient residual of `p₂`. -/
theorem predResidual_blended_at_right {a c : ℝ} (hac : a ≠ c) (a' h : ℝ) (m n : ℕ)
    (p₁ p₂ : Fin m → ℝ) (f : ℤ → ℝ) {i : ℤ} (hi : gridPoint a' h i = c) :
    predResidual a' h linearVariation m n (blendedP a c p₁ p₂) (blendedQ a c p₁ p₂) 0 f i =
      predResidual a' h constVariation m n p₂ 0 0 f i := by
  simp only [predResidual, linearVariation_apply, constVariation_apply, Pi.zero_apply, zero_mul,
    add_zero, one_mul, hi]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [blendedCoeff_at_right hac]

/-- Specialization of `predResidual_blended_at_left` to the interval `[0, 8]` at `x_i = 0`. -/
theorem predResidual_blended_zero_eight_at_zero (a' h : ℝ) (m n : ℕ) (p₁ p₂ : Fin m → ℝ)
    (f : ℤ → ℝ) {i : ℤ} (hi : gridPoint a' h i = 0) :
    predResidual a' h linearVariation m n (blendedP 0 8 p₁ p₂) (blendedQ 0 8 p₁ p₂) 0 f i =
      predResidual a' h constVariation m n p₁ 0 0 f i :=
  predResidual_blended_at_left (by norm_num) a' h m n p₁ p₂ f hi

/-- Specialization of `predResidual_blended_at_right` to the interval `[0, 8]` at `x_i = 8`. -/
theorem predResidual_blended_zero_eight_at_eight (a' h : ℝ) (m n : ℕ) (p₁ p₂ : Fin m → ℝ)
    (f : ℤ → ℝ) {i : ℤ} (hi : gridPoint a' h i = 8) :
    predResidual a' h linearVariation m n (blendedP 0 8 p₁ p₂) (blendedQ 0 8 p₁ p₂) 0 f i =
      predResidual a' h constVariation m n p₂ 0 0 f i :=
  predResidual_blended_at_right (by norm_num) a' h m n p₁ p₂ f hi

/-- Since a blended model has `qLead = 0` (`1 + 0 * x = 1 ≠ 0` everywhere), its variational
approximation-extension functional on `[0, n₁]` admits a unique global minimizer for every
`0 < μ`, `0 < n`, and `m * n ≤ N + 1`. -/
theorem existsUnique_isMinOn_blended_variational (p : ℕ) {μ : ℝ} (hμ : 0 < μ) {N : ℕ}
    (n₁ : ℤ) (a' h a c : ℝ) {m n : ℕ} (hn : 0 < n) (hmn : m * n ≤ N + 1)
    (p₁ p₂ : Fin m → ℝ) (f : ℤ → ℝ) :
    ∃! g ∈ modelSubmodule1D a' h linearVariation m n (blendedP a c p₁ p₂)
        (blendedQ a c p₁ p₂) 0 0 n₁,
      IsMinOn (variationalObjOnIcc p μ N 0 n₁ f)
        (modelSubmodule1D a' h linearVariation m n (blendedP a c p₁ p₂)
          (blendedQ a c p₁ p₂) 0 0 n₁ : Set (Finset.Icc (0 : ℤ) n₁ → ℝ)) g :=
  existsUnique_isMinOn_variationalObjOnIcc_of_forwardModel p hμ n₁ a' h linearVariation hn hmn
    (blendedP a c p₁ p₂) (blendedQ a c p₁ p₂) 0 (fun _ _ ↦ by norm_num) f

end ModelBlending

/-! ### Benchmark non-vacuity witnesses (`m = 2`, `n = 2`, roots `2, 3`) -/

section BenchmarkWitnesses

/-- Benchmark order-`2` Prony parameter vector `p = (-6, 5)` with characteristic polynomial
`-6 + 5 λ - λ^2 = -(λ - 2)(λ - 3)`. -/
@[expose]
def witnessParams : Fin 2 → ℝ := ![-6, 5]
/-- Bi-infinite stride-`2` benchmark sequence `g_{2r} = 2^r + 3^r`, `g_{2r+1} = 2^r - 3^r`. -/
@[expose]
noncomputable def witnessSeq (i : ℤ) : ℝ :=
  if i % 2 = 0 then (2 : ℝ) ^ (i / 2) + (3 : ℝ) ^ (i / 2)
  else (2 : ℝ) ^ (i / 2) - (3 : ℝ) ^ (i / 2)

/-- Non-vacuity witness instantiating the Prony characteristic polynomial factorization,
nonzero constant term, separability, stride-`2` recurrence satisfaction, smooth exponential-sum
extension (`2^x + 3^x`), and grid compatibility for `m = 2, n = 2`, roots `2, 3`. -/
theorem witness_prony_and_expSum :
    let pC : Fin 2 → ℂ := fun k ↦ (witnessParams k : ℂ)
    pronyCharPoly 2 pC =
        -((Polynomial.X - Polynomial.C (2 : ℂ)) * (Polynomial.X - Polynomial.C (3 : ℂ))) ∧
      (pronyCharPoly 2 pC).coeff 0 ≠ 0 ∧ (pronyCharPoly 2 pC).Separable ∧
      SatisfiesConstStrideModel 2 2 witnessParams witnessSeq ∧
      ContDiff ℝ ⊤ (expSumExtension ![1, 1] ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]) ∧
      SatisfiesConstStrideModel 2 2 pC
        (fun i ↦ expSumExtension ![1, 1] ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]
          (gridPoint 0 (1 / 2) i)) := by
  intro pC
  have hpoly : pronyCharPoly 2 pC =
      Polynomial.C (-6) + Polynomial.C 5 * Polynomial.X - Polynomial.X ^ 2 := by
    simp [pronyCharPoly, Fin.sum_univ_two, pC, witnessParams]
  have hfact : pronyCharPoly 2 pC =
      -((Polynomial.X - Polynomial.C (2 : ℂ)) * (Polynomial.X - Polynomial.C (3 : ℂ))) := by
    have h5 : (Polynomial.C (5 : ℂ) : ℂ[X]) = Polynomial.C 2 + Polynomial.C 3 := by
      rw [← Polynomial.C_add]; norm_num
    have h6 : (Polynomial.C (6 : ℂ) : ℂ[X]) = Polynomial.C 2 * Polynomial.C 3 := by
      rw [← Polynomial.C_mul]; norm_num
    rw [hpoly, show Polynomial.C (-6 : ℂ) = -Polynomial.C 6 from Polynomial.C_neg, h5, h6]; ring
  have hsep : (pronyCharPoly 2 pC).Separable := by
    refine ⟨Polynomial.C 4, Polynomial.derivative (pronyCharPoly 2 pC), ?_⟩
    have hder : Polynomial.derivative (pronyCharPoly 2 pC) =
        Polynomial.C 5 - Polynomial.C 2 * Polynomial.X := by
      rw [hpoly, derivative_sub, derivative_add, derivative_C, zero_add, derivative_C_mul_X,
        derivative_X_pow]; simp
    rw [hder, hpoly]
    calc Polynomial.C (4 : ℂ) *
            (Polynomial.C (-6) + Polynomial.C 5 * Polynomial.X - Polynomial.X ^ 2) +
          (Polynomial.C 5 - Polynomial.C 2 * Polynomial.X) *
            (Polynomial.C 5 - Polynomial.C 2 * Polynomial.X)
        = (Polynomial.C (4 : ℂ) * Polynomial.C (-6) + Polynomial.C 5 * Polynomial.C 5) +
            (Polynomial.C 4 * Polynomial.C 5 - Polynomial.C 2 * Polynomial.C 5 -
              Polynomial.C 5 * Polynomial.C 2) * Polynomial.X +
            (Polynomial.C 2 * Polynomial.C 2 - Polynomial.C 4) * Polynomial.X ^ 2 := by ring
      _ = Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X +
            Polynomial.C 0 * Polynomial.X ^ 2 := by
          simp only [← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_sub]; norm_num
      _ = 1 := by simp
  have hseq : SatisfiesConstStrideModel 2 2 witnessParams witnessSeq := by
    intro i
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, witnessParams, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hmod1 : (i - ((2 - 0 : ℕ) : ℤ) * (2 : ℤ)) % 2 = i % 2 := by omega
    have hmod2 : (i - ((2 - 1 : ℕ) : ℤ) * (2 : ℤ)) % 2 = i % 2 := by omega
    have hdiv1 : (i - ((2 - 0 : ℕ) : ℤ) * (2 : ℤ)) / 2 = i / 2 - 2 := by omega
    have hdiv2 : (i - ((2 - 1 : ℕ) : ℤ) * (2 : ℤ)) / 2 = i / 2 - 1 := by omega
    have hpow (a : ℝ) (ha : a ≠ 0) :
        a ^ (i / 2) = a ^ (i / 2 - 2) * a ^ (2 : ℤ) ∧
          a ^ (i / 2 - 1) = a ^ (i / 2 - 2) * a ^ (1 : ℤ) :=
      ⟨by rw [← zpow_add₀ ha]; congr 1; omega, by rw [← zpow_add₀ ha]; congr 1; omega⟩
    obtain ⟨h2a, h2b⟩ := hpow 2 (by norm_num); obtain ⟨h3a, h3b⟩ := hpow 3 (by norm_num)
    simp only [witnessSeq]; norm_num only at hmod1 hmod2 hdiv1 hdiv2 ⊢
    rw [hmod1, hmod2, hdiv1, hdiv2, h2a, h2b, h3a, h3b]; norm_num; split_ifs <;> ring
  refine ⟨hfact, ?_, hsep, hseq, contDiff_expSumExtension _ _, ?_⟩
  · rw [pronyCharPoly_coeff_zero, dite_eq_left (by decide)]; simp [pC, witnessParams]
  · refine expSumExtension_grid_satisfies_model _ _ 0 (1 / 2) pC fun j ↦ ?_
    have hd : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hd, Complex.ofReal_one, mul_one, hfact, Polynomial.IsRoot.def, eval_neg, eval_mul,
      eval_sub, eval_X, eval_C]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num

/-- Non-vacuity witness instantiating Tikhonov uniqueness (`ν = μ = 1`), model-subspace
membership, variational uniqueness (`p = 2, μ = 1, N = 6, n₁ = 10`), and `[0, 8]` linear
model blending agreement and uniqueness on `witnessSeq`. -/
theorem witness_tikhonov_variational_blended :
    (∃! θ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ,
      IsMinOn (fun x ↦ tikhonovObj1D 1 1 0 (1 / 2) linearVariation 2 2 6 x.1 x.2.1 x.2.2
        witnessSeq) Set.univ θ) ∧
    restrictToIcc 0 10 witnessSeq ∈
      modelSubmodule1D 0 (1 / 2) constVariation 2 2 witnessParams 0 0 0 10 ∧
    (∃! g ∈ modelSubmodule1D 0 (1 / 2) constVariation 2 2 witnessParams 0 0 0 10,
      IsMinOn (variationalObjOnIcc 2 1 6 0 10 witnessSeq)
        (modelSubmodule1D 0 (1 / 2) constVariation 2 2 witnessParams 0 0 0 10 :
          Set (Finset.Icc (0 : ℤ) 10 → ℝ)) g) ∧
    predResidual 0 1 linearVariation 2 2 (blendedP 0 8 witnessParams ![-2, 3])
        (blendedQ 0 8 witnessParams ![-2, 3]) 0 witnessSeq 0 =
      predResidual 0 1 constVariation 2 2 witnessParams 0 0 witnessSeq 0 ∧
    predResidual 0 1 linearVariation 2 2 (blendedP 0 8 witnessParams ![-2, 3])
        (blendedQ 0 8 witnessParams ![-2, 3]) 0 witnessSeq 8 =
      predResidual 0 1 constVariation 2 2 ![-2, 3] 0 0 witnessSeq 8 ∧
    (∃! g ∈ modelSubmodule1D 0 1 linearVariation 2 2 (blendedP 0 8 witnessParams ![-2, 3])
        (blendedQ 0 8 witnessParams ![-2, 3]) 0 0 10,
      IsMinOn (variationalObjOnIcc 2 1 6 0 10 witnessSeq)
        (modelSubmodule1D 0 1 linearVariation 2 2 (blendedP 0 8 witnessParams ![-2, 3])
          (blendedQ 0 8 witnessParams ![-2, 3]) 0 0 10 : Set (Finset.Icc (0 : ℤ) 10 → ℝ)) g) :=
  ⟨existsUnique_isMinOn_tikhonovObj1D one_pos one_pos 0 (1 / 2) linearVariation 2 2 6 witnessSeq,
    restrictToIcc_mem_modelSubmodule1D 0 10
      ((satisfiesVaryingModel_constVariation_iff_constStride 0 (1 / 2) 2 2
        witnessParams 0 0 witnessSeq).mpr witness_prony_and_expSum.2.2.2.1),
    existsUnique_isMinOn_variationalObjOnIcc_of_smoothOrder one_pos (by decide) (by decide)
      (by decide) witnessSeq _,
    predResidual_blended_zero_eight_at_zero 0 1 2 2 _ _ _ (by simp [gridPoint]),
    predResidual_blended_zero_eight_at_eight 0 1 2 2 _ _ _ (by simp [gridPoint]),
    existsUnique_isMinOn_blended_variational 2 one_pos 10 0 1 0 8
      (by decide) (by decide) witnessParams ![-2, 3] witnessSeq⟩

end BenchmarkWitnesses

end Papers.arxiv_2410_09423
