module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Feng, Nuoya Xiong, Zhijie Zhang, Wei
   Chen, "A Correction of Pseudo Log-Likelihood Method", arXiv:2403.18127 (v1),
   https://arxiv.org/abs/2403.18127. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18127.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Two-Stage Logarithmic Link Conversion

This module proves the analytical properties of the two-stage piecewise logarithmic tail extension
(`upperConvert`, `lowerConvert`, and `correctedLink`) defined in
`Papers.«arxiv-2403.18127».Defs` (`arXiv:2403.18127v1`).

## Main declarations

- `Papers.«arxiv-2403.18127».hasDerivAt_piecewise_le`,
  `Papers.«arxiv-2403.18127».hasDerivAt_piecewise_ge`: piecewise derivative glueing at a cutoff
  point when values and derivatives match.
- `Papers.«arxiv-2403.18127».differentiable_upperTailExtend`,
  `Papers.«arxiv-2403.18127».differentiable_deriv_upperTailExtend`,
  `Papers.«arxiv-2403.18127».tendsto_upperTailExtend_atTop`,
  `Papers.«arxiv-2403.18127».monotone_upperTailExtend`: twice differentiability, coercivity at
  `+∞`, monotonicity, and derivative bounds for `upperTailExtend`.
- `Papers.«arxiv-2403.18127».differentiable_lowerTailExtend`,
  `Papers.«arxiv-2403.18127».differentiable_deriv_lowerTailExtend`,
  `Papers.«arxiv-2403.18127».tendsto_lowerTailExtend_atBot`,
  `Papers.«arxiv-2403.18127».monotone_lowerTailExtend`: symmetric twice differentiability,
  coercivity at `-∞`, monotonicity, and derivative bounds for `lowerTailExtend`.
- `Papers.«arxiv-2403.18127».tendsto_deriv_atTop_of_monotone_bddAbove`,
  `Papers.«arxiv-2403.18127».coord_le_sSup_deriv_eq_sub_one`,
  `Papers.«arxiv-2403.18127».exists_upperCutPoint`,
  `Papers.«arxiv-2403.18127».exists_lowerCutPoint`: asymptotic vanishing of derivatives for bounded
  monotone links, root bounds for `θStar`, and existence of upper/lower cutoff points outside the
  inner-product ball.
- `Papers.«arxiv-2403.18127».lemma1_upperConvert`,
  `Papers.«arxiv-2403.18127».lemma2_correctedLink`: main two-stage conversion results preserving
  twice differentiability, monotonicity, local slope infimum `κ`, derivative bounds, and exact
  values on `[-∑ i, max 0 (-θStar i), ∑ i, max 0 (θStar i)]` while achieving unbounded limits
  `±∞`.

## Source correspondence

- `\label{lemma.1}`: `lemma1_upperConvert`, `strictMono_upperConvert`,
  `twoSidedDerivBounds_upperConvert`, `upperConvert_inner_eq_of_mem_unitCube`.
- `\label{lemma.2}`: `lemma2_correctedLink`, `strictMono_correctedLink`,
  `twoSidedDerivBounds_correctedLink`, `correctedLink_inner_eq_of_mem_unitCube`.
-/

@[expose] public section

open Filter InnerProductSpace Set
open scoped Topology Pointwise

namespace Papers.arxiv_2403_18127

/-! ### Piecewise glueing and logarithmic tail calculus -/

private theorem nhdsWithin_ne_eq_sup (x₀ : ℝ) : 𝓝[≠] x₀ = 𝓝[<] x₀ ⊔ 𝓝[>] x₀ := by
  rw [← nhdsWithin_union]
  congr 1
  ext y
  exact ne_iff_lt_or_gt

/-- Piecewise glueing of derivatives at `x₀` for `fun x ↦ if x ≤ x₀ then f₁ x else f₂ x`
when `f₁` and `f₂` agree in value and derivative at `x₀`. -/
theorem hasDerivAt_piecewise_le {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x₀ : ℝ}
    (hf₁ : HasDerivAt f₁ d₁ x₀) (hf₂ : HasDerivAt f₂ d₂ x₀)
    (hval : f₁ x₀ = f₂ x₀) (hderiv : d₁ = d₂) :
    HasDerivAt (fun x ↦ if x ≤ x₀ then f₁ x else f₂ x) d₁ x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, nhdsWithin_ne_eq_sup]
  refine Tendsto.sup ?_ ?_
  · refine ((hasDerivAt_iff_tendsto_slope.mp hf₁).mono_left
      (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_lt hy)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y < x₀ := hy
    rw [slope_def_field, slope_def_field,
      ite_eq_left_iff.mpr fun h ↦ (h hy'.le).elim,
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
  · refine (hderiv ▸ (hasDerivAt_iff_tendsto_slope.mp hf₂).mono_left
      (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_gt hy)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : x₀ < y := hy
    rw [slope_def_field, slope_def_field,
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy' h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, hval]

/-- Piecewise glueing of derivatives at `x₀` for `fun x ↦ if x₀ ≤ x then f₂ x else f₁ x`
when `f₁` and `f₂` agree in value and derivative at `x₀`. -/
theorem hasDerivAt_piecewise_ge {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x₀ : ℝ}
    (hf₁ : HasDerivAt f₁ d₁ x₀) (hf₂ : HasDerivAt f₂ d₂ x₀)
    (hval : f₁ x₀ = f₂ x₀) (hderiv : d₁ = d₂) :
    HasDerivAt (fun x ↦ if x₀ ≤ x then f₂ x else f₁ x) d₂ x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, nhdsWithin_ne_eq_sup]
  refine Tendsto.sup ?_ ?_
  · refine (hderiv ▸ (hasDerivAt_iff_tendsto_slope.mp hf₁).mono_left
      (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_lt hy)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y < x₀ := hy
    rw [slope_def_field, slope_def_field,
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy' h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, hval]
  · refine ((hasDerivAt_iff_tendsto_slope.mp hf₂).mono_left
      (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_gt hy)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : x₀ < y := hy
    rw [slope_def_field, slope_def_field,
      ite_eq_left_iff.mpr fun h ↦ (h hy'.le).elim,
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]

private noncomputable def upperBranch (μ : ℝ → ℝ) (xStar x : ℝ) : ℝ :=
  μ xStar + (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
      Real.log (- deriv μ xStar / deriv (deriv μ) xStar) -
    (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
      Real.log (x - xStar - deriv μ xStar / deriv (deriv μ) xStar)

private noncomputable def upperBranchDeriv (μ : ℝ → ℝ) (xStar x : ℝ) : ℝ :=
  - (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
    (x - xStar - deriv μ xStar / deriv (deriv μ) xStar)

private noncomputable def upperBranchDeriv2 (μ : ℝ → ℝ) (xStar x : ℝ) : ℝ :=
  (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
    (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) ^ 2

private theorem upperBranch_arg_pos {a b xStar x : ℝ} (ha : 0 < a) (hb : b < 0)
    (hx : xStar ≤ x) : 0 < x - xStar - a / b := by
  have h1 : 0 < -(a / b) := by
    rw [← neg_div]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb
  linarith

private theorem upperBranch_eq_at (μ : ℝ → ℝ) (xStar : ℝ) :
    upperBranch μ xStar xStar = μ xStar := by
  simp only [upperBranch]
  have hsub : xStar - xStar - deriv μ xStar / deriv (deriv μ) xStar =
      - deriv μ xStar / deriv (deriv μ) xStar := by ring
  rw [hsub]
  ring

private theorem upperBranchDeriv_eq_at {μ : ℝ → ℝ} {xStar : ℝ}
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) :
    upperBranchDeriv μ xStar xStar = deriv μ xStar := by
  set a := deriv μ xStar
  set b := deriv (deriv μ) xStar
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne
  have hsub : xStar - xStar - a / b = -a / b := by ring
  change - (a ^ 2 / b) / (xStar - xStar - a / b) = a
  rw [hsub]
  field_simp

private theorem upperBranchDeriv2_eq_at {μ : ℝ → ℝ} {xStar : ℝ}
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) :
    upperBranchDeriv2 μ xStar xStar = deriv (deriv μ) xStar := by
  set a := deriv μ xStar
  set b := deriv (deriv μ) xStar
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne
  have hsub : xStar - xStar - a / b = -a / b := by ring
  change (a ^ 2 / b) / (xStar - xStar - a / b) ^ 2 = b
  rw [hsub]
  field_simp

private theorem hasDerivAt_upperBranch {μ : ℝ → ℝ} {xStar x : ℝ}
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (hx : xStar ≤ x) :
    HasDerivAt (upperBranch μ xStar) (upperBranchDeriv μ xStar x) x := by
  set a := deriv μ xStar
  set b := deriv (deriv μ) xStar
  have hpos : 0 < x - xStar - a / b := upperBranch_arg_pos ha hb hx
  have hlin : HasDerivAt (fun y : ℝ ↦ y - xStar - a / b) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const xStar).sub_const (a / b)
  have hmul := (hlin.log hpos.ne').const_mul (a ^ 2 / b)
  refine (hmul.const_sub (μ xStar + (a ^ 2 / b) * Real.log (-a / b))).congr_deriv ?_
  simp only [upperBranchDeriv, a, b]
  ring

private theorem hasDerivAt_upperBranchDeriv {μ : ℝ → ℝ} {xStar x : ℝ}
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (hx : xStar ≤ x) :
    HasDerivAt (upperBranchDeriv μ xStar) (upperBranchDeriv2 μ xStar x) x := by
  set a := deriv μ xStar
  set b := deriv (deriv μ) xStar
  have hpos : 0 < x - xStar - a / b := upperBranch_arg_pos ha hb hx
  have hlin : HasDerivAt (fun y : ℝ ↦ y - xStar - a / b) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const xStar).sub_const (a / b)
  have hmul := (hlin.fun_inv hpos.ne').const_mul (- (a ^ 2 / b))
  have hfn :
      (fun y : ℝ ↦ - (a ^ 2 / b) * (y - xStar - a / b)⁻¹) = upperBranchDeriv μ xStar := by
    ext y
    simp only [upperBranchDeriv, div_eq_mul_inv, a, b]
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  simp only [upperBranchDeriv2, a, b]
  ring

/-- First derivative of `upperTailExtend μ xStar` at every `x : ℝ` when `μ` is twice
differentiable with `0 < deriv μ xStar` and `deriv (deriv μ) xStar < 0`. -/
theorem hasDerivAt_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) (x : ℝ) :
    HasDerivAt (upperTailExtend μ xStar)
      (if x ≤ xStar then deriv μ x
       else - (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
         (x - xStar - deriv μ xStar / deriv (deriv μ) xStar)) x := by
  rcases lt_trichotomy x xStar with hlt | hxeq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    refine (hμ x).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact upperTailExtend_of_le μ (le_of_lt hy)
  · subst hxeq
    rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    have hfun : upperTailExtend μ x = fun y ↦ if y ≤ x then μ y else upperBranch μ x y :=
      funext (upperTailExtend_def μ x)
    rw [hfun]
    exact hasDerivAt_piecewise_le (hμ x).hasDerivAt
      (hasDerivAt_upperBranch ha hb le_rfl)
      (upperBranch_eq_at μ x).symm (upperBranchDeriv_eq_at ha hb).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]
    refine (hasDerivAt_upperBranch ha hb hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact upperTailExtend_of_gt μ hy

/-- `upperTailExtend μ xStar` is differentiable everywhere when `μ` is twice differentiable with
`0 < deriv μ xStar` and `deriv (deriv μ) xStar < 0`. -/
theorem differentiable_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) :
    Differentiable ℝ (upperTailExtend μ xStar) :=
  fun x ↦ (hasDerivAt_upperTailExtend hμ ha hb x).differentiableAt

/-- Explicit formula for `deriv (upperTailExtend μ xStar)` everywhere on `ℝ`. -/
theorem deriv_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) (x : ℝ) :
    deriv (upperTailExtend μ xStar) x =
      if x ≤ xStar then deriv μ x
      else - (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
        (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) :=
  (hasDerivAt_upperTailExtend hμ ha hb x).deriv

/-- On `x ≤ xStar`, `deriv (upperTailExtend μ xStar) x = deriv μ x`. -/
theorem deriv_upperTailExtend_of_le {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) (hx : x ≤ xStar) :
    deriv (upperTailExtend μ xStar) x = deriv μ x := by
  rw [deriv_upperTailExtend hμ ha hb x]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- On `xStar < x`, closed-form formula for `deriv (upperTailExtend μ xStar) x`. -/
theorem deriv_upperTailExtend_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    deriv (upperTailExtend μ xStar) x =
      - (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
        (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) := by
  rw [deriv_upperTailExtend hμ ha hb x]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

/-- Second derivative of `upperTailExtend μ xStar` at every `x : ℝ`. -/
theorem hasDerivAt_deriv_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (x : ℝ) :
    HasDerivAt (deriv (upperTailExtend μ xStar))
      (if x ≤ xStar then deriv (deriv μ) x
       else (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
         (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) ^ 2) x := by
  have hfun :
      deriv (upperTailExtend μ xStar) =
        fun y ↦ if y ≤ xStar then deriv μ y else upperBranchDeriv μ xStar y :=
    funext (deriv_upperTailExtend hμ ha hb)
  rw [hfun]
  rcases lt_trichotomy x xStar with hlt | hxeq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    refine (hμ' x).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact ite_eq_left_iff.mpr fun h ↦ (h (le_of_lt hy)).elim
  · subst hxeq
    rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    exact hasDerivAt_piecewise_le (hμ' x).hasDerivAt
      (hasDerivAt_upperBranchDeriv ha hb le_rfl)
      (upperBranchDeriv_eq_at ha hb).symm (upperBranchDeriv2_eq_at ha hb).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim]
    refine (hasDerivAt_upperBranchDeriv ha hb hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy h).elim

/-- `deriv (upperTailExtend μ xStar)` is differentiable everywhere when `μ` is twice differentiable
with `0 < deriv μ xStar` and `deriv (deriv μ) xStar < 0`. -/
theorem differentiable_deriv_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) :
    Differentiable ℝ (deriv (upperTailExtend μ xStar)) :=
  fun x ↦ (hasDerivAt_deriv_upperTailExtend hμ hμ' ha hb x).differentiableAt

/-- Explicit formula for `deriv (deriv (upperTailExtend μ xStar))` everywhere on `ℝ`. -/
theorem deriv_deriv_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (x : ℝ) :
    deriv (deriv (upperTailExtend μ xStar)) x =
      if x ≤ xStar then deriv (deriv μ) x
      else (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
        (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) ^ 2 :=
  (hasDerivAt_deriv_upperTailExtend hμ hμ' ha hb x).deriv

/-- On `x ≤ xStar`, `deriv (deriv (upperTailExtend μ xStar)) x = deriv (deriv μ) x`. -/
theorem deriv_deriv_upperTailExtend_of_le {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (hx : x ≤ xStar) :
    deriv (deriv (upperTailExtend μ xStar)) x = deriv (deriv μ) x := by
  rw [deriv_deriv_upperTailExtend hμ hμ' ha hb x]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- On `xStar < x`, closed-form formula for `deriv (deriv (upperTailExtend μ xStar)) x`. -/
theorem deriv_deriv_upperTailExtend_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    deriv (deriv (upperTailExtend μ xStar)) x =
      (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) /
        (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) ^ 2 := by
  rw [deriv_deriv_upperTailExtend hμ hμ' ha hb x]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

/-- `upperTailExtend μ xStar` diverges to `+∞` as `x → +∞`. -/
theorem tendsto_upperTailExtend_atTop {μ : ℝ → ℝ} {xStar : ℝ}
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) :
    Tendsto (upperTailExtend μ xStar) atTop atTop := by
  set a := deriv μ xStar
  set b := deriv (deriv μ) xStar
  set c := μ xStar + (a ^ 2 / b) * Real.log (-a / b)
  set k := - (a ^ 2 / b)
  have hk : 0 < k := neg_pos.mpr (div_neg_of_pos_of_neg (sq_pos_of_pos ha) hb)
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have harg : Tendsto (fun x : ℝ ↦ x - xStar - a / b) atTop atTop := by
    simpa only [sub_eq_add_neg, add_assoc] using
      hid.atTop_add (tendsto_const_nhds (x := -xStar + -(a / b)))
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (x - xStar - a / b)) atTop atTop :=
    Real.tendsto_log_atTop.comp harg
  have hlin : Tendsto (fun x : ℝ ↦ c + k * Real.log (x - xStar - a / b)) atTop atTop :=
    tendsto_const_nhds.add_atTop (hlog.const_mul_atTop hk)
  refine hlin.congr' ?_
  filter_upwards [eventually_gt_atTop xStar] with x hx
  rw [upperTailExtend_of_gt μ hx]
  simp only [c, k, a, b]
  ring

/-- On `xStar < x`, `deriv (upperTailExtend μ xStar) x` is strictly positive. -/
theorem deriv_upperTailExtend_pos_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    0 < deriv (upperTailExtend μ xStar) x := by
  rw [deriv_upperTailExtend_of_gt hμ ha hb hx]
  exact div_pos (neg_pos.mpr (div_neg_of_pos_of_neg (sq_pos_of_pos ha) hb))
    (upperBranch_arg_pos ha hb hx.le)

/-- On `xStar < x`, `deriv (upperTailExtend μ xStar) x < deriv μ xStar`. -/
theorem deriv_upperTailExtend_lt_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    deriv (upperTailExtend μ xStar) x < deriv μ xStar := by
  rw [deriv_upperTailExtend_of_gt hμ ha hb hx]
  set a := deriv μ xStar
  set b := deriv (deriv μ) xStar
  have hnum : 0 < - (a ^ 2 / b) := neg_pos.mpr (div_neg_of_pos_of_neg (sq_pos_of_pos ha) hb)
  have h0 : 0 < -a / b := div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb
  have hlt : -a / b < x - xStar - a / b := by rw [neg_div]; linarith
  have hdiv := div_lt_div_of_pos_left hnum h0 hlt
  have heq : - (a ^ 2 / b) / (-a / b) = a := by
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne
    field_simp
  exact hdiv.trans_eq heq

/-- On `xStar < x`, `deriv (deriv μ) xStar < deriv (deriv (upperTailExtend μ xStar)) x`. -/
theorem deriv_deriv_upperTailExtend_gt_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    deriv (deriv μ) xStar < deriv (deriv (upperTailExtend μ xStar)) x := by
  rw [deriv_deriv_upperTailExtend_of_gt hμ hμ' ha hb hx, div_eq_mul_inv]
  set a := deriv μ xStar
  set b := deriv (deriv μ) xStar
  have hcoef : a ^ 2 / b < 0 := div_neg_of_pos_of_neg (sq_pos_of_pos ha) hb
  have h0 : 0 < -a / b := div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb
  have hlt : -a / b < x - xStar - a / b := by rw [neg_div]; linarith
  have hsq : (-a / b) ^ 2 < (x - xStar - a / b) ^ 2 := sq_lt_sq' (by linarith) hlt
  have hmul := mul_lt_mul_of_neg_left (inv_strictAnti₀ (sq_pos_of_pos h0) hsq) hcoef
  have heq : (a ^ 2 / b) * ((-a / b) ^ 2)⁻¹ = b := by
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne
    field_simp
  exact heq.symm.trans_lt hmul

/-- On `xStar < x`, `deriv (deriv (upperTailExtend μ xStar)) x < 0`. -/
theorem deriv_deriv_upperTailExtend_neg_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    deriv (deriv (upperTailExtend μ xStar)) x < 0 := by
  rw [deriv_deriv_upperTailExtend_of_gt hμ hμ' ha hb hx]
  exact div_neg_of_neg_of_pos (div_neg_of_pos_of_neg (sq_pos_of_pos ha) hb)
    (sq_pos_of_pos (upperBranch_arg_pos ha hb hx.le))

/-- On `xStar < x`, `|deriv (upperTailExtend μ xStar) x| ≤ |deriv μ xStar|`. -/
theorem abs_deriv_upperTailExtend_le_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    |deriv (upperTailExtend μ xStar) x| ≤ |deriv μ xStar| := by
  rw [abs_of_pos (deriv_upperTailExtend_pos_of_gt hμ ha hb hx), abs_of_pos ha]
  exact (deriv_upperTailExtend_lt_of_gt hμ ha hb hx).le

/-- On `xStar < x`, `|deriv (deriv (upperTailExtend μ xStar)) x| ≤ |deriv (deriv μ) xStar|`. -/
theorem abs_deriv_deriv_upperTailExtend_le_of_gt {μ : ℝ → ℝ} {xStar x : ℝ}
    (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) (hx : xStar < x) :
    |deriv (deriv (upperTailExtend μ xStar)) x| ≤ |deriv (deriv μ) xStar| := by
  rw [abs_of_neg (deriv_deriv_upperTailExtend_neg_of_gt hμ hμ' ha hb hx), abs_of_neg hb]
  exact neg_le_neg (deriv_deriv_upperTailExtend_gt_of_gt hμ hμ' ha hb hx).le

private theorem strictMonoOn_Ici_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hμ : Differentiable ℝ μ) (ha : 0 < deriv μ xStar)
    (hb : deriv (deriv μ) xStar < 0) :
    StrictMonoOn (upperTailExtend μ xStar) (Set.Ici xStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici xStar)
    (differentiable_upperTailExtend hμ ha hb).continuous.continuousOn fun z hz ↦ ?_
  rw [interior_Ici] at hz
  exact deriv_upperTailExtend_pos_of_gt hμ ha hb hz

/-- If `μ` is monotone non-decreasing, so is `upperTailExtend μ xStar`. -/
theorem monotone_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hmono : Monotone μ) (hμ : Differentiable ℝ μ)
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) :
    Monotone (upperTailExtend μ xStar) := by
  have hstrict := strictMonoOn_Ici_upperTailExtend hμ ha hb
  intro x y hxy
  rcases le_total y xStar with hy | hy
  · rw [upperTailExtend_of_le μ (hxy.trans hy), upperTailExtend_of_le μ hy]
    exact hmono hxy
  · rcases le_total x xStar with hx | hx
    · rw [upperTailExtend_of_le μ hx]
      calc
        μ x ≤ μ xStar := hmono hx
        _ = upperTailExtend μ xStar xStar := (upperTailExtend_of_le μ le_rfl).symm
        _ ≤ upperTailExtend μ xStar y := hstrict.monotoneOn self_mem_Ici hy hy
    · exact hstrict.monotoneOn hx hy hxy

/-- If `μ` is strictly increasing, so is `upperTailExtend μ xStar`. -/
theorem strictMono_upperTailExtend {μ : ℝ → ℝ} {xStar : ℝ}
    (hstrictμ : StrictMono μ) (hμ : Differentiable ℝ μ)
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0) :
    StrictMono (upperTailExtend μ xStar) := by
  have hstrict := strictMonoOn_Ici_upperTailExtend hμ ha hb
  intro x y hxy
  rcases le_total y xStar with hy | hy
  · rw [upperTailExtend_of_le μ (hxy.trans_le hy).le, upperTailExtend_of_le μ hy]
    exact hstrictμ hxy
  · rcases le_total x xStar with hx | hx
    · rw [upperTailExtend_of_le μ hx]
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simpa only [upperTailExtend_of_le μ le_rfl] using hstrict self_mem_Ici hy hxy
      · calc
          μ x < μ xStar := hstrictμ hlt
          _ = upperTailExtend μ xStar xStar := (upperTailExtend_of_le μ le_rfl).symm
          _ ≤ upperTailExtend μ xStar y := hstrict.monotoneOn self_mem_Ici hy hy
    · exact hstrict hx hy hxy

private theorem deriv_neg_comp_neg (g : ℝ → ℝ) (y : ℝ) :
    deriv (fun z ↦ - g (-z)) y = deriv g (-y) := by
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

private theorem deriv_deriv_neg_comp_neg (g : ℝ → ℝ) (y : ℝ) :
    deriv (deriv (fun z ↦ - g (-z))) y = - deriv (deriv g) (-y) := by
  have h1 : deriv (fun z ↦ - g (-z)) = fun z ↦ deriv g (-z) := funext (deriv_neg_comp_neg g)
  rw [h1, deriv_comp_neg]

private theorem differentiable_neg_comp_neg {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun z ↦ - g (-z)) :=
  (hg.comp differentiable_neg).neg

private theorem differentiable_deriv_neg_comp_neg {g : ℝ → ℝ}
    (hg' : Differentiable ℝ (deriv g)) :
    Differentiable ℝ (deriv (fun z ↦ - g (-z))) := by
  have h1 : deriv (fun z ↦ - g (-z)) = fun z ↦ deriv g (-z) := funext (deriv_neg_comp_neg g)
  rw [h1]
  exact hg'.comp differentiable_neg

/-- Reflection identity relating `lowerTailExtend` to `upperTailExtend`. -/
theorem lowerTailExtend_eq_neg_upperTailExtend (g : ℝ → ℝ) (xStar2 x : ℝ) :
    lowerTailExtend g xStar2 x =
      - upperTailExtend (fun y ↦ - g (-y)) (-xStar2) (-x) := by
  rcases le_total xStar2 x with hx | hx
  · rw [lowerTailExtend_of_le g hx, upperTailExtend_of_le _ (neg_le_neg hx)]
    simp
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · rw [lowerTailExtend_of_le g le_rfl, upperTailExtend_of_le _ le_rfl]
      simp
    · rw [lowerTailExtend_of_lt g hlt, upperTailExtend_of_gt _ (neg_lt_neg hlt),
        deriv_neg_comp_neg g (-xStar2), deriv_deriv_neg_comp_neg g (-xStar2)]
      simp only [neg_neg]
      rw [neg_div_neg_eq, div_neg, div_neg]
      ring_nf

/-- First derivative of `lowerTailExtend g xStar2` at every `x : ℝ`. -/
theorem hasDerivAt_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) (x : ℝ) :
    HasDerivAt (lowerTailExtend g xStar2)
      (if xStar2 ≤ x then deriv g x
       else (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) /
         (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2)) x := by
  have ha' : 0 < deriv (fun y ↦ - g (-y)) (-xStar2) := by
    rwa [deriv_neg_comp_neg, neg_neg]
  have hb' : deriv (deriv (fun y ↦ - g (-y))) (-xStar2) < 0 := by
    rw [deriv_deriv_neg_comp_neg, neg_neg]
    exact neg_neg_of_pos hb
  have hd := hasDerivAt_upperTailExtend (differentiable_neg_comp_neg hg) ha' hb' (-x)
  have hcomp := (hd.comp x (hasDerivAt_neg x)).neg
  have hfn :
      (fun z ↦ - upperTailExtend (fun y ↦ - g (-y)) (-xStar2) (-z)) =
        lowerTailExtend g xStar2 :=
    funext fun z ↦ (lowerTailExtend_eq_neg_upperTailExtend g xStar2 z).symm
  change HasDerivAt (fun z ↦ - upperTailExtend (fun y ↦ - g (-y)) (-xStar2) (-z)) _ x at hcomp
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  rw [deriv_neg_comp_neg, deriv_neg_comp_neg, deriv_deriv_neg_comp_neg]
  simp only [neg_neg, neg_le_neg_iff]
  split_ifs
  · ring
  · rw [div_neg, div_neg]
    ring

/-- `lowerTailExtend g xStar2` is differentiable everywhere when `g` is twice differentiable with
`0 < deriv g xStar2` and `0 < deriv (deriv g) xStar2`. -/
theorem differentiable_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) :
    Differentiable ℝ (lowerTailExtend g xStar2) :=
  fun x ↦ (hasDerivAt_lowerTailExtend hg ha hb x).differentiableAt

/-- Explicit formula for `deriv (lowerTailExtend g xStar2)` everywhere on `ℝ`. -/
theorem deriv_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) (x : ℝ) :
    deriv (lowerTailExtend g xStar2) x =
      if xStar2 ≤ x then deriv g x
      else (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) /
        (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) :=
  (hasDerivAt_lowerTailExtend hg ha hb x).deriv

/-- On `xStar2 ≤ x`, `deriv (lowerTailExtend g xStar2) x = deriv g x`. -/
theorem deriv_lowerTailExtend_of_le {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) (hx : xStar2 ≤ x) :
    deriv (lowerTailExtend g xStar2) x = deriv g x := by
  rw [deriv_lowerTailExtend hg ha hb x]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- On `x < xStar2`, closed-form formula for `deriv (lowerTailExtend g xStar2) x`. -/
theorem deriv_lowerTailExtend_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    deriv (lowerTailExtend g xStar2) x =
      (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) /
        (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) := by
  rw [deriv_lowerTailExtend hg ha hb x]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

/-- Second derivative of `lowerTailExtend g xStar2` at every `x : ℝ`. -/
theorem hasDerivAt_deriv_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) (x : ℝ) :
    HasDerivAt (deriv (lowerTailExtend g xStar2))
      (if xStar2 ≤ x then deriv (deriv g) x
       else (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) /
         (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) ^ 2) x := by
  have ha' : 0 < deriv (fun y ↦ - g (-y)) (-xStar2) := by rwa [deriv_neg_comp_neg, neg_neg]
  have hb' : deriv (deriv (fun y ↦ - g (-y))) (-xStar2) < 0 := by
    rw [deriv_deriv_neg_comp_neg, neg_neg]; exact neg_neg_of_pos hb
  have hd2 := hasDerivAt_deriv_upperTailExtend (differentiable_neg_comp_neg hg)
    (differentiable_deriv_neg_comp_neg hg') ha' hb' (-x)
  have hcomp := hd2.comp x (hasDerivAt_neg x)
  have hfn :
      (fun z ↦ deriv (upperTailExtend (fun y ↦ - g (-y)) (-xStar2)) (-z)) =
        deriv (lowerTailExtend g xStar2) := by
    ext z
    rw [deriv_upperTailExtend (differentiable_neg_comp_neg hg) ha' hb' (-z),
      deriv_lowerTailExtend hg ha hb z,
      deriv_neg_comp_neg, deriv_neg_comp_neg, deriv_deriv_neg_comp_neg]
    simp only [neg_neg, neg_le_neg_iff]
    split_ifs <;> [rfl; (rw [div_neg, div_neg]; ring)]
  change HasDerivAt (fun z ↦ deriv (upperTailExtend (fun y ↦ - g (-y)) (-xStar2)) (-z)) _ x
    at hcomp
  rw [hfn] at hcomp
  refine hcomp.congr_deriv ?_
  rw [deriv_neg_comp_neg, deriv_deriv_neg_comp_neg, deriv_deriv_neg_comp_neg]
  simp only [neg_neg, neg_le_neg_iff]
  split_ifs <;> [ring; (rw [div_neg, div_neg]; ring)]

/-- `deriv (lowerTailExtend g xStar2)` is differentiable everywhere when `g` is twice differentiable
with `0 < deriv g xStar2` and `0 < deriv (deriv g) xStar2`. -/
theorem differentiable_deriv_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) :
    Differentiable ℝ (deriv (lowerTailExtend g xStar2)) :=
  fun x ↦ (hasDerivAt_deriv_lowerTailExtend hg hg' ha hb x).differentiableAt

/-- Explicit formula for `deriv (deriv (lowerTailExtend g xStar2))` everywhere on `ℝ`. -/
theorem deriv_deriv_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) (x : ℝ) :
    deriv (deriv (lowerTailExtend g xStar2)) x =
      if xStar2 ≤ x then deriv (deriv g) x
      else (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) /
        (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) ^ 2 :=
  (hasDerivAt_deriv_lowerTailExtend hg hg' ha hb x).deriv

/-- On `xStar2 ≤ x`, `deriv (deriv (lowerTailExtend g xStar2)) x = deriv (deriv g) x`. -/
theorem deriv_deriv_lowerTailExtend_of_le {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) (hx : xStar2 ≤ x) :
    deriv (deriv (lowerTailExtend g xStar2)) x = deriv (deriv g) x := by
  rw [deriv_deriv_lowerTailExtend hg hg' ha hb x]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- On `x < xStar2`, closed-form formula for `deriv (deriv (lowerTailExtend g xStar2)) x`. -/
theorem deriv_deriv_lowerTailExtend_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    deriv (deriv (lowerTailExtend g xStar2)) x =
      (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) /
        (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) ^ 2 := by
  rw [deriv_deriv_lowerTailExtend hg hg' ha hb x]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

/-- `lowerTailExtend g xStar2` diverges to `-∞` as `x → -∞`. -/
theorem tendsto_lowerTailExtend_atBot {g : ℝ → ℝ} {xStar2 : ℝ}
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) :
    Tendsto (lowerTailExtend g xStar2) atBot atBot := by
  have ha' : 0 < deriv (fun y ↦ - g (-y)) (-xStar2) := by rwa [deriv_neg_comp_neg, neg_neg]
  have hb' : deriv (deriv (fun y ↦ - g (-y))) (-xStar2) < 0 := by
    rw [deriv_deriv_neg_comp_neg, neg_neg]; exact neg_neg_of_pos hb
  exact (tendsto_neg_atTop_atBot.comp
    ((tendsto_upperTailExtend_atTop ha' hb').comp tendsto_neg_atBot_atTop)).congr
    fun x ↦ (lowerTailExtend_eq_neg_upperTailExtend g xStar2 x).symm

/-- If `g` is monotone non-decreasing, so is `lowerTailExtend g xStar2`. -/
theorem monotone_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hmono : Monotone g) (hg : Differentiable ℝ g)
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) :
    Monotone (lowerTailExtend g xStar2) := by
  have ha' : 0 < deriv (fun y ↦ - g (-y)) (-xStar2) := by rwa [deriv_neg_comp_neg, neg_neg]
  have hb' : deriv (deriv (fun y ↦ - g (-y))) (-xStar2) < 0 := by
    rw [deriv_deriv_neg_comp_neg, neg_neg]; exact neg_neg_of_pos hb
  have humono := monotone_upperTailExtend
    (fun x y hxy ↦ neg_le_neg (hmono (neg_le_neg hxy))) (differentiable_neg_comp_neg hg) ha' hb'
  intro x y hxy
  rw [lowerTailExtend_eq_neg_upperTailExtend g xStar2 x,
    lowerTailExtend_eq_neg_upperTailExtend g xStar2 y]
  exact neg_le_neg (humono (neg_le_neg hxy))

/-- If `g` is strictly increasing, so is `lowerTailExtend g xStar2`. -/
theorem strictMono_lowerTailExtend {g : ℝ → ℝ} {xStar2 : ℝ}
    (hstrictg : StrictMono g) (hg : Differentiable ℝ g)
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) :
    StrictMono (lowerTailExtend g xStar2) := by
  have ha' : 0 < deriv (fun y ↦ - g (-y)) (-xStar2) := by rwa [deriv_neg_comp_neg, neg_neg]
  have hb' : deriv (deriv (fun y ↦ - g (-y))) (-xStar2) < 0 := by
    rw [deriv_deriv_neg_comp_neg, neg_neg]; exact neg_neg_of_pos hb
  have hustrict := strictMono_upperTailExtend
    (fun x y hxy ↦ neg_lt_neg (hstrictg (neg_lt_neg hxy))) (differentiable_neg_comp_neg hg) ha' hb'
  intro x y hxy
  rw [lowerTailExtend_eq_neg_upperTailExtend g xStar2 x,
    lowerTailExtend_eq_neg_upperTailExtend g xStar2 y]
  exact neg_lt_neg (hustrict (neg_lt_neg hxy))

/-- On `x < xStar2`, `deriv (lowerTailExtend g xStar2) x` is strictly positive. -/
theorem deriv_lowerTailExtend_pos_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    0 < deriv (lowerTailExtend g xStar2) x := by
  rw [deriv_lowerTailExtend_of_lt hg ha hb hx]
  exact div_pos (div_pos (sq_pos_of_pos ha) hb) (by linarith [div_pos ha hb])

/-- On `x < xStar2`, `deriv (lowerTailExtend g xStar2) x < deriv g xStar2`. -/
theorem deriv_lowerTailExtend_lt_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    deriv (lowerTailExtend g xStar2) x < deriv g xStar2 := by
  rw [deriv_lowerTailExtend_of_lt hg ha hb hx]
  set a := deriv g xStar2
  set b := deriv (deriv g) xStar2
  have hdiv := div_lt_div_of_pos_left (div_pos (sq_pos_of_pos ha) hb) (div_pos ha hb)
    (by linarith : a / b < -x + xStar2 + a / b)
  have heq : (a ^ 2 / b) / (a / b) = a := by
    have ha0 : a ≠ 0 := ha.ne'; have hb0 : b ≠ 0 := hb.ne'; field_simp
  exact hdiv.trans_eq heq

/-- On `x < xStar2`, `deriv (deriv (lowerTailExtend g xStar2)) x` is strictly positive. -/
theorem deriv_deriv_lowerTailExtend_pos_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    0 < deriv (deriv (lowerTailExtend g xStar2)) x := by
  rw [deriv_deriv_lowerTailExtend_of_lt hg hg' ha hb hx]
  exact div_pos (div_pos (sq_pos_of_pos ha) hb) (sq_pos_of_pos (by linarith [div_pos ha hb]))

/-- On `x < xStar2`, `deriv (deriv (lowerTailExtend g xStar2)) x < deriv (deriv g) xStar2`. -/
theorem deriv_deriv_lowerTailExtend_lt_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    deriv (deriv (lowerTailExtend g xStar2)) x < deriv (deriv g) xStar2 := by
  rw [deriv_deriv_lowerTailExtend_of_lt hg hg' ha hb hx]
  set a := deriv g xStar2
  set b := deriv (deriv g) xStar2
  have h0 : 0 < a / b := div_pos ha hb
  have hsq : (a / b) ^ 2 < (-x + xStar2 + a / b) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have hdiv := div_lt_div_of_pos_left (div_pos (sq_pos_of_pos ha) hb) (sq_pos_of_pos h0) hsq
  have heq : (a ^ 2 / b) / (a / b) ^ 2 = b := by
    have ha0 : a ≠ 0 := ha.ne'; have hb0 : b ≠ 0 := hb.ne'; field_simp
  exact hdiv.trans_eq heq

/-- On `x < xStar2`, `|deriv (lowerTailExtend g xStar2) x| ≤ |deriv g xStar2|`. -/
theorem abs_deriv_lowerTailExtend_le_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (ha : 0 < deriv g xStar2)
    (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    |deriv (lowerTailExtend g xStar2) x| ≤ |deriv g xStar2| := by
  rw [abs_of_pos (deriv_lowerTailExtend_pos_of_lt hg ha hb hx), abs_of_pos ha]
  exact (deriv_lowerTailExtend_lt_of_lt hg ha hb hx).le

/-- On `x < xStar2`, `|deriv (deriv (lowerTailExtend g xStar2)) x| ≤ |deriv (deriv g) xStar2|`. -/
theorem abs_deriv_deriv_lowerTailExtend_le_of_lt {g : ℝ → ℝ} {xStar2 x : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2) (hx : x < xStar2) :
    |deriv (deriv (lowerTailExtend g xStar2)) x| ≤ |deriv (deriv g) xStar2| := by
  rw [abs_of_pos (deriv_deriv_lowerTailExtend_pos_of_lt hg hg' ha hb hx), abs_of_pos hb]
  exact (deriv_deriv_lowerTailExtend_lt_of_lt hg hg' ha hb hx).le

/-! ### Cutoff point existence and asymptotic derivative bounds -/

private theorem deriv_pos_of_deriv2_neg {μ : ℝ → ℝ} {xStar : ℝ}
    (hmono : Monotone μ) (hneg : deriv (deriv μ) xStar < 0) : 0 < deriv μ xStar := by
  rcases eq_or_lt_of_le (hmono.deriv_nonneg : 0 ≤ deriv μ xStar) with h0 | hpos
  · have hmin : IsLocalMin (deriv μ) xStar :=
      Filter.Eventually.of_forall fun y ↦ h0 ▸ hmono.deriv_nonneg
    exact False.elim (hneg.ne hmin.deriv_eq_zero)
  · exact hpos

private theorem deriv_pos_of_deriv2_pos {g : ℝ → ℝ} {xStar2 : ℝ}
    (hmono : Monotone g) (hpos2 : 0 < deriv (deriv g) xStar2) : 0 < deriv g xStar2 := by
  have hneg' : deriv (deriv (fun y ↦ - g (-y))) (-xStar2) < 0 := by
    rw [deriv_deriv_neg_comp_neg, neg_neg]; exact neg_neg_of_pos hpos2
  have hpos' := deriv_pos_of_deriv2_neg
    (fun x y hxy ↦ neg_le_neg (hmono (neg_le_neg hxy))) hneg'
  rwa [deriv_neg_comp_neg, neg_neg] at hpos'

private theorem nonneg_second_deriv_bound_of_monotone {μ : ℝ → ℝ} {Mμ : ℝ}
    (hmono : Monotone μ) (hdiff2 : Differentiable ℝ (deriv μ))
    (hbound : ∀ z, deriv (deriv μ) z ≤ Mμ) : 0 ≤ Mμ := by
  by_contra! hlt
  have h0 : 0 ≤ deriv μ 0 := hmono.deriv_nonneg
  let z : ℝ := (deriv μ 0 + 1) / (-Mμ)
  have hz_pos : 0 < z := div_pos (by linarith) (neg_pos.mpr hlt)
  have hle := image_sub_le_mul_sub_of_deriv_le hdiff2 hbound hz_pos.le
  rw [sub_zero] at hle
  have hmz : Mμ * z = - (deriv μ 0 + 1) := by
    have hm0 : Mμ ≠ 0 := hlt.ne; simp only [z]; field_simp
  have hz_nonneg : 0 ≤ deriv μ z := hmono.deriv_nonneg
  linarith

private theorem closedBall_neg_mem {d : ℕ} {θStar θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Metric.closedBall θStar 1) : -θ ∈ Metric.closedBall (-θStar) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hθ
  simpa only [add_comm, ← sub_eq_add_neg] using hθ

private theorem linkBallInfDeriv_neg_comp_neg (d : ℕ) (μ : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    linkBallInfDeriv d (fun y ↦ - μ (-y)) (-θStar) = linkBallInfDeriv d μ θStar := by
  simp only [linkBallInfDeriv_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_prod, Prod.exists, deriv_neg_comp_neg]
  constructor
  · rintro ⟨x, θ, ⟨hx, hθ⟩, rfl⟩
    exact ⟨x, -θ, ⟨hx, by simpa using closedBall_neg_mem hθ⟩, by rw [inner_neg_right]⟩
  · rintro ⟨x, θ, ⟨hx, hθ⟩, rfl⟩
    exact ⟨x, -θ, ⟨hx, closedBall_neg_mem hθ⟩, by rw [inner_neg_right, neg_neg]⟩

private theorem ballMaxInner_neg (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    ballMaxInner d (-θStar) = - ballMinInner d θStar := by
  rw [ballMaxInner_def, ballMinInner_def, ← Real.sSup_neg]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_neg]
  constructor
  · rintro ⟨x, θ, ⟨hx, hθ⟩, rfl⟩
    exact ⟨x, -θ, ⟨hx, by simpa using closedBall_neg_mem hθ⟩, inner_neg_right x θ⟩
  · rintro ⟨x, θ, ⟨hx, hθ⟩, hxz⟩
    exact ⟨x, -θ, ⟨hx, closedBall_neg_mem hθ⟩, by rw [inner_neg_right, hxz, neg_neg]⟩

private theorem bddAbove_range_neg_comp_neg {g : ℝ → ℝ} (hbdd : BddBelow (Set.range g)) :
    BddAbove (Set.range (fun y ↦ - g (-y))) := by
  rcases hbdd with ⟨b, hb⟩
  exact ⟨-b, by rintro _ ⟨x, rfl⟩; exact neg_le_neg (hb ⟨-x, rfl⟩)⟩

/-- If `μ` is monotone, twice differentiable with upper-bounded second derivative, and bounded
above on `ℝ`, then `deriv μ x → 0` as `x → +∞`. -/
theorem tendsto_deriv_atTop_of_monotone_bddAbove {μ : ℝ → ℝ} {Mμ : ℝ}
    (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ))
    (hbound : ∀ x, deriv (deriv μ) x ≤ Mμ)
    (hbdd : BddAbove (Set.range μ)) :
    Tendsto (deriv μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  by_contra! hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  set M : ℝ := max Mμ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right Mμ 1)
  have hboundM : ∀ z, deriv (deriv μ) z ≤ M := fun z ↦ (hbound z).trans (le_max_left Mμ 1)
  set δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hstep : ∀ x : ℝ, ε ≤ deriv μ x → (ε / 2) * δ ≤ μ x - μ (x - δ) := by
    intro x hx
    have hy_ge : ∀ y ∈ Set.Icc (x - δ) x, ε / 2 ≤ deriv μ y := by
      intro y hy
      have hsub := image_sub_le_mul_sub_of_deriv_le hdiff2 hboundM hy.2
      have hxy : x - y ≤ δ := by linarith [hy.1]
      have hmul := mul_le_mul_of_nonneg_left hxy hM_pos.le
      have hMδ : M * δ = ε / 2 := by
        have hM0 : M ≠ 0 := hM_pos.ne'
        simp only [δ]
        field_simp
      linarith
    have hconv := (convex_Icc (x - δ) x).mul_sub_le_image_sub_of_le_deriv
      hdiff.continuous.continuousOn hdiff.differentiableOn
      (fun y hy ↦ hy_ge y (interior_subset hy))
      (x - δ) (left_mem_Icc.mpr (by linarith))
      x (right_mem_Icc.mpr (by linarith)) (by linarith)
    have hsub_eq : x - (x - δ) = δ := by ring
    rwa [hsub_eq] at hconv
  have htop : Tendsto μ atTop (𝓝 (sSup (Set.range μ))) :=
    tendsto_atTop_isLUB hmono (isLUB_csSup (Set.range_nonempty μ) hbdd)
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have hshift : Tendsto (fun x ↦ μ (x - δ)) atTop (𝓝 (sSup (Set.range μ))) := by
    refine htop.comp ?_
    simpa only [sub_eq_add_neg] using hid.atTop_add (tendsto_const_nhds (x := -δ))
  have hdiff_tend : Tendsto (fun x ↦ μ x - μ (x - δ)) atTop (𝓝 0) := by
    simpa only [sub_self] using htop.sub hshift
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_tend ((ε / 2) * δ) (by positivity)
  obtain ⟨x, hxN, hxd⟩ := hfreq N
  have hnonneg : 0 ≤ deriv μ x := hmono.deriv_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hxd
  have h1 := hstep x hxd
  have h2 := hN x hxN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hmono (by linarith)))] at h2
  linarith

/-- If `μ` is monotone, twice differentiable with lower-bounded second derivative, and bounded
below on `ℝ`, then `deriv μ x → 0` as `x → -∞`. -/
theorem tendsto_deriv_atBot_of_monotone_bddBelow {μ : ℝ → ℝ} {Mμ : ℝ}
    (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ))
    (hbound : ∀ x, -Mμ ≤ deriv (deriv μ) x)
    (hbdd : BddBelow (Set.range μ)) :
    Tendsto (deriv μ) atBot (𝓝 0) := by
  have hbound' : ∀ x, deriv (deriv (fun y ↦ - μ (-y))) x ≤ Mμ := fun x ↦ by
    rw [deriv_deriv_neg_comp_neg]
    exact neg_le.mp (hbound (-x))
  have htop := tendsto_deriv_atTop_of_monotone_bddAbove
    (fun x y hxy ↦ neg_le_neg (hmono (neg_le_neg hxy)))
    (differentiable_neg_comp_neg hdiff) (differentiable_deriv_neg_comp_neg hdiff2)
    hbound' (bddAbove_range_neg_comp_neg hbdd)
  exact (htop.comp tendsto_neg_atBot_atTop).congr fun x ↦ by
    simp only [Function.comp_apply, deriv_neg_comp_neg, neg_neg]

private theorem sInf_deriv_ball_mem {d : ℕ} {μ : ℝ → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hcont : Continuous (deriv μ)) :
    ∃ x ∈ unitCube d, ∃ θ ∈ Metric.closedBall θStar 1,
      deriv μ (inner ℝ x θ) = linkBallInfDeriv d μ θStar := by
  let S : Set ℝ :=
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      deriv μ (inner ℝ p.1 p.2)) '' (unitCube d ×ˢ Metric.closedBall θStar 1)
  have hcomp : IsCompact S :=
    ((isCompact_unitCube d).prod (isCompact_closedBall θStar 1)).image
      (hcont.comp (continuous_fst.inner continuous_snd))
  have hne : S.Nonempty :=
    ⟨deriv μ (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) θStar),
      ⟨(0, θStar), ⟨zero_mem_unitCube d, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩⟩
  obtain ⟨_, ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
  refine ⟨x, hx, θ, hθ, le_antisymm ?_ (linkBallInfDeriv_le μ hcont hx hθ)⟩
  rw [linkBallInfDeriv_def]
  exact le_csInf hne hmin

/-- When `0 < κ := linkBallInfDeriv d μ θStar` and `deriv μ x → 0` as `x → +∞`, the level set
`{x | deriv μ x = κ}` attains its maximum `sSup S` and `θStar i ≤ sSup S - 1` for every `i`. -/
theorem coord_le_sSup_deriv_eq_sub_one {d : ℕ} {μ : ℝ → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hcont : Continuous (deriv μ))
    (hκ : 0 < linkBallInfDeriv d μ θStar)
    (htend : Tendsto (deriv μ) atTop (𝓝 0)) :
    sSup {x | deriv μ x = linkBallInfDeriv d μ θStar} ∈
        {x | deriv μ x = linkBallInfDeriv d μ θStar} ∧
      ∀ i : Fin d, θStar i ≤ sSup {x | deriv μ x = linkBallInfDeriv d μ θStar} - 1 := by
  set κ := linkBallInfDeriv d μ θStar
  set S : Set ℝ := {x | deriv μ x = κ}
  have hne : S.Nonempty := by
    obtain ⟨x₀, _, θ₀, _, h0⟩ := sInf_deriv_ball_mem hcont
    exact ⟨inner ℝ x₀ θ₀, h0⟩
  have hbdd : BddAbove S := by
    obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp htend (κ / 2) (half_pos hκ)
    refine ⟨B, fun x hx ↦ ?_⟩
    by_contra! hlt
    have hx' : deriv μ x = κ := hx
    have hdist := hB x hlt.le
    rw [Real.dist_eq, sub_zero, hx', abs_of_pos hκ] at hdist
    linarith
  have hsup_mem : sSup S ∈ S := (isClosed_singleton.preimage hcont).csSup_mem hne hbdd
  refine ⟨hsup_mem, fun i ↦ ?_⟩
  by_contra! hlt
  have hsup_lt : sSup S < θStar i + 1 := by linarith
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hθ_ball : θStar + e ∈ Metric.closedBall θStar 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (EuclideanSpace.orthonormal_single.norm_eq_one i).le
  have hinner : inner ℝ e (θStar + e) = θStar i + 1 := by
    rw [inner_add_right]
    simp [e, EuclideanSpace.inner_single_left]
  have hle : κ ≤ deriv μ (θStar i + 1) := by
    rw [← hinner]
    exact linkBallInfDeriv_le μ hcont (single_mem_unitCube i) hθ_ball
  rcases eq_or_lt_of_le hle with heq | hltκ
  · exact not_le_of_gt hsup_lt (le_csSup hbdd heq.symm)
  · obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp htend (κ / 2) (half_pos hκ)
    let y : ℝ := max (θStar i + 1) B
    have hy_lt : deriv μ y < κ := by
      have hdist := hB y (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      linarith [hdist.2]
    obtain ⟨z, hz, hzk⟩ :=
      intermediate_value_Icc' (le_max_left _ _) hcont.continuousOn ⟨hy_lt.le, hltκ.le⟩
    have hz_le : z ≤ sSup S := le_csSup hbdd hzk
    linarith [hz.1]

/-- Symmetric root bound at `-∞`: when `0 < κ := linkBallInfDeriv d μ θStar` and `deriv μ x → 0`
as `x → -∞`, `{x | deriv μ x = κ}` attains its minimum `sInf S` and `-θStar i ≤ -sInf S - 1`. -/
theorem neg_coord_le_neg_sInf_deriv_eq_sub_one {d : ℕ} {μ : ℝ → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hcont : Continuous (deriv μ))
    (hκ : 0 < linkBallInfDeriv d μ θStar)
    (htend : Tendsto (deriv μ) atBot (𝓝 0)) :
    sInf {x | deriv μ x = linkBallInfDeriv d μ θStar} ∈
        {x | deriv μ x = linkBallInfDeriv d μ θStar} ∧
      ∀ i : Fin d, - θStar i ≤ - sInf {x | deriv μ x = linkBallInfDeriv d μ θStar} - 1 := by
  have hcont' : Continuous (deriv (fun y ↦ - μ (-y))) := by
    have h1 : deriv (fun y ↦ - μ (-y)) = fun z ↦ deriv μ (-z) := funext (deriv_neg_comp_neg μ)
    rw [h1]
    exact hcont.comp continuous_neg
  have hκ_eq := linkBallInfDeriv_neg_comp_neg d μ θStar
  have htend' : Tendsto (deriv (fun y ↦ - μ (-y))) atTop (𝓝 0) :=
    (htend.comp tendsto_neg_atTop_atBot).congr fun x ↦ by
      simp only [Function.comp_apply, deriv_neg_comp_neg]
  obtain ⟨hmem', hcoord'⟩ := coord_le_sSup_deriv_eq_sub_one hcont' (hκ_eq ▸ hκ) htend'
  have hset_eq :
      {x | deriv (fun y ↦ - μ (-y)) x = linkBallInfDeriv d (fun y ↦ - μ (-y)) (-θStar)} =
        - {x | deriv μ x = linkBallInfDeriv d μ θStar} := by
    ext x
    simp [deriv_neg_comp_neg, hκ_eq]
  rw [hset_eq, Real.sSup_neg] at hmem' hcoord'
  exact ⟨by simpa using hmem', fun i ↦ by simpa using hcoord' i⟩

private theorem exists_upperCutPoint_from_pos {μ : ℝ → ℝ}
    (hdiff : Differentiable ℝ μ) (hdiff2 : Differentiable ℝ (deriv μ))
    (hbdd : BddAbove (Set.range μ)) {a : ℝ} (ha : 0 < deriv μ a) :
    ∃ xStar > a, deriv (deriv μ) xStar < 0 := by
  by_contra! hnonneg
  have hmono_deriv : MonotoneOn (deriv μ) (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      hdiff2.continuous.continuousOn hdiff2.differentiableOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    exact hnonneg x hx
  have hge : ∀ x ∈ interior (Set.Ici a), deriv μ a ≤ deriv μ x := fun x hx ↦
    hmono_deriv self_mem_Ici (interior_subset hx) (interior_subset hx : a ≤ x)
  rcases hbdd with ⟨U, hU⟩
  have hUa : 0 ≤ U - μ a := sub_nonneg.mpr (hU ⟨a, rfl⟩)
  let b : ℝ := a + (U - μ a + 1) / deriv μ a
  have hab : a ≤ b := by
    have hdiv : 0 ≤ (U - μ a + 1) / deriv μ a := div_nonneg (by linarith) ha.le
    linarith
  have hslope := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn hge a self_mem_Ici b hab hab
  have hmul : deriv μ a * (b - a) = U - μ a + 1 := by
    have ha0 : deriv μ a ≠ 0 := ha.ne'
    simp only [b]
    field_simp
    ring
  have hUb : μ b ≤ U := hU ⟨b, rfl⟩
  linarith

/-- Existence of an upper cutoff point `xStar > ballMaxInner d θStar` with
`deriv (deriv μ) xStar < 0` and `0 < deriv μ xStar` whenever `μ` is monotone, twice
differentiable, upper-bounded, and satisfies `0 < linkBallInfDeriv d μ θStar`. -/
theorem exists_upperCutPoint {d : ℕ} {μ : ℝ → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ))
    (hκ : 0 < linkBallInfDeriv d μ θStar)
    (hbdd : BddAbove (Set.range μ)) :
    ∃ xStar > ballMaxInner d θStar, deriv (deriv μ) xStar < 0 ∧ 0 < deriv μ xStar := by
  obtain ⟨x₀, hx₀, θ₀, hθ₀, hmax⟩ := exists_mem_ball_inner_eq_ballMaxInner d θStar
  have ha : 0 < deriv μ (ballMaxInner d θStar) := by
    rw [← hmax]
    exact lt_of_lt_of_le hκ (linkBallInfDeriv_le μ hdiff2.continuous hx₀ hθ₀)
  obtain ⟨xStar, hxStar, hneg⟩ := exists_upperCutPoint_from_pos hdiff hdiff2 hbdd ha
  exact ⟨xStar, hxStar, hneg, deriv_pos_of_deriv2_neg hmono hneg⟩

/-- Existence of an arbitrarily large upper cutoff point `xStar > max U (ballMaxInner d θStar)`
with `deriv (deriv μ) xStar < 0` and `0 < deriv μ xStar` when `μ` is strictly increasing. -/
theorem exists_upperCutPoint_ge_of_strictMono {d : ℕ} {μ : ℝ → ℝ}
    (θStar : EuclideanSpace ℝ (Fin d)) (U : ℝ)
    (hstrict : StrictMono μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ))
    (hbdd : BddAbove (Set.range μ)) :
    ∃ xStar > max U (ballMaxInner d θStar),
      deriv (deriv μ) xStar < 0 ∧ 0 < deriv μ xStar := by
  set a := max U (ballMaxInner d θStar)
  obtain ⟨a', ha', hslope⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) (lt_add_one a)
    hdiff.continuous.continuousOn (fun x _ ↦ (hdiff x).hasDerivAt)
  have hpos : 0 < deriv μ a' := by
    rw [hslope]
    exact div_pos (sub_pos.mpr (hstrict (lt_add_one a))) (by linarith)
  obtain ⟨xStar, hxStar, hneg⟩ := exists_upperCutPoint_from_pos hdiff hdiff2 hbdd hpos
  exact ⟨xStar, ha'.1.trans hxStar, hneg, deriv_pos_of_deriv2_neg hstrict.monotone hneg⟩

/-- Existence of a lower cutoff point `xStar2 < ballMinInner d θStar` with
`0 < deriv (deriv g) xStar2` and `0 < deriv g xStar2` whenever `g` is monotone, twice
differentiable, lower-bounded, and satisfies `0 < linkBallInfDeriv d g θStar`. -/
theorem exists_lowerCutPoint {d : ℕ} {g : ℝ → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hmono : Monotone g) (hdiff : Differentiable ℝ g)
    (hdiff2 : Differentiable ℝ (deriv g))
    (hκ : 0 < linkBallInfDeriv d g θStar)
    (hbdd : BddBelow (Set.range g)) :
    ∃ xStar2 < ballMinInner d θStar, 0 < deriv (deriv g) xStar2 ∧ 0 < deriv g xStar2 := by
  obtain ⟨yStar, hyStar, hneg2, hpos1⟩ := exists_upperCutPoint
    (fun x y hxy ↦ neg_le_neg (hmono (neg_le_neg hxy)))
    (differentiable_neg_comp_neg hdiff) (differentiable_deriv_neg_comp_neg hdiff2)
    (linkBallInfDeriv_neg_comp_neg d g θStar ▸ hκ) (bddAbove_range_neg_comp_neg hbdd)
  refine ⟨-yStar, ?_, ?_, ?_⟩
  · rw [ballMaxInner_neg] at hyStar
    linarith
  · rw [deriv_deriv_neg_comp_neg] at hneg2
    linarith
  · rwa [deriv_neg_comp_neg] at hpos1

/-- Existence of an arbitrarily small lower cutoff point `xStar2 < min L (ballMinInner d θStar)`
with `0 < deriv (deriv g) xStar2` and `0 < deriv g xStar2` when `g` is strictly increasing. -/
theorem exists_lowerCutPoint_le_of_strictMono {d : ℕ} {g : ℝ → ℝ}
    (θStar : EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (hstrict : StrictMono g) (hdiff : Differentiable ℝ g)
    (hdiff2 : Differentiable ℝ (deriv g))
    (hbdd : BddBelow (Set.range g)) :
    ∃ xStar2 < min L (ballMinInner d θStar),
      0 < deriv (deriv g) xStar2 ∧ 0 < deriv g xStar2 := by
  obtain ⟨yStar, hyStar, hneg2, hpos1⟩ := exists_upperCutPoint_ge_of_strictMono (-θStar) (-L)
    (fun x y hxy ↦ neg_lt_neg (hstrict (neg_lt_neg hxy)))
    (differentiable_neg_comp_neg hdiff) (differentiable_deriv_neg_comp_neg hdiff2)
    (bddAbove_range_neg_comp_neg hbdd)
  refine ⟨-yStar, ?_, ?_, ?_⟩
  · rw [ballMaxInner_neg] at hyStar
    exact lt_min (by linarith [le_max_left (-L) (-ballMinInner d θStar)])
      (by linarith [le_max_right (-L) (-ballMinInner d θStar)])
  · rw [deriv_deriv_neg_comp_neg] at hneg2
    linarith
  · rwa [deriv_neg_comp_neg] at hpos1

/-! ### Two-stage link conversion properties -/

private theorem tendsto_atTop_of_monotone_not_bddAbove {μ : ℝ → ℝ}
    (hmono : Monotone μ) (hnot : ¬ BddAbove (Set.range μ)) : Tendsto μ atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  rw [not_bddAbove_iff] at hnot
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hnot M
  exact ⟨x₀, fun x hx ↦ hx₀.le.trans (hmono hx)⟩

private theorem tendsto_atBot_of_monotone_not_bddBelow {g : ℝ → ℝ}
    (hmono : Monotone g) (hnot : ¬ BddBelow (Set.range g)) : Tendsto g atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro M
  rw [not_bddBelow_iff] at hnot
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hnot M
  exact ⟨x₀, fun x hx ↦ (hmono hx).trans hx₀.le⟩

private theorem upperConvert_eq_of_bddAbove {d : ℕ} (μ : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) (hbdd : BddAbove (Set.range μ)) :
    upperConvert d μ θStar = upperTailExtend μ (upperCutPoint d μ θStar) := by
  classical
  rw [upperConvert_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hbdd).elim

private theorem upperConvert_eq_of_not_bddAbove {d : ℕ} (μ : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) (hbdd : ¬ BddAbove (Set.range μ)) :
    upperConvert d μ θStar = μ := by
  classical
  rw [upperConvert_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hbdd h).elim

private theorem lowerConvert_eq_of_bddBelow {d : ℕ} (g : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) (hbdd : BddBelow (Set.range g)) :
    lowerConvert d g θStar = lowerTailExtend g (lowerCutPoint d g θStar) := by
  classical
  rw [lowerConvert_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hbdd).elim

private theorem lowerConvert_eq_of_not_bddBelow {d : ℕ} (g : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) (hbdd : ¬ BddBelow (Set.range g)) :
    lowerConvert d g θStar = g := by
  classical
  rw [lowerConvert_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hbdd h).elim

private theorem upperCutPoint_spec {d : ℕ} {μ : ℝ → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hmono : Monotone μ)
    (hdiff : Differentiable ℝ μ) (hdiff2 : Differentiable ℝ (deriv μ))
    (hκ : 0 < linkBallInfDeriv d μ θStar) (hbdd : BddAbove (Set.range μ)) :
    ballMaxInner d θStar < upperCutPoint d μ θStar ∧
      deriv (deriv μ) (upperCutPoint d μ θStar) < 0 ∧
      0 < deriv μ (upperCutPoint d μ θStar) := by
  obtain ⟨w, hw1, hw2, _⟩ := exists_upperCutPoint hmono hdiff hdiff2 hκ hbdd
  have hspec : ballMaxInner d θStar < upperCutPoint d μ θStar ∧
      deriv (deriv μ) (upperCutPoint d μ θStar) < 0 := by
    rw [upperCutPoint_def]
    exact Classical.epsilon_spec (p := fun x ↦ ballMaxInner d θStar < x ∧ deriv (deriv μ) x < 0)
      ⟨w, hw1, hw2⟩
  exact ⟨hspec.1, hspec.2, deriv_pos_of_deriv2_neg hmono hspec.2⟩

private theorem upperCutPoint_spec_of_strictMono {d : ℕ} {μ : ℝ → ℝ}
    (θStar : EuclideanSpace ℝ (Fin d)) (hstrict : StrictMono μ)
    (hdiff : Differentiable ℝ μ) (hdiff2 : Differentiable ℝ (deriv μ))
    (hbdd : BddAbove (Set.range μ)) :
    ballMaxInner d θStar < upperCutPoint d μ θStar ∧
      deriv (deriv μ) (upperCutPoint d μ θStar) < 0 ∧
      0 < deriv μ (upperCutPoint d μ θStar) := by
  obtain ⟨w, hw1, hw2, _⟩ :=
    exists_upperCutPoint_ge_of_strictMono θStar 0 hstrict hdiff hdiff2 hbdd
  have hspec : ballMaxInner d θStar < upperCutPoint d μ θStar ∧
      deriv (deriv μ) (upperCutPoint d μ θStar) < 0 := by
    rw [upperCutPoint_def]
    exact Classical.epsilon_spec (p := fun x ↦ ballMaxInner d θStar < x ∧ deriv (deriv μ) x < 0)
      ⟨w, (le_max_right 0 _).trans_lt hw1, hw2⟩
  exact ⟨hspec.1, hspec.2, deriv_pos_of_deriv2_neg hstrict.monotone hspec.2⟩

private theorem lowerCutPoint_spec {d : ℕ} {g : ℝ → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hmono : Monotone g)
    (hdiff : Differentiable ℝ g) (hdiff2 : Differentiable ℝ (deriv g))
    (hκ : 0 < linkBallInfDeriv d g θStar) (hbdd : BddBelow (Set.range g)) :
    lowerCutPoint d g θStar < ballMinInner d θStar ∧
      0 < deriv (deriv g) (lowerCutPoint d g θStar) ∧
      0 < deriv g (lowerCutPoint d g θStar) := by
  obtain ⟨w, hw1, hw2, _⟩ := exists_lowerCutPoint hmono hdiff hdiff2 hκ hbdd
  have hspec : lowerCutPoint d g θStar < ballMinInner d θStar ∧
      0 < deriv (deriv g) (lowerCutPoint d g θStar) := by
    rw [lowerCutPoint_def]
    exact Classical.epsilon_spec (p := fun x ↦ x < ballMinInner d θStar ∧ 0 < deriv (deriv g) x)
      ⟨w, hw1, hw2⟩
  exact ⟨hspec.1, hspec.2, deriv_pos_of_deriv2_pos hmono hspec.2⟩

private theorem upperTailExtend_deriv_le {μ : ℝ → ℝ} {xStar Lμ Mμ : ℝ}
    (hmono : Monotone μ) (hdiff : Differentiable ℝ μ) (hdiff2 : Differentiable ℝ (deriv μ))
    (ha : 0 < deriv μ xStar) (hb : deriv (deriv μ) xStar < 0)
    (hL : ∀ z, deriv μ z ≤ Lμ) (hM : ∀ z, deriv (deriv μ) z ≤ Mμ) :
    (∀ z, deriv (upperTailExtend μ xStar) z ≤ Lμ) ∧
      (∀ z, deriv (deriv (upperTailExtend μ xStar)) z ≤ Mμ) := by
  have hM0 : 0 ≤ Mμ := nonneg_second_deriv_bound_of_monotone hmono hdiff2 hM
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases le_or_gt z xStar with hz | hz
    · rw [deriv_upperTailExtend_of_le hdiff ha hb hz]; exact hL z
    · exact (deriv_upperTailExtend_lt_of_gt hdiff ha hb hz).le.trans (hL xStar)
  · rcases le_or_gt z xStar with hz | hz
    · rw [deriv_deriv_upperTailExtend_of_le hdiff hdiff2 ha hb hz]; exact hM z
    · exact (deriv_deriv_upperTailExtend_neg_of_gt hdiff hdiff2 ha hb hz).le.trans hM0

private theorem lowerTailExtend_deriv_le {g : ℝ → ℝ} {xStar2 Lμ Mμ : ℝ}
    (hdiff : Differentiable ℝ g) (hdiff2 : Differentiable ℝ (deriv g))
    (ha : 0 < deriv g xStar2) (hb : 0 < deriv (deriv g) xStar2)
    (hL : ∀ z, deriv g z ≤ Lμ) (hM : ∀ z, deriv (deriv g) z ≤ Mμ) :
    (∀ z, deriv (lowerTailExtend g xStar2) z ≤ Lμ) ∧
      (∀ z, deriv (deriv (lowerTailExtend g xStar2)) z ≤ Mμ) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases le_or_gt xStar2 z with hz | hz
    · rw [deriv_lowerTailExtend_of_le hdiff ha hb hz]; exact hL z
    · exact (deriv_lowerTailExtend_lt_of_lt hdiff ha hb hz).le.trans (hL xStar2)
  · rcases le_or_gt xStar2 z with hz | hz
    · rw [deriv_deriv_lowerTailExtend_of_le hdiff hdiff2 ha hb hz]; exact hM z
    · exact (deriv_deriv_lowerTailExtend_lt_of_lt hdiff hdiff2 ha hb hz).le.trans (hM xStar2)

private theorem upperConvert_core {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar) :
    Tendsto (upperConvert d μ θStar) atTop atTop ∧
      Monotone (upperConvert d μ θStar) ∧
      (Differentiable ℝ (upperConvert d μ θStar) ∧
        Differentiable ℝ (deriv (upperConvert d μ θStar))) ∧
      linkBallInfDeriv d (upperConvert d μ θStar) θStar = linkBallInfDeriv d μ θStar ∧
      ∀ z ∈ Set.Icc (- ∑ i : Fin d, max 0 (- θStar i)) (∑ i : Fin d, max 0 (θStar i)),
        upperConvert d μ θStar z = μ z := by
  by_cases hbdd : BddAbove (Set.range μ)
  · rw [upperConvert_eq_of_bddAbove μ θStar hbdd]
    set xStar := upperCutPoint d μ θStar
    obtain ⟨hxStar_max, hxStar_d2, hxStar_d1⟩ :=
      upperCutPoint_spec hmono hdiff hdiff2 hκ hbdd
    refine ⟨tendsto_upperTailExtend_atTop hxStar_d1 hxStar_d2,
      monotone_upperTailExtend hmono hdiff hxStar_d1 hxStar_d2,
      ⟨differentiable_upperTailExtend hdiff hxStar_d1 hxStar_d2,
        differentiable_deriv_upperTailExtend hdiff hdiff2 hxStar_d1 hxStar_d2⟩, ?_, ?_⟩
    · refine linkBallInfDeriv_congr fun x hx θ hθ ↦ ?_
      exact deriv_upperTailExtend_of_le hdiff hxStar_d1 hxStar_d2
        ((inner_le_ballMaxInner hx hθ).trans_lt hxStar_max).le
    · intro z hz
      exact upperTailExtend_of_le μ
        (hz.2.trans ((sum_relu_le_ballMaxInner d θStar).trans hxStar_max.le))
  · rw [upperConvert_eq_of_not_bddAbove μ θStar hbdd]
    exact ⟨tendsto_atTop_of_monotone_not_bddAbove hmono hbdd,
      hmono, ⟨hdiff, hdiff2⟩, rfl, fun _ _ ↦ rfl⟩

/-- First-stage logarithmic link conversion preserves monotonicity, twice differentiability,
local slope infimum `κ`, derivative upper bounds `Lμ` and `Mμ`, and exact values on the ReLU
inner-product interval `[-∑ i, max 0 (-θStar i), ∑ i, max 0 (θStar i)]`, while diverging to
`+∞` at `+∞`. -/
theorem lemma1_upperConvert {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) (Lμ Mμ : ℝ)
    {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    (hL : ∀ z, deriv μ z ≤ Lμ) (hM : ∀ z, deriv (deriv μ) z ≤ Mμ) :
    Tendsto (upperConvert d μ θStar) atTop atTop ∧
      Monotone (upperConvert d μ θStar) ∧
      (Differentiable ℝ (upperConvert d μ θStar) ∧
        Differentiable ℝ (deriv (upperConvert d μ θStar))) ∧
      linkBallInfDeriv d (upperConvert d μ θStar) θStar = linkBallInfDeriv d μ θStar ∧
      ((∀ z, deriv (upperConvert d μ θStar) z ≤ Lμ) ∧
        (∀ z, deriv (deriv (upperConvert d μ θStar)) z ≤ Mμ)) ∧
      ∀ z ∈ Set.Icc (- ∑ i : Fin d, max 0 (- θStar i)) (∑ i : Fin d, max 0 (θStar i)),
        upperConvert d μ θStar z = μ z := by
  obtain ⟨htop, hmg, hdg, hκg, heqg⟩ := upperConvert_core θStar hmono hdiff hdiff2 hκ
  refine ⟨htop, hmg, hdg, hκg, ?_, heqg⟩
  by_cases hbdd : BddAbove (Set.range μ)
  · rw [upperConvert_eq_of_bddAbove μ θStar hbdd]
    obtain ⟨_, hxStar_d2, hxStar_d1⟩ := upperCutPoint_spec hmono hdiff hdiff2 hκ hbdd
    exact upperTailExtend_deriv_le hmono hdiff hdiff2 hxStar_d1 hxStar_d2 hL hM
  · rw [upperConvert_eq_of_not_bddAbove μ θStar hbdd]
    exact ⟨hL, hM⟩

/-- First-stage conversion preserves strict monotonicity. -/
theorem strictMono_upperConvert {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {μ : ℝ → ℝ} (hstrict : StrictMono μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) : StrictMono (upperConvert d μ θStar) := by
  by_cases hbdd : BddAbove (Set.range μ)
  · rw [upperConvert_eq_of_bddAbove μ θStar hbdd]
    obtain ⟨_, hxStar_d2, hxStar_d1⟩ :=
      upperCutPoint_spec_of_strictMono θStar hstrict hdiff hdiff2 hbdd
    exact strictMono_upperTailExtend hstrict hdiff hxStar_d1 hxStar_d2
  · rw [upperConvert_eq_of_not_bddAbove μ θStar hbdd]
    exact hstrict

/-- First-stage conversion preserves two-sided derivative bounds `|deriv μ z| ≤ Lμ` and
`|deriv (deriv μ) z| ≤ Mμ`. -/
theorem twoSidedDerivBounds_upperConvert {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (Lμ Mμ : ℝ) {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    (habs : ∀ z, |deriv μ z| ≤ Lμ ∧ |deriv (deriv μ) z| ≤ Mμ) :
    ∀ z, |deriv (upperConvert d μ θStar) z| ≤ Lμ ∧
      |deriv (deriv (upperConvert d μ θStar)) z| ≤ Mμ := by
  by_cases hbdd : BddAbove (Set.range μ)
  · rw [upperConvert_eq_of_bddAbove μ θStar hbdd]
    set xStar := upperCutPoint d μ θStar
    obtain ⟨_, hxStar_d2, hxStar_d1⟩ := upperCutPoint_spec hmono hdiff hdiff2 hκ hbdd
    intro z
    rcases le_or_gt z xStar with hz | hz
    · rw [deriv_upperTailExtend_of_le hdiff hxStar_d1 hxStar_d2 hz,
        deriv_deriv_upperTailExtend_of_le hdiff hdiff2 hxStar_d1 hxStar_d2 hz]
      exact habs z
    · exact ⟨(abs_deriv_upperTailExtend_le_of_gt hdiff hxStar_d1 hxStar_d2 hz).trans
          (habs xStar).1,
        (abs_deriv_deriv_upperTailExtend_le_of_gt hdiff hdiff2 hxStar_d1 hxStar_d2 hz).trans
          (habs xStar).2⟩
  · rw [upperConvert_eq_of_not_bddAbove μ θStar hbdd]
    exact habs

/-- First-stage conversion preserves `μ ⟪x, θStar⟫_ℝ` for all `x ∈ unitCube d`. -/
theorem upperConvert_inner_eq_of_mem_unitCube {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    upperConvert d μ θStar (inner ℝ x θStar) = μ (inner ℝ x θStar) :=
  (upperConvert_core θStar hmono hdiff hdiff2 hκ).2.2.2.2 _ (inner_mem_Icc_relu hx)

/-- First-stage conversion preserves positivity of `linkBallInfDeriv`. -/
theorem linkBallInfDeriv_upperConvert_pos {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar) :
    0 < linkBallInfDeriv d (upperConvert d μ θStar) θStar :=
  (upperConvert_core θStar hmono hdiff hdiff2 hκ).2.2.2.1 ▸ hκ

/-- Complete two-stage logarithmic link conversion `correctedLink d μ θStar` produces a twice
differentiable, monotone link diverging to `+∞` at `+∞` and `-∞` at `-∞`, preserving the
local slope infimum `κ`, derivative upper bounds `Lμ` and `Mμ`, and exact values on
`[-∑ i, max 0 (-θStar i), ∑ i, max 0 (θStar i)]`. -/
theorem lemma2_correctedLink {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) (Lμ Mμ : ℝ)
    {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    (hL : ∀ z, deriv μ z ≤ Lμ) (hM : ∀ z, deriv (deriv μ) z ≤ Mμ) :
    (Tendsto (correctedLink d μ θStar) atTop atTop ∧
      Tendsto (correctedLink d μ θStar) atBot atBot) ∧
      Monotone (correctedLink d μ θStar) ∧
      (Differentiable ℝ (correctedLink d μ θStar) ∧
        Differentiable ℝ (deriv (correctedLink d μ θStar))) ∧
      linkBallInfDeriv d (correctedLink d μ θStar) θStar = linkBallInfDeriv d μ θStar ∧
      ((∀ z, deriv (correctedLink d μ θStar) z ≤ Lμ) ∧
        (∀ z, deriv (deriv (correctedLink d μ θStar)) z ≤ Mμ)) ∧
      ∀ z ∈ Set.Icc (- ∑ i : Fin d, max 0 (- θStar i)) (∑ i : Fin d, max 0 (θStar i)),
        correctedLink d μ θStar z = μ z := by
  obtain ⟨hg_top, hg_mono, ⟨hg_diff, hg_diff2⟩, hg_κ_eq, ⟨hg_L, hg_M⟩, hg_eq⟩ :=
    lemma1_upperConvert θStar Lμ Mμ hmono hdiff hdiff2 hκ hL hM
  have hg_κ : 0 < linkBallInfDeriv d (upperConvert d μ θStar) θStar := hg_κ_eq ▸ hκ
  rw [correctedLink_def]
  by_cases hbdd : BddBelow (Set.range (upperConvert d μ θStar))
  · rw [lowerConvert_eq_of_bddBelow _ θStar hbdd]
    set g := upperConvert d μ θStar
    set xStar2 := lowerCutPoint d g θStar
    obtain ⟨hxStar2_min, hxStar2_d2, hxStar2_d1⟩ :=
      lowerCutPoint_spec hg_mono hg_diff hg_diff2 hg_κ hbdd
    refine ⟨⟨?_, tendsto_lowerTailExtend_atBot hxStar2_d1 hxStar2_d2⟩,
      monotone_lowerTailExtend hg_mono hg_diff hxStar2_d1 hxStar2_d2,
      ⟨differentiable_lowerTailExtend hg_diff hxStar2_d1 hxStar2_d2,
        differentiable_deriv_lowerTailExtend hg_diff hg_diff2 hxStar2_d1 hxStar2_d2⟩,
      ?_, lowerTailExtend_deriv_le hg_diff hg_diff2 hxStar2_d1 hxStar2_d2 hg_L hg_M, ?_⟩
    · refine hg_top.congr' ?_
      filter_upwards [eventually_ge_atTop xStar2] with x hx
      exact (lowerTailExtend_of_le g hx).symm
    · rw [← hg_κ_eq]
      refine linkBallInfDeriv_congr fun x hx θ hθ ↦ ?_
      exact deriv_lowerTailExtend_of_le hg_diff hxStar2_d1 hxStar2_d2
        (hxStar2_min.trans_le (ballMinInner_le_inner hx hθ)).le
    · intro z hz
      rw [lowerTailExtend_of_le g
        ((hxStar2_min.le.trans (ballMinInner_le_neg_sum_relu d θStar)).trans hz.1), hg_eq z hz]
  · rw [lowerConvert_eq_of_not_bddBelow _ θStar hbdd]
    exact ⟨⟨hg_top, tendsto_atBot_of_monotone_not_bddBelow hg_mono hbdd⟩,
      hg_mono, ⟨hg_diff, hg_diff2⟩, hg_κ_eq, ⟨hg_L, hg_M⟩, hg_eq⟩

/-- Two-stage link conversion preserves strict monotonicity. -/
theorem strictMono_correctedLink {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {μ : ℝ → ℝ} (hstrict : StrictMono μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) : StrictMono (correctedLink d μ θStar) := by
  have hg_strict : StrictMono (upperConvert d μ θStar) :=
    strictMono_upperConvert θStar hstrict hdiff hdiff2
  have hg_diff :
      Differentiable ℝ (upperConvert d μ θStar) ∧
        Differentiable ℝ (deriv (upperConvert d μ θStar)) := by
    by_cases hbdd : BddAbove (Set.range μ)
    · rw [upperConvert_eq_of_bddAbove μ θStar hbdd]
      obtain ⟨_, hxStar_d2, hxStar_d1⟩ :=
        upperCutPoint_spec_of_strictMono θStar hstrict hdiff hdiff2 hbdd
      exact ⟨differentiable_upperTailExtend hdiff hxStar_d1 hxStar_d2,
        differentiable_deriv_upperTailExtend hdiff hdiff2 hxStar_d1 hxStar_d2⟩
    · rw [upperConvert_eq_of_not_bddAbove μ θStar hbdd]
      exact ⟨hdiff, hdiff2⟩
  rw [correctedLink_def]
  by_cases hbdd : BddBelow (Set.range (upperConvert d μ θStar))
  · rw [lowerConvert_eq_of_bddBelow _ θStar hbdd]
    set g := upperConvert d μ θStar
    obtain ⟨w, hw1, hw2, _⟩ :=
      exists_lowerCutPoint_le_of_strictMono θStar 0 hg_strict hg_diff.1 hg_diff.2 hbdd
    have hspec : lowerCutPoint d g θStar < ballMinInner d θStar ∧
        0 < deriv (deriv g) (lowerCutPoint d g θStar) := by
      rw [lowerCutPoint_def]
      exact Classical.epsilon_spec
        (p := fun x ↦ x < ballMinInner d θStar ∧ 0 < deriv (deriv g) x)
        ⟨w, hw1.trans_le (min_le_right 0 _), hw2⟩
    exact strictMono_lowerTailExtend hg_strict hg_diff.1
      (deriv_pos_of_deriv2_pos hg_strict.monotone hspec.2) hspec.2
  · rw [lowerConvert_eq_of_not_bddBelow _ θStar hbdd]
    exact hg_strict

/-- Two-stage link conversion preserves two-sided derivative bounds `|deriv μ z| ≤ Lμ` and
`|deriv (deriv μ) z| ≤ Mμ`. -/
theorem twoSidedDerivBounds_correctedLink {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (Lμ Mμ : ℝ) {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    (habs : ∀ z, |deriv μ z| ≤ Lμ ∧ |deriv (deriv μ) z| ≤ Mμ) :
    ∀ z, |deriv (correctedLink d μ θStar) z| ≤ Lμ ∧
      |deriv (deriv (correctedLink d μ θStar)) z| ≤ Mμ := by
  obtain ⟨_, hg_mono, ⟨hg_diff, hg_diff2⟩, hg_κ_eq, _⟩ :=
    upperConvert_core θStar hmono hdiff hdiff2 hκ
  have hg_abs := twoSidedDerivBounds_upperConvert θStar Lμ Mμ hmono hdiff hdiff2 hκ habs
  have hg_κ : 0 < linkBallInfDeriv d (upperConvert d μ θStar) θStar := hg_κ_eq ▸ hκ
  rw [correctedLink_def]
  by_cases hbdd : BddBelow (Set.range (upperConvert d μ θStar))
  · rw [lowerConvert_eq_of_bddBelow _ θStar hbdd]
    set g := upperConvert d μ θStar
    set xStar2 := lowerCutPoint d g θStar
    obtain ⟨_, hxStar2_d2, hxStar2_d1⟩ :=
      lowerCutPoint_spec hg_mono hg_diff hg_diff2 hg_κ hbdd
    intro z
    rcases le_or_gt xStar2 z with hz | hz
    · rw [deriv_lowerTailExtend_of_le hg_diff hxStar2_d1 hxStar2_d2 hz,
        deriv_deriv_lowerTailExtend_of_le hg_diff hg_diff2 hxStar2_d1 hxStar2_d2 hz]
      exact hg_abs z
    · exact ⟨(abs_deriv_lowerTailExtend_le_of_lt hg_diff hxStar2_d1 hxStar2_d2 hz).trans
          (hg_abs xStar2).1,
        (abs_deriv_deriv_lowerTailExtend_le_of_lt hg_diff hg_diff2 hxStar2_d1 hxStar2_d2 hz).trans
          (hg_abs xStar2).2⟩
  · rw [lowerConvert_eq_of_not_bddBelow _ θStar hbdd]
    exact hg_abs

/-- Two-stage link conversion preserves `μ ⟪x, θStar⟫_ℝ` for all `x ∈ unitCube d`. -/
theorem correctedLink_inner_eq_of_mem_unitCube {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    correctedLink d μ θStar (inner ℝ x θStar) = μ (inner ℝ x θStar) := by
  obtain ⟨_, hg_mono, ⟨hg_diff, hg_diff2⟩, hg_κ_eq, hg_eq⟩ :=
    upperConvert_core θStar hmono hdiff hdiff2 hκ
  have hg_κ : 0 < linkBallInfDeriv d (upperConvert d μ θStar) θStar := hg_κ_eq ▸ hκ
  rw [correctedLink_def]
  by_cases hbdd : BddBelow (Set.range (upperConvert d μ θStar))
  · rw [lowerConvert_eq_of_bddBelow _ θStar hbdd]
    set g := upperConvert d μ θStar
    obtain ⟨hxStar2_min, _, _⟩ := lowerCutPoint_spec hg_mono hg_diff hg_diff2 hg_κ hbdd
    rw [lowerTailExtend_of_le g
      (hxStar2_min.le.trans (ballMinInner_le_inner hx (Metric.mem_closedBall_self zero_le_one)))]
    exact hg_eq _ (inner_mem_Icc_relu hx)
  · rw [lowerConvert_eq_of_not_bddBelow _ θStar hbdd]
    exact hg_eq _ (inner_mem_Icc_relu hx)

/-- Two-stage link conversion preserves positivity of `linkBallInfDeriv`. -/
theorem linkBallInfDeriv_correctedLink_pos {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar) :
    0 < linkBallInfDeriv d (correctedLink d μ θStar) θStar := by
  obtain ⟨_, hg_mono, ⟨hg_diff, hg_diff2⟩, hg_κ_eq, _⟩ :=
    upperConvert_core θStar hmono hdiff hdiff2 hκ
  have hg_κ : 0 < linkBallInfDeriv d (upperConvert d μ θStar) θStar := hg_κ_eq ▸ hκ
  rw [correctedLink_def]
  by_cases hbdd : BddBelow (Set.range (upperConvert d μ θStar))
  · rw [lowerConvert_eq_of_bddBelow _ θStar hbdd]
    set g := upperConvert d μ θStar
    obtain ⟨hxStar2_min, hxStar2_d2, hxStar2_d1⟩ :=
      lowerCutPoint_spec hg_mono hg_diff hg_diff2 hg_κ hbdd
    have hcongr :
        linkBallInfDeriv d (lowerTailExtend g (lowerCutPoint d g θStar)) θStar =
          linkBallInfDeriv d g θStar :=
      linkBallInfDeriv_congr fun x hx θ hθ ↦
        deriv_lowerTailExtend_of_le hg_diff hxStar2_d1 hxStar2_d2
          (hxStar2_min.trans_le (ballMinInner_le_inner hx hθ)).le
    rwa [hcongr]
  · rwa [lowerConvert_eq_of_not_bddBelow _ θStar hbdd]

end Papers.arxiv_2403_18127
