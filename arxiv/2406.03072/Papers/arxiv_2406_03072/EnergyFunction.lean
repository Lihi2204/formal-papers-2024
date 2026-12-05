module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2406_03072.PotentialPhi

/-!
# Gradient-Flow Energy Functions, Saddle Asymptotes, and Isotropic Gaussian Initialization

This module formalizes under standard Lean axioms the 2D and 3D gradient-flow energy invariants,
the `w = 0` energy barrier limits, the complete monotonicity and range analysis of the `x`-axis
energy function, the saddle-point asymptote curve `g(w)`, and the concentration of small-variance
isotropic Gaussian initializations `N(0, σ ^ 2 I_n)` on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `yAxis2D`, `xAxis2D`, `eaPlane3D`: coordinate barrier sets `{w = 0}` and `{e = 0}` in 2D and 3D
  canonical parameter spaces.
- `flowEnergy2D`, `flowEnergy3D`, `energySaddle`, `flowEnergy2D_saddle`,
  `hasDerivAt_sq_add_sign_mul_log_abs`, `continuousOn_flowEnergy2D`, `continuousOn_flowEnergy3D`,
  `tendsto_flowEnergy2D_nhdsLT_zero`, `tendsto_flowEnergy2D_nhdsGT_zero`: 2D and 3D conserved
  gradient-flow energies, saddle energy `-(1 + log 2) / 2`, derivative off `{w = 0}`, continuity on
  the barrier complements, and `±∞` barrier limits as `w → 0±`.
- `xAxisEnergy`, `strictMonoOn_xAxisEnergy_Iic`, `tendsto_xAxisEnergy_atBot`,
  `xAxisEnergy_le_energySaddle`, `xAxisEnergy_eq_energySaddle_iff`, `image_xAxisEnergy_Iic`,
  `existsUnique_xAxisEnergy_Iio`, `strictAntiOn_xAxisEnergy_Ico`,
  `tendsto_xAxisEnergy_nhdsLT_zero`, `image_xAxisEnergy_Ico`, `existsUnique_xAxisEnergy_Ioo`,
  `hasDerivAt_xAxisEnergy_saddle`, `deriv_xAxisEnergy_saddle`, `strictAntiOn_xAxisEnergy_Ioi`,
  `tendsto_xAxisEnergy_nhdsGT_zero`, `tendsto_xAxisEnergy_atTop`, `image_xAxisEnergy_Ioi`,
  `existsUnique_xAxisEnergy_Ioi`: complete four-part analysis and contour root uniqueness for the
  `x`-axis energy profile.
- `saddleAsymptote`, `saddleAsymptote_radicand_nonneg`, `saddleAsymptote_radicand_pos_iff`,
  `saddleAsymptote_saddle`, `flowEnergy2D_lt_energySaddle_iff`,
  `flowEnergy2D_eq_energySaddle_iff`, `energySaddle_lt_flowEnergy2D_iff`,
  `quarter_lt_saddleAsymptote`: saddle-contour asymptote `g(w)` and sublevel/superlevel
  characterizations for `w < 0`.
- `isotropicGaussian`, `isotropicGaussian_eq_map_pi_gaussianReal`,
  `instIsProbabilityMeasureIsotropicGaussian`, `isotropicGaussian_hyperplane_eq_zero`,
  `tendsto_isotropicGaussian_of_mem_nhds_zero`,
  `tendsto_isotropicGaussian_of_sdiff_hyperplane_subset`: isotropic Gaussian law `N(0, σ ^ 2 I_n)`
  on `EuclideanSpace ℝ (Fin n)` via `ProbabilityTheory.multivariateGaussian`, product-measure
  pushforward representation, vanishing measure on coordinate hyperplanes for `σ ≠ 0`, and
  small-variance concentration on neighborhoods (and hyperplane-punctured neighborhoods) of `0`.

## Source correspondence

- `arXiv:2406.03072v1`, `learning_dynamics.tex` (`\label{eq:energy}`, line 17): 2D and 3D
  gradient-flow energy functions, `w = 0` barrier
  limits, saddle energy `E_sad`, and saddle asymptote `g(w)`.
- `arXiv:2406.03072v1`, `gf_analysis.tex` (`\label{eq:energy1}`, line 162) and
  `proofs_gf_analysis.tex`
  (`\label{app:proofs_gf_analysis}`, lines 17 and 108-117): derivative of `w^2 + sign(w) log |w|`,
  four-part analysis of `f(w) = E(0, w)`, and small-variance Gaussian initialization concentration.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Coordinate axes, barrier planes, and 2D/3D energy functions -/

section EnergyDefinitions

/-- The `y`-axis `{θ | θ 1 = 0}` (`w = 0`) in 2D canonical parameter space `(e, w)`. -/
def yAxis2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 1 = 0}

/-- Unfolding identity for `yAxis2D`. -/
theorem yAxis2D_def : yAxis2D = {θ : EuclideanSpace ℝ (Fin 2) | θ 1 = 0} :=
  rfl

/-- Membership characterization for `yAxis2D`. -/
@[simp]
theorem mem_yAxis2D_iff (θ : EuclideanSpace ℝ (Fin 2)) : θ ∈ yAxis2D ↔ θ 1 = 0 :=
  Iff.rfl

/-- Membership characterization for `yAxis2Dᶜ`. -/
theorem mem_compl_yAxis2D_iff (θ : EuclideanSpace ℝ (Fin 2)) : θ ∈ yAxis2Dᶜ ↔ θ 1 ≠ 0 :=
  Iff.rfl

/-- `yAxis2D` is a closed subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_yAxis2D : IsClosed yAxis2D :=
  isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const

/-- The complement `yAxis2Dᶜ` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_compl_yAxis2D : IsOpen yAxis2Dᶜ :=
  isClosed_yAxis2D.isOpen_compl

/-- The `x`-axis `{θ | θ 0 = 0}` (`e = 0`) in 2D canonical parameter space `(e, w)`. -/
def xAxis2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 = 0}

/-- Unfolding identity for `xAxis2D`. -/
theorem xAxis2D_def : xAxis2D = {θ : EuclideanSpace ℝ (Fin 2) | θ 0 = 0} :=
  rfl

/-- Membership characterization for `xAxis2D`. -/
@[simp]
theorem mem_xAxis2D_iff (θ : EuclideanSpace ℝ (Fin 2)) : θ ∈ xAxis2D ↔ θ 0 = 0 :=
  Iff.rfl

/-- `xAxis2D` is a closed subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_xAxis2D : IsClosed xAxis2D :=
  isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const

/-- The `(e, a)`-plane `{θ | θ 1 = 0}` (`w = 0`) in 3D canonical parameter space `(e, w, a)`. -/
def eaPlane3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 1 = 0}

/-- Unfolding identity for `eaPlane3D`. -/
theorem eaPlane3D_def : eaPlane3D = {θ : EuclideanSpace ℝ (Fin 3) | θ 1 = 0} :=
  rfl

/-- Membership characterization for `eaPlane3D`. -/
@[simp]
theorem mem_eaPlane3D_iff (θ : EuclideanSpace ℝ (Fin 3)) : θ ∈ eaPlane3D ↔ θ 1 = 0 :=
  Iff.rfl

/-- Membership characterization for `eaPlane3Dᶜ`. -/
theorem mem_compl_eaPlane3D_iff (θ : EuclideanSpace ℝ (Fin 3)) : θ ∈ eaPlane3Dᶜ ↔ θ 1 ≠ 0 :=
  Iff.rfl

/-- `eaPlane3D` is a closed subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_eaPlane3D : IsClosed eaPlane3D :=
  isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const

/-- The complement `eaPlane3Dᶜ` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_compl_eaPlane3D : IsOpen eaPlane3Dᶜ :=
  isClosed_eaPlane3D.isOpen_compl

/-- 2D gradient-flow energy `E(e, w) = e^2 - (w^2 + sign(w) * log |w|)`. -/
noncomputable def flowEnergy2D (e w : ℝ) : ℝ :=
  e ^ 2 - (w ^ 2 + Real.sign w * Real.log |w|)

/-- Unfolding identity for `flowEnergy2D`. -/
theorem flowEnergy2D_def (e w : ℝ) :
    flowEnergy2D e w = e ^ 2 - (w ^ 2 + Real.sign w * Real.log |w|) :=
  rfl

/-- For `w < 0`, `flowEnergy2D e w = e ^ 2 - w ^ 2 + Real.log (-w)`. -/
theorem flowEnergy2D_of_neg {w : ℝ} (hw : w < 0) (e : ℝ) :
    flowEnergy2D e w = e ^ 2 - w ^ 2 + Real.log (-w) := by
  rw [flowEnergy2D_def, Real.sign_of_neg hw, abs_of_neg hw]
  ring

/-- For `0 < w`, `flowEnergy2D e w = e ^ 2 - w ^ 2 - Real.log w`. -/
theorem flowEnergy2D_of_pos {w : ℝ} (hw : 0 < w) (e : ℝ) :
    flowEnergy2D e w = e ^ 2 - w ^ 2 - Real.log w := by
  rw [flowEnergy2D_def, Real.sign_of_pos hw, abs_of_pos hw]
  ring

/-- Symmetry of `flowEnergy2D` under `e ↦ -e`. -/
theorem flowEnergy2D_neg_e (e w : ℝ) : flowEnergy2D (-e) w = flowEnergy2D e w := by
  rw [flowEnergy2D_def, flowEnergy2D_def, neg_sq]

/-- 3D gradient-flow energy with linear-attention scalar `a`:
`E(e, w, a) = e^2 - (w^2 + sign(w) * log |w|) - 2 * a^2`. -/
noncomputable def flowEnergy3D (e w a : ℝ) : ℝ :=
  e ^ 2 - (w ^ 2 + Real.sign w * Real.log |w|) - 2 * a ^ 2

/-- Unfolding identity for `flowEnergy3D`. -/
theorem flowEnergy3D_def (e w a : ℝ) :
    flowEnergy3D e w a = e ^ 2 - (w ^ 2 + Real.sign w * Real.log |w|) - 2 * a ^ 2 :=
  rfl

/-- Decomposition `flowEnergy3D e w a = flowEnergy2D e w - 2 * a ^ 2`. -/
theorem flowEnergy3D_eq_flowEnergy2D_sub (e w a : ℝ) :
    flowEnergy3D e w a = flowEnergy2D e w - 2 * a ^ 2 :=
  rfl

/-- At `a = 0`, `flowEnergy3D` reduces to `flowEnergy2D`. -/
@[simp]
theorem flowEnergy3D_zero_a (e w : ℝ) : flowEnergy3D e w 0 = flowEnergy2D e w := by
  rw [flowEnergy3D_eq_flowEnergy2D_sub]
  ring

/-- Saddle energy value `E_sad = -(1 + log 2) / 2`. -/
noncomputable def energySaddle : ℝ :=
  -(1 + Real.log 2) / 2

/-- Unfolding identity for `energySaddle`. -/
theorem energySaddle_def : energySaddle = -(1 + Real.log 2) / 2 :=
  rfl

/-- `energySaddle` is strictly negative. -/
theorem energySaddle_neg : energySaddle < 0 := by
  rw [energySaddle_def]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

private lemma neg_one_div_sqrt_two_lt_zero : (-1 / Real.sqrt 2 : ℝ) < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

/-- Evaluation of `flowEnergy2D` at the saddle point `(0, -1 / √2)` equals `energySaddle`. -/
theorem flowEnergy2D_saddle : flowEnergy2D 0 (-1 / Real.sqrt 2) = energySaddle := by
  have hw := neg_one_div_sqrt_two_lt_zero
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [flowEnergy2D_of_neg hw, energySaddle_def]
  have hsq : (-1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, neg_sq, one_pow, Real.sq_sqrt (by norm_num)]
  have hneg : -(-1 / Real.sqrt 2 : ℝ) = (Real.sqrt 2)⁻¹ := by ring
  rw [hsq, hneg, Real.log_inv, Real.log_sqrt (by norm_num)]
  ring

/-- For every `w ≠ 0`, `t ↦ Real.sign t * Real.log |t|` has derivative `1 / |w|` at `w`. -/
theorem hasDerivAt_sign_mul_log_abs {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (fun t ↦ Real.sign t * Real.log |t|) (1 / |w|) w := by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have hev : (fun t ↦ Real.sign t * Real.log |t|) =ᶠ[𝓝 w] (fun t ↦ -Real.log (-t)) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      rw [Real.sign_of_neg ht, abs_of_neg ht]
      ring
    have hd : HasDerivAt (fun t ↦ -Real.log (-t)) (1 / |w|) w := by
      have hlog := ((hasDerivAt_neg w).log (neg_ne_zero.mpr hw)).neg
      refine hlog.congr_deriv ?_
      rw [abs_of_neg hlt]
      ring
    exact hd.congr_of_eventuallyEq hev
  · have hev : (fun t ↦ Real.sign t * Real.log |t|) =ᶠ[𝓝 w] Real.log := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]
    have hd : HasDerivAt Real.log (1 / |w|) w := by
      refine (Real.hasDerivAt_log hw).congr_deriv ?_
      rw [abs_of_pos hgt, one_div]
    exact hd.congr_of_eventuallyEq hev

/-- For every `w ≠ 0`, `t ↦ t ^ 2 + Real.sign t * Real.log |t|` has derivative
`(1 + 2 * w * |w|) / |w|` at `w`. -/
theorem hasDerivAt_sq_add_sign_mul_log_abs {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (fun t ↦ t ^ 2 + Real.sign t * Real.log |t|) ((1 + 2 * w * |w|) / |w|) w := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w)
  have hsum := hsq.add (hasDerivAt_sign_mul_log_abs hw)
  refine hsum.congr_deriv ?_
  have habs : |w| ≠ 0 := abs_ne_zero.mpr hw
  field_simp [habs]
  ring

/-- `flowEnergy2D` is continuous on the complement `yAxis2Dᶜ = {θ | θ 1 ≠ 0}`. -/
theorem continuousOn_flowEnergy2D :
    ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ flowEnergy2D (θ 0) (θ 1)) yAxis2Dᶜ := by
  intro θ hθ
  have hw : θ 1 ≠ 0 := hθ
  have h0 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 ^ 2) θ :=
    ((PiLp.continuous_apply 2 _ 0).pow 2).continuousAt
  have h1 : ContinuousAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 ^ 2 + Real.sign (v 1) * Real.log |v 1|) θ :=
    ContinuousAt.comp (g := fun t ↦ t ^ 2 + Real.sign t * Real.log |t|)
      (f := fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (hasDerivAt_sq_add_sign_mul_log_abs hw).continuousAt
      (PiLp.continuous_apply 2 _ 1).continuousAt
  exact (h0.sub h1).continuousWithinAt

/-- `flowEnergy3D` is continuous on the complement `eaPlane3Dᶜ = {θ | θ 1 ≠ 0}`. -/
theorem continuousOn_flowEnergy3D :
    ContinuousOn
      (fun θ : EuclideanSpace ℝ (Fin 3) ↦ flowEnergy3D (θ 0) (θ 1) (θ 2)) eaPlane3Dᶜ := by
  intro θ hθ
  have hw : θ 1 ≠ 0 := hθ
  have h0 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 ^ 2) θ :=
    ((PiLp.continuous_apply 2 _ 0).pow 2).continuousAt
  have h1 : ContinuousAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1 ^ 2 + Real.sign (v 1) * Real.log |v 1|) θ :=
    ContinuousAt.comp (g := fun t ↦ t ^ 2 + Real.sign t * Real.log |t|)
      (f := fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
      (hasDerivAt_sq_add_sign_mul_log_abs hw).continuousAt
      (PiLp.continuous_apply 2 _ 1).continuousAt
  have h2 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ 2 * v 2 ^ 2) θ :=
    (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).pow 2)).continuousAt
  exact ((h0.sub h1).sub h2).continuousWithinAt

/-- Left-hand energy barrier limit: for every fixed `e : ℝ`, `flowEnergy2D e w → -∞` as `w → 0⁻`.
-/
theorem tendsto_flowEnergy2D_nhdsLT_zero (e : ℝ) :
    Tendsto (fun w ↦ flowEnergy2D e w) (𝓝[<] 0) atBot := by
  have hev : (fun w ↦ flowEnergy2D e w) =ᶠ[𝓝[<] 0]
      (fun w ↦ (e ^ 2 - w ^ 2) + Real.log (-w)) := by
    filter_upwards [eventually_mem_nhdsWithin] with w (hw : w < 0)
    exact flowEnergy2D_of_neg hw e
  rw [tendsto_congr' hev]
  have hpoly : Tendsto (fun w : ℝ ↦ e ^ 2 - w ^ 2) (𝓝[<] 0) (𝓝 (e ^ 2 - 0 ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun w : ℝ ↦ -w) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp))
      (eventually_mem_nhdsWithin.mono fun w (hw : w < 0) ↦ neg_pos.mpr hw)
  have hlog : Tendsto (fun w : ℝ ↦ Real.log (-w)) (𝓝[<] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hneg
  exact Tendsto.add_atBot hpoly hlog

/-- Right-hand energy barrier limit: for every fixed `e : ℝ`, `flowEnergy2D e w → +∞` as `w → 0⁺`.
-/
theorem tendsto_flowEnergy2D_nhdsGT_zero (e : ℝ) :
    Tendsto (fun w ↦ flowEnergy2D e w) (𝓝[>] 0) atTop := by
  have hev : (fun w ↦ flowEnergy2D e w) =ᶠ[𝓝[>] 0]
      (fun w ↦ (e ^ 2 - w ^ 2) + (-Real.log w)) := by
    filter_upwards [eventually_mem_nhdsWithin] with w (hw : 0 < w)
    rw [flowEnergy2D_of_pos hw e]
    ring
  rw [tendsto_congr' hev]
  have hpoly : Tendsto (fun w : ℝ ↦ e ^ 2 - w ^ 2) (𝓝[>] 0) (𝓝 (e ^ 2 - 0 ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun w : ℝ ↦ -Real.log w) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact Tendsto.add_atTop hpoly hlog

end EnergyDefinitions

/-! ### Complete analysis of the `x`-axis energy profile (`f(w) = E(0, w)`) -/

section XAxisEnergyAnalysis

/-- Energy evaluated along the `x`-axis (`e = 0`):
`f(w) = flowEnergy2D 0 w = -(w^2 + sign(w) * log |w|)`. -/
noncomputable def xAxisEnergy (w : ℝ) : ℝ :=
  flowEnergy2D 0 w

/-- Unfolding identity for `xAxisEnergy`. -/
theorem xAxisEnergy_def (w : ℝ) : xAxisEnergy w = flowEnergy2D 0 w :=
  rfl

/-- Explicit formula `xAxisEnergy w = -(w ^ 2 + Real.sign w * Real.log |w|)`. -/
theorem xAxisEnergy_eq (w : ℝ) :
    xAxisEnergy w = -(w ^ 2 + Real.sign w * Real.log |w|) := by
  rw [xAxisEnergy_def, flowEnergy2D_def]
  ring

/-- Decomposition `flowEnergy2D e w = e ^ 2 + xAxisEnergy w`. -/
theorem flowEnergy2D_eq_sq_add_xAxisEnergy (e w : ℝ) :
    flowEnergy2D e w = e ^ 2 + xAxisEnergy w := by
  rw [flowEnergy2D_def, xAxisEnergy_eq]
  ring

/-- Value of `xAxisEnergy` at `-1 / √2` equals `energySaddle`. -/
theorem xAxisEnergy_saddle : xAxisEnergy (-1 / Real.sqrt 2) = energySaddle :=
  flowEnergy2D_saddle

/-- For every `w ≠ 0`, `xAxisEnergy` has derivative `-(1 + 2 * w * |w|) / |w|` at `w`. -/
theorem hasDerivAt_xAxisEnergy {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt xAxisEnergy (-(1 + 2 * w * |w|) / |w|) w := by
  have hfn : xAxisEnergy = fun t ↦ -(t ^ 2 + Real.sign t * Real.log |t|) :=
    funext xAxisEnergy_eq
  rw [hfn]
  exact ((hasDerivAt_sq_add_sign_mul_log_abs hw).neg).congr_deriv (by ring)

/-- Derivative formula `deriv xAxisEnergy w = -(1 + 2 * w * |w|) / |w|` for `w ≠ 0`. -/
theorem deriv_xAxisEnergy {w : ℝ} (hw : w ≠ 0) :
    deriv xAxisEnergy w = -(1 + 2 * w * |w|) / |w| :=
  (hasDerivAt_xAxisEnergy hw).deriv

/-- Part (iii) of the `x`-axis energy analysis: `xAxisEnergy` has derivative `0` at `-1 / √2`. -/
theorem hasDerivAt_xAxisEnergy_saddle : HasDerivAt xAxisEnergy 0 (-1 / Real.sqrt 2) := by
  have hw := neg_one_div_sqrt_two_lt_zero
  refine (hasDerivAt_xAxisEnergy hw.ne).congr_deriv ?_
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [abs_of_neg hw]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hnum : 1 + 2 * (-1 / Real.sqrt 2) * -(-1 / Real.sqrt 2) = 0 := by
    field_simp [hsqrt_pos.ne']
    nlinarith
  rw [hnum, neg_zero, zero_div]

/-- Part (iii) of the `x`-axis energy analysis (`deriv` form):
`deriv xAxisEnergy (-1 / Real.sqrt 2) = 0`. -/
theorem deriv_xAxisEnergy_saddle : deriv xAxisEnergy (-1 / Real.sqrt 2) = 0 :=
  hasDerivAt_xAxisEnergy_saddle.deriv

/-- Part (i) monotonicity: `xAxisEnergy` is strictly increasing on `(-∞, -1 / √2]`. -/
theorem strictMonoOn_xAxisEnergy_Iic :
    StrictMonoOn xAxisEnergy (Set.Iic (-1 / Real.sqrt 2)) := by
  have hw_sad := neg_one_div_sqrt_two_lt_zero
  have hcont : ContinuousOn xAxisEnergy (Set.Iic (-1 / Real.sqrt 2)) := fun w hw ↦
    (hasDerivAt_xAxisEnergy (lt_of_le_of_lt hw hw_sad).ne).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Iic _) hcont fun w hw ↦ ?_
  rw [interior_Iic] at hw
  have hw' : w < -1 / Real.sqrt 2 := hw
  have hw_neg : w < 0 := lt_trans hw' hw_sad
  rw [deriv_xAxisEnergy hw_neg.ne, abs_of_neg hw_neg]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [neg_div] at hw'
  have hgt : 1 / Real.sqrt 2 < -w := by linarith
  have hsq_gt : 1 / 2 < w ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 < (-w) ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  exact div_pos (by nlinarith) (neg_pos.mpr hw_neg)

/-- Part (i) asymptotic limit: `xAxisEnergy w → -∞` as `w → -∞`. -/
theorem tendsto_xAxisEnergy_atBot : Tendsto xAxisEnergy atBot atBot := by
  have hle : xAxisEnergy ≤ᶠ[atBot] id := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with w hw
    have hlog : Real.log (-w) ≤ -w - 1 := Real.log_le_sub_one_of_pos (neg_pos.mpr hw)
    have hval : xAxisEnergy w = -w ^ 2 + Real.log (-w) := by
      simpa [xAxisEnergy_def] using flowEnergy2D_of_neg hw 0
    have hsq : 0 ≤ (w + 1) ^ 2 := sq_nonneg (w + 1)
    dsimp only [id_eq]
    nlinarith
  exact tendsto_atBot_mono' atBot hle tendsto_id

/-- Part (ii) monotonicity: `xAxisEnergy` is strictly decreasing on `[-1 / √2, 0)`. -/
theorem strictAntiOn_xAxisEnergy_Ico :
    StrictAntiOn xAxisEnergy (Set.Ico (-1 / Real.sqrt 2) 0) := by
  have hcont : ContinuousOn xAxisEnergy (Set.Ico (-1 / Real.sqrt 2) 0) := fun w hw ↦
    (hasDerivAt_xAxisEnergy hw.2.ne).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) hcont fun w hw ↦ ?_
  rw [interior_Ico] at hw
  have hw1 : -1 / Real.sqrt 2 < w := hw.1
  have hw_neg : w < 0 := hw.2
  rw [deriv_xAxisEnergy hw_neg.ne, abs_of_neg hw_neg]
  rw [neg_div] at hw1
  have hlt : -w < 1 / Real.sqrt 2 := by linarith
  have hsq_lt : w ^ 2 < 1 / 2 := by
    have h1 : (-w) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hlt (neg_nonneg.mpr hw_neg.le) (by decide)
    rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  exact div_neg_of_neg_of_pos (by nlinarith) (neg_pos.mpr hw_neg)

/-- Part (ii) barrier limit: `xAxisEnergy w → -∞` as `w → 0⁻`. -/
theorem tendsto_xAxisEnergy_nhdsLT_zero : Tendsto xAxisEnergy (𝓝[<] 0) atBot :=
  tendsto_flowEnergy2D_nhdsLT_zero 0

/-- Global maximum of `xAxisEnergy` on `(-∞, 0)`: `xAxisEnergy w ≤ energySaddle` for all `w < 0`.
-/
theorem xAxisEnergy_le_energySaddle {w : ℝ} (hw : w < 0) : xAxisEnergy w ≤ energySaddle := by
  rw [← xAxisEnergy_saddle]
  rcases le_or_gt w (-1 / Real.sqrt 2) with hle | hgt
  · exact strictMonoOn_xAxisEnergy_Iic.monotoneOn hle le_rfl hle
  · exact strictAntiOn_xAxisEnergy_Ico.antitoneOn
      ⟨le_rfl, neg_one_div_sqrt_two_lt_zero⟩ ⟨hgt.le, hw⟩ hgt.le

/-- Equality characterization on `(-∞, 0)`: for `w < 0`, `xAxisEnergy w = energySaddle` iff
`w = -1 / √2`. -/
theorem xAxisEnergy_eq_energySaddle_iff {w : ℝ} (hw : w < 0) :
    xAxisEnergy w = energySaddle ↔ w = -1 / Real.sqrt 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ xAxisEnergy_saddle⟩
  rw [← xAxisEnergy_saddle] at h
  rcases lt_trichotomy w (-1 / Real.sqrt 2) with hlt | rfl | hgt
  · exact absurd h (strictMonoOn_xAxisEnergy_Iic hlt.le le_rfl hlt).ne
  · rfl
  · exact absurd h
      (strictAntiOn_xAxisEnergy_Ico ⟨le_rfl, neg_one_div_sqrt_two_lt_zero⟩ ⟨hgt.le, hw⟩ hgt).ne

/-- Strict inequality characterization on `(-∞, 0)`: for `w < 0`, `xAxisEnergy w < energySaddle`
iff `w ≠ -1 / √2`. -/
theorem xAxisEnergy_lt_energySaddle_iff {w : ℝ} (hw : w < 0) :
    xAxisEnergy w < energySaddle ↔ w ≠ -1 / Real.sqrt 2 := by
  rw [lt_iff_le_and_ne, and_iff_right (xAxisEnergy_le_energySaddle hw), ne_eq,
    xAxisEnergy_eq_energySaddle_iff hw]

/-- Part (i) range: `xAxisEnergy '' (-∞, -1 / √2] = (-∞, energySaddle]`. -/
theorem image_xAxisEnergy_Iic :
    xAxisEnergy '' Set.Iic (-1 / Real.sqrt 2) = Set.Iic energySaddle := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact xAxisEnergy_le_energySaddle (lt_of_le_of_lt hw neg_one_div_sqrt_two_lt_zero)
  · intro c hc
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact ⟨-1 / Real.sqrt 2, le_rfl, xAxisEnergy_saddle⟩
    · obtain ⟨a, ha_lt, hfa⟩ :=
        ((eventually_lt_atBot (-1 / Real.sqrt 2)).and
          (tendsto_xAxisEnergy_atBot.eventually (eventually_lt_atBot c))).exists
      have hcont : ContinuousOn xAxisEnergy (Set.Icc a (-1 / Real.sqrt 2)) := fun w hw ↦
        (hasDerivAt_xAxisEnergy
          (lt_of_le_of_lt hw.2 neg_one_div_sqrt_two_lt_zero).ne).continuousAt.continuousWithinAt
      have hmem : c ∈ Set.Icc (xAxisEnergy a) (xAxisEnergy (-1 / Real.sqrt 2)) := by
        rw [xAxisEnergy_saddle]
        exact ⟨hfa.le, hlt.le⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc ha_lt.le hcont hmem
      exact ⟨w, hw.2, hfw⟩

/-- Part (i) unique contour root: for every `c < energySaddle`, there exists a unique
`w < -1 / √2` with `xAxisEnergy w = c`. -/
theorem existsUnique_xAxisEnergy_Iio {c : ℝ} (hc : c < energySaddle) :
    ∃! w, w ∈ Set.Iio (-1 / Real.sqrt 2) ∧ xAxisEnergy w = c := by
  have hc_mem : c ∈ xAxisEnergy '' Set.Iic (-1 / Real.sqrt 2) := by
    rw [image_xAxisEnergy_Iic]
    exact hc.le
  obtain ⟨w, hw, hfw⟩ := hc_mem
  have hw_ne : w ≠ -1 / Real.sqrt 2 := fun h ↦ by
    rw [h, xAxisEnergy_saddle] at hfw
    exact hc.ne' hfw
  refine ⟨w, ⟨lt_of_le_of_ne hw hw_ne, hfw⟩, fun y hy ↦ ?_⟩
  exact strictMonoOn_xAxisEnergy_Iic.injOn hy.1.le hw (hy.2.trans hfw.symm)

/-- Part (ii) range: `xAxisEnergy '' [-1 / √2, 0) = (-∞, energySaddle]`. -/
theorem image_xAxisEnergy_Ico :
    xAxisEnergy '' Set.Ico (-1 / Real.sqrt 2) 0 = Set.Iic energySaddle := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact xAxisEnergy_le_energySaddle hw.2
  · intro c hc
    rcases eq_or_lt_of_le hc with rfl | hlt
    · exact ⟨-1 / Real.sqrt 2, ⟨le_rfl, neg_one_div_sqrt_two_lt_zero⟩, xAxisEnergy_saddle⟩
    · have hIoo_mem : ∀ᶠ w in 𝓝[<] (0 : ℝ), w ∈ Set.Ioo (-1 / Real.sqrt 2) 0 := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds neg_one_div_sqrt_two_lt_zero),
          eventually_mem_nhdsWithin] with w hw1 hw2
        exact ⟨hw1, hw2⟩
      obtain ⟨b, hb_mem, hfb⟩ :=
        (hIoo_mem.and
          (tendsto_xAxisEnergy_nhdsLT_zero.eventually (eventually_lt_atBot c))).exists
      have hcont : ContinuousOn xAxisEnergy (Set.Icc (-1 / Real.sqrt 2) b) := fun w hw ↦
        (hasDerivAt_xAxisEnergy (lt_of_le_of_lt hw.2 hb_mem.2).ne).continuousAt.continuousWithinAt
      have hmem : c ∈ Set.Icc (xAxisEnergy b) (xAxisEnergy (-1 / Real.sqrt 2)) := by
        rw [xAxisEnergy_saddle]
        exact ⟨hfb.le, hlt.le⟩
      obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hb_mem.1.le hcont hmem
      exact ⟨w, ⟨hw.1, lt_of_le_of_lt hw.2 hb_mem.2⟩, hfw⟩

/-- Part (ii) unique contour root: for every `c < energySaddle`, there exists a unique
`w ∈ (-1 / √2, 0)` with `xAxisEnergy w = c`. -/
theorem existsUnique_xAxisEnergy_Ioo {c : ℝ} (hc : c < energySaddle) :
    ∃! w, w ∈ Set.Ioo (-1 / Real.sqrt 2) 0 ∧ xAxisEnergy w = c := by
  have hc_mem : c ∈ xAxisEnergy '' Set.Ico (-1 / Real.sqrt 2) 0 := by
    rw [image_xAxisEnergy_Ico]
    exact hc.le
  obtain ⟨w, hw, hfw⟩ := hc_mem
  have hw_ne : w ≠ -1 / Real.sqrt 2 := fun h ↦ by
    rw [h, xAxisEnergy_saddle] at hfw
    exact hc.ne' hfw
  refine ⟨w, ⟨⟨lt_of_le_of_ne hw.1 hw_ne.symm, hw.2⟩, hfw⟩, fun y hy ↦ ?_⟩
  exact strictAntiOn_xAxisEnergy_Ico.injOn ⟨hy.1.1.le, hy.1.2⟩ hw (hy.2.trans hfw.symm)

/-- Part (iv) monotonicity: `xAxisEnergy` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_xAxisEnergy_Ioi : StrictAntiOn xAxisEnergy (Set.Ioi 0) := by
  have hcont : ContinuousOn xAxisEnergy (Set.Ioi 0) := fun w hw ↦
    (hasDerivAt_xAxisEnergy (mem_Ioi.mp hw).ne').continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun w hw ↦ ?_
  rw [interior_Ioi] at hw
  have hw_pos : 0 < w := hw
  rw [deriv_xAxisEnergy hw_pos.ne', abs_of_pos hw_pos]
  exact div_neg_of_neg_of_pos (by nlinarith) hw_pos

/-- Part (iv) right barrier limit: `xAxisEnergy w → +∞` as `w → 0⁺`. -/
theorem tendsto_xAxisEnergy_nhdsGT_zero : Tendsto xAxisEnergy (𝓝[>] 0) atTop :=
  tendsto_flowEnergy2D_nhdsGT_zero 0

/-- Part (iv) asymptotic limit: `xAxisEnergy w → -∞` as `w → +∞`. -/
theorem tendsto_xAxisEnergy_atTop : Tendsto xAxisEnergy atTop atBot := by
  have hle : xAxisEnergy ≤ᶠ[atTop] (fun w : ℝ ↦ -w) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw
    have hval : xAxisEnergy w = -w ^ 2 - Real.log w := by
      simpa [xAxisEnergy_def] using flowEnergy2D_of_pos hw_pos 0
    have hlog : 0 ≤ Real.log w := Real.log_nonneg hw
    nlinarith
  exact tendsto_atBot_mono' atTop hle tendsto_neg_atTop_atBot

/-- Part (iv) range: `xAxisEnergy '' (0, ∞) = ℝ`. -/
theorem image_xAxisEnergy_Ioi : xAxisEnergy '' Set.Ioi 0 = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun c _ ↦ ?_
  obtain ⟨a, ha_pos, hfa⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w).and
      (tendsto_xAxisEnergy_nhdsGT_zero.eventually (eventually_gt_atTop c))).exists
  obtain ⟨b, hb_gt, hfb⟩ :=
    ((eventually_gt_atTop a).and
      (tendsto_xAxisEnergy_atTop.eventually (eventually_lt_atBot c))).exists
  have hcont : ContinuousOn xAxisEnergy (Set.Icc a b) := fun w hw ↦
    (hasDerivAt_xAxisEnergy (lt_of_lt_of_le ha_pos hw.1).ne').continuousAt.continuousWithinAt
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hb_gt.le hcont ⟨hfb.le, hfa.le⟩
  exact ⟨w, lt_of_lt_of_le ha_pos hw.1, hfw⟩

/-- Part (iv) unique contour root: for every `c : ℝ`, there exists a unique `w > 0` with
`xAxisEnergy w = c`. -/
theorem existsUnique_xAxisEnergy_Ioi (c : ℝ) :
    ∃! w, w ∈ Set.Ioi 0 ∧ xAxisEnergy w = c := by
  have hc_mem : c ∈ xAxisEnergy '' Set.Ioi 0 := by
    rw [image_xAxisEnergy_Ioi]
    exact mem_univ c
  obtain ⟨w, hw, hfw⟩ := hc_mem
  exact ⟨w, ⟨hw, hfw⟩, fun y hy ↦ strictAntiOn_xAxisEnergy_Ioi.injOn hy.1 hw (hy.2.trans hfw.symm)⟩

end XAxisEnergyAnalysis

/-! ### Saddle asymptote curve `g(w)` -/

section SaddleAsymptote

/-- Saddle-contour asymptote `g(w) = √(w^2 - log(-w) + E_sad)` separating the gradient-flow basins
in the negative `w` half-plane. -/
noncomputable def saddleAsymptote (w : ℝ) : ℝ :=
  Real.sqrt (w ^ 2 - Real.log (-w) + energySaddle)

/-- Unfolding identity for `saddleAsymptote`. -/
theorem saddleAsymptote_def (w : ℝ) :
    saddleAsymptote w = Real.sqrt (w ^ 2 - Real.log (-w) + energySaddle) :=
  rfl

/-- For `w < 0`, `w ^ 2 - Real.log (-w) + energySaddle = energySaddle - xAxisEnergy w`. -/
theorem saddleAsymptote_radicand_eq {w : ℝ} (hw : w < 0) :
    w ^ 2 - Real.log (-w) + energySaddle = energySaddle - xAxisEnergy w := by
  have hx : xAxisEnergy w = -w ^ 2 + Real.log (-w) := by
    simpa [xAxisEnergy_def] using flowEnergy2D_of_neg hw 0
  linarith

/-- For all `w < 0`, the radicand `w ^ 2 - Real.log (-w) + energySaddle` is nonnegative. -/
theorem saddleAsymptote_radicand_nonneg {w : ℝ} (hw : w < 0) :
    0 ≤ w ^ 2 - Real.log (-w) + energySaddle := by
  rw [saddleAsymptote_radicand_eq hw]
  exact sub_nonneg.mpr (xAxisEnergy_le_energySaddle hw)

/-- For `w < 0`, `0 < w ^ 2 - Real.log (-w) + energySaddle` iff `w ≠ -1 / √2`. -/
theorem saddleAsymptote_radicand_pos_iff {w : ℝ} (hw : w < 0) :
    0 < w ^ 2 - Real.log (-w) + energySaddle ↔ w ≠ -1 / Real.sqrt 2 := by
  rw [saddleAsymptote_radicand_eq hw, sub_pos, xAxisEnergy_lt_energySaddle_iff hw]

/-- For `w < 0`, `saddleAsymptote w ^ 2 = w ^ 2 - Real.log (-w) + energySaddle`. -/
theorem saddleAsymptote_sq {w : ℝ} (hw : w < 0) :
    saddleAsymptote w ^ 2 = w ^ 2 - Real.log (-w) + energySaddle :=
  Real.sq_sqrt (saddleAsymptote_radicand_nonneg hw)

/-- At the saddle `w = -1 / √2`, `saddleAsymptote (-1 / √2) = 0`. -/
@[simp]
theorem saddleAsymptote_saddle : saddleAsymptote (-1 / Real.sqrt 2) = 0 := by
  rw [saddleAsymptote_def, saddleAsymptote_radicand_eq neg_one_div_sqrt_two_lt_zero,
    xAxisEnergy_saddle, sub_self, Real.sqrt_zero]

/-- Sublevel equivalence for `w < 0`: `flowEnergy2D e w < energySaddle ↔ |e| < saddleAsymptote w`.
-/
theorem flowEnergy2D_lt_energySaddle_iff {e w : ℝ} (hw : w < 0) :
    flowEnergy2D e w < energySaddle ↔ |e| < saddleAsymptote w := by
  rw [flowEnergy2D_eq_sq_add_xAxisEnergy]
  have hsq : saddleAsymptote w ^ 2 = energySaddle - xAxisEnergy w := by
    rw [saddleAsymptote_sq hw, saddleAsymptote_radicand_eq hw]
  have hnonneg : 0 ≤ saddleAsymptote w := Real.sqrt_nonneg _
  constructor
  · intro h
    have hlt : |e| ^ 2 < saddleAsymptote w ^ 2 := by
      rw [sq_abs, hsq]
      linarith
    nlinarith [abs_nonneg e]
  · intro h
    have hlt : |e| ^ 2 < saddleAsymptote w ^ 2 :=
      pow_lt_pow_left₀ h (abs_nonneg e) (by decide)
    rw [sq_abs, hsq] at hlt
    linarith

/-- Saddle-contour equivalence for `w < 0`:
`flowEnergy2D e w = energySaddle ↔ |e| = saddleAsymptote w`. -/
theorem flowEnergy2D_eq_energySaddle_iff {e w : ℝ} (hw : w < 0) :
    flowEnergy2D e w = energySaddle ↔ |e| = saddleAsymptote w := by
  rw [flowEnergy2D_eq_sq_add_xAxisEnergy]
  have hsq : saddleAsymptote w ^ 2 = energySaddle - xAxisEnergy w := by
    rw [saddleAsymptote_sq hw, saddleAsymptote_radicand_eq hw]
  have hnonneg : 0 ≤ saddleAsymptote w := Real.sqrt_nonneg _
  constructor
  · intro h
    have heq : |e| ^ 2 = saddleAsymptote w ^ 2 := by
      rw [sq_abs, hsq]
      linarith
    nlinarith [abs_nonneg e]
  · intro h
    have heq : |e| ^ 2 = saddleAsymptote w ^ 2 := by rw [h]
    rw [sq_abs, hsq] at heq
    linarith

/-- Superlevel equivalence for `w < 0`:
`energySaddle < flowEnergy2D e w ↔ saddleAsymptote w < |e|`. -/
theorem energySaddle_lt_flowEnergy2D_iff {e w : ℝ} (hw : w < 0) :
    energySaddle < flowEnergy2D e w ↔ saddleAsymptote w < |e| := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact h.ne' ((flowEnergy2D_eq_energySaddle_iff hw).mpr heq)
    · exact not_lt_of_gt h ((flowEnergy2D_lt_energySaddle_iff hw).mpr hlt)
  · intro h
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact h.ne' ((flowEnergy2D_eq_energySaddle_iff hw).mp heq)
    · exact not_lt_of_gt h ((flowEnergy2D_lt_energySaddle_iff hw).mp hlt)

/-- Quantitative lower bound near the origin: for every `w ∈ (-1 / 4, 0)`,
`1 / 4 < saddleAsymptote w`. -/
theorem quarter_lt_saddleAsymptote {w : ℝ} (hw : w ∈ Set.Ioo (-1 / 4) 0) :
    1 / 4 < saddleAsymptote w := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hinv
    linarith
  have hneg_w_pos : 0 < -w := neg_pos.mpr hw.2
  have hneg_w_lt : -w < 1 / 4 := by linarith [hw.1]
  have hlog_lt : Real.log (-w) < -2 * Real.log 2 := by
    calc Real.log (-w) < Real.log (1 / 4) := Real.log_lt_log hneg_w_pos hneg_w_lt
      _ = Real.log ((2 ^ 2 : ℝ)⁻¹) := by norm_num
      _ = -2 * Real.log 2 := by
        rw [Real.log_inv, Real.log_pow]
        ring
  have hrad_gt : (1 / 4 : ℝ) ^ 2 < w ^ 2 - Real.log (-w) + energySaddle := by
    rw [energySaddle_def]
    nlinarith [sq_nonneg w]
  calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt (w ^ 2 - Real.log (-w) + energySaddle) :=
      Real.sqrt_lt_sqrt (by positivity) hrad_gt
    _ = saddleAsymptote w := rfl

end SaddleAsymptote

/-! ### Isotropic Gaussian initialization `N(0, σ ^ 2 I_n)` -/

section IsotropicGaussian

/-- Isotropic centered multivariate Gaussian law `N(0, σ ^ 2 I_n)` on `EuclideanSpace ℝ (Fin n)`,
defined via `ProbabilityTheory.multivariateGaussian`. -/
noncomputable def isotropicGaussian (n : ℕ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Unfolding identity for `isotropicGaussian`. -/
theorem isotropicGaussian_def (n : ℕ) (σ : ℝ) :
    isotropicGaussian n σ =
      ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

private def varNNReal (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

private lemma coe_varNNReal (σ : ℝ) : (varNNReal σ : ℝ) = σ ^ 2 :=
  rfl

private lemma gaussianReal_varNNReal (σ : ℝ) :
    gaussianReal 0 (varNNReal σ) = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ :=
  rfl

/-- `isotropicGaussian n σ` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance instIsProbabilityMeasureIsotropicGaussian (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (isotropicGaussian n σ) := by
  rw [isotropicGaussian_def]
  infer_instance

/-- Explicit theorem form of `IsProbabilityMeasure (isotropicGaussian n σ)`. -/
theorem isProbabilityMeasure_isotropicGaussian (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (isotropicGaussian n σ) :=
  inferInstance

/-- Product-measure coordinate pushforward representation of `isotropicGaussian n σ`. -/
theorem isotropicGaussian_eq_map_pi_gaussianReal (n : ℕ) (σ : ℝ) :
    isotropicGaussian n σ =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map (WithLp.toLp 2) := by
  have hpos : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hprob :
      IsProbabilityMeasure
        ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map (WithLp.toLp 2)) := by
    refine ⟨?_⟩
    rw [← MeasurableEquiv.coe_toLp 2 (Fin n → ℝ),
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_apply, Set.preimage_univ]
    simp_rw [← gaussianReal_varNNReal σ]
    exact measure_univ
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin n))
  ext t
  rw [isotropicGaussian_def, ProbabilityTheory.charFun_multivariateGaussian hpos]
  simp_rw [← gaussianReal_varNNReal σ, MeasureTheory.charFun_pi,
    ProbabilityTheory.charFun_gaussianReal, coe_varNNReal, ← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, dotProduct, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Finset.sum_div, zero_sub, mul_zero, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- For `σ ≠ 0`, every coordinate hyperplane `{θ | θ i = 0}` has `isotropicGaussian` measure `0`. -/
theorem isotropicGaussian_hyperplane_eq_zero {n : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (i : Fin n) :
    isotropicGaussian n σ {θ | θ i = 0} = 0 := by
  have hv : varNNReal σ ≠ 0 := fun h ↦ pow_ne_zero 2 hσ (congrArg Subtype.val h)
  have hnull : NullSingletonClass (gaussianReal 0 (varNNReal σ)) :=
    nullSingletonClass_gaussianReal hv
  rw [isotropicGaussian_eq_map_pi_gaussianReal, ← MeasurableEquiv.coe_toLp 2 (Fin n → ℝ),
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_apply]
  simp_rw [← gaussianReal_varNNReal σ]
  exact Measure.pi_hyperplane (μ := fun _ : Fin n ↦ gaussianReal 0 (varNNReal σ)) i 0

private lemma gaussianReal_compl_Ioo_le (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    gaussianReal 0 (varNNReal σ) (Set.Ioo (-δ) δ)ᶜ ≤ ENNReal.ofReal (σ ^ 2 / δ ^ 2) := by
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 (varNNReal σ)) :=
    (memLp_id_gaussianReal (μ := 0) (v := varNNReal σ) 2).integrable_sq
  have hmean : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (varNNReal σ) = σ ^ 2 := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := varNNReal σ)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      coe_varNNReal] at hvar
    simpa only [sub_zero] using hvar
  have hlint :
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 (varNNReal σ) =
        ENNReal.ofReal (σ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun x ↦ sq_nonneg x), hmean]
  have hsub : (Set.Ioo (-δ) δ)ᶜ ⊆ {x : ℝ | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (x ^ 2)} := by
    intro x hx
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hx
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hx with hx | hx <;> nlinarith
  have hmarkov := mul_meas_ge_le_lintegral (μ := gaussianReal 0 (varNNReal σ))
    (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) (by fun_prop) (ENNReal.ofReal (δ ^ 2))
  rw [hlint] at hmarkov
  have hmul :
      ENNReal.ofReal (δ ^ 2) * gaussianReal 0 (varNNReal σ) (Set.Ioo (-δ) δ)ᶜ ≤
        ENNReal.ofReal (σ ^ 2) := by
    refine le_trans ?_ hmarkov
    gcongr
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ_ne_zero : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hδ2_pos).ne'
  have hδ_ne_top : ENNReal.ofReal (δ ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos hδ2_pos]
  rwa [ENNReal.le_div_iff_mul_le (Or.inl hδ_ne_zero) (Or.inl hδ_ne_top), mul_comm]

/-- Small-variance concentration: for every neighborhood `U ∈ 𝓝 0` in `EuclideanSpace ℝ (Fin n)`,
`isotropicGaussian n σ U → 1` as `σ → 0⁺`. -/
theorem tendsto_isotropicGaussian_of_mem_nhds_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 0) :
    Tendsto (fun σ : ℝ ↦ isotropicGaussian n σ U) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set δ : ℝ := ε / (Real.sqrt n + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  set C : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-δ) δ
  have hC_sub : C ⊆ (WithLp.toLp 2) ⁻¹' U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hsq_le : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin n, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 ≤ δ ^ 2 := by
        intro i
        have hi := hx i (mem_univ i)
        change ‖x i‖ ^ 2 ≤ δ ^ 2
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hi.1, hi.2]
      calc ∑ i : Fin n, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) i‖ ^ 2
          ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (n : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hlt_sq : (n : ℝ) * δ ^ 2 < ε ^ 2 := by
      have hlt_denom : (n : ℝ) < (Real.sqrt n + 1) ^ 2 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
      have hpos_d : 0 < (Real.sqrt n + 1) ^ 2 := by positivity
      dsimp only [δ]
      rw [div_pow, mul_div_left_comm]
      exact mul_lt_of_lt_one_right (sq_pos_of_pos hε) ((div_lt_one hpos_d).mpr hlt_denom)
    have htot : ‖WithLp.toLp 2 x‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hsq_le hlt_sq
    nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  let f : ℝ → ℝ := fun σ ↦ (gaussianReal 0 (varNNReal σ)).real (Set.Ioo (-δ) δ)
  have hf_ge : ∀ σ : ℝ, 1 - σ ^ 2 / δ ^ 2 ≤ f σ := fun σ ↦ by
    have hadd : (gaussianReal 0 (varNNReal σ)).real (Set.Ioo (-δ) δ) +
        (gaussianReal 0 (varNNReal σ)).real (Set.Ioo (-δ) δ)ᶜ = 1 :=
      probReal_add_probReal_compl measurableSet_Ioo
    have hle_enn := gaussianReal_compl_Ioo_le σ hδ
    have hle_real : (gaussianReal 0 (varNNReal σ)).real (Set.Ioo (-δ) δ)ᶜ ≤ σ ^ 2 / δ ^ 2 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (div_nonneg (sq_nonneg σ) (sq_nonneg δ))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    change 1 - σ ^ 2 / δ ^ 2 ≤ (gaussianReal 0 (varNNReal σ)).real (Set.Ioo (-δ) δ)
    linarith
  have hf_le : ∀ σ : ℝ, f σ ≤ 1 := fun σ ↦ by
    change (gaussianReal 0 (varNNReal σ)).real (Set.Ioo (-δ) δ) ≤ 1
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  have hlim_low : Tendsto (fun σ : ℝ ↦ 1 - σ ^ 2 / δ ^ 2) (𝓝 0) (𝓝 1) := by
    have hcont : Continuous (fun σ : ℝ ↦ (1 : ℝ) - σ ^ 2 / δ ^ 2) :=
      continuous_const.sub ((continuous_pow 2).div_const (δ ^ 2))
    simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
  have hf_tendsto : Tendsto f (𝓝 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hf_ge hf_le
  have hpow_tendsto : Tendsto (fun σ : ℝ ↦ ENNReal.ofReal (f σ ^ n)) (𝓝 0) (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal ((hf_tendsto.pow n).trans (by simp))
  have hlow_le : ∀ σ : ℝ, ENNReal.ofReal (f σ ^ n) ≤ isotropicGaussian n σ U := fun σ ↦ by
    have hC_eq :
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (varNNReal σ)) C =
          ENNReal.ofReal (f σ ^ n) := by
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin]
      have hμ : gaussianReal 0 (varNNReal σ) (Set.Ioo (-δ) δ) = ENNReal.ofReal (f σ) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [hμ, ← ENNReal.ofReal_pow measureReal_nonneg]
    rw [← hC_eq, isotropicGaussian_eq_map_pi_gaussianReal, ← MeasurableEquiv.coe_toLp 2 (Fin n → ℝ),
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_apply]
    simp_rw [← gaussianReal_varNNReal σ]
    exact measure_mono hC_sub
  have hup_le : ∀ σ : ℝ, isotropicGaussian n σ U ≤ 1 := fun σ ↦ prob_le_one
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le hpow_tendsto tendsto_const_nhds
    hlow_le hup_le).mono_left nhdsWithin_le_nhds

/-- Punctured small-variance concentration: if `V ∈ 𝓝 0` and `V \ {θ | θ i = 0} ⊆ U`, then
`isotropicGaussian n σ U → 1` as `σ → 0⁺`. -/
theorem tendsto_isotropicGaussian_of_sdiff_hyperplane_subset {n : ℕ}
    {V U : Set (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    (hV : V ∈ 𝓝 0) (hVU : V \ {θ | θ i = 0} ⊆ U) :
    Tendsto (fun σ : ℝ ↦ isotropicGaussian n σ U) (𝓝[>] 0) (𝓝 1) := by
  have hlow : (fun σ : ℝ ↦ isotropicGaussian n σ V) ≤ᶠ[𝓝[>] 0]
      (fun σ : ℝ ↦ isotropicGaussian n σ U) := by
    filter_upwards [eventually_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hsub : V ⊆ U ∪ {θ | θ i = 0} := fun θ hθ ↦ by
      by_cases hi : θ i = 0
      · exact Or.inr hi
      · exact Or.inl (hVU ⟨hθ, hi⟩)
    calc isotropicGaussian n σ V
        ≤ isotropicGaussian n σ (U ∪ {θ | θ i = 0}) := measure_mono hsub
      _ ≤ isotropicGaussian n σ U + isotropicGaussian n σ {θ | θ i = 0} := measure_union_le _ _
      _ = isotropicGaussian n σ U := by
        rw [isotropicGaussian_hyperplane_eq_zero hσ.ne' i, add_zero]
  have hup : (fun σ : ℝ ↦ isotropicGaussian n σ U) ≤ᶠ[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ≥0∞)) :=
    Eventually.of_forall fun _ ↦ prob_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_isotropicGaussian_of_mem_nhds_zero hV) tendsto_const_nhds hlow hup

/-- Non-vacuity benchmark verifying 2D/3D energy evaluations, the near-origin saddle asymptote
bound at `w = -1 / 8`, and punctured small-variance Gaussian concentration onto
`((-1 / 4, 1 / 4) × (-1 / 4, 1 / 4)) \ yAxis2D`. -/
theorem energyFunction_benchmark :
    flowEnergy2D 1 (-1) = 0 ∧
      flowEnergy3D 1 (-1) (1 / 2) = -1 / 2 ∧
      1 / 4 < saddleAsymptote (-1 / 8) ∧
      isotropicGaussian 2 (1 / 10) yAxis2D = 0 ∧
      Tendsto
        (fun σ : ℝ ↦ isotropicGaussian 2 σ
          ({θ : EuclideanSpace ℝ (Fin 2) | |θ 0| < 1 / 4 ∧ |θ 1| < 1 / 4} \ yAxis2D))
        (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_, ?_, quarter_lt_saddleAsymptote ⟨by norm_num, by norm_num⟩,
    isotropicGaussian_hyperplane_eq_zero (by norm_num) 1, ?_⟩
  · rw [flowEnergy2D_of_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  · rw [flowEnergy3D_eq_flowEnergy2D_sub, flowEnergy2D_of_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num
  · set V : Set (EuclideanSpace ℝ (Fin 2)) :=
      {θ : EuclideanSpace ℝ (Fin 2) | |θ 0| < 1 / 4} ∩
        {θ : EuclideanSpace ℝ (Fin 2) | |θ 1| < 1 / 4}
    have hV : V ∈ 𝓝 0 := by
      have h0 : {θ : EuclideanSpace ℝ (Fin 2) | |θ 0| < 1 / 4} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
        ((PiLp.continuous_apply 2 _ 0).abs.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
      have h1 : {θ : EuclideanSpace ℝ (Fin 2) | |θ 1| < 1 / 4} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
        ((PiLp.continuous_apply 2 _ 1).abs.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
      exact Filter.inter_mem h0 h1
    exact tendsto_isotropicGaussian_of_sdiff_hyperplane_subset 1 hV Subset.rfl

end IsotropicGaussian

end Papers.arxiv_2406_03072
