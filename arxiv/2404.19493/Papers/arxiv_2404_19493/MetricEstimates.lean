module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Spherically Symmetric Einstein–Scalar-Field Equations: Radial and Metric Estimates

A priori radial and metric estimates (two-regime deviation bounds, uniform positive lower
bounds on `metricG` and `metricQ`, and second radial derivative estimate `\eqref{bg}`) for the
spherically symmetric Einstein–scalar-field system in `Papers.«arxiv-2404.19493»`.

## Main declarations

- **Explicit iteration constants**: `estC`, `estK`, `estC1`, `estC2`, `estC3`, `estC4`, `estC5`,
  `estCMain`, `estK_pos`, `estK_le_one`, `estCMain_pos`, `estCMain_mono`,
  `estCMain_le_estCMain_one`.
- **A priori estimates**: `abs_radialAvg_le_of_inSpaceY`, `abs_radialAvg_le_of_inSpaceX`,
  `abs_sub_radialAvg_le_two_regime`, `abs_sub_radialAvg_le`,
  `integrableOn_metricIntegrand_of_inSpaceX`, `metricG_ge_estK`, `metricQ_ge_estK`,
  `metricG_sub_metricQ_le_two_regime`, `metricG_sub_metricQ_le`, `abs_secondDeriv_metricQ_le`.

## Source correspondence

Formalizes Section 2 (`\eqref{2-2}`–`\eqref{bg}`) of Chuxiao Liu and Xiao Zhang, *Spherically
symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`),
under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Explicit constants and monotonicity -/

/-- Constant `c = 5 / (ε (1 - ε))` in the radial deviation bound. -/
noncomputable def estC (ε : ℝ) : ℝ := 5 / (ε * (1 - ε))
/-- Defining equation for `estC`. -/
@[simp] theorem estC_def (ε : ℝ) : estC ε = 5 / (ε * (1 - ε)) := by rw [estC]

/-- Metric lower-bound constant `k = exp(-2π c² x² / ε)`. -/
noncomputable def estK (ε x : ℝ) : ℝ := Real.exp (-2 * Real.pi * estC ε ^ 2 * x ^ 2 / ε)
/-- Defining equation for `estK`. -/
@[simp] theorem estK_def (ε x : ℝ) :
    estK ε x = Real.exp (-2 * Real.pi * estC ε ^ 2 * x ^ 2 / ε) := by rw [estK]

/-- Constant `c₁ = 4π c² / ε` in the metric deviation bound `g - q`. -/
noncomputable def estC1 (ε : ℝ) : ℝ := 4 * Real.pi * estC ε ^ 2 / ε
/-- Defining equation for `estC1`. -/
@[simp] theorem estC1_def (ε : ℝ) : estC1 ε = 4 * Real.pi * estC ε ^ 2 / ε := by rw [estC1]

/-- Constant `c₂ = c₁ / (2^(2 - ε) k^ε ε (1 - ε))` in the amplitude bound for `h_{n+1}`. -/
noncomputable def estC2 (ε x : ℝ) : ℝ :=
  estC1 ε / ((2 : ℝ) ^ (2 - ε) * estK ε x ^ ε * ε * (1 - ε))
/-- Defining equation for `estC2`. -/
@[simp] theorem estC2_def (ε x : ℝ) :
    estC2 ε x = estC1 ε / ((2 : ℝ) ^ (2 - ε) * estK ε x ^ ε * ε * (1 - ε)) := by rw [estC2]

/-- Constant `c₃ = c₂ (2π c² + c₁) / (1 - ε)` in the source bound for `∂_r h_{n+1}`. -/
noncomputable def estC3 (ε x : ℝ) : ℝ :=
  estC2 ε x * (2 * Real.pi * estC ε ^ 2 + estC1 ε) / (1 - ε)
/-- Defining equation for `estC3`. -/
@[simp] theorem estC3_def (ε x : ℝ) :
    estC3 ε x = estC2 ε x * (2 * Real.pi * estC ε ^ 2 + estC1 ε) / (1 - ε) := by rw [estC3]

/-- Constant `c₄ = c₃ + c c₁ / 2` in the total source bound `|f₁|`. -/
noncomputable def estC4 (ε x : ℝ) : ℝ := estC3 ε x + estC ε * estC1 ε / 2
/-- Defining equation for `estC4`. -/
@[simp] theorem estC4_def (ε x : ℝ) :
    estC4 ε x = estC3 ε x + estC ε * estC1 ε / 2 := by rw [estC4]

/-- Constant `c₅ = max (2 c₂) (2^ε c₄ / (ε k^(1 + ε)))` in the radial derivative bound. -/
noncomputable def estC5 (ε x : ℝ) : ℝ :=
  max (2 * estC2 ε x) ((2 : ℝ) ^ ε * estC4 ε x / (ε * estK ε x ^ (1 + ε)))
/-- Defining equation for `estC5`. -/
@[simp] theorem estC5_def (ε x : ℝ) : estC5 ε x =
    max (2 * estC2 ε x) ((2 : ℝ) ^ ε * estC4 ε x / (ε * estK ε x ^ (1 + ε))) := by rw [estC5]

/-- Main iteration constant `C = 2 max(c₅, c₂²)`. -/
noncomputable def estCMain (ε x : ℝ) : ℝ := 2 * max (estC5 ε x) (estC2 ε x ^ 2)
/-- Defining equation for `estCMain`. -/
@[simp] theorem estCMain_def (ε x : ℝ) :
    estCMain ε x = 2 * max (estC5 ε x) (estC2 ε x ^ 2) := by rw [estCMain]

/-- Lower bound `20 ≤ estC ε` for `0 < ε < 1`. -/
theorem twenty_le_estC {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 20 ≤ estC ε := by
  rw [estC_def, le_div_iff₀ (mul_pos hε₀ (sub_pos.mpr hε₁))]; nlinarith [sq_nonneg (ε - 1 / 2)]

/-- Positivity of `estC ε` for `0 < ε < 1`. -/
theorem estC_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < estC ε :=
  lt_of_lt_of_le (by norm_num) (twenty_le_estC hε₀ hε₁)

/-- Strict positivity of `estK ε x`. -/
theorem estK_pos (ε x : ℝ) : 0 < estK ε x := Real.exp_pos _

/-- For `0 < ε`, `estK ε x ≤ 1`. -/
theorem estK_le_one {ε : ℝ} (hε₀ : 0 < ε) (x : ℝ) : estK ε x ≤ 1 :=
  Real.exp_le_one_iff.mpr <| div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [Real.pi_pos, sq_nonneg (estC ε * x)]) hε₀.le

/-- Antitonicity of `estK ε` on `[0, ∞)` when `0 < ε`. -/
theorem estK_le_estK {ε x y : ℝ} (hε₀ : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y) :
    estK ε y ≤ estK ε x := by
  rw [estK_def, estK_def, Real.exp_le_exp]; have : 0 ≤ 2 * Real.pi * estC ε ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (by nlinarith [sq_le_sq' (by linarith) hxy]) hε₀.le

/-- Positivity of `estC1 ε` for `0 < ε < 1`. -/
theorem estC1_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 0 < estC1 ε := by
  have := estC_pos hε₀ hε₁; rw [estC1_def]; positivity

private lemma four_hundred_le_estC1 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) : 400 ≤ estC1 ε := by
  have := twenty_le_estC hε₀ hε₁; rw [estC1_def, le_div_iff₀ hε₀]
  nlinarith [Real.two_le_pi, show 400 ≤ estC ε ^ 2 by nlinarith]

/-- Positivity of `estC2 ε x` for `0 < ε < 1`. -/
theorem estC2_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) : 0 < estC2 ε x := by
  have := estC1_pos hε₀ hε₁; have := estK_pos ε x; have := sub_pos.mpr hε₁
  rw [estC2_def]; positivity

/-- Lower bound `2^ε / estK ε x ^ ε ≤ estC2 ε x` for `0 < ε < 1`. -/
theorem two_rpow_div_estK_rpow_le_estC2 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) :
    (2 : ℝ) ^ ε / estK ε x ^ ε ≤ estC2 ε x := by
  have hk := Real.rpow_pos_of_pos (estK_pos ε x) ε; have h1 := sub_pos.mpr hε₁
  have h2p : (2 : ℝ) ^ (2 - ε) * (2 : ℝ) ^ ε = 4 := by rw [← Real.rpow_add two_pos]; norm_num
  rw [estC2_def, div_le_div_iff₀ hk (by positivity), show (2 : ℝ) ^ ε *
    ((2 : ℝ) ^ (2 - ε) * estK ε x ^ ε * ε * (1 - ε)) = 4 * ε * (1 - ε) * estK ε x ^ ε from by
      linear_combination (ε * (1 - ε) * estK ε x ^ ε) * h2p]
  nlinarith [sq_nonneg (ε - 1 / 2), four_hundred_le_estC1 hε₀ hε₁]

/-- Lower bound `1 ≤ estC2 ε x` for `0 < ε < 1`. -/
theorem one_le_estC2 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) : 1 ≤ estC2 ε x :=
  ((le_div_iff₀ (Real.rpow_pos_of_pos (estK_pos ε x) ε)).mpr <| by
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hε₀.le
    have := Real.rpow_le_one (estK_pos ε x).le (estK_le_one hε₀ x) hε₀.le; linarith).trans
    (two_rpow_div_estK_rpow_le_estC2 hε₀ hε₁ x)

/-- Exponent bound `estC1 ε / (4 * ε) ≤ estC2 ε x` for `0 < ε < 1`. -/
theorem estC1_div_four_eps_le_estC2 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) :
    estC1 ε / (4 * ε) ≤ estC2 ε x := by
  have h1' := sub_pos.mpr hε₁; have hk_pos := Real.rpow_pos_of_pos (estK_pos ε x) ε
  have hk_le := Real.rpow_le_one (estK_pos ε x).le (estK_le_one hε₀ x) hε₀.le
  have h2le : (2 : ℝ) ^ (2 - ε) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith : 2 - ε ≤ (2 : ℝ))).trans_eq (by norm_num)
  rw [estC2_def]; refine div_le_div_of_nonneg_left (estC1_pos hε₀ hε₁).le (by positivity) ?_
  have : (2 : ℝ) ^ (2 - ε) * estK ε x ^ ε * (1 - ε) ≤ 4 * 1 * 1 := by gcongr; linarith
  nlinarith

/-- Positivity of `estC3 ε x` for `0 < ε < 1`. -/
theorem estC3_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) : 0 < estC3 ε x := by
  have := estC2_pos hε₀ hε₁ x; have := estC1_pos hε₀ hε₁; have := sub_pos.mpr hε₁
  rw [estC3_def]; positivity

/-- Positivity of `estC4 ε x` for `0 < ε < 1`. -/
theorem estC4_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) : 0 < estC4 ε x := by
  have := estC3_pos hε₀ hε₁ x; have := estC_pos hε₀ hε₁; have := estC1_pos hε₀ hε₁
  rw [estC4_def]; positivity

/-- Positivity of `estC5 ε x` for `0 < ε < 1`. -/
theorem estC5_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) : 0 < estC5 ε x :=
  lt_of_lt_of_le (mul_pos two_pos (estC2_pos hε₀ hε₁ x)) (le_max_left _ _)

/-- Lower bound `2^(1+ε) / estK ε x ^ (1+ε) ≤ estC5 ε x` for `0 < ε < 1`. -/
theorem two_rpow_one_add_div_estK_le_estC5 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) :
    (2 : ℝ) ^ (1 + ε) / estK ε x ^ (1 + ε) ≤ estC5 ε x := by
  have hk := Real.rpow_pos_of_pos (estK_pos ε x) (1 + ε)
  have hc4 : 2 * ε ≤ estC4 ε x := by
    rw [estC4_def]; nlinarith [(estC3_pos hε₀ hε₁ x).le, twenty_le_estC hε₀ hε₁,
      four_hundred_le_estC1 hε₀ hε₁]
  refine (div_le_div_iff₀ hk (mul_pos hε₀ hk)).mpr ?_ |>.trans (le_max_right _ _)
  rw [Real.rpow_add two_pos, Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left hc4 (mul_nonneg (Real.rpow_nonneg zero_le_two ε) hk.le)]

/-- Exponent bound `estC2 ε x + estC1 ε / (2 * ε) ≤ estC5 ε x`. -/
theorem estC2_add_estC1_div_two_eps_le_estC5 {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) :
    estC2 ε x + estC1 ε / (2 * ε) ≤ estC5 ε x := by
  have h4 := (div_le_iff₀ (by positivity)).mp (estC1_div_four_eps_le_estC2 hε₀ hε₁ x)
  have hc4 : 3 * estC2 ε x ≤ estC4 ε x := by
    have : 0 ≤ 2 * Real.pi * estC ε ^ 2 := by positivity
    have hc3 : 3 * estC2 ε x ≤ estC3 ε x := by
      rw [estC3_def, le_div_iff₀ (sub_pos.mpr hε₁)]
      nlinarith [four_hundred_le_estC1 hε₀ hε₁, (estC2_pos hε₀ hε₁ x).le]
    rw [estC4_def]; nlinarith [(estC_pos hε₀ hε₁).le, (estC1_pos hε₀ hε₁).le]
  have h2 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hε₀.le
  have hk1 := Real.rpow_pos_of_pos (estK_pos ε x) (1 + ε)
  have hk1_le := Real.rpow_le_one (estK_pos ε x).le (estK_le_one hε₀ x) (by linarith : 0 ≤ 1 + ε)
  have hbr : 3 * estC2 ε x ≤ (2 : ℝ) ^ ε * estC4 ε x / (ε * estK ε x ^ (1 + ε)) := by
    rw [le_div_iff₀ (mul_pos hε₀ hk1)]
    have hc2_nn : 0 ≤ 3 * estC2 ε x := by have := (estC2_pos hε₀ hε₁ x).le; positivity
    exact (mul_le_mul_of_nonneg_left (by nlinarith : ε * estK ε x ^ (1 + ε) ≤ 1) hc2_nn).trans
      ((by linarith : 3 * estC2 ε x * 1 ≤ 1 * estC4 ε x).trans
        (mul_le_mul_of_nonneg_right h2 (estC4_pos hε₀ hε₁ x).le))
  have h1 : estC1 ε / (2 * ε) ≤ 2 * estC2 ε x := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (by linarith : estC2 ε x + estC1 ε / (2 * ε) ≤ 3 * estC2 ε x).trans
    (hbr.trans (le_max_right _ _))

/-- Positivity of `estCMain ε x` for `0 < ε < 1`. -/
theorem estCMain_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (x : ℝ) : 0 < estCMain ε x :=
  mul_pos two_pos (lt_of_lt_of_le (estC5_pos hε₀ hε₁ x) (le_max_left _ _))

/-- Monotonicity of `estC2 ε` on `[0, ∞)`. -/
theorem estC2_mono {ε x y : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    estC2 ε x ≤ estC2 ε y := by
  have hk_le := Real.rpow_le_rpow (estK_pos ε y).le (estK_le_estK hε₀ hx hxy) hε₀.le
  have hky := Real.rpow_pos_of_pos (estK_pos ε y) ε; have h1 := sub_pos.mpr hε₁
  exact div_le_div_of_nonneg_left (estC1_pos hε₀ hε₁).le (by positivity) (by gcongr)

/-- Monotonicity of `estCMain ε` on `[0, ∞)`. -/
theorem estCMain_mono {ε x y : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    estCMain ε x ≤ estCMain ε y := by
  have hc2 := estC2_mono hε₀ hε₁ hx hxy
  have hsum : 0 ≤ 2 * Real.pi * estC ε ^ 2 + estC1 ε := by
    have := (estC1_pos hε₀ hε₁).le; positivity
  have hc4 : estC4 ε x ≤ estC4 ε y := add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc2 hsum) (sub_pos.mpr hε₁).le) le_rfl
  have hk1 := Real.rpow_le_rpow (estK_pos ε y).le (estK_le_estK hε₀ hx hxy)
    (by linarith : 0 ≤ 1 + ε)
  have hky1 := Real.rpow_pos_of_pos (estK_pos ε y) (1 + ε)
  have hc5 : estC5 ε x ≤ estC5 ε y := max_le_max (by linarith) (div_le_div₀
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (estC4_pos hε₀ hε₁ y).le)
    (by gcongr) (by positivity) (mul_le_mul_of_nonneg_left hk1 hε₀.le))
  exact mul_le_mul_of_nonneg_left
    (max_le_max hc5 (pow_le_pow_left₀ (estC2_pos hε₀ hε₁ x).le hc2 2)) zero_le_two

/-- For `0 ≤ x ≤ 1`, `estCMain ε x ≤ estCMain ε 1`. -/
theorem estCMain_le_estCMain_one {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : estCMain ε x ≤ estCMain ε 1 :=
  estCMain_mono hε₀ hε₁ hx₀ hx₁

/-! ### A priori radial and metric estimates -/

/-- Joint continuity on `[0, ∞)²` of a parametric integral over `[0, 1]`. -/
theorem continuousOn_unit_param_integral (F : (ℝ × ℝ) → ℝ → ℝ)
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1 q.2) ((Ici 0 ×ˢ Ici 0) ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, F p t) (Ici 0 ×ˢ Ici 0) := by
  have hc : ContDiffOn ℝ (0 : ℕ∞)
      (fun p : ℝ × ℝ ↦ ∫ t : unitInterval, (1 : ℝ) • F p t) (Ici 0 ×ˢ Ici 0) :=
    ((convex_Ici 0).prod (convex_Ici 0)).contDiffOn_integral_smul_of_contDiffOn
      (integrable_const (μ := (volume : Measure unitInterval)) 1) continuous_subtype_val
      ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
      (((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)).prod (uniqueDiffOn_Icc zero_lt_one))
      (contDiffOn_zero.mpr hF) fun _ hp t ↦ ⟨hp, t.2⟩
  refine (contDiffOn_zero.mp hc).congr fun p _ ↦ ?_; simp only [one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← integral_subtype_comap measurableSet_Icc (F p)]; rfl

/-- Joint continuity of the radial rescaling map `((u, r), t) ↦ (u, t * r)`. -/
theorem continuousOn_scale_prod :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2)) ((Ici 0 ×ˢ Ici 0) ×ˢ Icc 0 1) :=
  ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.mul (continuous_snd.comp continuous_fst))).continuousOn

private lemma rpow_sq_eq {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast (x ^ p) 2, ← Real.rpow_mul hx, mul_comm]; norm_cast

private lemma rpow_add_two_eq {x p : ℝ} (hx : 0 < x) : x ^ p * x ^ 2 = x ^ (p + 2) := by
  rw [← Real.rpow_two, ← Real.rpow_add hx]

/-- Improper integrability and exact integral of `(a + s)^(-(1 + p))` on `(0, ∞)`. -/
theorem integrableOn_and_integral_rpow_Ioi {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun s ↦ (a + s) ^ (-(1 + p))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (a + s) ^ (-(1 + p)) = 1 / (p * a ^ p) := by
  let g : ℝ → ℝ := fun s ↦ -((a + s) ^ (-p) / p)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g ((a + s) ^ (-(1 + p))) s := fun s hs ↦ by
    have has : 0 < a + s := by linarith [mem_Ici.mp hs]
    refine ((((hasDerivAt_id s).const_add a).rpow_const (p := -p)
      (Or.inl has.ne')).div_const p |>.neg).congr_deriv ?_
    dsimp only [id_eq]; rw [show -p - 1 = -(1 + p) from by ring]; field_simp [hp.ne']
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (a + s) ^ (-(1 + p)) :=
    fun s hs ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _
  have htend : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (((tendsto_rpow_neg_atTop hp).comp
      (tendsto_const_nhds.add_atTop tendsto_id)).div_const p).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
  simp only [g, add_zero, zero_sub, neg_neg, Real.rpow_neg ha.le]; field_simp [hp.ne']

/-- Exact integral of `(a + s)^q` on `[0, r]` for `a > 0`, `q ≠ -1`. -/
theorem integral_one_add_rpow_neg {a q r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hq : q ≠ -1) :
    ∫ s in (0 : ℝ)..r, (a + s) ^ q = ((a + r) ^ (q + 1) - a ^ (q + 1)) / (q + 1) := by
  have h0not : (0 : ℝ) ∉ uIcc (a + 0) (a + r) := by
    rw [uIcc_of_le (by linarith)]; intro h0; linarith [h0.1]
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x ^ q) a,
    integral_rpow (Or.inr ⟨hq, h0not⟩), add_zero]

/-- Radial average decay bound in the weighted continuous space `Y`. -/
theorem abs_radialAvg_le_of_inSpaceY {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceY ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |radialAvg (h u) r| ≤ yNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) := by
  have h1e := sub_pos.mpr hε₁; have hu1 : 0 < 1 + u := by linarith
  have hur : 0 < 1 + u + r := by linarith
  have hurp := Real.rpow_pos_of_pos hur ε; have hyn := yNorm_nonneg ε h
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [radialAvg_zero]; exact (abs_apply_le_of_inSpaceY hh hu le_rfl).trans <|
      div_le_div_of_nonneg_left hyn (mul_pos h1e hurp)
        (mul_le_of_le_one_left hurp.le (by linarith))
  · rw [radialAvg_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos]
    have hcont : ContinuousOn (h u) (Ici 0) := ((inSpaceY_iff ε h).mp hh).1.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hu, hs⟩
    have hdom : ContinuousOn (fun s : ℝ ↦ yNorm ε h * (1 + u + s) ^ (-ε)) (Icc 0 r) :=
      continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))
    have hftc : ∫ s in (0 : ℝ)..r, (1 + u + s) ^ (-ε) =
        ((1 + u + r) ^ (1 - ε) - (1 + u) ^ (1 - ε)) / (1 - ε) := by
      simpa [show -ε + 1 = 1 - ε from by ring] using
        integral_one_add_rpow_neg hu1 hr_pos.le (by linarith : -ε ≠ -1)
    have hint_le : |∫ s in (0 : ℝ)..r, h u s| ≤
        yNorm ε h * (((1 + u + r) ^ (1 - ε) - (1 + u) ^ (1 - ε)) / (1 - ε)) := by
      refine ((intervalIntegral.abs_integral_le_integral_abs hr_pos.le).trans <|
        intervalIntegral.integral_mono_on hr_pos.le
          ((hcont.norm.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
          (hdom.intervalIntegrable_of_Icc hr_pos.le) fun s hs ↦ by
            rw [Real.rpow_neg (by linarith [hs.1]), ← div_eq_mul_inv]
            exact abs_apply_le_of_inSpaceY hh hu hs.1).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, hftc]
    have hpow_diff : (1 + u + r) ^ (1 - ε) - (1 + u) ^ (1 - ε) ≤ r / (1 + u + r) ^ ε := by
      rw [le_div_iff₀ hurp, sub_mul]
      have h1 : (1 + u + r) ^ (1 - ε) * (1 + u + r) ^ ε = 1 + u + r := by
        rw [← Real.rpow_add hur, sub_add_cancel, Real.rpow_one]
      have h1u : 1 + u = (1 + u) ^ (1 - ε) * (1 + u) ^ ε := by
        rw [← Real.rpow_add hu1, sub_add_cancel, Real.rpow_one]
      have h2 : 1 + u ≤ (1 + u) ^ (1 - ε) * (1 + u + r) ^ ε := h1u.le.trans <|
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu1.le (by linarith) hε₀.le)
          (Real.rpow_nonneg hu1.le _)
      linarith
    exact (div_le_div_of_nonneg_right hint_le hr_pos.le).trans <|
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hpow_diff h1e.le) hyn) hr_pos.le).trans_eq
          (by field_simp [hr_pos.ne', h1e.ne'])

/-- Radial average decay bound in the weighted `C¹` space `X`. -/
theorem abs_radialAvg_le_of_inSpaceX {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |radialAvg (h u) r| ≤ xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) :=
  (abs_radialAvg_le_of_inSpaceY hε₀ hε₁ hh.inSpaceY hu hr).trans <| div_le_div_of_nonneg_right
    (yNorm_le_xNorm hh) (mul_nonneg (sub_pos.mpr hε₁).le (Real.rpow_nonneg (by linarith) ε))

private lemma sub_radialAvg_eq_mul_integral {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hr : 0 ≤ r) :
    f r - radialAvg f r = r * ∫ t in (0 : ℝ)..1, t * derivWithin f (Ici 0) (t * r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hd1 := (hasDerivWithinAt_radialAvg_Ici hf hr).derivWithin (uniqueDiffOn_Ici 0 r hr)
    have hd2 := (hasDerivWithinAt_radialAvg_eq_integral hf hr).derivWithin
      (uniqueDiffOn_Ici 0 r hr)
    simp only [hr_pos.ne', ↓reduceIte] at hd1
    linarith [(div_eq_iff hr_pos.ne').mp (hd1.symm.trans hd2)]

private lemma abs_sub_radialAvg_le_half {ε : ℝ} (hε₀ : 0 < ε)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |h u r - radialAvg (h u) r| ≤ xNorm ε h * r / (2 * (1 + u) ^ (1 + ε)) := by
  have hslice := contDiffOn_slice_of_inSpaceX hh hu
  rw [sub_radialAvg_eq_mul_integral hslice hr, abs_mul, abs_of_nonneg hr]
  have hd_cont := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hslice).2
  have h1 := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
    intervalIntegral.integral_mono_on zero_le_one
      (((continuousOn_id.mul (hd_cont.comp (continuous_id.mul continuous_const).continuousOn
        fun _ (ht : _ ∈ Icc 0 1) ↦ mul_nonneg ht.1 hr)).norm).intervalIntegrable_of_Icc
          zero_le_one)
      ((continuousOn_id.mul (continuousOn_const (c := xNorm ε h / (1 + u) ^ (1 + ε)))
        ).intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun t ht ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, id_eq]
        rw [abs_mul, abs_of_nonneg ht.1]; have hu1 : 0 < 1 + u := by linarith
        exact mul_le_mul_of_nonneg_left ((abs_derivWithin_le_of_inSpaceX hh hu
          (mul_nonneg ht.1 hr)).trans <| div_le_div_of_nonneg_left (xNorm_nonneg ε h)
          (Real.rpow_pos_of_pos hu1 _) (Real.rpow_le_rpow hu1.le (by nlinarith [ht.1])
            (by linarith))) ht.1
  dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] at h1
  rw [intervalIntegral.integral_mul_const, integral_id] at h1
  exact (mul_le_mul_of_nonneg_left (by simpa using h1) hr).trans_eq (by ring)

/-- Two-regime deviation bound for `h - radialAvg h` (`0 ≤ r ≤ 1 + u` vs `r ≥ 1 + u`). -/
theorem abs_sub_radialAvg_le_two_regime {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    (r ≤ 1 + u → |h u r - radialAvg (h u) r| ≤
        estC ε * xNorm ε h * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) ∧
    (1 + u ≤ r → |h u r - radialAvg (h u) r| ≤
        estC ε * xNorm ε h * r / (1 + u + r) ^ (1 + ε)) := by
  have hx0 := xNorm_nonneg ε h
  have hu1 : 0 < 1 + u := by linarith
  have hur : 0 < 1 + u + r := by linarith
  have h1e := sub_pos.mpr hε₁
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have hsq : (1 + u + r) ^ 2 ≤ 4 * ((1 + u) ^ (1 + ε) * (1 + u) ^ (1 - ε)) := by
      rw [← Real.rpow_add hu1, show (1 + ε) + (1 - ε) = (2 : ℝ) from by ring, Real.rpow_two]
      nlinarith
    have hc := twenty_le_estC hε₀ hε₁
    have := Real.rpow_pos_of_pos hu1 (1 + ε); have := Real.rpow_pos_of_pos hu1 (1 - ε)
    refine (abs_sub_radialAvg_le_half hε₀ hh hu hr).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hx0 hr)
    have : 0 ≤ xNorm ε h * r * (1 + u) ^ (1 - ε) * (2 * (1 + u) ^ (1 + ε)) := by positivity
    nlinarith
  · have h1r := Real.rpow_pos_of_pos hur ε
    have htri : |h u r - radialAvg (h u) r| ≤ 2 * xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) := by
      have h1 : |h u r - radialAvg (h u) r| ≤ |h u r| + |radialAvg (h u) r| := by
        simpa using abs_sub_le (h u r) 0 (radialAvg (h u) r)
      have hb1 := (abs_apply_le_of_inSpaceX hh hu hr).trans <| div_le_div_of_nonneg_left hx0
        (mul_pos h1e h1r) (mul_le_of_le_one_left h1r.le (by linarith))
      linarith [abs_radialAvg_le_of_inSpaceX hε₀ hε₁ hh hu hr,
        show xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) + xNorm ε h /
          ((1 - ε) * (1 + u + r) ^ ε) = 2 * xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) from by ring]
    have hc_ge : 4 ≤ estC ε * (1 - ε) := by rw [estC_def]; field_simp [h1e.ne', hε₀.ne']; linarith
    refine htri.trans ?_
    rw [show (1 + u + r) ^ (1 + ε) = (1 + u + r) * (1 + u + r) ^ ε from by
        rw [Real.rpow_add hur, Real.rpow_one, mul_comm],
      div_le_div_iff₀ (mul_pos h1e h1r) (mul_pos hur h1r)]
    have : 0 ≤ xNorm ε h * (1 + u + r) ^ ε := mul_nonneg hx0 h1r.le
    have : 0 ≤ xNorm ε h * r * (1 + u + r) ^ ε := by positivity
    nlinarith

/-- Uniform radial deviation bound `|h u r - radialAvg (h u) r| ≤ c x r / (1 + u + r)^(1 + ε)`. -/
theorem abs_sub_radialAvg_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |h u r - radialAvg (h u) r| ≤ estC ε * xNorm ε h * r / (1 + u + r) ^ (1 + ε) := by
  obtain ⟨h1, h2⟩ := abs_sub_radialAvg_le_two_regime hε₀ hε₁ hh hu hr
  rcases le_total r (1 + u) with hle | hge
  · have hu1 : 0 < 1 + u := by linarith
    have hur : 0 < 1 + u + r := by linarith
    have hc : 0 ≤ estC ε * xNorm ε h * r := by
      have := (estC_pos hε₀ hε₁).le; have := xNorm_nonneg ε h; positivity
    have hpow := Real.rpow_le_rpow hu1.le (by linarith : 1 + u ≤ 1 + u + r) (sub_pos.mpr hε₁).le
    have hsq : (1 + u + r) ^ (1 - ε) * (1 + u + r) ^ (1 + ε) = (1 + u + r) ^ 2 := by
      rw [← Real.rpow_add hur, show (1 - ε) + (1 + ε) = (2 : ℝ) from by ring, Real.rpow_two]
    refine (h1 hle).trans ?_; rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hur _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc)
      (by positivity)).trans_eq (by linear_combination estC ε * xNorm ε h * r * hsq)
  · exact h2 hge

/-- Joint continuity of `∂_r h(u, r)` on `[0, ∞) × [0, ∞)` for `h ∈ X`. -/
theorem continuousOn_derivWithin_slice {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (h p.1) (Ici 0) p.2) (Ici 0 ×ˢ Ici 0) := by
  refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
    (hh.1.fderivWithin ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
      (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn).congr fun p hp ↦ ?_
  have hdf := (hh.1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have h2 := (hdf.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt
    (fun r' (hr' : r' ∈ Ici 0) ↦ (⟨hp.1, hr'⟩ : (p.1, r') ∈ Ici 0 ×ˢ Ici 0))
      ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 p.2 hp.2)
  simpa [Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply] using h2

/-- Integral representation `(h u r - radialAvg (h u) r) / r = ∫₀¹ t ∂_r h(u, t r) dt`. -/
noncomputable def radialSlope (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * derivWithin (h u) (Ici 0) (t * r)

/-- Defining equation for `radialSlope`. -/
theorem radialSlope_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    radialSlope h u r = ∫ t in (0 : ℝ)..1, t * derivWithin (h u) (Ici 0) (t * r) := by
  rw [radialSlope]

/-- Joint continuity of `radialSlope h` on `[0, ∞) × [0, ∞)` for `h ∈ X`. -/
theorem continuousOn_radialSlope {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (uncurry (radialSlope h)) (Ici 0 ×ˢ Ici 0) :=
  continuousOn_unit_param_integral (fun p t ↦ t * derivWithin (h p.1) (Ici 0) (t * p.2)) <|
    continuousOn_snd.mul ((continuousOn_derivWithin_slice hh).comp continuousOn_scale_prod
      fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩)

private lemma metricIntegrand_eq_mul_radialSlope_sq {ε : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    metricIntegrand h u r = r * (radialSlope h u r) ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [metricIntegrand_def]
  · rw [metricIntegrand_def, divRadius_of_ne_zero hr_pos.ne',
      sub_radialAvg_eq_mul_integral (contDiffOn_slice_of_inSpaceX hh hu) hr, radialSlope]
    field_simp [hr_pos.ne']

private lemma continuousOn_metricIntegrand {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (uncurry (metricIntegrand h)) (Ici 0 ×ˢ Ici 0) :=
  (continuousOn_snd.mul ((continuousOn_radialSlope hh).pow 2)).congr
    fun _ hp ↦ metricIntegrand_eq_mul_radialSlope_sq hh hp.1 hp.2

private lemma metricIntegrand_le_dom {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    metricIntegrand h u s ≤ estC ε ^ 2 * xNorm ε h ^ 2 * (1 + u + s) ^ (-(1 + 2 * ε)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp only [metricIntegrand_def, divRadius_zero]; positivity
  · rw [metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne']
    have hsq : (h u s - radialAvg (h u) s) ^ 2 ≤
        (estC ε * xNorm ε h * s / (1 + u + s) ^ (1 + ε)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_radialAvg_le hε₀ hε₁ hh hu hs) 2
    have hus : 0 < 1 + u + s := by linarith
    have hpow2 : ((1 + u + s) ^ (1 + ε)) ^ 2 = (1 + u + s) ^ (2 + 2 * ε) := by
      rw [rpow_sq_eq hus.le]; congr 1; ring
    have h1 : (h u s - radialAvg (h u) s) ^ 2 / s ≤
        estC ε ^ 2 * xNorm ε h ^ 2 * s / (1 + u + s) ^ (2 + 2 * ε) :=
      (div_le_div_of_nonneg_right hsq hs_pos.le).trans_eq
        (by rw [div_pow, hpow2]; field_simp [hs_pos.ne'])
    have hle_s := div_le_div_of_nonneg_right
      (by gcongr; linarith : estC ε ^ 2 * xNorm ε h ^ 2 * s ≤
        estC ε ^ 2 * xNorm ε h ^ 2 * (1 + u + s)) (by positivity : 0 ≤ (1 + u + s) ^ (2 + 2 * ε))
    refine h1.trans (hle_s.trans_eq ?_)
    rw [show 2 + 2 * ε = 1 + (1 + 2 * ε) from by ring, Real.rpow_add hus, Real.rpow_one,
      Real.rpow_neg hus.le]; field_simp [hus.ne']

/-- For `0 < ε < 1` and `h ∈ X`, `metricIntegrand h u` is integrable on `(0, ∞)` for `u ≥ 0`. -/
theorem integrableOn_metricIntegrand_of_inSpaceX {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (metricIntegrand h u) (Ioi 0) := by
  have hdom := ((integrableOn_and_integral_rpow_Ioi (by linarith : 0 < 1 + u)
    (by positivity : 0 < 2 * ε)).1).const_mul (estC ε ^ 2 * xNorm ε h ^ 2)
  have hcont : ContinuousOn (metricIntegrand h u) (Ioi 0) :=
    (continuousOn_metricIntegrand hh).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨hu, (mem_Ioi.mp hs).le⟩
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) <|
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
  have hs0 := (mem_Ioi.mp hs).le
  rw [Real.norm_of_nonneg (by rw [metricIntegrand_eq_mul_radialSlope_sq hh hu hs0]; positivity)]
  exact metricIntegrand_le_dom hε₀ hε₁ hh hu hs0

/-- Uniform positive lower bound `metricG h u r ≥ estK ε (xNorm ε h)` on `[0, ∞) × [0, ∞)`. -/
theorem metricG_ge_estK {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    estK ε (xNorm ε h) ≤ metricG h u r := by
  have hint := integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu
  refine (?_ : estK ε (xNorm ε h) ≤ metricG h u 0).trans
    (monotoneOn_metricG hint self_mem_Ici hr hr)
  rw [estK_def, metricG_def, Real.exp_le_exp]
  have hdom := integrableOn_and_integral_rpow_Ioi (by linarith : 0 < 1 + u)
    (by positivity : 0 < 2 * ε)
  have hint_le := setIntegral_mono_on hint (hdom.1.const_mul _) measurableSet_Ioi
    fun s hs ↦ metricIntegrand_le_dom hε₀ hε₁ hh hu (mem_Ioi.mp hs).le
  rw [integral_const_mul, hdom.2] at hint_le
  have hu_pow : 1 ≤ (1 + u) ^ (2 * ε) := Real.one_le_rpow (by linarith) (by positivity)
  have htot : ∫ s in Ioi (0 : ℝ), metricIntegrand h u s ≤ estC ε ^ 2 * xNorm ε h ^ 2 / (2 * ε) :=
    (hint_le.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos hε₀) (by nlinarith))
      (by positivity))).trans_eq (by ring)
  nlinarith [Real.pi_pos, show -4 * Real.pi * (estC ε ^ 2 * xNorm ε h ^ 2 / (2 * ε)) =
    -2 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 / ε by field_simp [hε₀.ne']; ring]

/-- Uniform positive lower bound `metricQ h u r ≥ estK ε (xNorm ε h)` on `[0, ∞) × [0, ∞)`. -/
theorem metricQ_ge_estK {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    estK ε (xNorm ε h) ≤ metricQ h u r := by
  rw [metricQ_def]; rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [radialAvg_zero]; exact metricG_ge_estK hε₀ hε₁ hh hu le_rfl
  · rw [radialAvg_of_ne_zero hr_pos.ne', le_div_iff₀ hr_pos]
    have hint := integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu
    simpa [mul_comm] using intervalIntegral.integral_mono_on hr
      (intervalIntegrable_const (μ := volume)) (((monotoneOn_metricG hint).mono
        (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable)
      fun s hs ↦ metricG_ge_estK hε₀ hε₁ hh hu hs.1

private lemma setIntegral_Ioi_eq_sub_intervalIntegral {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hint : IntegrableOn f (Ioi 0)) :
    ∫ s in Ioi r, f s = (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..r, f s := by
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hr))
  rw [Ioc_union_Ioi_eq_Ioi hr, ← intervalIntegral.integral_of_le hr] at hsplit; linarith

/-- Joint continuity of `metricG h` on `[0, ∞) × [0, ∞)` for `h ∈ X`. -/
theorem continuousOn_metricG {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (uncurry (metricG h)) (Ici 0 ×ˢ Ici 0) := by
  have hI0 : ContinuousOn (fun u : ℝ ↦ ∫ s in Ioi (0 : ℝ), metricIntegrand h u s) (Ici 0) := by
    refine continuousOn_of_dominated
      (fun u hu ↦ (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu).aestronglyMeasurable)
      (fun u (hu : 0 ≤ u) ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
      (((integrableOn_and_integral_rpow_Ioi zero_lt_one (by positivity : 0 < 2 * ε)).1).const_mul
        (estC ε ^ 2 * xNorm ε h ^ 2))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        (continuousOn_metricIntegrand hh).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun u hu ↦ ⟨hu, (mem_Ioi.mp hs).le⟩)
    have hs0 := (mem_Ioi.mp hs).le
    rw [Real.norm_of_nonneg (by rw [metricIntegrand_eq_mul_radialSlope_sq hh hu hs0]; positivity)]
    refine (metricIntegrand_le_dom hε₀ hε₁ hh hu hs0).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
  have hIr : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, metricIntegrand h p.1 s)
      (Ici 0 ×ˢ Ici 0) := by
    refine (continuousOn_snd.mul <| continuousOn_unit_param_integral
      (fun p t ↦ metricIntegrand h p.1 (t * p.2)) ((continuousOn_metricIntegrand hh).comp
        continuousOn_scale_prod fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩)).congr
        fun p (hp : p ∈ Ici 0 ×ˢ Ici 0) ↦ ?_
    rcases eq_or_lt_of_le hp.2 with h0 | hr_pos
    · simp [← h0]
    · have havg := radialAvg_eq_integral_unit hr_pos ((continuousOn_metricIntegrand hh).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hp.1, hs.1⟩)
      rw [radialAvg_of_ne_zero hr_pos.ne'] at havg
      exact ((div_eq_iff hr_pos.ne').mp havg).trans (mul_comm _ _)
  exact (Real.continuous_exp.comp_continuousOn <| (continuousOn_const (c := -4 * Real.pi)).mul
      ((hI0.comp continuous_fst.continuousOn fun _ (hp : _ ∈ Ici 0 ×ˢ Ici 0) ↦ hp.1).sub hIr)
    ).congr fun p (hp : p ∈ Ici 0 ×ˢ Ici 0) ↦ by
      simp only [uncurry, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
      rw [metricG_def, setIntegral_Ioi_eq_sub_intervalIntegral hp.2
        (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hp.1)]

private lemma hasDerivWithinAt_metricG_Ici {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    HasDerivWithinAt (metricG h u)
      (4 * Real.pi * metricIntegrand h u r * metricG h u r) (Ici 0) r := by
  have hint := integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu
  have hf_cont : ContinuousOn (metricIntegrand h u) (Ici 0) :=
    (continuousOn_metricIntegrand hh).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨hu, hs⟩
  have hprim : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, metricIntegrand h u τ)
      (metricIntegrand h u r) (Ici 0) r := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := ext fun x ↦ by simp [lt_iff_le_and_ne, eq_comm]
      rw [hasDerivWithinAt_iff_tendsto_slope, hIoi, ← radialAvg_zero (metricIntegrand h u)]
      refine ((continuousOn_radialAvg_Ici hf_cont 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
          simp [slope_def_field, radialAvg_of_ne_zero hs.ne'])
    · exact (intervalIntegral.integral_hasDerivAt_right
        ((hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr_pos.le)
        ((hf_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
          isOpen_Ioo r ⟨hr_pos, lt_add_one r⟩)
        (hf_cont.continuousAt (Ici_mem_nhds hr_pos))).hasDerivWithinAt
  have hexp := (((hasDerivWithinAt_const r (Ici 0)
    (∫ s in Ioi (0 : ℝ), metricIntegrand h u s)).sub hprim).const_mul (-4 * Real.pi)).exp
  dsimp only [Pi.sub_apply] at hexp
  rw [show Real.exp (-4 * Real.pi * ((∫ s in Ioi (0 : ℝ), metricIntegrand h u s) -
      ∫ τ in (0 : ℝ)..r, metricIntegrand h u τ)) * (-4 * Real.pi * (0 - metricIntegrand h u r)) =
      4 * Real.pi * metricIntegrand h u r * metricG h u r from by
        rw [metricG_def, setIntegral_Ioi_eq_sub_intervalIntegral hr hint]; ring] at hexp
  exact hexp.congr_of_mem (fun s hs ↦ by
    rw [metricG_def, setIntegral_Ioi_eq_sub_intervalIntegral hs hint]) hr

/-- `C¹` regularity of `metricG h u` on `[0, ∞)` for `h ∈ X`. -/
theorem contDiffOn_metricG_Ici {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    ContDiffOn ℝ 1 (metricG h u) (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun r hr ↦ (hasDerivWithinAt_metricG_Ici hε₀ hε₁ hh hu hr).differentiableWithinAt, ?_⟩
  have hf_c := (continuousOn_metricIntegrand hh).comp
    (continuous_const.prodMk continuous_id).continuousOn (s := Ici 0) fun _ hs ↦ ⟨hu, hs⟩
  have hg_c := (continuousOn_metricG hε₀ hε₁ hh).comp
    (continuous_const.prodMk continuous_id).continuousOn (s := Ici 0) fun _ hs ↦ ⟨hu, hs⟩
  exact ((continuousOn_const.mul hf_c).mul hg_c).congr fun r hr ↦
    (hasDerivWithinAt_metricG_Ici hε₀ hε₁ hh hu hr).derivWithin (uniqueDiffOn_Ici 0 r hr)

/-- Two-regime bound on the metric deviation `metricG h u r - metricQ h u r`. -/
theorem metricG_sub_metricQ_le_two_regime {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    (r ≤ 1 + u → metricG h u r - metricQ h u r ≤
      estC1 ε * xNorm ε h ^ 2 * r ^ 2 / ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3)) ∧
    (1 + u ≤ r → metricG h u r - metricQ h u r ≤
      estC1 ε * xNorm ε h ^ 2 * r / ((1 + u) ^ (2 * ε) * (1 + u + r))) := by
  have hg_c1 := contDiffOn_metricG_Ici hε₀ hε₁ hh hu
  have hu1 : 0 < 1 + u := by linarith
  have hur : 0 < 1 + u + r := by linarith
  have hpi := Real.pi_pos.le; refine ⟨fun hle ↦ ?_, fun _ ↦ ?_⟩
  · rw [metricQ_def, sub_radialAvg_eq_mul_integral hg_c1 hr]
    have hd_b : ∀ s ≥ 0, derivWithin (metricG h u) (Ici 0) s ≤
        Real.pi * xNorm ε h ^ 2 * s / (1 + u) ^ (2 + 2 * ε) := fun s hs ↦ by
      rw [(hasDerivWithinAt_metricG_Ici hε₀ hε₁ hh hu hs).derivWithin (uniqueDiffOn_Ici 0 s hs)]
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp [metricIntegrand_def]
      · rw [metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne']
        have hsq : (h u s - radialAvg (h u) s) ^ 2 ≤
            (xNorm ε h * s / (2 * (1 + u) ^ (1 + ε))) ^ 2 :=
          sq_abs (h u s - radialAvg (h u) s) ▸
            pow_le_pow_left₀ (abs_nonneg _) (abs_sub_radialAvg_le_half hε₀ hh hu hs) 2
        have := metricG_le_one h u hs; have := (metricG_pos h u s).le
        have hp : ((1 + u) ^ (1 + ε)) ^ 2 = (1 + u) ^ (2 + 2 * ε) := by
          rw [rpow_sq_eq hu1.le]; congr 1; ring
        exact (by gcongr : 4 * Real.pi * ((h u s - radialAvg (h u) s) ^ 2 / s) * metricG h u s ≤
          4 * Real.pi * ((xNorm ε h * s / (2 * (1 + u) ^ (1 + ε))) ^ 2 / s) * 1).trans_eq
          (by rw [div_pow, mul_pow, mul_pow, hp]; field_simp [hs_pos.ne']; ring)
    have hd_c := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hg_c1).2
    have hconst : ContinuousOn (fun t : ℝ ↦
        t ^ 2 * (Real.pi * xNorm ε h ^ 2 * r / (1 + u) ^ (2 + 2 * ε))) (Icc 0 1) :=
      (continuous_id.pow 2).continuousOn.mul continuousOn_const
    have hint_le := intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_id.mul (hd_c.comp (continuous_id.mul continuous_const).continuousOn
        fun _ (ht : _ ∈ Icc 0 1) ↦ mul_nonneg ht.1 hr)).intervalIntegrable_of_Icc zero_le_one)
      (hconst.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun t ht ↦
        (mul_le_mul_of_nonneg_left (hd_b (t * r) (mul_nonneg ht.1 hr)) ht.1).trans_eq (by ring)
    rw [intervalIntegral.integral_mul_const, integral_pow 2] at hint_le
    refine ((mul_le_mul_of_nonneg_left hint_le hr).trans_eq (by push_cast; ring : _ =
      Real.pi * xNorm ε h ^ 2 * r ^ 2 / (3 * (1 + u) ^ (2 + 2 * ε)))).trans ?_
    have hpe : (1 + u) ^ (2 * ε - 1) * (1 + u) ^ 3 = (1 + u) ^ (2 + 2 * ε) := by
      rw [← Real.rpow_natCast (1 + u) 3, ← Real.rpow_add hu1]; congr 1; push_cast; ring
    have hur3 : (1 + u + r) ^ 3 ≤ 8 * (1 + u) ^ 3 :=
      (pow_le_pow_left₀ hur.le (by linarith : 1 + u + r ≤ 2 * (1 + u)) 3).trans_eq (by ring)
    have hc1 : 8 * Real.pi / 3 ≤ estC1 ε := by
      rw [estC1_def, le_div_iff₀ hε₀]; have := twenty_le_estC hε₀ hε₁
      nlinarith [Real.pi_pos, show 400 ≤ estC ε ^ 2 by nlinarith]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.pi * xNorm ε h ^ 2 * r ^ 2 * ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3)
        ≤ Real.pi * xNorm ε h ^ 2 * r ^ 2 * ((1 + u) ^ (2 * ε - 1) * (8 * (1 + u) ^ 3)) := by
          gcongr
      _ = (8 * Real.pi / 3) * xNorm ε h ^ 2 * r ^ 2 * (3 * (1 + u) ^ (2 + 2 * ε)) := by
          linear_combination (8 * Real.pi * xNorm ε h ^ 2 * r ^ 2) * hpe
      _ ≤ estC1 ε * xNorm ε h ^ 2 * r ^ 2 * (3 * (1 + u) ^ (2 + 2 * ε)) := by gcongr
  · have hint := integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu
    have hq_ge : metricG h u 0 ≤ metricQ h u r := by
      rw [metricQ_def]; rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp
      · rw [radialAvg_of_ne_zero hr_pos.ne', le_div_iff₀ hr_pos]
        simpa [mul_comm] using intervalIntegral.integral_mono_on hr
          (intervalIntegrable_const (μ := volume)) (((monotoneOn_metricG hint).mono
            (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable)
          fun s hs ↦ monotoneOn_metricG hint self_mem_Ici hs.1 hs.1
    have hf_c : ContinuousOn (fun s ↦ 4 * Real.pi * metricIntegrand h u s * metricG h u s)
        (Icc 0 r) := ((continuousOn_const.mul ((continuousOn_metricIntegrand hh).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hu, hs⟩)).mul
      hg_c1.continuousOn).mono Icc_subset_Ici_self
    have hftc_g : metricG h u r - metricG h u 0 =
        ∫ s in (0 : ℝ)..r, 4 * Real.pi * metricIntegrand h u s * metricG h u s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr (hg_c1.continuousOn.mono
        Icc_subset_Ici_self) (fun s hs ↦ (hasDerivWithinAt_metricG_Ici hε₀ hε₁ hh hu hs.1.le
          ).hasDerivAt (Ici_mem_nhds hs.1)) (hf_c.intervalIntegrable_of_Icc hr)).symm
    have hdom_c : ContinuousOn (fun s : ℝ ↦ 4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 *
        (1 + u + s) ^ (-(1 + 2 * ε))) (Icc 0 r) :=
      continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))
    have hd_dom : ∫ s in (0 : ℝ)..r, 4 * Real.pi * metricIntegrand h u s * metricG h u s ≤
        4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 *
          (((1 + u) ^ (-(2 * ε)) - (1 + u + r) ^ (-(2 * ε))) / (2 * ε)) := by
      have hftc : ∫ s in (0 : ℝ)..r, (1 + u + s) ^ (-(1 + 2 * ε)) =
          ((1 + u + r) ^ (-(2 * ε)) - (1 + u) ^ (-(2 * ε))) / (-(2 * ε)) := by
        simpa [show -(1 + 2 * ε) + 1 = -(2 * ε) from by ring] using
          integral_one_add_rpow_neg hu1 hr (by linarith : -(1 + 2 * ε) ≠ -1)
      have := (estC_pos hε₀ hε₁).le
      refine (intervalIntegral.integral_mono_on hr (hf_c.intervalIntegrable_of_Icc hr)
        (hdom_c.intervalIntegrable_of_Icc hr) fun s hs ↦ ?_).trans_eq ?_
      · have hg_nn := (metricG_pos h u s).le
        have hrpow_nn : 0 ≤ (1 + u + s) ^ (-(1 + 2 * ε)) := Real.rpow_nonneg (by linarith [hs.1]) _
        exact (mul_le_mul (mul_le_mul_of_nonneg_left
          (metricIntegrand_le_dom hε₀ hε₁ hh hu hs.1) (by positivity))
          (metricG_le_one h u hs.1) hg_nn (by positivity)).trans_eq (by ring)
      · rw [intervalIntegral.integral_const_mul, hftc]; ring
    let t : ℝ := (1 + u) / (1 + u + r); have ht_pos : 0 < t := div_pos hu1 hur
    have ht_le : t ≤ 1 := (div_le_one hur).mpr (by linarith)
    have ht_pow : t ^ 2 ≤ t ^ (2 * ε) :=
      Real.rpow_two t ▸ Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le (by linarith)
    have h1t : 2 * (1 - t) = 2 * r / (1 + u + r) := by dsimp [t]; field_simp [hur.ne']; ring
    have hdiv_le := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (1 - t)] :
      1 - t ^ (2 * ε) ≤ 2 * r / (1 + u + r)) (Real.rpow_nonneg hu1.le (2 * ε))
    have hlhs : (1 - t ^ (2 * ε)) / (1 + u) ^ (2 * ε) =
        ((1 + u) ^ (2 * ε))⁻¹ - ((1 + u + r) ^ (2 * ε))⁻¹ := by
      rw [show t ^ (2 * ε) = (1 + u) ^ (2 * ε) / (1 + u + r) ^ (2 * ε) from
        Real.div_rpow hu1.le hur.le (2 * ε)]
      field_simp [(Real.rpow_pos_of_pos hu1 (2 * ε)).ne', (Real.rpow_pos_of_pos hur (2 * ε)).ne']
    have hratio : (1 + u) ^ (-(2 * ε)) - (1 + u + r) ^ (-(2 * ε)) ≤
        2 * r / ((1 + u) ^ (2 * ε) * (1 + u + r)) := by
      rw [Real.rpow_neg hu1.le, Real.rpow_neg hur.le, ← hlhs]
      exact hdiv_le.trans_eq (by field_simp [hur.ne', (Real.rpow_pos_of_pos hu1 (2 * ε)).ne'])
    exact ((by linarith : metricG h u r - metricQ h u r ≤
        4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 *
          (((1 + u) ^ (-(2 * ε)) - (1 + u + r) ^ (-(2 * ε))) / (2 * ε))).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hratio (by positivity))
        (by positivity))).trans_eq (by rw [estC1_def]; field_simp [hε₀.ne'])

/-- Global bound `metricG h u r - metricQ h u r ≤ c₁ x² r / (1 + u)^(2ε + 1)`. -/
theorem metricG_sub_metricQ_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    metricG h u r - metricQ h u r ≤ estC1 ε * xNorm ε h ^ 2 * r / (1 + u) ^ (2 * ε + 1) := by
  obtain ⟨h1, h2⟩ := metricG_sub_metricQ_le_two_regime hε₀ hε₁ hh hu hr
  have hu1 : 0 < 1 + u := by linarith
  have hur : 0 < 1 + u + r := by linarith
  have := (estC1_pos hε₀ hε₁).le; rcases le_total r (1 + u) with hle | hge
  · refine (h1 hle).trans ?_
    have hpow : (1 + u) ^ (2 * ε + 1) ≤ (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 2 := by
      rw [show 2 * ε + 1 = (2 * ε - 1) + 2 from by ring, ← rpow_add_two_eq hu1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu1.le (by linarith) 2)
        (Real.rpow_nonneg hu1.le _)
    have hmul : estC1 ε * xNorm ε h ^ 2 * r ^ 2 * (1 + u) ^ (2 * ε + 1) ≤
        estC1 ε * xNorm ε h ^ 2 * r * ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3) := by
      have hnn : 0 ≤ estC1 ε * xNorm ε h ^ 2 * r * ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 2) :=
        by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ estC1 ε * xNorm ε h ^ 2 * r ^ 2)]
    rwa [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hu1 _)]
  · refine (h2 hge).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu1 _) ?_)
    rw [Real.rpow_add hu1, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hu1.le _)

/-- Slice identity `metricQ h u = radialAvg (metricG h u)`. -/
theorem metricQ_eq_radialAvg (h : ℝ → ℝ → ℝ) (u : ℝ) :
    metricQ h u = radialAvg (metricG h u) := funext (metricQ_def h u)

/-- Radial derivative `∂_r metricQ h u r = (metricG h u r - metricQ h u r) / r`. -/
theorem derivWithin_metricQ_eq_divRadius {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    derivWithin (metricQ h u) (Ici 0) r =
      divRadius (fun s ↦ metricG h u s - metricQ h u s) r := by
  have hd := hasDerivWithinAt_radialAvg_Ici (contDiffOn_metricG_Ici hε₀ hε₁ hh hu) hr
  rw [← metricQ_eq_radialAvg] at hd; rw [hd.derivWithin (uniqueDiffOn_Ici 0 r hr)]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [↓reduceIte, divRadius_zero]
    rw [(hasDerivWithinAt_metricG_Ici hε₀ hε₁ hh hu le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)]; simp [metricIntegrand_def]
  · simp [hr_pos.ne', divRadius_of_ne_zero hr_pos.ne']

/-- Auxiliary integral `∫₀¹ t² (radialSlope h u (t r))² metricG h u (t r) dt`. -/
noncomputable def metricQQuadIntegral (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ 2 * (radialSlope h u (t * r)) ^ 2 * metricG h u (t * r)

/-- Defining equation for `metricQQuadIntegral`. -/
theorem metricQQuadIntegral_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    metricQQuadIntegral h u r =
      ∫ t in (0 : ℝ)..1, t ^ 2 * (radialSlope h u (t * r)) ^ 2 * metricG h u (t * r) := by
  rw [metricQQuadIntegral]

/-- Joint continuity of `metricQQuadIntegral h` on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_metricQQuadIntegral {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (uncurry (metricQQuadIntegral h)) (Ici 0 ×ˢ Ici 0) :=
  continuousOn_unit_param_integral _ <|
    (((continuousOn_snd.pow 2).mul (((continuousOn_radialSlope hh).comp continuousOn_scale_prod
      fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩).pow 2)).mul
      ((continuousOn_metricG hε₀ hε₁ hh).comp continuousOn_scale_prod
        fun _ hq ↦ ⟨hq.1.1, mul_nonneg hq.2.1 hq.1.2⟩))

/-- Exact formula for `∂_r² metricQ h u r` on `[0, ∞) × [0, ∞)`. -/
noncomputable def metricQSecondDerivFormula (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  4 * Real.pi * (radialSlope h u r) ^ 2 * metricG h u r - 8 * Real.pi * metricQQuadIntegral h u r

/-- Defining equation for `metricQSecondDerivFormula`. -/
theorem metricQSecondDerivFormula_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    metricQSecondDerivFormula h u r =
      4 * Real.pi * (radialSlope h u r) ^ 2 * metricG h u r -
        8 * Real.pi * metricQQuadIntegral h u r := by
  rw [metricQSecondDerivFormula]

/-- Integral representation `∂_r metricQ h u r = 4π r * metricQQuadIntegral h u r`. -/
theorem derivWithin_metricQ_eq_integral {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    derivWithin (metricQ h u) (Ici 0) r = 4 * Real.pi * r * metricQQuadIntegral h u r := by
  have hd := hasDerivWithinAt_radialAvg_eq_integral (contDiffOn_metricG_Ici hε₀ hε₁ hh hu) hr
  rw [← metricQ_eq_radialAvg] at hd
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 r hr), metricQQuadIntegral,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht; have htr : 0 ≤ t * r := mul_nonneg ht.1 hr
  rw [(hasDerivWithinAt_metricG_Ici hε₀ hε₁ hh hu htr).derivWithin (uniqueDiffOn_Ici 0 _ htr),
    metricIntegrand_eq_mul_radialSlope_sq hh hu htr]; ring

/-- Joint continuity of `∂_r metricQ h` on `[0, ∞) × [0, ∞)` for `h ∈ X`. -/
theorem continuousOn_derivWithin_metricQ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (metricQ h p.1) (Ici 0) p.2) (Ici 0 ×ˢ Ici 0) :=
  ((continuousOn_const.mul continuousOn_snd).mul
    (continuousOn_metricQQuadIntegral hε₀ hε₁ hh)).congr fun _ hp ↦
      derivWithin_metricQ_eq_integral hε₀ hε₁ hh hp.1 hp.2

private lemma metricQQuadIntegral_eq_div_sq {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    4 * Real.pi * metricQQuadIntegral h u r = (metricG h u r - metricQ h u r) / r ^ 2 := by
  have hd1 := derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hu hr.le
  rw [divRadius_of_ne_zero hr.ne', derivWithin_metricQ_eq_integral hε₀ hε₁ hh hu hr.le] at hd1
  field_simp [hr.ne'] at hd1 ⊢; linarith

/-- Exact second radial derivative `HasDerivWithinAt` for `∂_r metricQ h u`. -/
theorem hasDerivWithinAt_derivWithin_metricQ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun r' ↦ derivWithin (metricQ h u) (Ici 0) r')
      (metricQSecondDerivFormula h u r) (Ici 0) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hIoi : Ici (0 : ℝ) \ ({0} : Set ℝ) = Ioi 0 :=
      ext fun x ↦ by simp [lt_iff_le_and_ne, eq_comm]
    rw [hasDerivWithinAt_iff_tendsto_slope, hIoi]
    have hJ_cont : ContinuousOn (metricQQuadIntegral h u) (Ici 0) :=
      ((continuousOn_metricQQuadIntegral hε₀ hε₁ hh).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨hu, hs⟩).congr
        fun _ _ ↦ rfl
    have hj0 : metricQQuadIntegral h u 0 = (1 / 3) * (radialSlope h u 0) ^ 2 * metricG h u 0 := by
      rw [metricQQuadIntegral]
      simp only [mul_zero, mul_assoc, intervalIntegral.integral_mul_const, integral_pow 2]
      norm_num
    rw [show metricQSecondDerivFormula h u 0 = 4 * Real.pi * metricQQuadIntegral h u 0 from by
      rw [metricQSecondDerivFormula, hj0]; ring]
    refine (tendsto_const_nhds.mul ((hJ_cont 0 self_mem_Ici).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self))).congr'
      (eventually_nhdsWithin_of_forall fun s (hs_pos : 0 < s) ↦ ?_)
    rw [slope_def_field, derivWithin_metricQ_eq_integral hε₀ hε₁ hh hu hs_pos.le,
      derivWithin_metricQ_eq_integral hε₀ hε₁ hh hu le_rfl]
    field_simp [hs_pos.ne']; ring
  · have hg_at := (hasDerivWithinAt_metricG_Ici hε₀ hε₁ hh hu hr_pos.le).hasDerivAt
      (Ici_mem_nhds hr_pos)
    have hq_at : HasDerivAt (metricQ h u) ((metricG h u r - metricQ h u r) / r) r := by
      rw [metricQ_eq_radialAvg]; simpa [← metricQ_def] using hasDerivAt_radialAvg_of_pos hr_pos
        (contDiffOn_metricG_Ici hε₀ hε₁ hh hu).continuousOn
    have hquot := (hg_at.sub hq_at).div (hasDerivAt_id r) hr_pos.ne'
    dsimp only [Pi.sub_apply, id_eq] at hquot
    have hgq := metricQQuadIntegral_eq_div_sq hε₀ hε₁ hh hu hr_pos
    have hval : ((4 * Real.pi * metricIntegrand h u r * metricG h u r -
        (metricG h u r - metricQ h u r) / r) * r - (metricG h u r - metricQ h u r) * 1) /
          r ^ 2 = metricQSecondDerivFormula h u r := by
      rw [metricIntegrand_eq_mul_radialSlope_sq hh hu hr_pos.le, metricQSecondDerivFormula]
      linear_combination 2 * hgq + (by field_simp [hr_pos.ne']; ring :
        ((4 * Real.pi * (r * radialSlope h u r ^ 2) * metricG h u r -
          (metricG h u r - metricQ h u r) / r) * r - (metricG h u r - metricQ h u r) * 1) /
          r ^ 2 = 4 * Real.pi * radialSlope h u r ^ 2 * metricG h u r -
            2 * ((metricG h u r - metricQ h u r) / r ^ 2))
    rw [hval] at hquot
    exact (hquot.congr_of_eventuallyEq <| eventually_of_mem (Ioi_mem_nhds hr_pos)
      fun s (hs_pos : 0 < s) ↦ by
        rw [derivWithin_metricQ_eq_divRadius hε₀ hε₁ hh hu hs_pos.le,
          divRadius_of_ne_zero hs_pos.ne']; rfl).hasDerivWithinAt

/-- Second radial derivative bound on `metricQ h u` (`\eqref{bg}`). -/
theorem abs_secondDeriv_metricQ_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |derivWithin (fun r' ↦ derivWithin (metricQ h u) (Ici 0) r') (Ici 0) r| ≤
      (2 * estC1 ε + 4 * Real.pi * estC ε ^ 2) * xNorm ε h ^ 2 /
        ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) := by
  have hu1 : 0 < 1 + u := by linarith
  have hpi := Real.pi_pos.le; have hc1 := (estC1_pos hε₀ hε₁).le
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [(hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hh hu le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl), metricQSecondDerivFormula]
    have hj0 : metricQQuadIntegral h u 0 = (1 / 3) * (radialSlope h u 0) ^ 2 * metricG h u 0 := by
      rw [metricQQuadIntegral]
      simp only [mul_zero, mul_assoc, intervalIntegral.integral_mul_const, integral_pow 2]
      norm_num
    have hsl0 : |radialSlope h u 0| ≤ xNorm ε h / (2 * (1 + u) ^ (1 + ε)) := by
      rw [radialSlope]; simp only [mul_zero, intervalIntegral.integral_mul_const, integral_id]
      have hd0 := abs_derivWithin_le_of_inSpaceX hh hu le_rfl; rw [add_zero] at hd0
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hd0 (by norm_num)).trans_eq (by norm_num; ring)
    have hsq0 : (radialSlope h u 0) ^ 2 ≤ xNorm ε h ^ 2 / (4 * (1 + u) ^ (2 * ε + 2)) := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hsl0 2).trans_eq
        (by rw [div_pow, mul_pow, rpow_sq_eq hu1.le]; norm_num; ring_nf)
    have hg0 := (metricG_pos h u 0).le; have hg1 := metricG_le_one h u le_rfl
    rw [hj0, show 4 * Real.pi * radialSlope h u 0 ^ 2 * metricG h u 0 -
        8 * Real.pi * (1 / 3 * radialSlope h u 0 ^ 2 * metricG h u 0) =
        (4 / 3 * Real.pi) * radialSlope h u 0 ^ 2 * metricG h u 0 from by ring,
      abs_of_nonneg (by positivity), add_zero,
      show (1 + u) ^ (2 * ε + 1) * (1 + u) = (1 + u) ^ (2 * ε + 2) from by
        rw [← Real.rpow_add_one hu1.ne']; ring_nf]
    have hc400 : 400 ≤ estC ε ^ 2 := by have := twenty_le_estC hε₀ hε₁; nlinarith
    have hmul : (4 / 3 * Real.pi) * radialSlope h u 0 ^ 2 * metricG h u 0 ≤
        (Real.pi / 3) * xNorm ε h ^ 2 / (1 + u) ^ (2 * ε + 2) :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left hsq0 (by positivity)) hg1 hg0
        (by positivity)).trans_eq (by ring_nf))
    exact hmul.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)) (Real.rpow_nonneg hu1.le _))
  · have hus : 0 < 1 + u + r := by linarith
    have hden0 : 0 < (1 + u) ^ (2 * ε + 1) * (1 + u + r) := by positivity
    have hgq := metricQQuadIntegral_eq_div_sq hε₀ hε₁ hh hu hr_pos
    have hsub : radialSlope h u r = (h u r - radialAvg (h u) r) / r := by
      have := sub_radialAvg_eq_mul_integral (contDiffOn_slice_of_inSpaceX hh hu) hr_pos.le
      rw [← radialSlope] at this; field_simp [hr_pos.ne']; linarith
    rw [(hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hh hu hr_pos.le).derivWithin
      (uniqueDiffOn_Ici 0 r hr_pos.le), metricQSecondDerivFormula, hsub,
      show 4 * Real.pi * ((h u r - radialAvg (h u) r) / r) ^ 2 * metricG h u r -
        8 * Real.pi * metricQQuadIntegral h u r = -2 * (metricG h u r - metricQ h u r) / r ^ 2 +
          4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r ^ 2 * metricG h u r from by
        linear_combination -2 * hgq + (by ring :
          4 * Real.pi * ((h u r - radialAvg (h u) r) / r) ^ 2 * metricG h u r -
            2 * ((metricG h u r - metricQ h u r) / r ^ 2) =
          -2 * (metricG h u r - metricQ h u r) / r ^ 2 +
            4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r ^ 2 * metricG h u r)]
    have hgq_nn : 0 ≤ metricG h u r - metricQ h u r := sub_nonneg.mpr (metricQ_le_metricG
      (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hh hu) hr_pos.le)
    have htri : |-2 * (metricG h u r - metricQ h u r) / r ^ 2 +
        4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r ^ 2 * metricG h u r| ≤
        2 * (metricG h u r - metricQ h u r) / r ^ 2 +
          4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [show -2 * (metricG h u r - metricQ h u r) / r ^ 2 =
          -(2 * (metricG h u r - metricQ h u r) / r ^ 2) from by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      · rw [abs_of_nonneg (by have := (metricG_pos h u r).le; positivity)]
        exact mul_le_of_le_one_right (by positivity) (metricG_le_one h u hr_pos.le)
    have ht1 : 2 * (metricG h u r - metricQ h u r) / r ^ 2 ≤
        2 * estC1 ε * xNorm ε h ^ 2 / ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) := by
      obtain ⟨h1, h2⟩ := metricG_sub_metricQ_le_two_regime hε₀ hε₁ hh hu hr_pos.le
      rcases le_total r (1 + u) with hle | hge
      · have hdiv : 2 * (metricG h u r - metricQ h u r) / r ^ 2 ≤
            2 * estC1 ε * xNorm ε h ^ 2 / ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 hle) zero_le_two)
            (sq_nonneg r)).trans_eq (by field_simp [hr_pos.ne'])
        refine hdiv.trans (div_le_div_of_nonneg_left (by positivity) hden0 ?_)
        rw [show (2 * ε + 1 : ℝ) = (2 * ε - 1) + 2 from by ring, ← rpow_add_two_eq hu1, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu1.le _)
        have hu2 : (1 + u) ^ 2 ≤ (1 + u + r) ^ 2 := pow_le_pow_left₀ hu1.le (by linarith) 2
        nlinarith [mul_le_mul_of_nonneg_right hu2 hus.le]
      · have hdiv : 2 * (metricG h u r - metricQ h u r) / r ^ 2 ≤
            2 * estC1 ε * xNorm ε h ^ 2 / ((1 + u) ^ (2 * ε) * r * (1 + u + r)) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h2 hge) zero_le_two)
            (sq_nonneg r)).trans_eq (by field_simp [hr_pos.ne'])
        refine hdiv.trans (div_le_div_of_nonneg_left (by positivity) hden0 ?_)
        rw [Real.rpow_add hu1, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hu1.le _)) hus.le
    have ht2 : 4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r ^ 2 ≤
        4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 / ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) := by
      obtain ⟨h1, h2⟩ := abs_sub_radialAvg_le_two_regime hε₀ hε₁ hh hu hr_pos.le
      have hc0 := (estC_pos hε₀ hε₁).le; rcases le_total r (1 + u) with hle | hge
      · have hsq : (h u r - radialAvg (h u) r) ^ 2 ≤
            (estC ε * xNorm ε h * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) ^ 2 :=
          sq_abs (h u r - radialAvg (h u) r) ▸ pow_le_pow_left₀ (abs_nonneg _) (h1 hle) 2
        have hd : 4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r ^ 2 ≤
            4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 * ((1 + u) ^ (1 - ε)) ^ 2 /
              (1 + u + r) ^ 4 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
            (sq_nonneg r)).trans_eq (by rw [div_pow]; field_simp [hr_pos.ne'])
        refine hd.trans ?_; rw [div_le_div_iff₀ (by positivity) hden0]
        have hp3 : ((1 + u) ^ (1 - ε)) ^ 2 * (1 + u) ^ (2 * ε + 1) = (1 + u) ^ 3 := by
          rw [rpow_sq_eq hu1.le, ← Real.rpow_add hu1, ← Real.rpow_natCast (1 + u) 3]
          congr 1; push_cast; ring
        have hu3 : (1 + u) ^ 3 ≤ (1 + u + r) ^ 3 := pow_le_pow_left₀ hu1.le (by linarith) 3
        calc 4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 * ((1 + u) ^ (1 - ε)) ^ 2 *
              ((1 + u) ^ (2 * ε + 1) * (1 + u + r))
            = 4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 * (1 + u) ^ 3 * (1 + u + r) := by
              linear_combination 4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 * (1 + u + r) * hp3
          _ ≤ 4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ 4 := by
              nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu3
                (by positivity : 0 ≤ 4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2)) hus.le]
      · have hsq : (h u r - radialAvg (h u) r) ^ 2 ≤
            (estC ε * xNorm ε h * r / (1 + u + r) ^ (1 + ε)) ^ 2 :=
          sq_abs (h u r - radialAvg (h u) r) ▸ pow_le_pow_left₀ (abs_nonneg _) (h2 hge) 2
        have hp2 : ((1 + u + r) ^ (1 + ε)) ^ 2 = (1 + u + r) ^ (2 * ε + 1) * (1 + u + r) := by
          rw [rpow_sq_eq hus.le, ← Real.rpow_add_one hus.ne']; congr 1; ring
        exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
          (sq_nonneg r)).trans_eq (by rw [div_pow, hp2]; field_simp [hr_pos.ne'])).trans
          (div_le_div_of_nonneg_left (by positivity) hden0 (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hu1.le (by linarith) (by positivity)) hus.le))
    linarith [show 2 * estC1 ε * xNorm ε h ^ 2 / ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) +
      4 * Real.pi * estC ε ^ 2 * xNorm ε h ^ 2 / ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) =
      (2 * estC1 ε + 4 * Real.pi * estC ε ^ 2) * xNorm ε h ^ 2 /
        ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) by ring]


end Papers.arxiv_2404_19493
