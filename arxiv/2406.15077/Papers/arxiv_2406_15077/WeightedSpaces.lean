module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Weighted Velocity Spaces, Carleman Entropy Control, and Integral Grönwall Bounds

Weighted-$L^p_s(\mathbb{R}^3)$ spaces, normalized initial velocity data, Carleman
negative-entropy control, and Fubini integral-equation Grönwall inequalities formalized under
standard Lean axioms for the spatially homogeneous inelastic Boltzmann equation
(`arXiv:2406.15077v2`).

## Main declarations

- **Weighted norms & Carleman control**: `japaneseWeight`, `MemWeightedLp`, `weightedLpNorm`,
  `IsNormalizedInitialDatum`, `boltzmannEntropy`, `integrable_exp_neg_norm_sq_div_four`,
  `carlemanNegEntropyConst`, `integrable_negPart_mul_log_of_integrable_norm_sq`,
  `integrable_mul_log_of_memWeightedLp_top`.
- **Integral Grönwall bounds**: `gronwall_exp_integral_le_of_integral_ineq`,
  `gronwall_sup_div_add_init_of_integral_ineq`, `gronwall_le_const_add_init_of_integral_ineq`.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`): Section 1.1 (lines 296–312)
  and Section 1.4.2 (`\label{initial contidion}`–`\label{def_H0}`, lines 434–450).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_15077

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Weighted Norms, Normalized Initial Data & Carleman Negative-Entropy Control -/

section WeightedLpAndEntropy

section JapaneseWeight
variable (s : ℝ) (v : EuclideanSpace ℝ (Fin 3))

/-- Japanese-bracket velocity weight `(1 + ‖v‖ ^ 2) ^ (s / 2)` on `ℝ³`. -/
def japaneseWeight : ℝ := (1 + ‖v‖ ^ 2) ^ (s / 2)
/-- Definitional expansion of `japaneseWeight`. -/
theorem japaneseWeight_def : japaneseWeight s v = (1 + ‖v‖ ^ 2) ^ (s / 2) := rfl
/-- Evaluation of `japaneseWeight` at exponent `0`. -/
@[simp, grind =] theorem japaneseWeight_zero_left : japaneseWeight 0 v = 1 := by
  simp [japaneseWeight]
/-- Evaluation of `japaneseWeight` at zero velocity. -/
@[simp, grind =] theorem japaneseWeight_zero_right : japaneseWeight s 0 = 1 := by
  simp [japaneseWeight]
/-- Strict positivity of `japaneseWeight s v`. -/
theorem japaneseWeight_pos : 0 < japaneseWeight s v := by unfold japaneseWeight; positivity
/-- Lower bound `1 ≤ japaneseWeight s v` for `0 ≤ s`. -/
theorem one_le_japaneseWeight {s : ℝ} (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ japaneseWeight s v := Real.one_le_rpow (by linarith [sq_nonneg ‖v‖]) (by positivity)
/-- Monotonicity of `japaneseWeight s v` in `s : ℝ`. -/
theorem japaneseWeight_mono_exponent {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (v : EuclideanSpace ℝ (Fin 3)) :
    japaneseWeight s₁ v ≤ japaneseWeight s₂ v :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖]) (by linarith)
/-- Exact identity `japaneseWeight 2 v = 1 + ‖v‖ ^ 2`. -/
@[simp] theorem japaneseWeight_two : japaneseWeight 2 v = 1 + ‖v‖ ^ 2 := by simp [japaneseWeight]
/-- Linear comparison `1 + ‖v‖ ≤ Real.sqrt 2 * japaneseWeight 1 v`. -/
theorem one_add_norm_le_sqrt_two_mul_japaneseWeight_one :
    1 + ‖v‖ ≤ Real.sqrt 2 * japaneseWeight 1 v := by
  simpa [japaneseWeight, Real.sqrt_eq_rpow] using one_add_norm_le_sqrt_two_mul_sqrt v
/-- Quadratic comparison `(1 + ‖v‖) ^ 2 ≤ 2 * japaneseWeight 2 v`. -/
theorem sq_one_add_norm_le_two_mul_japaneseWeight_two :
    (1 + ‖v‖) ^ 2 ≤ 2 * japaneseWeight 2 v := by
  rw [japaneseWeight_two]; nlinarith [sq_nonneg (1 - ‖v‖)]
/-- Continuity of `japaneseWeight s`. -/
theorem continuous_japaneseWeight : Continuous (japaneseWeight s) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun w ↦ by
    dsimp only [Pi.add_apply, Pi.pow_apply]; exact Or.inl (by linarith [sq_nonneg ‖w‖])
/-- Borel measurability of `japaneseWeight s`. -/
theorem measurable_japaneseWeight : Measurable (japaneseWeight s) :=
  (continuous_japaneseWeight s).measurable
end JapaneseWeight

section WeightedLp
variable (p : ℝ≥0∞) (s : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)

/-- Weighted `L^p_s(ℝ³)` membership: `v ↦ f v * japaneseWeight s v` lies in `L^p`. -/
def MemWeightedLp : Prop := MemLp (fun v ↦ f v * japaneseWeight s v) p volume
/-- Equivalence characterization of `MemWeightedLp`. -/
@[simp, grind =] theorem memWeightedLp_iff :
    MemWeightedLp p s f ↔ MemLp (fun v ↦ f v * japaneseWeight s v) p volume := Iff.rfl

private lemma aestronglyMeasurable_mul_japaneseWeight_of_mem {p : ℝ≥0∞} {s₁ s₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemWeightedLp p s₂ f) :
    AEStronglyMeasurable (fun v ↦ f v * japaneseWeight s₁ v) volume := by
  have hr : Continuous (fun v ↦ japaneseWeight s₁ v * (japaneseWeight s₂ v)⁻¹) :=
    (continuous_japaneseWeight s₁).mul
      ((continuous_japaneseWeight s₂).inv₀ fun v ↦ (japaneseWeight_pos s₂ v).ne')
  rw [show (fun v ↦ f v * japaneseWeight s₁ v) =
      fun v ↦ (f v * japaneseWeight s₂ v) * (japaneseWeight s₁ v * (japaneseWeight s₂ v)⁻¹)
    from funext fun v ↦ by field_simp [(japaneseWeight_pos s₂ v).ne']]
  exact hf.aestronglyMeasurable.mul hr.aestronglyMeasurable

/-- Monotonicity of `MemWeightedLp` in the weight exponent `s₁ ≤ s₂`. -/
theorem MemWeightedLp.mono_exponent {p : ℝ≥0∞} {s₁ s₂ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hs : s₁ ≤ s₂) (hf : MemWeightedLp p s₂ f) : MemWeightedLp p s₁ f :=
  hf.mono (aestronglyMeasurable_mul_japaneseWeight_of_mem hf)
    (Filter.Eventually.of_forall fun v ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (japaneseWeight_pos _ v)]
      exact mul_le_mul_of_nonneg_left (japaneseWeight_mono_exponent hs v) (abs_nonneg (f v)))

/-- Weighted `L^p_s(ℝ³)` norm. -/
def weightedLpNorm : ℝ := (eLpNorm (fun v ↦ f v * japaneseWeight s v) p volume).toReal
/-- Definitional expansion of `weightedLpNorm`. -/
theorem weightedLpNorm_def :
    weightedLpNorm p s f = (eLpNorm (fun v ↦ f v * japaneseWeight s v) p volume).toReal := rfl
/-- Nonnegativity of `weightedLpNorm p s f`. -/
theorem weightedLpNorm_nonneg : 0 ≤ weightedLpNorm p s f := ENNReal.toReal_nonneg
/-- Monotonicity of `weightedLpNorm p s f` in the exponent `s₁ ≤ s₂`. -/
theorem weightedLpNorm_mono_exponent {p : ℝ≥0∞} {s₁ s₂ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hs : s₁ ≤ s₂) (hf : MemWeightedLp p s₂ f) : weightedLpNorm p s₁ f ≤ weightedLpNorm p s₂ f :=
  ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_mono_ae (aestronglyMeasurable_mul_japaneseWeight_of_mem hf)
      (Filter.Eventually.of_forall fun v ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (japaneseWeight_pos _ v)]
        exact mul_le_mul_of_nonneg_left (japaneseWeight_mono_exponent hs v) (abs_nonneg (f v))))
/-- A.e. weighted `L^∞` bound `|f v| * japaneseWeight s v ≤ weightedLpNorm ⊤ s f`. -/
theorem ae_abs_mul_japaneseWeight_le_weightedLpNorm_top {s : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemWeightedLp ⊤ s f) :
    ∀ᵐ v ∂volume, |f v| * japaneseWeight s v ≤ weightedLpNorm ⊤ s f := by
  filter_upwards [ae_le_eLpNormEssSup (f := fun v ↦ f v * japaneseWeight s v) (μ := volume)]
    with v hv
  have hle : ‖f v * japaneseWeight s v‖ₑ ≤ eLpNorm (fun v ↦ f v * japaneseWeight s v) ⊤ volume :=
    hv.trans eLpNormEssSup_le_eLpNorm_top
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, Real.eNorm_eq_ofReal_abs, abs_mul,
    abs_of_pos (japaneseWeight_pos s v)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
/-- A.e. decay bound `|f v| ≤ weightedLpNorm ⊤ s f * (1 + ‖v‖ ^ 2) ^ (-s / 2)`. -/
theorem ae_abs_le_weightedLpNorm_top_mul {s : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemWeightedLp ⊤ s f) :
    ∀ᵐ v ∂volume, |f v| ≤ weightedLpNorm ⊤ s f * (1 + ‖v‖ ^ 2) ^ (-s / 2) := by
  filter_upwards [ae_abs_mul_japaneseWeight_le_weightedLpNorm_top hf] with v hv
  rw [show (1 + ‖v‖ ^ 2) ^ (-s / 2) = (japaneseWeight s v)⁻¹ by
      rw [japaneseWeight_def, ← Real.rpow_neg (by positivity), show -(s / 2) = -s / 2 by ring],
    ← div_eq_mul_inv]
  exact (le_div_iff₀ (japaneseWeight_pos s v)).mpr hv
end WeightedLp

/-- Normalized initial velocity datum with unit mass, zero momentum, and unit second moment. -/
def IsNormalizedInitialDatum (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  Measurable f₀ ∧ (∀ v, 0 ≤ f₀ v) ∧ Integrable f₀ volume ∧ (∫ v, f₀ v) = 1 ∧
    (∀ i : Fin 3, (∫ v, f₀ v * v i) = 0) ∧ Integrable (fun v ↦ f₀ v * ‖v‖ ^ 2) volume ∧
    (∫ v, f₀ v * ‖v‖ ^ 2) = 1
/-- Equivalence characterization of `IsNormalizedInitialDatum`. -/
@[simp, grind =] theorem isNormalizedInitialDatum_iff (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsNormalizedInitialDatum f₀ ↔
      Measurable f₀ ∧ (∀ v, 0 ≤ f₀ v) ∧ Integrable f₀ volume ∧ (∫ v, f₀ v) = 1 ∧
        (∀ i : Fin 3, (∫ v, f₀ v * v i) = 0) ∧ Integrable (fun v ↦ f₀ v * ‖v‖ ^ 2) volume ∧
        (∫ v, f₀ v * ‖v‖ ^ 2) = 1 := Iff.rfl

namespace IsNormalizedInitialDatum
variable {f₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
/-- Measurability of a normalized initial datum. -/
theorem measurable (h : IsNormalizedInitialDatum f₀) : Measurable f₀ := h.1
/-- Nonnegativity of a normalized initial datum. -/
theorem nonneg (h : IsNormalizedInitialDatum f₀) : ∀ v, 0 ≤ f₀ v := h.2.1
/-- `L¹` integrability of a normalized initial datum. -/
theorem integrable (h : IsNormalizedInitialDatum f₀) : Integrable f₀ volume := h.2.2.1
/-- Unit mass normalization `∫ v, f₀ v = 1`. -/
theorem integral_eq_one (h : IsNormalizedInitialDatum f₀) : (∫ v, f₀ v) = 1 := h.2.2.2.1
/-- Zero bulk momentum `∫ v, f₀ v * v i = 0`. -/
theorem integral_mul_coord_eq_zero (h : IsNormalizedInitialDatum f₀) (i : Fin 3) :
    (∫ v, f₀ v * v i) = 0 := h.2.2.2.2.1 i
/-- Integrability of `v ↦ f₀ v * ‖v‖ ^ 2`. -/
theorem integrable_mul_norm_sq (h : IsNormalizedInitialDatum f₀) :
    Integrable (fun v ↦ f₀ v * ‖v‖ ^ 2) volume := h.2.2.2.2.2.1
/-- Unit second-moment normalization `∫ v, f₀ v * ‖v‖ ^ 2 = 1`. -/
theorem integral_mul_norm_sq_eq_one (h : IsNormalizedInitialDatum f₀) :
    (∫ v, f₀ v * ‖v‖ ^ 2) = 1 := h.2.2.2.2.2.2

/-- Integrability of `v ↦ f₀ v * ‖v‖`. -/
theorem integrable_mul_norm (h : IsNormalizedInitialDatum f₀) :
    Integrable (fun v ↦ f₀ v * ‖v‖) volume := by
  have hsum : Integrable (fun v ↦ (1 / 2 : ℝ) * (f₀ v + f₀ v * ‖v‖ ^ 2)) volume :=
    ((h.integrable.add h.integrable_mul_norm_sq : Integrable (fun v ↦ f₀ v + f₀ v * ‖v‖ ^ 2)
      volume)).const_mul (1 / 2)
  refine hsum.mono' (h.measurable.mul continuous_norm.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg v), abs_norm]
  nlinarith [h.nonneg v, sq_nonneg (‖v‖ - 1)]
/-- Integrability of `v ↦ f₀ v * v i`. -/
theorem integrable_mul_coord (h : IsNormalizedInitialDatum f₀) (i : Fin 3) :
    Integrable (fun v ↦ f₀ v * v i) volume :=
  h.integrable_mul_norm.mono' (h.measurable.mul
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg v)]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (h.nonneg v))
/-- Upper bound `∫ v, f₀ v * ‖v‖ ≤ 1`. -/
theorem integral_mul_norm_le_one (h : IsNormalizedInitialDatum f₀) :
    (∫ v, f₀ v * ‖v‖) ≤ 1 := by
  have hsum : Integrable (fun v ↦ f₀ v + f₀ v * ‖v‖ ^ 2) volume :=
    h.integrable.add h.integrable_mul_norm_sq
  have hle := integral_mono h.integrable_mul_norm (hsum.const_mul (1 / 2))
    fun v ↦ by nlinarith [h.nonneg v, sq_nonneg (‖v‖ - 1)]
  rw [integral_const_mul, integral_add h.integrable h.integrable_mul_norm_sq,
    h.integral_eq_one, h.integral_mul_norm_sq_eq_one] at hle; linarith
/-- Membership of a normalized initial datum in `L¹₂(ℝ³)`. -/
theorem memWeightedLp_one_two (h : IsNormalizedInitialDatum f₀) : MemWeightedLp 1 2 f₀ := by
  rw [memWeightedLp_iff, memLp_one_iff_integrable,
    show (fun v ↦ f₀ v * japaneseWeight 2 v) = fun v ↦ f₀ v + f₀ v * ‖v‖ ^ 2
      from funext fun v ↦ by rw [japaneseWeight_two]; ring]
  exact h.integrable.add h.integrable_mul_norm_sq

private lemma weightedLpNorm_one_eq_integral {s : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_nn : ∀ v, 0 ≤ f v) (hf_int : Integrable (fun v ↦ f v * japaneseWeight s v) volume) :
    weightedLpNorm 1 s f = ∫ v, f v * japaneseWeight s v := by
  rw [weightedLpNorm_def, eLpNorm_one_eq_lintegral_eNorm hf_int.aestronglyMeasurable]
  have hnn : ∀ v, 0 ≤ f v * japaneseWeight s v :=
    fun v ↦ mul_nonneg (hf_nn v) (japaneseWeight_pos s v).le
  rw [show (fun v ↦ ‖f v * japaneseWeight s v‖ₑ) = fun v ↦ ENNReal.ofReal (f v * japaneseWeight s v)
      from funext fun v ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn v)],
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- Exact identity `weightedLpNorm 1 0 f₀ = 1`. -/
theorem weightedLpNorm_one_zero_eq_one (h : IsNormalizedInitialDatum f₀) :
    weightedLpNorm 1 0 f₀ = 1 := by
  rw [weightedLpNorm_one_eq_integral h.nonneg (by simpa [japaneseWeight_zero_left] using
    h.integrable)]
  simpa [japaneseWeight_zero_left] using h.integral_eq_one
/-- Exact identity `weightedLpNorm 1 2 f₀ = 2`. -/
theorem weightedLpNorm_one_two_eq_two (h : IsNormalizedInitialDatum f₀) :
    weightedLpNorm 1 2 f₀ = 2 := by
  rw [weightedLpNorm_one_eq_integral h.nonneg (memLp_one_iff_integrable.mp
      ((memWeightedLp_iff 1 2 f₀).mp h.memWeightedLp_one_two)),
    show (fun v ↦ f₀ v * japaneseWeight 2 v) = fun v ↦ f₀ v + f₀ v * ‖v‖ ^ 2
      from funext fun v ↦ by rw [japaneseWeight_two]; ring,
    integral_add h.integrable h.integrable_mul_norm_sq, h.integral_eq_one,
    h.integral_mul_norm_sq_eq_one]; norm_num
end IsNormalizedInitialDatum

/-- Boltzmann velocity-space entropy `∫ v, f v * Real.log (f v)`. -/
def boltzmannEntropy (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := ∫ v, f v * Real.log (f v)
/-- Definitional expansion of `boltzmannEntropy`. -/
theorem boltzmannEntropy_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boltzmannEntropy f = ∫ v, f v * Real.log (f v) := rfl

/-- Integrability of `v ↦ Real.exp (-(‖v‖ ^ 2) / 4)` on `ℝ³`. -/
theorem integrable_exp_neg_norm_sq_div_four :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(‖v‖ ^ 2) / 4)) volume := by
  have hv := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 3)) (b := (1 / 4 : ℝ)) (by norm_num) 0 0
  refine hv.norm.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
  simp only [sq, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, neg_zero, sub_zero]; norm_num; ring

/-- Carleman Gaussian constant `(2 / Real.exp 1) * ∫ v, Real.exp (-(‖v‖ ^ 2) / 4)`. -/
def carlemanNegEntropyConst : ℝ :=
  (2 / Real.exp 1) * ∫ v : EuclideanSpace ℝ (Fin 3), Real.exp (-(‖v‖ ^ 2) / 4)
/-- Definitional expansion of `carlemanNegEntropyConst`. -/
theorem carlemanNegEntropyConst_def : carlemanNegEntropyConst =
    (2 / Real.exp 1) * ∫ v : EuclideanSpace ℝ (Fin 3), Real.exp (-(‖v‖ ^ 2) / 4) := rfl
/-- Strict positivity of `carlemanNegEntropyConst`. -/
theorem carlemanNegEntropyConst_pos : 0 < carlemanNegEntropyConst := by
  rw [carlemanNegEntropyConst_def]
  have hlt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤ := measure_ball_lt_top
  have hlow := mul_pos (Real.exp_pos (-1 / 4))
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' hlt.ne)
  have hball : Real.exp (-1 / 4) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal ≤
      ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Real.exp (-(‖v‖ ^ 2) / 4) := by
    simpa [Measure.real, mul_comm] using setIntegral_mono_on
      (integrableOn_const (C := Real.exp (-1 / 4)) (hs := hlt.ne))
      integrable_exp_neg_norm_sq_div_four.integrableOn measurableSet_ball fun v hv ↦
        Real.exp_le_exp.mpr (by
          rw [Metric.mem_ball, dist_zero_right] at hv; nlinarith [norm_nonneg v])
  exact mul_pos (div_pos zero_lt_two (Real.exp_pos 1)) (hlow.trans_le (hball.trans
    (setIntegral_le_integral integrable_exp_neg_norm_sq_div_four
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))))

private lemma mul_neg_log_le_two_div_exp_mul_sqrt {u : ℝ} (hu : 0 < u) :
    u * (-Real.log u) ≤ (2 / Real.exp 1) * Real.sqrt u := by
  let t := Real.sqrt u
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hu
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (Real.exp_pos 1) ht_pos))
  rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' ht_pos.ne', Real.log_exp] at hlog
  have ht_log := (mul_le_mul_of_nonneg_left (show -Real.log t ≤ (Real.exp 1 * t)⁻¹ by linarith)
    ht_pos.le).trans_eq (show t * (Real.exp 1 * t)⁻¹ = (Real.exp 1)⁻¹ by
      field_simp [ht_pos.ne', (Real.exp_pos 1).ne'])
  rw [show u * (-Real.log u) = 2 * t * (t * (-Real.log t)) by
    rw [← Real.sq_sqrt hu.le, Real.log_pow]; push_cast; ring]
  exact (mul_le_mul_of_nonneg_left ht_log (by positivity)).trans_eq
    (by simp only [t, div_eq_mul_inv]; ring)

/-- Carleman negative-entropy control for `(f * log f)₋`. -/
theorem integrable_negPart_mul_log_of_integrable_norm_sq
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (_hf_int : Integrable f volume) (hf_sq : Integrable (fun v ↦ f v * ‖v‖ ^ 2) volume) :
    Integrable (fun v ↦ max (-(f v * Real.log (f v))) 0) volume ∧
      (∫ v, max (-(f v * Real.log (f v))) 0) ≤
        (1 / 2) * (∫ v, f v * ‖v‖ ^ 2) + carlemanNegEntropyConst := by
  let g := fun v ↦ max (-(f v * Real.log (f v))) 0
  let maj := fun v ↦ (1 / 2) * (f v * ‖v‖ ^ 2) + (2 / Real.exp 1) * Real.exp (-(‖v‖ ^ 2) / 4)
  have hmaj_int : Integrable maj volume :=
    (hf_sq.const_mul (1 / 2)).add (integrable_exp_neg_norm_sq_div_four.const_mul (2 / Real.exp 1))
  have hg_le : ∀ v, g v ≤ maj v := fun v ↦ by
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (mul_nonneg (hf_nn v) (sq_nonneg ‖v‖))
    have h2 : 0 ≤ (2 / Real.exp 1) * Real.exp (-(‖v‖ ^ 2) / 4) := by positivity
    rcases eq_or_lt_of_le (hf_nn v) with hf0 | hp
    · simp only [g, ← hf0, zero_mul, neg_zero, max_self]; exact add_nonneg h1 h2
    · rcases le_or_gt 1 (f v) with hf1 | hf1
      · simp only [g, max_eq_right (neg_nonpos.mpr (mul_nonneg hp.le (Real.log_nonneg hf1)))]
        exact add_nonneg h1 h2
      · rw [show g v = f v * (-Real.log (f v)) by
          dsimp only [g]; rw [max_eq_left (neg_pos.mpr (mul_neg_of_pos_of_neg hp
            (Real.log_neg hp hf1))).le]; ring]
        rcases le_or_gt (Real.exp (-(‖v‖ ^ 2) / 2)) (f v) with hge | hlt
        · have hlog : -(‖v‖ ^ 2) / 2 ≤ Real.log (f v) := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hge
          exact ((mul_le_mul_of_nonneg_left (by linarith : -Real.log (f v) ≤ ‖v‖ ^ 2 / 2)
            hp.le).trans_eq (by ring)).trans (le_add_of_nonneg_right h2)
        · have hsq : Real.sqrt (f v) ≤ Real.exp (-(‖v‖ ^ 2) / 4) :=
            (Real.sqrt_le_sqrt hlt.le).trans_eq
              (by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring)
          exact ((mul_neg_log_le_two_div_exp_mul_sqrt hp).trans
            (mul_le_mul_of_nonneg_left hsq (by positivity))).trans (le_add_of_nonneg_left h1)
  have hg_int : Integrable g volume := hmaj_int.mono' (((hf_meas.mul
    (Real.measurable_log.comp hf_meas)).neg).max measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ 0)]; exact hg_le v)
  refine ⟨hg_int, (integral_mono hg_int hmaj_int hg_le).trans_eq ?_⟩
  dsimp only [maj]
  rw [integral_add (hf_sq.const_mul (1 / 2)) (integrable_exp_neg_norm_sq_div_four.const_mul _),
    integral_const_mul, integral_const_mul, carlemanNegEntropyConst_def]

/-- Entropy integrability and two-sided bounds in `L¹₂(ℝ³) ∩ L^∞₀(ℝ³)`. -/
theorem integrable_mul_log_of_memWeightedLp_top {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ v, 0 ≤ f v)
    (hf_12 : MemWeightedLp 1 2 f) (hf_top : MemWeightedLp ⊤ 0 f) :
    Integrable (fun v ↦ f v * Real.log (f v)) volume ∧
      boltzmannEntropy f ≤ weightedLpNorm 1 0 f * Real.log (max (weightedLpNorm ⊤ 0 f) 1) ∧
      -((1 / 2) * weightedLpNorm 1 2 f + carlemanNegEntropyConst) ≤ boltzmannEntropy f := by
  have hf_int : Integrable f volume := by
    simpa [memWeightedLp_iff, memLp_one_iff_integrable, japaneseWeight_zero_left] using
      hf_12.mono_exponent (by norm_num : (0 : ℝ) ≤ 2)
  have hf_2_int : Integrable (fun v ↦ f v * japaneseWeight 2 v) volume :=
    memLp_one_iff_integrable.mp ((memWeightedLp_iff 1 2 f).mp hf_12)
  have hf_sq_int : Integrable (fun v ↦ f v * ‖v‖ ^ 2) volume := hf_2_int.mono'
    (hf_meas.mul (continuous_norm.pow 2).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn v) (sq_nonneg _)),
        japaneseWeight_two]; nlinarith [hf_nn v])
  obtain ⟨hneg_int, hneg_le⟩ :=
    integrable_negPart_mul_log_of_integrable_norm_sq hf_meas hf_nn hf_int hf_sq_int
  let M := max (weightedLpNorm ⊤ 0 f) 1
  let posPart := fun v ↦ max (f v * Real.log (f v)) 0
  let negPart := fun v ↦ max (-(f v * Real.log (f v))) 0
  have hpos_le : ∀ᵐ v ∂volume, posPart v ≤ f v * Real.log M :=
    (ae_abs_mul_japaneseWeight_le_weightedLpNorm_top hf_top).mono fun v hv ↦ by
      rw [japaneseWeight_zero_left, mul_one, abs_of_nonneg (hf_nn v)] at hv
      rcases le_or_gt (f v) 1 with hf1 | hf1
      · have hle := (eq_or_lt_of_le (hf_nn v)).elim (fun h0 ↦ by simp [← h0]) fun hp ↦
          mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hf1)
        dsimp only [posPart]; rw [max_eq_right hle]
        exact mul_nonneg (hf_nn v) (Real.log_nonneg (le_max_right _ _))
      · have hp : 0 < f v := zero_lt_one.trans hf1
        dsimp only [posPart]; rw [max_eq_left (mul_pos hp (Real.log_pos hf1)).le]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (hv.trans (le_max_left _ _))) hp.le
  have hint : Integrable (fun v ↦ f v * Real.log (f v)) volume := by
    have hpos_int : Integrable posPart volume := (hf_int.mul_const (Real.log M)).mono'
      ((hf_meas.mul (Real.measurable_log.comp hf_meas)).max measurable_const).aestronglyMeasurable
      (hpos_le.mono fun v hv ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ 0)])
    rw [show (fun v ↦ f v * Real.log (f v)) = fun v ↦ posPart v - negPart v from funext fun v ↦ by
      dsimp only [posPart, negPart]; rcases le_total (f v * Real.log (f v)) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring]
    exact hpos_int.sub hneg_int
  have hw10 : weightedLpNorm 1 0 f = ∫ v, f v := by
    simpa [japaneseWeight_zero_left] using IsNormalizedInitialDatum.weightedLpNorm_one_eq_integral
      (s := 0) hf_nn (hf_int.congr (Filter.Eventually.of_forall fun v ↦ by simp))
  have hw12 : (∫ v, f v * ‖v‖ ^ 2) ≤ weightedLpNorm 1 2 f := by
    rw [IsNormalizedInitialDatum.weightedLpNorm_one_eq_integral hf_nn hf_2_int]
    exact integral_mono hf_sq_int hf_2_int fun v ↦ by rw [japaneseWeight_two]; nlinarith [hf_nn v]
  refine ⟨hint, ?_, ?_⟩
  · rw [boltzmannEntropy_def, hw10, ← integral_mul_const]
    exact integral_mono_ae hint (hf_int.mul_const (Real.log M))
      (hpos_le.mono fun v hv ↦ (le_max_left (f v * Real.log (f v)) 0).trans hv)
  · have hge : (∫ v, -negPart v) ≤ ∫ v, f v * Real.log (f v) := integral_mono hneg_int.neg hint
      fun v ↦ by have := le_max_left (-(f v * Real.log (f v))) 0; dsimp only [negPart]; linarith
    rw [integral_neg] at hge; rw [boltzmannEntropy_def]; linarith

end WeightedLpAndEntropy

/-! ### 2. Integral-Equation Fubini Grönwall Bounds -/

section IntegralGronwall

private lemma continuousOn_exp_neg_intervalIntegral {h₁ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) :
    ContinuousOn (fun τ ↦ Real.exp (-∫ s in τ..t, h₁ s)) (Set.Icc 0 t) := by
  have hprim : ContinuousOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, h₁ s) (Set.Icc 0 t) := by
    simpa [Set.uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval'
      (hh₁.intervalIntegrable_of_Icc ht) Set.left_mem_uIcc
  refine (Real.continuous_exp.comp_continuousOn
    ((continuousOn_const (c := ∫ s in (0 : ℝ)..t, h₁ s)).sub hprim).neg).congr fun τ hτ ↦ ?_
  dsimp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hh₁.mono (Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc (μ := volume) hτ.1)
    ((hh₁.mono (Set.Icc_subset_Icc_left hτ.1)).intervalIntegrable_of_Icc (μ := volume) hτ.2)]
  ring_nf

private lemma continuousOn_of_eq_integral {y G : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hG : IntegrableOn G (Set.Icc 0 t) volume)
    (hy : ∀ s ∈ Set.Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ) :
    ContinuousOn y (Set.Icc 0 t) :=
  (continuousOn_const.add (by
    simpa [Set.uIcc_of_le ht] using intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hG.mono_set Set.Ioc_subset_Icc_self)) Set.left_mem_uIcc)).congr fun s hs ↦ hy s hs

private lemma integral_Icc_exp_neg_integral_mul {h₁ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 t) :
    ∫ s in Set.Icc τ t, Real.exp (-∫ u in s..t, h₁ u) * h₁ s =
      1 - Real.exp (-∫ u in τ..t, h₁ u) := by
  let h₁e : ℝ → ℝ := fun x ↦ h₁ (max 0 (min t x))
  have hh₁e : Continuous h₁e := hh₁.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun x ↦ ⟨le_max_left 0 _, max_le ht (min_le_left t x)⟩
  have heq : ∀ x ∈ Set.Icc 0 t, h₁e x = h₁ x := fun x hx ↦ by
    simp only [h₁e, min_eq_right hx.2, max_eq_right hx.1]
  let H := fun s ↦ ∫ u in (0 : ℝ)..s, h₁e u
  have hH : ∀ s, HasDerivAt H (h₁e s) s := fun s ↦ (hh₁e.integral_hasStrictDerivAt 0 s).hasDerivAt
  let w := fun s ↦ Real.exp (H s - H t)
  have hw_eq : ∀ s ∈ Set.Icc 0 t, w s = Real.exp (-∫ u in s..t, h₁ u) := fun s hs ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hh₁e.intervalIntegrable (μ := volume) 0 s) (hh₁e.intervalIntegrable (μ := volume) s t)
    have hint : (∫ u in s..t, h₁e u) = ∫ u in s..t, h₁ u := intervalIntegral.integral_congr
      fun u hu ↦ by rw [Set.uIcc_of_le hs.2] at hu; exact heq u ⟨hs.1.trans hu.1, hu.2⟩
    dsimp only [w]; rw [show H s - H t = -(∫ u in s..t, h₁ u) by linarith]
  have hftc : ∫ s in τ..t, w s * h₁e s = w t - w τ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ by simpa [w, mul_comm] using ((hH s).sub_const (H t)).exp)
    (((Real.continuous_exp.comp ((Differentiable.continuous fun s ↦
      (hH s).differentiableAt).sub continuous_const)).mul hh₁e).intervalIntegrable τ t)
  have hcongr : (∫ s in τ..t, Real.exp (-∫ u in s..t, h₁ u) * h₁ s) = ∫ s in τ..t, w s * h₁e s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ.2] at hs
      rw [← hw_eq s ⟨hτ.1.trans hs.1, hs.2⟩, heq s ⟨hτ.1.trans hs.1, hs.2⟩]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.2, hcongr, hftc,
    show w t = 1 by simp [w], hw_eq τ hτ]

private lemma gronwall_exp_integral_identity {y G h₁ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hG : IntegrableOn G (Set.Icc 0 t) volume)
    (hy : ∀ s ∈ Set.Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ)
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) :
    ∫ s in Set.Icc 0 t, Real.exp (-∫ u in s..t, h₁ u) * (G s + h₁ s * y s) =
      y t - Real.exp (-∫ u in (0 : ℝ)..t, h₁ u) * y 0 := by
  let w := fun s ↦ Real.exp (-∫ u in s..t, h₁ u)
  let μ := volume.restrict (Set.Icc 0 t)
  have hw_cont := continuousOn_exp_neg_intervalIntegral ht hh₁
  have hwh_int : Integrable (fun s ↦ w s * h₁ s) μ := (hw_cont.mul hh₁).integrableOn_Icc
  have hwhy_int : Integrable (fun s ↦ w s * h₁ s * y s) μ :=
    ((hw_cont.mul hh₁).mul (continuousOn_of_eq_integral ht hG hy)).integrableOn_Icc
  have hwG_int : Integrable (fun s ↦ w s * G s) μ := hG.continuousOn_mul hw_cont isCompact_Icc
  let F : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator (fun p ↦ w p.2 * h₁ p.2 * G p.1)
  have hF_int : Integrable F (μ.prod μ) :=
    ((hG.mul_prod hwh_int).congr (Filter.Eventually.of_forall fun p ↦ by ring)).indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  have hrow : ∀ s ∈ Set.Icc 0 t, (∫ τ, F (τ, s) ∂μ) = w s * h₁ s * (y s - y 0) := fun s hs ↦ by
    rw [show (fun τ ↦ F (τ, s)) = (Set.Iic s).indicator (fun τ ↦ w s * h₁ s * G τ) from by
        ext τ; by_cases h : τ ≤ s <;> simp [F, h],
      setIntegral_indicator measurableSet_Iic, show Set.Icc 0 t ∩ Set.Iic s = Set.Icc 0 s from
        Set.ext fun τ ↦ ⟨fun ⟨⟨h0, _⟩, h⟩ ↦ ⟨h0, h⟩, fun ⟨h0, h⟩ ↦ ⟨⟨h0, h.trans hs.2⟩, h⟩⟩,
      integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1,
      hy s hs, add_sub_cancel_left]
  have hcol : ∀ τ ∈ Set.Icc 0 t, (∫ s, F (τ, s) ∂μ) = G τ * (1 - w τ) := fun τ hτ ↦ by
    rw [show (fun s ↦ F (τ, s)) = (Set.Ici τ).indicator (fun s ↦ w s * h₁ s * G τ) from by
        ext s; by_cases h : τ ≤ s <;> simp [F, h],
      setIntegral_indicator measurableSet_Ici, show Set.Icc 0 t ∩ Set.Ici τ = Set.Icc τ t from
        Set.ext fun s ↦ ⟨fun ⟨⟨_, hst⟩, h⟩ ↦ ⟨h, hst⟩, fun ⟨h, hst⟩ ↦ ⟨⟨hτ.1.trans h, hst⟩, h⟩⟩,
      integral_mul_const, integral_Icc_exp_neg_integral_mul ht hh₁ hτ, mul_comm]
  have hswap := (integral_integral_swap (f := fun τ s ↦ F (τ, s)) hF_int).symm
  have hLHS : (∫ s, (∫ τ, F (τ, s) ∂μ) ∂μ) = (∫ s, w s * h₁ s * y s ∂μ) - y 0 * (1 - w 0) := by
    rw [setIntegral_congr_fun measurableSet_Icc hrow,
      show (fun s ↦ w s * h₁ s * (y s - y 0)) = fun s ↦ w s * h₁ s * y s - y 0 * (w s * h₁ s)
        from by ext s; ring, integral_sub hwhy_int (hwh_int.const_mul (y 0)), integral_const_mul,
      integral_Icc_exp_neg_integral_mul ht hh₁ (τ := 0) ⟨le_rfl, ht⟩]
  have hRHS : (∫ τ, (∫ s, F (τ, s) ∂μ) ∂μ) = (y t - y 0) - ∫ τ, w τ * G τ ∂μ := by
    rw [setIntegral_congr_fun measurableSet_Icc hcol,
      show (fun τ ↦ G τ * (1 - w τ)) = fun τ ↦ G τ - w τ * G τ from by ext τ; ring,
      integral_sub hG hwG_int, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      hy t ⟨ht, le_rfl⟩, add_sub_cancel_left]
  rw [show (fun s ↦ w s * (G s + h₁ s * y s)) = fun s ↦ w s * G s + w s * h₁ s * y s
      from by ext s; ring, integral_add hwG_int hwhy_int]; linarith

/-- Integrating-factor (Duhamel) Grönwall upper bound on `[0, t]` for mild integral evolutions. -/
theorem gronwall_exp_integral_le_of_integral_ineq {y G h₁ h₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hG : IntegrableOn G (Set.Icc 0 t) volume)
    (hy : ∀ s ∈ Set.Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ)
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₂ : ContinuousOn h₂ (Set.Icc 0 t))
    (hineq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), G s + h₁ s * y s ≤ h₂ s) :
    y t ≤ Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) * y 0 +
      ∫ τ in (0 : ℝ)..t, Real.exp (-∫ s in τ..t, h₁ s) * h₂ τ := by
  have hid := gronwall_exp_integral_identity ht hG hy hh₁
  have hw_cont := continuousOn_exp_neg_intervalIntegral ht hh₁
  have hlhs : IntegrableOn (fun s ↦ Real.exp (-∫ u in s..t, h₁ u) * (G s + h₁ s * y s))
      (Set.Icc 0 t) volume :=
    ((hG.continuousOn_mul hw_cont isCompact_Icc).add
      ((hw_cont.mul (hh₁.mul (continuousOn_of_eq_integral ht hG hy))).integrableOn_Icc)).congr
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)
  have hmono := integral_mono_ae hlhs (hw_cont.mul hh₂).integrableOn_Icc
    (hineq.mono fun s hs ↦ mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  rw [hid, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht] at hmono
  dsimp only [Pi.mul_apply] at hmono; linarith

private lemma gronwall_le_const_add_init_of_bound {y G h₁ : ℝ → ℝ} {t M : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hy0 : 0 ≤ y 0) (hG : IntegrableOn G (Set.Icc 0 t) volume)
    (hy : ∀ s ∈ Set.Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ)
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₁_nn : ∀ s ∈ Set.Icc 0 t, 0 ≤ h₁ s)
    (hineq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), G s + h₁ s * y s ≤ M * h₁ s) :
    y t ≤ M + y 0 := by
  have h1 := gronwall_exp_integral_le_of_integral_ineq ht hG hy hh₁ (hh₁.const_mul M) hineq
  have hcongr : (∫ τ in (0 : ℝ)..t, Real.exp (-∫ s in τ..t, h₁ s) * (M * h₁ τ)) =
      M * ∫ τ in Set.Icc 0 t, Real.exp (-∫ s in τ..t, h₁ s) * h₁ τ := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by ring
  rw [hcongr, integral_Icc_exp_neg_integral_mul ht hh₁ (τ := 0) ⟨le_rfl, ht⟩] at h1
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, h₁ s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hh₁_nn s hs
  have hexp_le : Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-∫ s in (0 : ℝ)..t, h₁ s) := Real.exp_pos _
  nlinarith

/-- Supremum-ratio Grönwall inequality on `[0, t]` (`0 < t`) for mild integral evolutions. -/
theorem gronwall_sup_div_add_init_of_integral_ineq {y G h₁ h₂ : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hG : IntegrableOn G (Set.Icc 0 t) volume)
    (hy : ∀ s ∈ Set.Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ)
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₂ : ContinuousOn h₂ (Set.Icc 0 t))
    (hh₁_pos : ∀ s ∈ Set.Icc 0 t, 0 < h₁ s) (hh₂_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ h₂ s)
    (hy0 : 0 ≤ y 0) (hineq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), G s + h₁ s * y s ≤ h₂ s) :
    y t ≤ sSup ((fun s ↦ h₂ s / h₁ s) '' Set.Icc 0 t) + y 0 := by
  have hbdd := (isCompact_Icc.image_of_continuousOn
    (hh₂.div hh₁ fun s hs ↦ (hh₁_pos s hs).ne')).bddAbove
  have hS_nn := (div_nonneg (hh₂_nonneg 0 ⟨le_rfl, ht.le⟩) (hh₁_pos 0 ⟨le_rfl, ht.le⟩).le).trans
    (le_csSup hbdd (Set.mem_image_of_mem _ ⟨le_rfl, ht.le⟩))
  refine gronwall_le_const_add_init_of_bound ht.le hS_nn hy0 hG hy hh₁
    (fun s hs ↦ (hh₁_pos s hs).le) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hineq] with s hs hle
  exact hle.trans ((div_le_iff₀ (hh₁_pos s hs)).mp (le_csSup hbdd (Set.mem_image_of_mem _ hs)))

/-- Constant-ratio Grönwall inequality on `[0, t]` (`0 ≤ t`) for mild integral evolutions. -/
theorem gronwall_le_const_add_init_of_integral_ineq {y G h₁ h₂ : ℝ → ℝ} {t M : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hy0 : 0 ≤ y 0) (hG : IntegrableOn G (Set.Icc 0 t) volume)
    (hy : ∀ s ∈ Set.Icc 0 t, y s = y 0 + ∫ τ in (0 : ℝ)..s, G τ)
    (hh₁ : ContinuousOn h₁ (Set.Icc 0 t)) (hh₁_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ h₁ s)
    (hineq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), G s + h₁ s * y s ≤ h₂ s)
    (hbound : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), h₂ s ≤ M * h₁ s) : y t ≤ M + y 0 :=
  gronwall_le_const_add_init_of_bound ht hM hy0 hG hy hh₁ hh₁_nonneg
    (by filter_upwards [hineq, hbound] with s h1 h2; exact h1.trans h2)

end IntegralGronwall

end Papers.arxiv_2406_15077

end
