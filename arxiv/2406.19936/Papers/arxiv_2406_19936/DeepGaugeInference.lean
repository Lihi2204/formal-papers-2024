module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum J. R. Murphy-Barltrop, Reetam
   Majumder, Jordan Richards, "Deep Learning of Multivariate Extremes via a Geometric
   Representation", arXiv:2406.19936, https://arxiv.org/abs/2406.19936. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.ExtremeValue.AngularDependence
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Probability.Quantile
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2406_19936.ExtendedADF
public import Papers.arxiv_2406_19936.RescaledGauge

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf


/-!
# DeepGauge Inference, Goodness-of-Fit Diagnostics, and Parametric Copula Benchmarks

Formalization of Section 3, Appendix A (A.1–A.2), Appendix B.9, and Section 4.2 of Callum J. R.
Murphy-Barltrop, Reetam Majumder, and Jordan Richards, *Deep Learning of Multivariate Extremes via
a Geometric Representation* (`arXiv:2406.19936v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.19936».mkDeepGaugeMLP`, `Papers.«arxiv-2406.19936».deepRadialThreshold`,
  `Papers.«arxiv-2406.19936».deepUnscaledGauge`, `Papers.«arxiv-2406.19936».deepRescaledGauge`,
  `Papers.«arxiv-2406.19936».tiltedLoss`, `Papers.«arxiv-2406.19936».empQuantileRisk`,
  `Papers.«arxiv-2406.19936».pretrainGaugeLoss`: ReLU MLP DeepGauge models and training objectives.
- `Papers.«arxiv-2406.19936».truncGammaPDF`, `Papers.«arxiv-2406.19936».truncGammaMeasure`,
  `Papers.«arxiv-2406.19936».truncGammaNLL`,
  `Papers.«arxiv-2406.19936».truncGammaNLL_eq_neg_log_truncGammaPDF`: left-truncated Gamma law and
  negative log-likelihood.
- `Papers.«arxiv-2406.19936».structureVar`, `Papers.«arxiv-2406.19936».empExtendedADF`,
  `Papers.«arxiv-2406.19936».jointTailProb_cond_factorization`,
  `Papers.«arxiv-2406.19936».truncGammaPIT`, `Papers.«arxiv-2406.19936».hasLaw_truncGammaPIT`,
  `Papers.«arxiv-2406.19936».tendsto_extADFScaledExcess_tail`,
  `Papers.«arxiv-2406.19936».returnLevelRadius`, `Papers.«arxiv-2406.19936».returnLevelSet`,
  `Papers.«arxiv-2406.19936».bivariateSlice`: empirical extended ADF, tail factorization, PIT and
  excess diagnostics, calibrated return level sets, and bivariate limit-set slices.
- `Papers.«arxiv-2406.19936».gaussianCopulaGauge`,
  `Papers.«arxiv-2406.19936».studentTCopulaGauge`, `Papers.«arxiv-2406.19936».mcGaugeISE`,
  `Papers.«arxiv-2406.19936».deepGauge2DWitness_valid`,
  `Papers.«arxiv-2406.19936».gaussianCopula2DWitness_valid`: parametric copula benchmark gauges,
  Monte Carlo integrated squared error, and 2D non-vacuity witnesses.

## Source correspondence

`main_JASA.tex` (`arXiv:2406.19936v1`):
- Section 3 (`\label{sec:methods}`), Section 3.1 (Overview), and Section 3.2
  (`\label{sec:estimation_gauge_adf}`, Eq. `\label{eqn:trunc_gamma_assum}`): `truncGammaPDF`,
  `truncGammaMeasure`, `truncGammaMeasure_eq_cond`, `isProbabilityMeasure_truncGammaMeasure`,
  `integral_truncGammaPDF_eq_one`.
- Section 3.3 (`\label{sec:method:neuralnets}`, Eqs. `\label{eq:emp_loss}`, `\label{eq:nll}`):
  `deepRadialThreshold`, `deepUnscaledGauge`, `deepUnscaledRadial`, `deepRescaledGauge`,
  `deepRescaledGauge_valid`, `tiltedLoss`, `tiltedLoss_nonneg`, `empQuantileRisk`,
  `truncGammaNLL`, `truncGammaNLL_eq_neg_log_truncGammaPDF`, `empTruncGammaNLLRisk`.
- Section 3.4 (`\label{sec:method:est_ADF}`, Eqs. `\label{eq:ADF_prob_form}`,
  `\label{eq:ADF_emp}`): `structureVar`, `empRayScale`, `empMaxRayScale`, `empExtendedADF`,
  `linftyNorm_le_empExtendedADF`, `empExtendedADF_le_of_sample_on_ray`,
  `jointTailEvent_eq_structureVar`, `jointTailProb_cond_factorization`, `adfTailProbEst`.
- Section 3.5 (`\label{sec:inference:gof}`), Appendix B.9 (`\label{appen:extend_ADF}`, Algorithm
  `\label{alg:adf}`): `truncGammaPIT`, `hasLaw_truncGammaPIT`, `extADFScaledExcess`,
  `tendsto_extADFScaledExcess_tail`, `returnLevelTargetCDF`, `returnLevelRadius`, `returnLevelSet`,
  `measureReal_Iic_returnLevelRadius`, `empReturnProp`, `bivariateSlice`,
  `bivariateSlice_subset_unitSquare`, `bivariateSlice_tildeG_eq_image`,
  `angle_coord_eq_zero_iff_scaled_obs`.
- Appendix A.1 (`\label{appendix:NN1}`, Eq. `\label{Eq:MLP}`) and Appendix A.2
  (`\label{sec:methods:estimation:training}`): `mkDeepGaugeMLP`, `mlpScalarEval`,
  `continuous_mlpScalarEval`, `deepGauge2DParams`, `deepGauge2DWitness_valid`,
  `pretrainInitialGauge`, `pretrainGaugeLoss`, `pretrainGaugeLoss_nonneg_and_valid`.
- Section 4.2 (`\label{sec:sim_study:models}`, Eq. `\label{eq:ISE}`): `signedSqrtVec`,
  `gaussianCopulaGauge`, `linftyNorm_le_gaussianCopulaGauge`, `studentTCopulaGauge`,
  `linftyNorm_le_studentTCopulaGauge`, `sphereSurfaceArea`, `mcGaugeISE`, `mcGaugeISE_nonneg`,
  `gaussianCopula2DWitness_valid`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_19936

open Filter Matrix MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Pointwise

private lemma ne_zero_of_mem_sphere_one {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : w ≠ 0 := fun h ↦
  (zero_ne_one' ℝ) (by simpa [h] using mem_sphere_zero_iff_norm.mp hw)
private lemma continuous_sum_fin {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. ReLU MLP Architecture, DeepGauge Models, and Training Losses -/

section DeepGaugeMLP
open TauCeti.Neuromanifold
/-- Depth-`(N + 1)` ReLU MLP specification with input width `d` and scalar output width `1`. -/
def mkDeepGaugeMLP (d N : ℕ) (hiddenWidth : Fin N → ℕ) : MLPSpec ℝ (N + 1) where
  width i := if i.1 = 0 then d else if h : i.1 - 1 < N then hiddenWidth ⟨i.1 - 1, h⟩ else 1
  activation _ t := max 0 t
@[simp, grind =] theorem mkDeepGaugeMLP_width_zero (d N : ℕ) (hw : Fin N → ℕ) :
    (mkDeepGaugeMLP d N hw).width 0 = d := rfl
@[simp, grind =] theorem mkDeepGaugeMLP_width_hidden (d N : ℕ) (hw : Fin N → ℕ) (j : Fin N) :
    (mkDeepGaugeMLP d N hw).width j.castSucc.succ = hw j := by simp [mkDeepGaugeMLP]
@[simp, grind =] theorem mkDeepGaugeMLP_width_last (d N : ℕ) (hw : Fin N → ℕ) :
    (mkDeepGaugeMLP d N hw).width (Fin.last (N + 1)) = 1 := by simp [mkDeepGaugeMLP]
/-- Coordinatewise hidden activation of `mkDeepGaugeMLP` agrees with `reluActivation`. -/
theorem mkDeepGaugeMLP_activation_eq_relu {ι : Type*} (d N : ℕ) (hw : Fin N → ℕ)
    (j : Fin ((N + 1) - 1)) (x : ι → ℝ) :
    Pi.map (fun _ ↦ (mkDeepGaugeMLP d N hw).activation j) x = reluActivation PUnit.unit x := by
  ext i; simp [mkDeepGaugeMLP]
/-- Evaluates an `MLPSpec ℝ L` with input width `d` and output width `1` on `EuclideanSpace`. -/
def mlpScalarEval {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d) (hL : A.width (Fin.last L) = 1)
    (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  A.realize θ (fun i ↦ w (i.cast h0)) ((0 : Fin 1).cast hL.symm)
theorem mlpScalarEval_def {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) :
    mlpScalarEval A h0 hL θ w = A.realize θ (fun i ↦ w (i.cast h0)) ((0 : Fin 1).cast hL.symm) :=
  rfl
private lemma continuous_evalPrefix {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    ∀ k : Fin (L + 1), Continuous fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x k := by
  intro k; induction k using Fin.induction with
  | zero => simpa [MLPSpec.evalPrefix_zero] using continuous_id'
  | succ i ih =>
    have hlayer : Continuous (A.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [A.layerActivation_of_lt i hi]; exact hact ⟨i.val, by omega⟩
      · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact continuous_id
    have hsucc : (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i.succ) = fun x j ↦
        A.layerActivation i ((∑ m, (θ i).1 j m * A.evalPrefix θ x i.castSucc m) + (θ i).2 j) := by
      ext x j; simp [MLPSpec.evalPrefix_succ, mulVec, dotProduct]
    rw [hsucc]; refine continuous_pi fun j ↦ hlayer.comp ((continuous_sum_fin _ fun m _ ↦
      continuous_const.mul ((continuous_apply m).comp ih)).add continuous_const)
/-- `mlpScalarEval A h0 hL θ` is continuous whenever hidden activations of `A` are continuous. -/
theorem continuous_mlpScalarEval {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (hact : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    Continuous (mlpScalarEval A h0 hL θ) := by
  have hin : Continuous fun (w : EuclideanSpace ℝ (Fin d)) (i : Fin (A.width 0)) ↦ w (i.cast h0) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (i.cast h0)
  exact ((continuous_apply ((0 : Fin 1).cast hL.symm)).comp
    ((continuous_evalPrefix A hact θ (Fin.last L)).comp hin)).congr fun _ ↦ by
      simp [mlpScalarEval_def, MLPSpec.realize_def]
/-- Every hidden activation of `mkDeepGaugeMLP` is continuous. -/
theorem continuous_mkDeepGaugeMLP_activation (d N : ℕ) (hw : Fin N → ℕ) (j : Fin ((N + 1) - 1)) :
    Continuous ((mkDeepGaugeMLP d N hw).activation j) := continuous_const.max continuous_id
/-- DeepGauge neural radial threshold model `r_τ(w) = exp(m_ψ(w))`. -/
def deepRadialThreshold {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  exp (mlpScalarEval A h0 hL θ w)
/-- `deepRadialThreshold` is strictly positive everywhere. -/
theorem deepRadialThreshold_pos {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) :
    0 < deepRadialThreshold A h0 hL θ w := exp_pos _
/-- `deepRadialThreshold` is continuous whenever hidden activations are continuous. -/
theorem continuous_deepRadialThreshold {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (hact : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    Continuous (deepRadialThreshold A h0 hL θ) :=
  continuous_exp.comp (continuous_mlpScalarEval A h0 hL hact θ)
/-- DeepGauge unscaled gauge model `g_ψ(w) = max(m_ψ(w), 0) + ‖w‖_∞`. -/
def deepUnscaledGauge {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (mlpScalarEval A h0 hL θ w) 0 + linftyNorm w
/-- `deepUnscaledGauge` is continuous whenever hidden activations are continuous. -/
theorem continuous_deepUnscaledGauge {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (hact : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    Continuous (deepUnscaledGauge A h0 hL θ) :=
  ((continuous_mlpScalarEval A h0 hL hact θ).max continuous_const).add continuous_linftyNorm
/-- `deepUnscaledGauge` dominates `linftyNorm` everywhere. -/
theorem linftyNorm_le_deepUnscaledGauge {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) :
    linftyNorm w ≤ deepUnscaledGauge A h0 hL θ w := le_add_of_nonneg_left (le_max_right _ 0)
/-- On the unit sphere, `deepUnscaledGauge` is strictly positive. -/
theorem deepUnscaledGauge_pos_on_sphere {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : 0 < deepUnscaledGauge A h0 hL θ w :=
  (linftyNorm_pos_of_ne_zero (ne_zero_of_mem_sphere_one hw)).trans_le
    (linftyNorm_le_deepUnscaledGauge A h0 hL θ w)
/-- Unscaled radial boundary function `(deepUnscaledGauge A h0 hL θ w)⁻¹`. -/
def deepUnscaledRadial {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (deepUnscaledGauge A h0 hL θ w)⁻¹
/-- `deepUnscaledRadial` is continuous and strictly positive on the unit sphere. -/
theorem continuousOn_deepUnscaledRadial {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (hact : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    ContinuousOn (deepUnscaledRadial A h0 hL θ) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
    ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < deepUnscaledRadial A h0 hL θ w :=
  ⟨(continuous_deepUnscaledGauge A h0 hL hact θ).continuousOn.inv₀ fun _ hw ↦
      (deepUnscaledGauge_pos_on_sphere A h0 hL θ hw).ne',
    fun _ hw ↦ inv_pos.mpr (deepUnscaledGauge_pos_on_sphere A h0 hL θ hw)⟩
/-- DeepGauge rescaled gauge estimate `tildeG (deepUnscaledRadial A h0 hL θ)` on the sphere. -/
def deepRescaledGauge {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (θ : A.Parameters) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  tildeG (deepUnscaledRadial A h0 hL θ) w
/-- `deepRescaledGauge` is continuous on `sphere 0 1`, `≥ linftyNorm`, and yields a star body. -/
theorem deepRescaledGauge_valid {d L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (hact : ∀ j, Continuous (A.activation j)) (θ : A.Parameters) :
    ContinuousOn (deepRescaledGauge A h0 hL θ) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
    (∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      linftyNorm w ≤ deepRescaledGauge A h0 hL θ w) ∧
    Convex.IsStarBody (rescaledLimitSet (deepUnscaledRadial A h0 hL θ)) ∧
    rescaledLimitSet (deepUnscaledRadial A h0 hL θ) ⊆ {x | linftyNorm x ≤ 1} ∧
    (∀ i : Fin d, (∃ x ∈ rescaledLimitSet (deepUnscaledRadial A h0 hL θ), x i = 1) ∧
      (∃ x ∈ rescaledLimitSet (deepUnscaledRadial A h0 hL θ), x i = -1)) := by
  obtain ⟨hcont, hpos⟩ := continuousOn_deepUnscaledRadial A h0 hL hact θ
  have h := corol_all_properties hcont hpos
  exact ⟨continuousOn_tildeG hcont hpos, (corol_rescaled_gauge_estimate hcont hpos).1,
    h.1, h.2.1, h.2.2⟩
/-- Koenker tilted (pinball) loss `ρ_τ(z) = z * (τ - 1_{z < 0})`. -/
def tiltedLoss (τ z : ℝ) : ℝ := z * (τ - if z < 0 then 1 else 0)
/-- For `τ ∈ [0, 1]`, `tiltedLoss τ z` is everywhere nonnegative. -/
theorem tiltedLoss_nonneg {τ z : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 0 ≤ tiltedLoss τ z := by
  rw [tiltedLoss]
  by_cases hz : z < 0
  · rw [ite_eq_left hz]
    exact mul_nonneg_of_nonpos_of_nonpos hz.le (sub_nonpos.mpr h1)
  · rw [ite_eq_right hz]
    exact mul_nonneg (not_lt.mp hz) (sub_nonneg.mpr h0)
/-- Empirical quantile risk `(1 / n) * ∑_j ρ_τ(r_j - rHat(w_j))`. -/
def empQuantileRisk {d n : ℕ} (τ : ℝ) (rObs : Fin n → ℝ)
    (wObs : Fin n → EuclideanSpace ℝ (Fin d)) (rHat : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, tiltedLoss τ (rObs j - rHat (wObs j))
/-- For `τ ∈ [0, 1]`, `empQuantileRisk` is everywhere nonnegative. -/
theorem empQuantileRisk_nonneg {d n : ℕ} {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (rObs : Fin n → ℝ)
    (wObs : Fin n → EuclideanSpace ℝ (Fin d)) (rHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ empQuantileRisk τ rObs wObs rHat :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) <|
    Finset.sum_nonneg fun _ _ ↦ tiltedLoss_nonneg h0 h1
/-- Initial rescaled gauge estimate `tildeG rHat w` derived from radial threshold `rHat`. -/
def pretrainInitialGauge {d : ℕ} (rHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ := tildeG rHat w
/-- Pre-training squared-error objective matching `gTil` to `pretrainInitialGauge rHat`. -/
def pretrainGaugeLoss {d m : ℕ} (wGrid : Fin m → EuclideanSpace ℝ (Fin d))
    (rHat gTil : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, (pretrainInitialGauge rHat (wGrid j) - gTil (wGrid j)) ^ 2
/-- `pretrainGaugeLoss ≥ 0` and `pretrainInitialGauge (deepRadialThreshold ...)` is valid. -/
theorem pretrainGaugeLoss_nonneg_and_valid {d m L : ℕ} (A : MLPSpec ℝ L) (h0 : A.width 0 = d)
    (hL : A.width (Fin.last L) = 1) (hact : ∀ j, Continuous (A.activation j)) (θ : A.Parameters)
    (wGrid : Fin m → EuclideanSpace ℝ (Fin d)) (gTil : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ pretrainGaugeLoss wGrid (deepRadialThreshold A h0 hL θ) gTil ∧
    (∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      linftyNorm w ≤ pretrainInitialGauge (deepRadialThreshold A h0 hL θ) w) ∧
    Convex.IsStarBody (rescaledLimitSet (deepRadialThreshold A h0 hL θ)) ∧
    rescaledLimitSet (deepRadialThreshold A h0 hL θ) ⊆ {x | linftyNorm x ≤ 1} := by
  have hcont : ContinuousOn (deepRadialThreshold A h0 hL θ)
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (continuous_deepRadialThreshold A h0 hL hact θ).continuousOn
  have hpos : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < deepRadialThreshold A h0 hL θ w := fun w _ ↦ deepRadialThreshold_pos A h0 hL θ w
  exact ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), (corol_rescaled_gauge_estimate hcont hpos).1,
    (corol_all_properties hcont hpos).1, (corol_all_properties hcont hpos).2.1⟩
end DeepGaugeMLP

/-! ### 2. Truncated Gamma Distribution and Negative Log-Likelihood -/

section TruncatedGamma
/-- Density of the left-truncated Gamma distribution on `(r₀, ∞)`. -/
def truncGammaPDF (α β r₀ r : ℝ) : ℝ :=
  if r₀ < r then gammaPDFReal α β r / regularizedUpperGamma α (β * r₀) else 0
@[simp, grind =] theorem truncGammaPDF_of_le (α β : ℝ) {r₀ r : ℝ} (hr : r ≤ r₀) :
    truncGammaPDF α β r₀ r = 0 := ite_eq_right_iff.mpr fun hlt ↦ absurd hr hlt.not_ge
@[simp, grind =] theorem truncGammaPDF_of_gt (α β : ℝ) {r₀ r : ℝ} (hr : r₀ < r) :
    truncGammaPDF α β r₀ r = gammaPDFReal α β r / regularizedUpperGamma α (β * r₀) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot
@[fun_prop] theorem measurable_truncGammaPDF (α β r₀ : ℝ) : Measurable (truncGammaPDF α β r₀) :=
  Measurable.ite measurableSet_Ioi ((measurable_gammaPDFReal α β).div_const _) measurable_const
/-- For `0 < α` and `0 < β`, `truncGammaPDF α β r₀` is nonnegative everywhere. -/
theorem truncGammaPDF_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r₀ r : ℝ) :
    0 ≤ truncGammaPDF α β r₀ r := by
  by_cases hr : r₀ < r
  · rw [truncGammaPDF_of_gt α β hr]
    exact div_nonneg (gammaPDFReal_nonneg hα hβ r) (regularizedUpperGamma_pos hα (β * r₀)).le
  · rw [truncGammaPDF_of_le α β (not_lt.mp hr)]
/-- Measure on `ℝ` with density `truncGammaPDF α β r₀` against Lebesgue measure. -/
def truncGammaMeasure (α β r₀ : ℝ) : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal (truncGammaPDF α β r₀ r))
/-- Upper tail mass of `gammaMeasure α β` above `r₀` is `regularizedUpperGamma α (β * r₀) > 0`. -/
theorem measureReal_Ioi_gammaMeasure_eq_regularizedUpperGamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (r₀ : ℝ) : (gammaMeasure α β).real (Ioi r₀) = regularizedUpperGamma α (β * r₀) ∧
      0 < regularizedUpperGamma α (β * r₀) := by
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hα hβ r₀,
    ← regularizedUpperGamma_eq_one_sub hα (β * r₀)]
  exact ⟨rfl, regularizedUpperGamma_pos hα (β * r₀)⟩
/-- Exact identification `truncGammaMeasure α β r₀ = (gammaMeasure α β)[|Ioi r₀]`. -/
theorem truncGammaMeasure_eq_cond {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r₀ : ℝ) :
    truncGammaMeasure α β r₀ = (gammaMeasure α β)[|Ioi r₀] := by
  have hprob : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  let Q₀ := regularizedUpperGamma α (β * r₀); have hQ₀_pos := regularizedUpperGamma_pos hα (β * r₀)
  ext s hs; rw [truncGammaMeasure, withDensity_apply _ hs, cond_apply measurableSet_Ioi,
    ← ofReal_measureReal, (measureReal_Ioi_gammaMeasure_eq_regularizedUpperGamma hα hβ r₀).1,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_Ioi.inter hs)]
  have hfun : (fun r ↦ ENNReal.ofReal (truncGammaPDF α β r₀ r)) =
      (Ioi r₀).indicator (fun r ↦ (ENNReal.ofReal Q₀)⁻¹ * ENNReal.ofReal (gammaPDFReal α β r)) := by
    ext r; by_cases hr : r₀ < r
    · rw [Set.indicator_of_mem hr, truncGammaPDF_of_gt α β hr, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hQ₀_pos.le), ENNReal.ofReal_inv_of_pos hQ₀_pos]
    · rw [Set.indicator_of_notMem hr, truncGammaPDF_of_le α β (not_lt.mp hr), ENNReal.ofReal_zero]
  rw [hfun, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    lintegral_const_mul _ (measurable_gammaPDFReal α β).ennreal_ofReal]
/-- For `0 < α` and `0 < β`, `truncGammaMeasure α β r₀` is a probability measure. -/
theorem isProbabilityMeasure_truncGammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r₀ : ℝ) :
    IsProbabilityMeasure (truncGammaMeasure α β r₀) := by
  have hprob : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  rw [truncGammaMeasure_eq_cond hα hβ r₀]; refine cond_isProbabilityMeasure ?_
  rw [← ofReal_measureReal, (measureReal_Ioi_gammaMeasure_eq_regularizedUpperGamma hα hβ r₀).1]
  exact (ENNReal.ofReal_pos.mpr (regularizedUpperGamma_pos hα (β * r₀))).ne'
/-- Lebesgue `ℝ≥0∞`-integral of `truncGammaPDF α β r₀` equals `1` for `0 < α` and `0 < β`. -/
theorem lintegral_truncGammaPDF_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r₀ : ℝ) :
    ∫⁻ r, ENNReal.ofReal (truncGammaPDF α β r₀ r) = 1 := by
  have hprob := isProbabilityMeasure_truncGammaMeasure hα hβ r₀
  simpa [truncGammaMeasure, withDensity_apply _ MeasurableSet.univ] using
    measure_univ (μ := truncGammaMeasure α β r₀)
/-- Bochner integral of `truncGammaPDF α β r₀` over `ℝ` equals `1` for `0 < α` and `0 < β`. -/
theorem integral_truncGammaPDF_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r₀ : ℝ) :
    ∫ r, truncGammaPDF α β r₀ r = 1 := by
  have hlin := lintegral_truncGammaPDF_eq_one hα hβ r₀
  have hint : Integrable (truncGammaPDF α β r₀) :=
    ⟨(measurable_truncGammaPDF α β r₀).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, (funext fun r ↦ Real.eNorm_eq_ofReal
        (truncGammaPDF_nonneg hα hβ r₀ r) : (fun r ↦ ‖truncGammaPDF α β r₀ r‖ₑ) = _), hlin]
      exact ENNReal.one_lt_top⟩
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (truncGammaPDF_nonneg hα hβ r₀))
  rw [hlin] at h_ofReal
  simpa [ENNReal.toReal_ofReal (integral_nonneg (truncGammaPDF_nonneg hα hβ r₀))] using
    congrArg ENNReal.toReal h_ofReal
/-- Truncated Gamma negative log-likelihood loss on radial exceedances `r > rTau`. -/
def truncGammaNLL (r gVal α rTau : ℝ) : ℝ :=
  -(if rTau < r then α * log gVal + (α - 1) * log r - r * gVal -
      log (Gamma α) - log (regularizedUpperGamma α (gVal * rTau)) else 0)
/-- On `rTau < r` (`0 < α`, `0 < gVal`, `0 ≤ rTau`), `truncGammaNLL = -log truncGammaPDF`. -/
theorem truncGammaNLL_eq_neg_log_truncGammaPDF {r gVal α rTau : ℝ} (hα : 0 < α) (hg : 0 < gVal)
    (hrTau : 0 ≤ rTau) (hr : rTau < r) :
    truncGammaNLL r gVal α rTau = -log (truncGammaPDF α gVal rTau r) := by
  have hr_pos : 0 < r := hrTau.trans_lt hr; have hΓ : 0 < Gamma α := Gamma_pos_of_pos hα
  rw [truncGammaNLL, ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot, truncGammaPDF_of_gt α gVal hr,
    log_div (gammaPDFReal_pos hα hg hr_pos).ne' (regularizedUpperGamma_pos hα (gVal * rTau)).ne',
    TauCeti.Probability.gammaPDFReal_of_nonneg hr_pos.le,
    log_mul (mul_pos (div_pos (rpow_pos_of_pos hg α) hΓ) (rpow_pos_of_pos hr_pos (α - 1))).ne'
      (exp_pos _).ne',
    log_mul (div_pos (rpow_pos_of_pos hg α) hΓ).ne' (rpow_pos_of_pos hr_pos (α - 1)).ne',
    log_div (rpow_pos_of_pos hg α).ne' hΓ.ne', log_rpow hg, log_rpow hr_pos, log_exp]; ring
/-- Empirical truncated Gamma NLL objective `(1 / n) * ∑_j truncGammaNLL ...`. -/
def empTruncGammaNLLRisk {d n : ℕ} (rObs : Fin n → ℝ) (wObs : Fin n → EuclideanSpace ℝ (Fin d))
    (gTil : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (rTau : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, truncGammaNLL (rObs j) (gTil (wObs j)) α (rTau (wObs j))
end TruncatedGamma

/-! ### 3. Empirical Extended ADF and Joint Tail Probability Estimation -/

section EmpiricalExtendedADF

/-- Min-projection structure variable `T_w(x) = min_i (x_i / w_i)`. -/
def structureVar {d : ℕ} [NeZero d] (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ x i / w i)
theorem structureVar_def {d : ℕ} [NeZero d] (w x : EuclideanSpace ℝ (Fin d)) :
    structureVar w x = Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ x i / w i) := rfl
@[simp, grind =] theorem lt_structureVar_iff {d : ℕ} [NeZero d] (w x : EuclideanSpace ℝ (Fin d))
    (u : ℝ) : u < structureVar w x ↔ ∀ i : Fin d, u < x i / w i := lt_inf'_iff_forall_lt x w u
@[fun_prop] theorem continuous_structureVar {d : ℕ} [NeZero d] (w : EuclideanSpace ℝ (Fin d)) :
    Continuous (structureVar w) := by
  have h : Continuous (Finset.univ.inf' Finset.univ_nonempty
      fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦ x i / w i) :=
    Continuous.finset_inf' Finset.univ_nonempty fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).div_const (w i)
  exact h.congr fun x ↦ by simp [structureVar]
@[fun_prop] theorem measurable_structureVar {d : ℕ} [NeZero d] (w : EuclideanSpace ℝ (Fin d)) :
    Measurable (structureVar w) := (continuous_structureVar w).measurable
/-- Single-candidate ray-scaling factor `‖w‖_∞ * min_i (xTil_i / w_i)`. -/
def empRayScale {d : ℕ} [NeZero d] (xTil w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  linftyNorm w * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ xTil i / w i)
/-- Sample maximum ray-scaling factor `max_j empRayScale (samples j) w`. -/
def empMaxRayScale {d n : ℕ} [NeZero d] [NeZero n] (samples : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ empRayScale (samples j) w)
/-- Empirical extended ADF estimator `‖w‖_∞ / empMaxRayScale samples w`. -/
def empExtendedADF {d n : ℕ} [NeZero d] [NeZero n] (samples : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : ℝ := linftyNorm w / empMaxRayScale samples w
/-- Every candidate `xTil` in `[-1, 1]^d` yields `empRayScale xTil w ≤ 1` on `nonAxisSphere d`. -/
theorem empRayScale_le_one {d : ℕ} [NeZero d] {xTil w : EuclideanSpace ℝ (Fin d)}
    (hx : linftyNorm xTil ≤ 1) (hw : w ∈ nonAxisSphere d) : empRayScale xTil w ≤ 1 := by
  have hnorm_pos : 0 < linftyNorm w :=
    linftyNorm_pos_of_ne_zero (ne_zero_of_mem_sphere_one (mem_nonAxisSphere_iff.mp hw).1)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin d ↦ |w i|)
  have hwi₀ : |w i₀| = linftyNorm w := hi₀ ▸ le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ abs_apply_le_linftyNorm w i)
    ((linftyNorm_le_iff (Finset.le_sup'_of_le _ (Finset.mem_univ i₀) (abs_nonneg _))).mpr
      fun i ↦ Finset.le_sup' (fun k : Fin d ↦ |w k|) (Finset.mem_univ i))
  have hinf_le : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ xTil i / w i) ≤
      (linftyNorm w)⁻¹ := by
    calc Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ xTil i / w i)
        ≤ |xTil i₀| / |w i₀| :=
          (Finset.inf'_le _ (Finset.mem_univ i₀)).trans ((le_abs_self _).trans_eq (abs_div _ _))
      _ ≤ (linftyNorm w)⁻¹ := by
          rw [hwi₀, ← one_div]
          exact div_le_div_of_nonneg_right ((abs_apply_le_linftyNorm xTil i₀).trans hx) hnorm_pos.le
  exact (mul_le_mul_of_nonneg_left hinf_le hnorm_pos.le).trans_eq (mul_inv_cancel₀ hnorm_pos.ne')
/-- Any `xTil ∈ unitLevelSet g` in `[-1, 1]^d` with `0 < empRayScale` bounds `extRayScaleCoeff`. -/
theorem empRayScale_le_extRayScaleCoeff {d : ℕ} [NeZero d] {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {xTil w : EuclideanSpace ℝ (Fin d)} (hx_unit : xTil ∈ unitLevelSet g)
    (hx_cube : linftyNorm xTil ≤ 1) (hw : w ∈ nonAxisSphere d) (hr_pos : 0 < empRayScale xTil w) :
    empRayScale xTil w ≤ extRayScaleCoeff g w := by
  let r := empRayScale xTil w; have hw_nz := (mem_nonAxisSphere_iff.mp hw).2
  have hnorm_pos : 0 < linftyNorm w :=
    linftyNorm_pos_of_ne_zero (ne_zero_of_mem_sphere_one (mem_nonAxisSphere_iff.mp hw).1)
  refine le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨⟨hr_pos.le, empRayScale_le_one hx_cube hw⟩,
    ⟨xTil, Set.mem_smul_set.mpr ⟨r⁻¹ • xTil, fun i ↦ ?_, smul_inv_smul₀ hr_pos.ne' xTil⟩, hx_unit⟩⟩
  have hmin : r ≤ linftyNorm w * (xTil i / w i) :=
    mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hnorm_pos.le
  have hdiv : (linftyNorm w)⁻¹ ≤ (w i)⁻¹ * (xTil i / r) := by
    have h2 := div_le_div_of_nonneg_right ((div_le_iff₀' hnorm_pos).mpr hmin) hr_pos.le
    rw [div_right_comm, div_self hr_pos.ne', one_div] at h2
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
  simp only [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  by_cases hwi : 0 ≤ w i
  · have hwi_pos := lt_of_le_of_ne hwi (hw_nz i).symm
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hwi hnot]
    have hm := mul_le_mul_of_nonneg_left hdiv hwi_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hwi_pos.ne', one_mul, ← div_eq_mul_inv] at hm
  · have hwi_neg := lt_of_not_ge hwi
    rw [ite_eq_right_iff.mpr fun hge ↦ absurd hwi_neg hge.not_gt]
    have hm := mul_le_mul_of_nonpos_left hdiv hwi_neg.le
    rwa [← mul_assoc, mul_inv_cancel₀ hwi_neg.ne, one_mul, ← div_eq_mul_inv] at hm
/-- Samples in `[-1, 1]^d` satisfy `empMaxRayScale ≤ 1` and `linftyNorm w ≤ empExtendedADF`. -/
theorem linftyNorm_le_empExtendedADF {d n : ℕ} [NeZero d] [NeZero n]
    {samples : Fin n → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hsamp : ∀ j : Fin n, linftyNorm (samples j) ≤ 1) (hw : w ∈ nonAxisSphere d) :
    empMaxRayScale samples w ≤ 1 ∧
      (0 < empMaxRayScale samples w → linftyNorm w ≤ empExtendedADF samples w) := by
  have hle1 := Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ empRayScale_le_one (hsamp j) hw
  exact ⟨hle1, fun hpos ↦
    (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (linftyNorm_nonneg w) hle1)⟩
/-- On `nonAxisSphere d`, a sample `j₀` at `(gTil w)⁻¹ • w` gives `empExtendedADF ≤ gTil w`. -/
theorem empExtendedADF_le_of_sample_on_ray {d n : ℕ} [NeZero d] [NeZero n]
    {samples : Fin n → EuclideanSpace ℝ (Fin d)} {gTil : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ nonAxisSphere d) (hg : 0 < gTil w)
    {j₀ : Fin n} (hj₀ : samples j₀ = (gTil w)⁻¹ • w) :
    0 < empMaxRayScale samples w ∧ empExtendedADF samples w ≤ gTil w := by
  have hw_nz := (mem_nonAxisSphere_iff.mp hw).2
  have hnorm_pos : 0 < linftyNorm w :=
    linftyNorm_pos_of_ne_zero (ne_zero_of_mem_sphere_one (mem_nonAxisSphere_iff.mp hw).1)
  have hj₀_scale : empRayScale (samples j₀) w = linftyNorm w * (gTil w)⁻¹ := by
    rw [empRayScale, hj₀]
    simp_rw [show ∀ i : Fin d, (((gTil w)⁻¹ • w) i) / w i = (gTil w)⁻¹ from fun i ↦ by
      simp [mul_div_cancel_right₀ _ (hw_nz i)], Finset.inf'_const]
  have hle_max : linftyNorm w * (gTil w)⁻¹ ≤ empMaxRayScale samples w :=
    hj₀_scale ▸ Finset.le_sup' (fun j : Fin n ↦ empRayScale (samples j) w) (Finset.mem_univ j₀)
  have hmax_pos := (mul_pos hnorm_pos (inv_pos.mpr hg)).trans_le hle_max
  refine ⟨hmax_pos, (div_le_iff₀ hmax_pos).mpr ?_⟩
  calc linftyNorm w = (linftyNorm w * (gTil w)⁻¹) * gTil w := by
        rw [mul_assoc, inv_mul_cancel₀ hg.ne', mul_one]
    _ ≤ gTil w * empMaxRayScale samples w :=
        (mul_le_mul_of_nonneg_right hle_max hg.le).trans_eq (mul_comm _ _)
/-- For `x` with all coordinates nonzero (`r = ‖x‖`, `w = r⁻¹ • x`), `w ∈ nonAxisSphere d` and
`{∀ i, signCoord (x i) * x i < signCoord (x i) * X ω i} = {r < structureVar w (X ω)}`. -/
theorem jointTailEvent_eq_structureVar {Ω : Type*} {d : ℕ} [NeZero d]
    (X : Ω → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx_nz : ∀ i, x i ≠ 0) :
    let r := ‖x‖; let w := r⁻¹ • x
    0 < r ∧ w ∈ nonAxisSphere d ∧
      {ω : Ω | ∀ i : Fin d, signCoord (x i) * x i < signCoord (x i) * X ω i} =
        {ω : Ω | r < structureVar w (X ω)} := by
  intro r w; have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦ hx_nz ⟨0, NeZero.pos d⟩ (by simp [h])
  have hw_sph : w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_pos.ne']
  refine ⟨hr_pos, mem_nonAxisSphere_iff.mpr ⟨hw_sph, fun i ↦
    mul_ne_zero (inv_ne_zero hr_pos.ne') (hx_nz i)⟩, ?_⟩
  ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_structureVar_iff]
  refine forall_congr' fun i ↦ ?_
  have hwi : w i = r⁻¹ * x i := rfl
  have hx_rw : x i = r * w i := by rw [hwi, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
  rcases lt_or_gt_of_ne (hx_nz i) with hneg | hpos
  · rw [signCoord_of_neg hneg, lt_div_iff_of_neg (hwi ▸ mul_neg_of_pos_of_neg
      (inv_pos.mpr hr_pos) hneg), ← hx_rw]; constructor <;> intro h <;> linarith
  · rw [signCoord_of_nonneg hpos.le, lt_div_iff₀ (hwi ▸ mul_pos (inv_pos.mpr hr_pos) hpos),
      ← hx_rw]; simp
/-- Conditional probability factorization for joint tail regions along `w = ‖x‖⁻¹ • x`. -/
theorem jointTailProb_cond_factorization {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    {x : EuclideanSpace ℝ (Fin d)} (hx_nz : ∀ i : Fin d, x i ≠ 0) {u : ℝ} (hu : u ≤ ‖x‖) :
    let r := ‖x‖; let w := r⁻¹ • x; let q := P.real {ω | structureVar w (X ω) ≤ u}
    P.real {ω | ∀ i : Fin d, signCoord (x i) * x i < signCoord (x i) * X ω i} =
      (P[|{ω | u < structureVar w (X ω)}]).real {ω | r < structureVar w (X ω)} * (1 - q) := by
  intro r w q; rw [(jointTailEvent_eq_structureVar X hx_nz).2.2]
  have hm_str : Measurable fun ω ↦ structureVar w (X ω) := (measurable_structureVar w).comp hX
  have hm_gt : MeasurableSet {ω | u < structureVar w (X ω)} :=
    measurableSet_lt measurable_const hm_str
  have hmul := cond_mul_eq_inter hm_gt {ω | r < structureVar w (X ω)} P
  rw [Set.inter_eq_self_of_subset_right fun _ hω ↦ lt_of_le_of_lt hu hω] at hmul
  have hreal : P.real {ω | r < structureVar w (X ω)} =
      (P[|{ω | u < structureVar w (X ω)}]).real {ω | r < structureVar w (X ω)} *
        P.real {ω | u < structureVar w (X ω)} := by
    simp only [measureReal_def, ← hmul, ENNReal.toReal_mul]
  have hcompl : {ω | u < structureVar w (X ω)} = {ω | structureVar w (X ω) ≤ u}ᶜ := by ext ω; simp
  rw [hreal, hcompl, probReal_compl_eq_one_sub (measurableSet_le hm_str measurable_const)]
/-- Semiparametric joint tail probability estimator on ray `‖x‖⁻¹ • x` above threshold `u`. -/
def adfTailProbEst {d : ℕ} (lamHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u q : ℝ) : ℝ :=
  exp (-lamHat (‖x‖⁻¹ • x) * (‖x‖ - u)) * (1 - q)
end EmpiricalExtendedADF

/-! ### 4. Goodness-of-Fit Diagnostics, Return Level Sets, and Bivariate Slices -/

section DiagnosticsAndReturnLevels
/-- Truncated Gamma probability integral transform to unit-exponential scale. -/
def truncGammaPIT (α β r₀ r : ℝ) : ℝ :=
  -log (regularizedUpperGamma α (β * r) / regularizedUpperGamma α (β * r₀))
@[fun_prop] theorem measurable_truncGammaPIT (α β r₀ : ℝ) : Measurable (truncGammaPIT α β r₀) :=
  (((continuous_regularizedUpperGamma α).comp
    (continuous_const.mul continuous_id)).div_const _).measurable.log.neg
/-- Pushing `truncGammaMeasure α β r₀` forward along `truncGammaPIT α β r₀` gives `expMeasure 1`. -/
theorem hasLaw_truncGammaPIT {α β r₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr₀ : 0 ≤ r₀) :
    HasLaw (truncGammaPIT α β r₀) (expMeasure 1) (truncGammaMeasure α β r₀) := by
  let μ := gammaMeasure α β; let Q₀ := regularizedUpperGamma α (β * r₀)
  have hQ₀_pos : 0 < Q₀ := regularizedUpperGamma_pos hα (β * r₀)
  have hQ₀_le : Q₀ ≤ 1 := regularizedUpperGamma_le_one α (β * r₀)
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hα hβ
  have hprob_tr := isProbabilityMeasure_truncGammaMeasure hα hβ r₀
  have hprob_exp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable (truncGammaPIT α β r₀) := measurable_truncGammaPIT α β r₀
  have hprob_map := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hprob_tr
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun y ↦ ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (Measure.map (truncGammaPIT α β r₀) (truncGammaMeasure α β r₀)).real (Iic y) =
    (expMeasure 1).real (Iic y)
  rw [measureReal_def, Measure.map_apply hm measurableSet_Iic, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos y, one_mul]
  have hcond_real (S : Set ℝ) : (truncGammaMeasure α β r₀).real S = μ.real (Ioi r₀ ∩ S) / Q₀ := by
    rw [truncGammaMeasure_eq_cond hα hβ r₀, measureReal_def, cond_apply measurableSet_Ioi,
      ENNReal.toReal_mul, ← measureReal_def, ← ofReal_measureReal,
      (measureReal_Ioi_gammaMeasure_eq_regularizedUpperGamma hα hβ r₀).1,
      ← ENNReal.ofReal_inv_of_pos hQ₀_pos, ENNReal.toReal_ofReal (inv_nonneg.mpr hQ₀_pos.le),
      div_eq_inv_mul]
  rw [hcond_real]
  have hS_eq (r : ℝ) (hr : r₀ < r) :
      r ∈ truncGammaPIT α β r₀ ⁻¹' Iic y ↔ exp (-y) * Q₀ ≤ regularizedUpperGamma α (β * r) := by
    rw [mem_preimage, mem_Iic, truncGammaPIT, neg_le, ← exp_le_exp,
      exp_log (div_pos (regularizedUpperGamma_pos hα (β * r)) hQ₀_pos), le_div_iff₀ hQ₀_pos]
  rcases le_or_gt y 0 with hy | hy
  · have hempty : Ioi r₀ ∩ truncGammaPIT α β r₀ ⁻¹' Iic y = ∅ := by
      ext r; simp only [mem_inter_iff, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      intro hr hmem; have hle := (hS_eq r hr).mp hmem
      have hQr_lt := strictAntiOn_regularizedUpperGamma hα (mul_nonneg hβ.le hr₀)
        (mul_nonneg hβ.le (hr₀.trans hr.le)) (mul_lt_mul_of_pos_left hr hβ)
      nlinarith [one_le_exp (neg_nonneg.mpr hy)]
    rw [hempty, measureReal_empty, zero_div]
    rcases hy.eq_or_lt with rfl | hylt; · simp
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd hylt h0.not_gt]
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hy.le hnot]
    let t := 1 - exp (-y) * Q₀; let q := μ.quantile t
    have hexp_lt1 : exp (-y) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
    have ht0 : 0 < t := by dsimp [t]; nlinarith [exp_pos (-y)]
    have ht1 : t < 1 := by dsimp [t]; nlinarith [exp_pos (-y)]
    have hcdf_eq (r : ℝ) : cdf μ r = 1 - regularizedUpperGamma α (β * r) := by
      rw [TauCeti.Probability.cdf_gammaMeasure_eq hα hβ r,
        regularizedUpperGamma_eq_one_sub hα (β * r), sub_sub_cancel]
    have hr₀_lt_q : r₀ < q := by
      rw [Measure.lt_quantile_iff μ ht0 ht1, hcdf_eq r₀]; dsimp [t, Q₀]; nlinarith
    have hcdf_q : cdf μ q = t :=
      Measure.cdf_quantile μ (TauCeti.Probability.continuous_cdf_gammaMeasure hα hβ) ht0 ht1
    have hinter : Ioi r₀ ∩ truncGammaPIT α β r₀ ⁻¹' Iic y = Ioc r₀ q := by
      ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      refine and_congr_right fun hr ↦ (hS_eq r hr).trans ?_
      have h1 : exp (-y) * Q₀ ≤ regularizedUpperGamma α (β * r) ↔ cdf μ r ≤ t := by
        rw [hcdf_eq r]; dsimp [t]; constructor <;> intro h <;> linarith
      rw [h1]; refine ⟨fun hle ↦ not_lt.mp fun hqr ↦ ?_, fun hrq ↦ hcdf_q ▸ monotone_cdf μ hrq⟩
      have hlt_cdf : cdf μ q < cdf μ r := by
        rw [TauCeti.Probability.cdf_gammaMeasure_eq hα hβ q,
          TauCeti.Probability.cdf_gammaMeasure_eq hα hβ r]
        exact TauCeti.strictMonoOn_regularizedGamma hα (mul_nonneg hβ.le (hr₀.trans hr₀_lt_q.le))
          (mul_nonneg hβ.le (hr₀.trans hr.le)) (mul_lt_mul_of_pos_left hqr hβ)
      linarith [hcdf_q]
    have hnum_eq : t - (1 - Q₀) = (1 - exp (-y)) * Q₀ := by dsimp [t]; ring
    rw [hinter, Measure.measureReal_Ioc_eq_cdf_sub μ hr₀_lt_q.le, hcdf_q, hcdf_eq r₀]
    change (t - (1 - Q₀)) / Q₀ = 1 - exp (-y); rw [hnum_eq, mul_div_cancel_right₀ _ hQ₀_pos.ne']
/-- Scaled extended-ADF min-projection excess `E = Lam w * (structureVar w x - u)`. -/
def extADFScaledExcess {d : ℕ} [NeZero d] (Lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (w x : EuclideanSpace ℝ (Fin d)) (u : ℝ) : ℝ := Lam w * (structureVar w x - u)
/-- Under `HasExtendedADF` (`0 < Lam w`, `0 ≤ t`), conditional excess tail tends to `exp(-t)`. -/
theorem tendsto_extADFScaledExcess_tail {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {Lam : EuclideanSpace ℝ (Fin d) → ℝ} {calL : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX : Measurable X) (hext : HasExtendedADF P X Lam calL) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ nonAxisSphere d) (hLam : 0 < Lam w) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun u : ℝ ↦ P.real {ω | u + t / Lam w < structureVar w (X ω)} /
        P.real {ω | u < structureVar w (X ω)}) atTop (𝓝 (exp (-t))) ∧
    Tendsto (fun u : ℝ ↦ (P[|{ω | u < structureVar w (X ω)}]).real
        {ω | t < extADFScaledExcess Lam w (X ω) u}) atTop (𝓝 (exp (-t))) := by
  obtain ⟨hL, htend⟩ := hext w hw
  let c := t / Lam w; have hc_nonneg : 0 ≤ c := div_nonneg ht hLam.le
  let F : ℝ → ℝ := fun u ↦ P.real {ω | u < structureVar w (X ω)}
  have hF_tend : Tendsto (fun u : ℝ ↦ F u / (calL w (exp u) * exp (-Lam w * u))) atTop (𝓝 1) :=
    htend.congr fun u ↦ by simp only [F, set_lt_inf'_eq_forall_lt, structureVar]
  have hnum := hF_tend.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))
  have hcomb := ((hnum.div hF_tend one_ne_zero).mul
    ((hL.tendsto_div (exp_pos c)).comp tendsto_exp_atTop)).mul (tendsto_const_nhds (x := exp (-t)))
  rw [div_self one_ne_zero, one_mul, one_mul] at hcomb
  have hL_pos_u := tendsto_exp_atTop.eventually hL.eventually_pos
  have hL_pos_uc := (tendsto_exp_atTop.comp
    (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).eventually hL.eventually_pos
  have hF_rat_pos := hF_tend.eventually (Ioi_mem_nhds zero_lt_one)
  have hfirst : Tendsto (fun u : ℝ ↦ F (u + c) / F u) atTop (𝓝 (exp (-t))) := by
    refine hcomb.congr' ?_
    filter_upwards [hL_pos_u, hL_pos_uc, hF_rat_pos] with u hLu hLuc hFrat
    dsimp only [Function.comp_apply, Pi.div_apply, id_eq] at hLuc ⊢
    have hFu_pos : 0 < F u := (div_pos_iff_of_pos_right (mul_pos hLu (exp_pos _))).mp hFrat
    have hexp_uc : exp (u + c) = exp c * exp u := by rw [add_comm, exp_add]
    have hexp_lam : exp (-Lam w * (u + c)) = exp (-Lam w * u) * exp (-t) := by
      have hc_eq : -Lam w * (u + c) = -Lam w * u + -t := by dsimp [c]; field_simp [hLam.ne']; ring
      rw [hc_eq, exp_add]
    rw [← hexp_uc, hexp_lam]
    field_simp [hLu.ne', hLuc.ne', hFu_pos.ne', (exp_pos (-Lam w * u)).ne', (exp_pos (-t)).ne']
  refine ⟨hfirst, hfirst.congr' ?_⟩
  filter_upwards [hL_pos_u, hF_rat_pos] with u hLu hFrat
  have hFu_pos : 0 < F u := (div_pos_iff_of_pos_right (mul_pos hLu (exp_pos _))).mp hFrat
  have hm_u : MeasurableSet {ω | u < structureVar w (X ω)} :=
    measurableSet_lt measurable_const ((measurable_structureVar w).comp hX)
  have hev_eq : {ω | t < extADFScaledExcess Lam w (X ω) u} =
      {ω | u + c < structureVar w (X ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, extADFScaledExcess, c]
    rw [← div_lt_iff₀' hLam, lt_sub_iff_add_lt']
  have hmul := cond_mul_eq_inter hm_u {ω | u + c < structureVar w (X ω)} P
  rw [inter_eq_self_of_subset_right
    fun _ hω ↦ lt_of_le_of_lt (le_add_of_nonneg_right hc_nonneg) hω] at hmul
  have hreal : F (u + c) =
      (P[|{ω | u < structureVar w (X ω)}]).real {ω | u + c < structureVar w (X ω)} * F u := by
    simp only [F, measureReal_def, ← hmul, ENNReal.toReal_mul]
  rw [hev_eq, hreal, mul_div_cancel_right₀ _ hFu_pos.ne']
/-- Target Gamma CDF argument `((p - τ) / (1 - τ)) * (1 - F_Γ(r_τ(w))) + F_Γ(r_τ(w))`. -/
def returnLevelTargetCDF {d : ℕ} (p τ α : ℝ) (g rTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((p - τ) / (1 - τ)) * (1 - cdf (gammaMeasure α (g w)) (rTau w)) +
    cdf (gammaMeasure α (g w)) (rTau w)
/-- Angular return-level quantile radius `r_p(w)` at probability level `p`. -/
def returnLevelRadius {d : ℕ} (p τ α : ℝ) (g rTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gammaMeasure α (g w)).quantile (returnLevelTargetCDF p τ α g rTau w)
/-- Origin-centred Cartesian return level set `{0} ∪ {x ≠ 0 | ‖x‖ ≤ r_p(‖x‖⁻¹ • x)}`. -/
def returnLevelSet {d : ℕ} (p τ α : ℝ) (g rTau : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {0} ∪ {x | x ≠ 0 ∧ ‖x‖ ≤ returnLevelRadius p τ α g rTau (‖x‖⁻¹ • x)}
@[simp, grind =] theorem mem_returnLevelSet_iff_ne_zero {d : ℕ} {p τ α : ℝ}
    {g rTau : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    x ∈ returnLevelSet p τ α g rTau ↔ ‖x‖ ≤ returnLevelRadius p τ α g rTau (‖x‖⁻¹ • x) := by
  simp [returnLevelSet, hx]
/-- Exact conditional `p`-quantile calibration under `truncGammaMeasure` tail exceedances. -/
theorem measureReal_Iic_returnLevelRadius {d : ℕ} {μR : Measure ℝ} [IsProbabilityMeasure μR]
    {p τ α : ℝ} {g rTau : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hα : 0 < α) (hg : 0 < g w) (hτp : τ < p) (hp1 : p < 1) (hquant : μR.real (Iic (rTau w)) = τ)
    (htail : μR[|Ioi (rTau w)] = truncGammaMeasure α (g w) (rTau w)) :
    μR.real (Iic (returnLevelRadius p τ α g rTau w)) = p := by
  let γ := gammaMeasure α (g w); let F₀ := cdf γ (rTau w); let Q₀ := 1 - F₀
  have hprob_γ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hα hg
  have hQ₀_pos : 0 < Q₀ := sub_pos.mpr (TauCeti.Probability.cdf_gammaMeasure_lt_one hα hg (rTau w))
  have h1τ_pos : 0 < 1 - τ := by linarith
  have hfrac_pos : 0 < (p - τ) / (1 - τ) := div_pos (sub_pos.mpr hτp) h1τ_pos
  have hfrac_lt1 : (p - τ) / (1 - τ) < 1 := (div_lt_one h1τ_pos).mpr (by linarith)
  let u := returnLevelTargetCDF p τ α g rTau w; let rp := returnLevelRadius p τ α g rTau w
  have hu_eq : u = ((p - τ) / (1 - τ)) * Q₀ + F₀ := rfl
  have hu0 : 0 < u := add_pos_of_pos_of_nonneg (mul_pos hfrac_pos hQ₀_pos) (cdf_nonneg γ (rTau w))
  have hu1 : u < 1 := by
    rw [show u = 1 - (1 - (p - τ) / (1 - τ)) * Q₀ by dsimp [u, returnLevelTargetCDF, Q₀]; ring]
    linarith [mul_pos (sub_pos.mpr hfrac_lt1) hQ₀_pos]
  have hrTau_lt : rTau w < rp := by
    change rTau w < γ.quantile u; rw [Measure.lt_quantile_iff γ hu0 hu1]
    change F₀ < u; rw [hu_eq]; linarith [mul_pos hfrac_pos hQ₀_pos]
  have hcdf_rp : cdf γ rp = u :=
    Measure.cdf_quantile γ (TauCeti.Probability.continuous_cdf_gammaMeasure hα hg) hu0 hu1
  rw [(Iic_union_Ioc_eq_Iic hrTau_lt.le).symm,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hquant]
  have hIoi_μR : μR.real (Ioi (rTau w)) = 1 - τ := by
    rw [compl_Iic.symm, probReal_compl_eq_one_sub measurableSet_Iic, hquant]
  have hmul_μR := cond_mul_eq_inter (s := Ioi (rTau w)) measurableSet_Ioi (Ioc (rTau w) rp) μR
  rw [inter_eq_self_of_subset_right Ioc_subset_Ioi_self] at hmul_μR
  have hIoc_μR : μR.real (Ioc (rTau w) rp) =
      (μR[|Ioi (rTau w)]).real (Ioc (rTau w) rp) * (1 - τ) := by
    rw [← hIoi_μR]; simp only [measureReal_def, ← hmul_μR, ENNReal.toReal_mul]
  have hmul_γ := cond_mul_eq_inter (s := Ioi (rTau w)) measurableSet_Ioi (Ioc (rTau w) rp) γ
  rw [inter_eq_self_of_subset_right Ioc_subset_Ioi_self] at hmul_γ
  have hIoi_γ : γ.real (Ioi (rTau w)) = Q₀ := Measure.measureReal_Ioi_eq_one_sub_cdf _ _
  have hIoc_γ : (γ[|Ioi (rTau w)]).real (Ioc (rTau w) rp) = (p - τ) / (1 - τ) :=
    mul_right_cancel₀ hQ₀_pos.ne' <|
      calc (γ[|Ioi (rTau w)]).real (Ioc (rTau w) rp) * Q₀ = γ.real (Ioc (rTau w) rp) := by
            rw [← hIoi_γ]; simp only [measureReal_def, ← hmul_γ, ENNReal.toReal_mul]
        _ = ((p - τ) / (1 - τ)) * Q₀ := by
            rw [Measure.measureReal_Ioc_eq_cdf_sub γ hrTau_lt.le, hcdf_rp, hu_eq]; ring
  rw [hIoc_μR, htail, truncGammaMeasure_eq_cond hα hg (rTau w), hIoc_γ,
    div_mul_cancel₀ _ h1τ_pos.ne']; ring
/-- Empirical return-level probability estimate `(1 / n) * ∑_j 1_{‖x_j‖ ≤ r_p(‖x_j‖⁻¹ • x_j)}`. -/
def empReturnProp {d n : ℕ} (p τ α : ℝ) (g rTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (xObs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n,
    if ‖xObs j‖ ≤ returnLevelRadius p τ α g rTau (‖xObs j‖⁻¹ • xObs j) then 1 else 0
/-- `empReturnProp ∈ [0, 1]` and equals the sample mean of `(returnLevelSet ...).indicator 1`. -/
theorem empReturnProp_mem_Icc_and_indicator {d n : ℕ} (p τ α : ℝ)
    (g rTau : EuclideanSpace ℝ (Fin d) → ℝ) (xObs : Fin n → EuclideanSpace ℝ (Fin d))
    (hnz : ∀ j : Fin n, xObs j ≠ 0) :
    empReturnProp p τ α g rTau xObs ∈ Icc (0 : ℝ) 1 ∧
    empReturnProp p τ α g rTau xObs = (n : ℝ)⁻¹ * ∑ j : Fin n,
        Set.indicator (returnLevelSet p τ α g rTau) (fun _ ↦ (1 : ℝ)) (xObs j) := by
  have hnonneg : 0 ≤ empReturnProp p τ α g rTau xObs :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hle1 : empReturnProp p τ α g rTau xObs ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [empReturnProp]
    · rw [empReturnProp, inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), mul_one]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        split_ifs <;> norm_num).trans_eq (by simp)
  refine ⟨⟨hnonneg, hle1⟩, ?_⟩; rw [empReturnProp]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ‖xObs j‖ ≤ returnLevelRadius p τ α g rTau (‖xObs j‖⁻¹ • xObs j)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot,
      Set.indicator_of_mem ((mem_returnLevelSet_iff_ne_zero (hnz j)).mpr h)]
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle h,
      Set.indicator_of_notMem fun hm ↦ h ((mem_returnLevelSet_iff_ne_zero (hnz j)).mp hm)]
/-- Bivariate slice `{(w_i / gTil w, w_j / gTil w) | w ∈ sphere 0 1, ∀ k ∉ {i, j}, w_k = 0}`. -/
def bivariateSlice {d : ℕ} (i j : Fin d) (gTil : EuclideanSpace ℝ (Fin d) → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    (∀ k : Fin d, k ≠ i → k ≠ j → w k = 0) ∧ p = (w i / gTil w, w j / gTil w)}
/-- Whenever `linftyNorm w ≤ gTil w` on `sphere 0 1`, `bivariateSlice i j gTil ⊆ [-1, 1]²`. -/
theorem bivariateSlice_subset_unitSquare {d : ℕ} (i j : Fin d)
    {gTil : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbound : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ gTil w) :
    bivariateSlice i j gTil ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  rintro _ ⟨w, hw, -, rfl⟩
  have hg_pos := (linftyNorm_pos_of_ne_zero (ne_zero_of_mem_sphere_one hw)).trans_le (hbound w hw)
  have hcoord (m : Fin d) : w m / gTil w ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
    rw [abs_div, abs_of_pos hg_pos, div_le_one hg_pos]
    exact (abs_apply_le_linftyNorm w m).trans (hbound w hw))
  exact ⟨hcoord i, hcoord j⟩
/-- `bivariateSlice i j (tildeG h)` is the `(i, j)`-projection of `rescaledBoundary h`. -/
theorem bivariateSlice_tildeG_eq_image {d : ℕ} (i j : Fin d) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    bivariateSlice i j (tildeG h) = (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i, x j)) ''
        {x ∈ rescaledBoundary h | ∀ k : Fin d, k ≠ i → k ≠ j → x k = 0} := by
  rw [rescaledBoundary_eq_boundaryOfRadial h_cont h_pos]; ext p; constructor
  · rintro ⟨w, hw, hzero, rfl⟩
    exact ⟨(tildeG h w)⁻¹ • w, ⟨⟨w, hw, rfl⟩, fun k hki hkj ↦ by simp [hzero k hki hkj]⟩,
      by simp [div_eq_inv_mul]⟩
  · rintro ⟨x, ⟨⟨w, hw, rfl⟩, hzero⟩, rfl⟩
    have hgt : 0 < tildeG h w := tildeG_pos h_cont h_pos hw
    exact ⟨w, hw, fun k hki hkj ↦ by simpa [rescaledRadialFun_def, hgt.ne'] using hzero k hki hkj,
      by simp [rescaledRadialFun_def, div_eq_inv_mul]⟩
/-- For `2 < n` and `x ≠ 0`, `(‖x‖⁻¹ • x) k = 0` iff `x k / log(n / 2) = 0`. -/
theorem angle_coord_eq_zero_iff_scaled_obs {d n : ℕ} (hn : 2 < n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (k : Fin d) :
    (‖x‖⁻¹ • x) k = 0 ↔ x k / log ((n : ℝ) / 2) = 0 := by
  have hn_gt2 : (2 : ℝ) < n := by exact_mod_cast hn
  simp [norm_ne_zero_iff.mpr hx, (log_pos (by linarith : (1 : ℝ) < (n : ℝ) / 2)).ne']
end DiagnosticsAndReturnLevels

/-! ### 5. Parametric Copula Gauges, Monte Carlo ISE, and 2D Non-Vacuity Witnesses -/

section ParametricCopulasAndISE
/-- Signed square-root vector `v_i = sign(x_i) * √|x_i|`. -/
def signedSqrtVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i ↦ Real.sign (x i) * sqrt |x i|
@[simp, grind =] theorem signedSqrtVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signedSqrtVec x i = Real.sign (x i) * sqrt |x i| := rfl
private lemma signedSqrt_eq_sqrt_max_sub (t : ℝ) :
    Real.sign t * sqrt |t| = sqrt (max t 0) - sqrt (max (-t) 0) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht, max_eq_right ht.le,
      max_eq_left (neg_nonneg.mpr ht.le), sqrt_zero]; ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, max_eq_left ht.le,
      max_eq_right (neg_nonpos.mpr ht.le), sqrt_zero]; ring
private lemma signedSqrt_sq (t : ℝ) : (Real.sign t * sqrt |t|) ^ 2 = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, mul_pow, sq_sqrt (abs_nonneg t)]; ring
  · simp
  · rw [Real.sign_of_pos ht, mul_pow, sq_sqrt (abs_nonneg t)]; ring
private lemma signedSqrtVec_smul_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) : signedSqrtVec (c • x) = sqrt c • signedSqrtVec x := by
  ext i; simp only [signedSqrtVec_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hsgn : Real.sign (c * x i) = Real.sign (x i) := by
      rcases lt_trichotomy (x i) 0 with hx | h0 | hx
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc_pos hx), Real.sign_of_neg hx]
      · simp [h0]
      · rw [Real.sign_of_pos (mul_pos hc_pos hx), Real.sign_of_pos hx]
    rw [hsgn, abs_mul, abs_of_pos hc_pos, sqrt_mul hc_pos.le]; ring
/-- Gaussian copula gauge `(sign(x) |x|^{1/2})ᵀ Q (sign(x) |x|^{1/2})` on Laplace margins. -/
def gaussianCopulaGauge {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := signedSqrtVec x ⬝ᵥ (Q *ᵥ signedSqrtVec x)
theorem gaussianCopulaGauge_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCopulaGauge Q x = signedSqrtVec x ⬝ᵥ (Q *ᵥ signedSqrtVec x) := rfl
@[fun_prop] theorem continuous_gaussianCopulaGauge {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (gaussianCopulaGauge Q) := by
  have hv : Continuous (signedSqrtVec (d := d)) := continuous_pi fun i ↦ by
    have hi := PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
    simp_rw [signedSqrtVec_apply, signedSqrt_eq_sqrt_max_sub]
    exact (continuous_sqrt.comp (hi.max continuous_const)).sub
      (continuous_sqrt.comp (hi.neg.max continuous_const))
  have hexpand : gaussianCopulaGauge Q = fun x ↦
      ∑ i : Fin d, signedSqrtVec x i * ∑ j : Fin d, Q i j * signedSqrtVec x j := by
    ext x; simp [gaussianCopulaGauge_def, mulVec, dotProduct]
  rw [hexpand]; refine continuous_sum_fin _ fun i _ ↦ ((continuous_apply i).comp hv).mul
    (continuous_sum_fin _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hv))
/-- `gaussianCopulaGauge Q` is positively 1-homogeneous for all `c > 0`. -/
theorem gaussianCopulaGauge_smul_pos {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianCopulaGauge Q (c • x) = c * gaussianCopulaGauge Q x := by
  rw [gaussianCopulaGauge_def, signedSqrtVec_smul_nonneg hc.le, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, sq_sqrt hc.le,
    ← gaussianCopulaGauge_def]
/-- When `Q` is positive semidefinite, `gaussianCopulaGauge Q` is everywhere nonnegative. -/
theorem gaussianCopulaGauge_nonneg {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussianCopulaGauge Q x := by
  simpa [gaussianCopulaGauge_def] using hQ.dotProduct_mulVec_nonneg (signedSqrtVec x)
/-- If `Q * R = 1` for correlation `R.PosDef` (`R i i = 1`), `linftyNorm ≤ gaussianCopulaGauge`. -/
theorem linftyNorm_le_gaussianCopulaGauge {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQR : Q * R = 1) (hR : R.PosDef) (hdiag : ∀ i : Fin d, R i i = 1)
    (x : EuclideanSpace ℝ (Fin d)) : linftyNorm x ≤ gaussianCopulaGauge Q x := by
  have hQ_eq : Q = R⁻¹ := calc
    Q = Q * (R * R⁻¹) := by
      rw [mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.mul_one]
    _ = R⁻¹ := by rw [← Matrix.mul_assoc, hQR, Matrix.one_mul]
  have hQ : Q.PosDef := hQ_eq ▸ hR.inv
  rw [linftyNorm_le_iff (gaussianCopulaGauge_nonneg hQ.posSemidef x)]; intro i
  let u : Fin d → ℝ := R *ᵥ Pi.single i 1
  have hQu : Q *ᵥ u = Pi.single i 1 := by dsimp [u]; rw [mulVec_mulVec, hQR, one_mulVec]
  have huQu : u ⬝ᵥ (Q *ᵥ u) = 1 := by rw [hQu, dotProduct_single, mul_one]; simp [u, hdiag i]
  have hvQu : signedSqrtVec x ⬝ᵥ (Q *ᵥ u) = signedSqrtVec x i := by
    rw [hQu, dotProduct_single, mul_one]
  have hcs := hQ.star_dotProduct_mulVec_mul_le (signedSqrtVec x) u
  simp only [star_trivial, hvQu, huQu, mul_one, ← sq] at hcs
  rwa [signedSqrtVec_apply, signedSqrt_sq, ← gaussianCopulaGauge_def] at hcs
private lemma continuous_l1Gauge {d : ℕ} : Continuous (l1Gauge (d := d)) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |x i|
  exact continuous_sum_fin _ fun i _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).abs
/-- Student-$t$ copula gauge `-ν⁻¹ * ∑_i |x_i| + (1 + d * ν⁻¹) * ‖x‖_∞` (`ν > 0`). -/
def studentTCopulaGauge (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(ν⁻¹) * l1Gauge x + (1 + (d : ℝ) * ν⁻¹) * linftyNorm x
@[fun_prop] theorem continuous_studentTCopulaGauge (d : ℕ) (ν : ℝ) :
    Continuous (studentTCopulaGauge d ν) :=
  (continuous_const.mul continuous_l1Gauge).add (continuous_const.mul continuous_linftyNorm)
/-- `studentTCopulaGauge d ν` is positively 1-homogeneous for `c > 0`. -/
theorem studentTCopulaGauge_smul_pos (d : ℕ) (ν : ℝ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) :
    studentTCopulaGauge d ν (c • x) = c * studentTCopulaGauge d ν x := by
  have hl1 : l1Gauge (c • x) = c * l1Gauge x := by
    simp only [l1Gauge_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, Finset.mul_sum]
  rw [studentTCopulaGauge, hl1, linftyNorm_smul, abs_of_pos hc, studentTCopulaGauge]; ring
/-- For `0 < ν`, `linftyNorm x ≤ studentTCopulaGauge d ν x`, with equality on `|x i| = ‖x‖_∞`. -/
theorem linftyNorm_le_studentTCopulaGauge {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    linftyNorm x ≤ studentTCopulaGauge d ν x ∧
    ((∀ i : Fin d, |x i| = linftyNorm x) → studentTCopulaGauge d ν x = linftyNorm x) := by
  have hl1_le : l1Gauge x ≤ (d : ℝ) * linftyNorm x := by
    simpa [l1Gauge_def] using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      abs_apply_le_linftyNorm x i)
  have hdiff : studentTCopulaGauge d ν x - linftyNorm x =
      ν⁻¹ * ((d : ℝ) * linftyNorm x - l1Gauge x) := by rw [studentTCopulaGauge]; ring
  refine ⟨by linarith [hdiff, mul_nonneg (inv_nonneg.mpr hν.le) (sub_nonneg.mpr hl1_le)],
    fun hdiag ↦ ?_⟩
  have hl1_eq : l1Gauge x = (d : ℝ) * linftyNorm x := by simp [l1Gauge_def, hdiag]
  linarith [hdiff, show ν⁻¹ * ((d : ℝ) * linftyNorm x - l1Gauge x) = 0 by rw [hl1_eq]; ring]
/-- Surface area `A_d = 2 * π ^ (d / 2) / Γ(d / 2)` of the unit `(d - 1)`-sphere. -/
def sphereSurfaceArea (d : ℕ) : ℝ := 2 * Real.pi ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)
/-- Monte Carlo integrated squared error estimator `(A_d / m) * ∑_j (g0(w_j)⁻¹ - gTil(w_j)⁻¹)²`. -/
def mcGaugeISE {d m : ℕ} (wGrid : Fin m → EuclideanSpace ℝ (Fin d))
    (g0 gTil : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (sphereSurfaceArea d / (m : ℝ)) * ∑ j : Fin m, ((g0 (wGrid j))⁻¹ - (gTil (wGrid j))⁻¹) ^ 2
/-- For `0 < d`, `sphereSurfaceArea d > 0` and `mcGaugeISE wGrid g0 gTil ≥ 0`. -/
theorem mcGaugeISE_nonneg {d m : ℕ} (hd : 0 < d) (wGrid : Fin m → EuclideanSpace ℝ (Fin d))
    (g0 gTil : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 < sphereSurfaceArea d ∧ 0 ≤ mcGaugeISE wGrid g0 gTil := by
  have harea : 0 < sphereSurfaceArea d := div_pos
    (mul_pos two_pos (rpow_pos_of_pos Real.pi_pos _))
    (Gamma_pos_of_pos (half_pos (Nat.cast_pos.mpr hd)))
  exact ⟨harea, mul_nonneg (div_nonneg harea.le (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
/-! #### Concrete 2D Non-Vacuity Witnesses -/
/-- Concrete 2D ReLU MLP parameter realization with 1 hidden layer of width 2. -/
def deepGauge2DParams : (mkDeepGaugeMLP 2 1 (fun _ ↦ 2)).Parameters := fun k ↦
  Fin.cases (Matrix.of (fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0), fun _ ↦ (0 : ℝ))
    (fun _ ↦ (Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ (1 / 2 : ℝ))) k
/-- Concrete 2D non-vacuity check for `deepGauge2DParams` (`mlpScalarEval = 3 / 2` at `(1, 0)`). -/
theorem deepGauge2DWitness_valid :
    let A := mkDeepGaugeMLP 2 1 (fun _ ↦ 2); let h0 := mkDeepGaugeMLP_width_zero 2 1 (fun _ ↦ 2)
    let hL := mkDeepGaugeMLP_width_last 2 1 (fun _ ↦ 2)
    mlpScalarEval A h0 hL deepGauge2DParams (EuclideanSpace.single 0 1) = 3 / 2 ∧
    (∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 < deepRadialThreshold A h0 hL deepGauge2DParams w ∧
      linftyNorm w ≤ deepRescaledGauge A h0 hL deepGauge2DParams w) ∧
    Convex.IsStarBody (rescaledLimitSet (deepUnscaledRadial A h0 hL deepGauge2DParams)) ∧
    rescaledLimitSet (deepUnscaledRadial A h0 hL deepGauge2DParams) ⊆
      {x | linftyNorm x ≤ 1} := by
  intro A h0 hL
  obtain ⟨_, hbound, hsb, hsub, _⟩ := deepRescaledGauge_valid A h0 hL
    (continuous_mkDeepGaugeMLP_activation 2 1 (fun _ ↦ 2)) deepGauge2DParams
  refine ⟨?_, fun w hw ↦ ⟨deepRadialThreshold_pos A h0 hL deepGauge2DParams w, hbound w hw⟩,
    hsb, hsub⟩
  let x₀ : Fin (A.width 0) → ℝ := fun i ↦ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (i.cast h0)
  have hlayer0 : A.layerActivation 0 = fun t ↦ max 0 t := by
    simpa [A, mkDeepGaugeMLP] using A.layerActivation_castSucc 0
  have hev0 : A.evalPrefix deepGauge2DParams x₀ (Fin.castSucc 0) = x₀ := A.evalPrefix_zero _ _
  have hd0 : deepGauge2DParams 0 =
      (Matrix.of (fun i k ↦ if i.1 = k.1 then (1 : ℝ) else 0), fun _ ↦ (0 : ℝ)) := rfl
  have hd1 : deepGauge2DParams (Fin.last 1) = (Matrix.of fun _ _ ↦ 1, fun _ ↦ 1 / 2) := rfl
  have hp1 : A.evalPrefix deepGauge2DParams x₀ (0 : Fin 2).succ =
      fun j ↦ if j.1 = 0 then 1 else 0 := by
    rw [A.evalPrefix_succ, hev0, hlayer0]; ext (j : Fin 2); rw [hd0]
    simp only [mulVec, dotProduct, add_zero]
    change max 0 (∑ k : Fin 2, (if j.1 = k.1 then (1 : ℝ) else 0) *
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) k) = if j.1 = 0 then 1 else 0
    fin_cases j <;> simp
  have hp2 : A.realize deepGauge2DParams x₀ = fun _ ↦ (3 / 2 : ℝ) := by
    rw [A.realize_succ]; ext j
    have hsum : ((deepGauge2DParams (Fin.last 1)).1 *ᵥ
        A.evalPrefix deepGauge2DParams x₀ (Fin.last 1).castSucc) j = 1 := by
      change ((deepGauge2DParams (Fin.last 1)).1 *ᵥ
        A.evalPrefix deepGauge2DParams x₀ (0 : Fin 2).succ) j = 1
      rw [hp1, hd1]; simp only [mulVec, dotProduct, Matrix.of_apply, one_mul]
      change (∑ x : Fin 2, if x.1 = 0 then (1 : ℝ) else 0) = 1; simp
    have hbias : (deepGauge2DParams (Fin.last 1)).2 j = 1 / 2 := rfl
    simp only [Pi.add_apply, hsum, hbias]; norm_num
  change A.realize deepGauge2DParams x₀ _ = 3 / 2; rw [hp2]
/-- Concrete 2D correlation matrix `R` with off-diagonal correlation `1 / 2`. -/
def corrMat2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
/-- Inverse precision matrix `Q = R⁻¹` of `corrMat2D`. -/
def precMat2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 3 else -(2 / 3)
/-- Concrete 2D non-vacuity check for `gaussianCopulaGauge` on `corrMat2D` and `precMat2D`. -/
theorem gaussianCopula2DWitness_valid :
    corrMat2D.PosDef ∧ (∀ i : Fin 2, corrMat2D i i = 1) ∧ precMat2D * corrMat2D = 1 ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), linftyNorm x ≤ gaussianCopulaGauge precMat2D x) ∧
    gaussianCopulaGauge precMat2D (WithLp.toLp 2 ![1, 0]) = 4 / 3 ∧
    gaussianCopulaGauge precMat2D (WithLp.toLp 2 ![1, 1 / 4]) =
      linftyNorm (WithLp.toLp 2 ![1, (1 / 4 : ℝ)]) := by
  have hsymm : corrMat2D.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [corrMat2D]
  have hposDef : corrMat2D.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rw [show star v ⬝ᵥ (corrMat2D *ᵥ v) = (v 0 + v 1 / 2) ^ 2 + 3 / 4 * v 1 ^ 2 by
      simp [corrMat2D, mulVec, dotProduct, Fin.sum_univ_two]; ring]
    rcases eq_or_ne (v 1) 0 with hv1 | hv1
    · simpa [hv1] using sq_pos_of_ne_zero (hne.resolve_right (not_not.mpr hv1))
    · nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg (v 0 + v 1 / 2)]
  have hdiag : ∀ i : Fin 2, corrMat2D i i = 1 := fun i ↦ by simp [corrMat2D]
  have hQR : precMat2D * corrMat2D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [precMat2D, corrMat2D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h10 : gaussianCopulaGauge precMat2D (WithLp.toLp 2 ![1, 0]) = 4 / 3 := by
    rw [gaussianCopulaGauge_def, show signedSqrtVec (WithLp.toLp 2 ![(1 : ℝ), 0]) = ![1, 0] by
      ext i; fin_cases i <;> simp [signedSqrtVec]]
    simp [precMat2D, mulVec, dotProduct, Fin.sum_univ_two]
  have h14_g : gaussianCopulaGauge precMat2D (WithLp.toLp 2 ![1, 1 / 4]) = 1 := by
    have hv14 : signedSqrtVec (WithLp.toLp 2 ![(1 : ℝ), 1 / 4]) = ![1, 1 / 2] := by
      ext i; fin_cases i; · simp [signedSqrtVec]
      change Real.sign (1 / 4 : ℝ) * sqrt |(1 / 4 : ℝ)| = 1 / 2
      rw [Real.sign_of_pos (by norm_num), abs_of_pos (by norm_num),
        show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    rw [gaussianCopulaGauge_def, hv14]; simp [precMat2D, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have h14_inf : linftyNorm (WithLp.toLp 2 ![1, (1 / 4 : ℝ)]) = 1 := by
    refine le_antisymm ((linftyNorm_le_iff zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num) ?_
    simpa using abs_apply_le_linftyNorm (WithLp.toLp 2 ![1, (1 / 4 : ℝ)]) 0
  exact ⟨hposDef, hdiag, hQR, linftyNorm_le_gaussianCopulaGauge hQR hposDef hdiag,
    h10, h14_g.trans h14_inf.symm⟩
end ParametricCopulasAndISE
end Papers.arxiv_2406_19936
end
