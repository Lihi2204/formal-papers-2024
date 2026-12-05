module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_09638.Model
public import Papers.arxiv_2410_09638.NormalTail
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Normal Goal and Discrepancy Analysis for Goodhart's Law

This module formalizes Section 3.2 (`results.tex`, Theorem 2, `\label{th:normal}`) and Appendix C
(`appendix.tex`, Section `app:normal`, Lemmas 7, 9, and 10) of El-Mahdi El-Mhamdi and Lê-Nguyên
Hoang, *"On Goodhart's law, with an application to value alignment"* (`arXiv:2410.09638v1`),
building on `Papers.«arxiv-2410.09638».NormalTail` (Lemmas 5, 6, and 8), under standard Lean
axioms: orthogonal Gaussian decomposition of $(G, \xi)$ into $(M, Z)$, 2D Gaussian quadrant
second-moment identity and $O(m^{-5} e^{-m^2/(2\sigma^2)})$ expansion (Lemma 7), exact and
asymptotic conditioned moments, variances, covariances, and correlation $\rho_\alpha$ (Lemmas 9
and 10), top-quantile threshold expansion $m_\alpha = \sigma\sqrt{2\ln(1/\alpha) -
\ln\ln(1/\alpha^2) - \ln(2\pi)} + o(1)$, and slow correlation decay (Theorem 2).

## Main declarations

* `noiseToSignalSq_gaussianReal`, `hasLaw_add_gaussianReal`, `hasLaw_add_unit_gaussianReal`,
  `indepFun_and_hasLaw_orth_gaussianReal`: variance calibration and orthogonal decomposition.
* `condExpAbove_sum_eq`, `condVarAbove_sum_eq`, `condVarAbove_sum_pos`: conditioned mean,
  variance, and Sampford positivity for $M \sim \mathcal{N}(0, \sigma^2)$.
* `setIntegral_topQuantile_gaussian_sq_exact`, `setIntegral_topQuantile_gaussian_sq_asymptotic`:
  Lemma 7 quadrant second-moment identity and expansion.
* `condExpAbove_goal_eq_millsFactor`, `condExpAbove_noise_eq_millsFactor`,
  `condExpAbove_goal_mul_noise_eq_millsFactor`, `condExpAbove_goal_sq_asymptotic`,
  `condExpAbove_noise_sq_asymptotic`: Lemma 9 conditioned moments.
* `condVarAbove_goal_asymptotic`, `condVarAbove_noise_asymptotic`,
  `condCovAbove_goal_noise_asymptotic`, `condCovAbove_goal_measure_asymptotic`,
  `condVarAbove_sum_asymptotic`: Lemma 10 variance and covariance expansions.
* `condCorrAbove_normal_eq`, `condCorrAbove_normal_pos`, `tendsto_mul_condCorrAbove_normal`:
  exact $\rho_\alpha$, positivity, and $m\rho_\alpha \to \sigma/\varepsilon$.
* `normalQuantileThreshold`, `normalThresholdAsymptotic`, `tendsto_normal_threshold_sub`,
  `theorem_normal`, `tendsto_condCorrAbove_normal_zero`, `theorem_normal_canonical`: quantile
  expansion and Theorem 2.
* `not_lemma_alpha_normal_typo`: errata witness for Lemma 8.

## Source correspondence

* `\label{th:normal}` (`results.tex`, lines 36–41, `arXiv:2410.09638v1`): `theorem_normal`,
  `tendsto_condCorrAbove_normal_zero`, `theorem_normal_canonical`.
* Appendix C, Lemma 7 (`appendix.tex`, line 134, `\label{lemma:main_normal}`):
  `setIntegral_topQuantile_gaussian_sq_exact`, `setIntegral_topQuantile_gaussian_sq_asymptotic`
  (noting that line 171 writes $m^2 / \delta^2$ as a harmless intermediate print slip for
  $m^2 / (2\sigma^2)$).
* Appendix C, Lemma 9 (`appendix.tex`, line 269): `condExpAbove_noise_eq_millsFactor`,
  `condExpAbove_goal_eq_millsFactor`, `condExpAbove_goal_mul_noise_eq_millsFactor`,
  `condExpAbove_noise_sq_asymptotic`, `condExpAbove_goal_sq_asymptotic` (with sign slip corrected
  on line 279).
* Appendix C, Lemma 10 (`appendix.tex`, lines 289–293): `condVarAbove_goal_asymptotic`,
  `condVarAbove_noise_asymptotic`, `condCovAbove_goal_noise_asymptotic`,
  `condCovAbove_goal_measure_asymptotic`, `condVarAbove_sum_asymptotic`,
  `tendsto_mul_condCorrAbove_normal`, `tendsto_normal_threshold_sub`. Note also that
  `condCorrAbove_normal_pos` proves strict positivity $\rho_\alpha > 0$ for every threshold
  $m \in \mathbb{R}$, sharpening the heuristic threshold remark in `results.tex` (line 55).
  See `README.md#formalization-notes` regarding the Lemma 8 $m^{-4}$ coefficient witnessed by
  `not_lemma_alpha_normal_typo`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2410_09638

private def nnrealSq (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg x⟩

@[simp]
private lemma coe_nnrealSq (x : ℝ) : (nnrealSq x : ℝ) = x ^ 2 := rfl

private lemma nnrealSq_ne_zero {x : ℝ} (hx : 0 < x) : nnrealSq x ≠ 0 :=
  fun h ↦ (sq_pos_of_pos hx).ne' (congrArg NNReal.toReal h)

private lemma nnrealSq_one : nnrealSq 1 = 1 := NNReal.eq (by simp)

private lemma norm_eq_self_of_pos {x : ℝ} (hx : 0 < x) : ‖x‖ = x := by
  rw [Real.norm_eq_abs, abs_of_pos hx]

private lemma tendsto_const_div_pow_atTop (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ c / x ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))

private lemma one_half_le_mul_millsRatio {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) / 2 ≤ x * ProbabilityTheory.millsRatio x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  calc
    (1 : ℝ) / 2 ≤ x ^ 2 / (x ^ 2 + 1) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith
    _ = x * (x / (x ^ 2 + 1)) := by ring
    _ ≤ x * ProbabilityTheory.millsRatio x :=
      mul_le_mul_of_nonneg_left (div_add_one_lt_millsRatio x).le hx0.le

private lemma abs_mul_millsRatio_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |x * ProbabilityTheory.millsRatio x - (1 - 1 / x ^ 2 + 3 / x ^ 4)| ≤ 105 / x ^ 6 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [show x * ProbabilityTheory.millsRatio x - (1 - 1 / x ^ 2 + 3 / x ^ 4) =
    x * (ProbabilityTheory.millsRatio x - millsUpper x) by
    rw [millsUpper_def]; field_simp [hx0.ne'], abs_mul, abs_of_pos hx0,
    show 105 / x ^ 6 = x * (105 / x ^ 7) by field_simp [hx0.ne']]
  exact mul_le_mul_of_nonneg_left (abs_millsRatio_sub_millsUpper_le hx) hx0.le

private lemma gaussianQ_div_eq_inv_mul_integral {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    ProbabilityTheory.gaussianQ (m / σ) =
      (σ * √(2 * Real.pi))⁻¹ * ∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one,
    integral_Ioi_exp_neg_sq_div_eq_millsRatio hσ m,
    show -((m / σ) ^ 2 / 2) = -m ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']]
  field_simp [hσ.ne', hsqrt.ne']

/-! ### 1. Orthogonal Gaussian Decomposition and Conditioned Moments -/

section OrthogonalDecomposition

private lemma map_cond_preimage_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {f : Ω → β} (hf : AEMeasurable f P) {t : Set β} (ht : MeasurableSet t) :
    (P[|f ⁻¹' t]).map f = (P.map f)[|t] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.restrict,
    Measure.map_apply_of_aemeasurable hf ht, Measure.restrict_map_of_aemeasurable hf ht]

private lemma prod_cond_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    (μ[|s]).prod ν = (μ.prod ν)[|s ×ˢ Set.univ] := by
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  have hs_prod : MeasurableSet (s ×ˢ (Set.univ : Set β)) := hs.prod MeasurableSet.univ
  have hinter : (s ×ˢ (Set.univ : Set β)) ∩ (A ×ˢ B) = (s ∩ A) ×ˢ B := by
    ext ⟨a, b⟩; simp [and_assoc]
  rw [ProbabilityTheory.cond_apply hs_prod (μ.prod ν) (A ×ˢ B), hinter, Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one, ← mul_assoc, ProbabilityTheory.cond_apply hs μ A]

private lemma indepFun_cond_preimage_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : IndepFun X Y P)
    [IsProbabilityMeasure (P.map Y)] {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : P (X ⁻¹' s) ≠ 0) :
    IndepFun X Y (P[|X ⁻¹' s]) ∧
      (P[|X ⁻¹' s]).map X = (P.map X)[|s] ∧
      (P[|X ⁻¹' s]).map Y = P.map Y := by
  have _ : IsProbabilityMeasure (P[|X ⁻¹' s]) := cond_isProbabilityMeasure hpos
  have hX_cond : AEMeasurable X (P[|X ⁻¹' s]) := hX.mono_ac cond_absolutelyContinuous
  have hY_cond : AEMeasurable Y (P[|X ⁻¹' s]) := hY.mono_ac cond_absolutelyContinuous
  have hmapX : (P[|X ⁻¹' s]).map X = (P.map X)[|s] := map_cond_preimage_eq hX hs
  have hposX : P.map X s ≠ 0 := by rwa [Measure.map_apply_of_aemeasurable hX hs]
  have _ : IsProbabilityMeasure ((P.map X)[|s]) := cond_isProbabilityMeasure hposX
  let f : Ω → ℝ × ℝ := fun ω ↦ (X ω, Y ω)
  have hf : AEMeasurable f P := hX.prodMk hY
  have hpre : f ⁻¹' (s ×ˢ Set.univ) = X ⁻¹' s := by ext ω; simp [f]
  have hmap_prod : (P[|X ⁻¹' s]).map f = ((P.map X)[|s]).prod (P.map Y) := by
    rw [← hpre, map_cond_preimage_eq hf (hs.prod MeasurableSet.univ),
      hXY.map_prod_eq_prod_map_map hX hY, prod_cond_univ (P.map X) (P.map Y) hs]
  have hmapY : (P[|X ⁻¹' s]).map Y = P.map Y := by
    conv_lhs => rw [show Y = Prod.snd ∘ f from rfl]
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hf.mono_ac cond_absolutelyContinuous), hmap_prod, Measure.map_snd_prod,
      measure_univ, one_smul]
  exact ⟨(indepFun_iff_map_prod_eq_prod_map_map hX_cond hY_cond).mpr
    (by rw [hmapX, hmapY, hmap_prod]), hmapX, hmapY⟩

/-- Squared noise-to-signal ratio for standard normal goal $G \sim \mathcal{N}(0, 1)$ and
normal discrepancy $\xi \sim \mathcal{N}(0, \varepsilon^2)$. -/
theorem noiseToSignalSq_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ : Ω → ℝ} {ε : ℝ}
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P) :
    noiseToSignalSq G ξ P = ε ^ 2 := by
  have hξ' : HasLaw ξ (gaussianReal 0 (nnrealSq ε)) P := hξ
  have hVG : Var[G; P] = 1 := by
    rw [← variance_id_map hG.aemeasurable, hG.map_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hVξ : Var[ξ; P] = ε ^ 2 := by
    rw [← variance_id_map hξ'.aemeasurable, hξ'.map_eq, variance_id_gaussianReal, coe_nnrealSq]
  exact noiseToSignalSq_eq_sq (by rw [hVG]; exact zero_lt_one) (by rw [hVξ, hVG, mul_one])

/-- Law of the sum $G + \xi$ of independent centered normal random variables with variances
$\delta^2$ and $\kappa^2$. -/
theorem hasLaw_add_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ : Ω → ℝ} {δ κ : ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨κ ^ 2, sq_nonneg κ⟩) P) :
    HasLaw (fun ω ↦ G ω + ξ ω)
      (gaussianReal 0 ⟨√(δ ^ 2 + κ ^ 2) ^ 2, sq_nonneg _⟩) P where
  aemeasurable := hG.aemeasurable.add hξ.aemeasurable
  map_eq := by
    have hG' : HasLaw G (gaussianReal 0 (nnrealSq δ)) P := hG
    have hξ' : HasLaw ξ (gaussianReal 0 (nnrealSq κ)) P := hξ
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hIndep hG' hξ'
    have hv : nnrealSq δ + nnrealSq κ = nnrealSq (√(δ ^ 2 + κ ^ 2)) := by
      ext; simp [Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + κ ^ 2)]
    rwa [zero_add, hv] at hmap

/-- Unit-goal specialization: for $G \sim \mathcal{N}(0, 1)$ independent of
$\xi \sim \mathcal{N}(0, \varepsilon^2)$, $G + \xi \sim \mathcal{N}(0, \sigma^2)$ with
$\sigma = \sqrt{1 + \varepsilon^2}$. -/
theorem hasLaw_add_unit_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ : Ω → ℝ} {ε : ℝ}
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P) :
    HasLaw (fun ω ↦ G ω + ξ ω)
      (gaussianReal 0 ⟨√(1 + ε ^ 2) ^ 2, sq_nonneg _⟩) P := by
  have hG' : HasLaw G (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) P := by
    change HasLaw G (gaussianReal 0 (nnrealSq 1)) P; rwa [nnrealSq_one]
  simpa only [one_pow] using hasLaw_add_gaussianReal hIndep hG' hξ

/-- Joint Gaussianity, orthogonal component law, and independence of $M = G + \xi$ and
$Z = (\kappa^2 G - \delta^2 \xi) / \sigma^2$ for independent $G \sim \mathcal{N}(0, \delta^2)$
and $\xi \sim \mathcal{N}(0, \kappa^2)$ with $\delta, \kappa > 0$ and
$\sigma = \sqrt{\delta^2 + \kappa^2}$. -/
theorem indepFun_and_hasLaw_orth_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ : Ω → ℝ} {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨κ ^ 2, sq_nonneg κ⟩) P) :
    let σ := √(δ ^ 2 + κ ^ 2)
    let Z := fun ω ↦ (κ ^ 2 * G ω - δ ^ 2 * ξ ω) / σ ^ 2
    IndepFun (fun ω ↦ G ω + ξ ω) Z P ∧
      HasLaw Z (gaussianReal 0 ⟨δ ^ 2 * κ ^ 2 / σ ^ 2, by positivity⟩) P := by
  intro σ Z
  have hG' : HasLaw G (gaussianReal 0 (nnrealSq δ)) P := hG
  have hξ' : HasLaw ξ (gaussianReal 0 (nnrealSq κ)) P := hξ
  have _ : IsProbabilityMeasure P := hG'.hasGaussianLaw.isProbabilityMeasure
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = δ ^ 2 + κ ^ 2 := Real.sq_sqrt (by positivity)
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ :=
    (κ ^ 2 / σ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (δ ^ 2 / σ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hMZ_eq : (L₁.prod L₂) ∘ (fun ω ↦ (G ω, ξ ω)) = fun ω ↦ (G ω + ξ ω, Z ω) := by
    ext ω <;> simp [L₁, L₂, Z]; ring
  have hMZ_gauss : HasGaussianLaw (fun ω ↦ (G ω + ξ ω, Z ω)) P := by
    rw [← hMZ_eq]; exact (hIndep.hasGaussianLaw hG'.hasGaussianLaw hξ'.hasGaussianLaw).map _
  have hVG : Var[G; P] = δ ^ 2 := by
    rw [← variance_id_map hG'.aemeasurable, hG'.map_eq, variance_id_gaussianReal, coe_nnrealSq]
  have hVξ : Var[ξ; P] = κ ^ 2 := by
    rw [← variance_id_map hξ'.aemeasurable, hξ'.map_eq, variance_id_gaussianReal, coe_nnrealSq]
  have hEG : P[G] = 0 := by
    change ∫ ω, id (G ω) ∂P = 0
    rw [← integral_map hG'.aemeasurable aestronglyMeasurable_id, hG'.map_eq]
    simp
  have hEξ : P[ξ] = 0 := by
    change ∫ ω, id (ξ ω) ∂P = 0
    rw [← integral_map hξ'.aemeasurable aestronglyMeasurable_id, hξ'.map_eq]
    simp
  have hG2 : MemLp G 2 P := hG'.hasGaussianLaw.memLp_two
  have hξ2 : MemLp ξ 2 P := hξ'.hasGaussianLaw.memLp_two
  have hcovGξ : cov[G, ξ; P] = 0 := hIndep.covariance_eq_zero hG2 hξ2
  have hZ_fun : Z = fun ω ↦ (κ ^ 2 / σ ^ 2) * G ω - (δ ^ 2 / σ ^ 2) * ξ ω := by
    ext ω; dsimp only [Z]; ring
  have hcov : cov[fun ω ↦ G ω + ξ ω, Z; P] = 0 := by
    rw [hZ_fun]
    change cov[G + ξ, (fun ω ↦ (κ ^ 2 / σ ^ 2) * G ω) - (fun ω ↦ (δ ^ 2 / σ ^ 2) * ξ ω); P] = 0
    rw [covariance_add_left hG2 hξ2 ((hG2.const_mul _).sub (hξ2.const_mul _)),
      covariance_sub_right hG2 (hG2.const_mul _) (hξ2.const_mul _),
      covariance_sub_right hξ2 (hG2.const_mul _) (hξ2.const_mul _),
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_self hG'.aemeasurable, covariance_self hξ'.aemeasurable,
      hcovGξ, hIndep.symm.covariance_eq_zero hξ2 hG2, hVG, hVξ]
    field_simp [hσ.ne']; ring
  have hEZ : P[Z] = 0 := by
    rw [hZ_fun, integral_sub ((hG2.integrable one_le_two).const_mul _)
      ((hξ2.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul,
      hEG, hEξ]; ring
  have hVZ : Var[Z; P] = δ ^ 2 * κ ^ 2 / σ ^ 2 := by
    rw [hZ_fun]
    change Var[(fun ω ↦ (κ ^ 2 / σ ^ 2) * G ω) - (fun ω ↦ (δ ^ 2 / σ ^ 2) * ξ ω); P] = _
    rw [variance_sub (hG2.const_mul _) (hξ2.const_mul _), variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right, hcovGξ, hVG, hVξ,
      show (κ ^ 2 / σ ^ 2) ^ 2 * δ ^ 2 -
        2 * ((κ ^ 2 / σ ^ 2) * ((δ ^ 2 / σ ^ 2) * 0)) + (δ ^ 2 / σ ^ 2) ^ 2 * κ ^ 2 =
        δ ^ 2 * κ ^ 2 * (δ ^ 2 + κ ^ 2) / σ ^ 4 by ring, ← hσ2]
    field_simp [hσ.ne']
  refine ⟨hMZ_gauss.indepFun_of_covariance_eq_zero hcov, ⟨hMZ_gauss.snd.aemeasurable, ?_⟩⟩
  rw [hMZ_gauss.snd.map_eq_gaussianReal, hEZ, hVZ]
  congr 1; exact NNReal.eq (Real.coe_toNNReal _ (by positivity))

private lemma topQuantileEvent_measure_ne_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (m : ℝ) :
    P {ω | m ≤ M ω} ≠ 0 := by
  have hpos_real : 0 < P.real {ω | m ≤ M ω} := by
    rw [measureReal_topQuantileEvent_gaussianReal hσ hM m]; exact gaussianQ_pos (m / σ)
  intro h0; simp [Measure.real, h0] at hpos_real

private lemma condMeasureAbove_orth_laws {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨κ ^ 2, sq_nonneg κ⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) (m : ℝ) :
    let σ := √(δ ^ 2 + κ ^ 2)
    let Z := fun ω ↦ (κ ^ 2 * G ω - δ ^ 2 * ξ ω) / σ ^ 2
    let Pα := condMeasureAbove M P m
    P (M ⁻¹' Set.Ici m) ≠ 0 ∧ IsProbabilityMeasure Pα ∧ IndepFun M Z Pα ∧
      HasLaw Z (gaussianReal 0 ⟨δ ^ 2 * κ ^ 2 / σ ^ 2, by positivity⟩) Pα := by
  intro σ Z Pα
  have hG' : HasLaw G (gaussianReal 0 (nnrealSq δ)) P := hG
  have _ : IsProbabilityMeasure P := hG'.hasGaussianLaw.isProbabilityMeasure
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_gaussianReal hIndep hG hξ
  obtain ⟨hMZ_ind_raw, hZ_law⟩ := indepFun_and_hasLaw_orth_gaussianReal hδ hκ hIndep hG hξ
  let vZ : ℝ≥0 := ⟨δ ^ 2 * κ ^ 2 / σ ^ 2, by positivity⟩
  have hZ_law' : HasLaw Z (gaussianReal 0 vZ) P := hZ_law
  have hMZ_ind : IndepFun M Z P := by rwa [hM]
  have hpos : P (M ⁻¹' Set.Ici m) ≠ 0 := topQuantileEvent_measure_ne_zero hσ hM_law m
  have _ : IsProbabilityMeasure (P.map Z) := by rw [hZ_law'.map_eq]; infer_instance
  obtain ⟨hMZ_cond, _, hmapZ⟩ := indepFun_cond_preimage_left
    hM_law.aemeasurable hZ_law'.aemeasurable hMZ_ind measurableSet_Ici hpos
  have hPα_eq : Pα = P[|M ⁻¹' Set.Ici m] := rfl
  refine ⟨hpos, isProbabilityMeasure_condMeasureAbove (by simpa [Set.preimage, Set.Ici] using hpos),
    by rwa [hPα_eq],
    ⟨hZ_law'.aemeasurable.mono_ac (condMeasureAbove_absolutelyContinuous M P m), ?_⟩⟩
  rw [hPα_eq, hmapZ, hZ_law'.map_eq]

private lemma truncatedNormal_Ici_moments {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    (∫ x, x ∂TauCeti.Probability.truncatedNormalMeasure 0 (nnrealSq σ) (Set.Ici m)) =
      σ / ProbabilityTheory.millsRatio (m / σ) ∧
    variance id (TauCeti.Probability.truncatedNormalMeasure 0 (nnrealSq σ) (Set.Ici m)) =
      σ ^ 2 * (1 + (m / σ) / ProbabilityTheory.millsRatio (m / σ) -
        (ProbabilityTheory.millsRatio (m / σ))⁻¹ ^ 2) := by
  have hv : nnrealSq σ ≠ 0 := nnrealSq_ne_zero hσ
  have hsqrt : √(nnrealSq σ : ℝ) = σ := by rw [coe_nnrealSq, Real.sqrt_sq hσ.le]
  have hlt : (m : EReal) < ⊤ := EReal.coe_lt_top m
  have hs₁ : Real.toEReal ⁻¹' Set.Ioo (m : EReal) ⊤ ⊆ Set.Ici m :=
    fun _ hx ↦ (EReal.coe_lt_coe_iff.mp hx.1).le
  have hs₂ : Set.Ici m ⊆ Real.toEReal ⁻¹' Set.Icc (m : EReal) ⊤ :=
    fun _ hx ↦ ⟨EReal.coe_le_coe_iff.mpr hx, le_top⟩
  have hmass : (gaussianReal 0 (nnrealSq σ)).real (Set.Ici m) =
      ProbabilityTheory.gaussianQ (m / σ) :=
    measureReal_topQuantileEvent_gaussianReal hσ ⟨aemeasurable_id, Measure.map_id⟩ m
  have hφ : ProbabilityTheory.gaussianPDFReal 0 1 (m / σ) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 (m / σ) one_ne_zero).ne'
  have hR : ProbabilityTheory.millsRatio (m / σ) ≠ 0 := (millsRatio_pos (m / σ)).ne'
  constructor
  · rw [TauCeti.Probability.integral_id_truncatedNormalMeasure hv hlt hs₁ hs₂]
    simp only [zero_add, TauCeti.Probability.gaussianPDFRealEReal_coe,
      TauCeti.Probability.gaussianPDFRealEReal_top, sub_zero]
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 (nnrealSq σ) m,
      hsqrt, sub_zero, hmass, gaussianQ_eq_millsRatio_mul_gaussianPDFReal, coe_nnrealSq]
    field_simp [hσ.ne', hφ, hR]
  · rw [TauCeti.Probability.variance_id_truncatedNormalMeasure hv hlt hs₁ hs₂]
    simp only [EReal.toReal_coe, sub_zero, TauCeti.Probability.gaussianPDFRealEReal_coe,
      TauCeti.Probability.gaussianPDFRealEReal_top, mul_zero]
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 (nnrealSq σ) m,
      hsqrt, sub_zero, hmass, gaussianQ_eq_millsRatio_mul_gaussianPDFReal, coe_nnrealSq]
    field_simp [hσ.ne', hφ, hR]

private lemma map_condMeasureAbove_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ}
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (m : ℝ) :
    (condMeasureAbove M P m).map M =
      TauCeti.Probability.truncatedNormalMeasure 0 (nnrealSq σ) (Set.Ici m) := by
  have hM' : HasLaw M (gaussianReal 0 (nnrealSq σ)) P := hM
  rw [condMeasureAbove_def]
  change (P[|M ⁻¹' Set.Ici m]).map M = _
  rw [map_cond_preimage_eq hM'.aemeasurable measurableSet_Ici, hM'.map_eq,
    ← TauCeti.Probability.truncatedNormalMeasure_def]

/-- Exact conditioned expectation $\mathbb{E}_\alpha[M] = \sigma / R(m / \sigma)$ for
$M \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$. -/
theorem condExpAbove_sum_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (m : ℝ) :
    condExpAbove M M P m = σ / ProbabilityTheory.millsRatio (m / σ) := by
  have hM_cond : AEMeasurable M (condMeasureAbove M P m) :=
    hM.aemeasurable.mono_ac (condMeasureAbove_absolutelyContinuous M P m)
  rw [condExpAbove_def]
  change ∫ ω, id (M ω) ∂(condMeasureAbove M P m) = _
  rw [← integral_map hM_cond aestronglyMeasurable_id, map_condMeasureAbove_gaussianReal hM m]
  exact (truncatedNormal_Ici_moments hσ m).1

/-- Exact conditioned variance
$\mathrm{Var}_\alpha(M) = \sigma^2 \left(1 + \frac{m / \sigma}{R(m / \sigma)} -
R(m / \sigma)^{-2}\right)$ for $M \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$. -/
theorem condVarAbove_sum_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (m : ℝ) :
    condVarAbove M M P m =
      σ ^ 2 * (1 + (m / σ) / ProbabilityTheory.millsRatio (m / σ) -
        (ProbabilityTheory.millsRatio (m / σ))⁻¹ ^ 2) := by
  have hM_cond : AEMeasurable M (condMeasureAbove M P m) :=
    hM.aemeasurable.mono_ac (condMeasureAbove_absolutelyContinuous M P m)
  rw [condVarAbove_def, ← variance_id_map hM_cond, map_condMeasureAbove_gaussianReal hM m]
  exact (truncatedNormal_Ici_moments hσ m).2

/-- Strict positivity $\mathrm{Var}_\alpha(M) > 0$ for every threshold $m \in \mathbb{R}$, by
Sampford's strict inequality. -/
theorem condVarAbove_sum_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (m : ℝ) :
    0 < condVarAbove M M P m := by
  rw [condVarAbove_sum_eq hσ hM m]
  refine mul_pos (sq_pos_of_pos hσ) ?_
  set x : ℝ := m / σ
  have hq : 0 < ProbabilityTheory.gaussianQ x := gaussianQ_pos x
  have hφ : 0 < ProbabilityTheory.gaussianPDFReal 0 1 x :=
    gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [show 1 + x / ProbabilityTheory.millsRatio x - (ProbabilityTheory.millsRatio x)⁻¹ ^ 2 =
    (ProbabilityTheory.gaussianQ x ^ 2 +
      ProbabilityTheory.gaussianQ x * ProbabilityTheory.gaussianPDFReal 0 1 x * x -
      ProbabilityTheory.gaussianPDFReal 0 1 x ^ 2) /
      ProbabilityTheory.gaussianQ x ^ 2 by rw [millsRatio_def]; field_simp [hq.ne', hφ.ne']]
  exact div_pos (sampford_strict_inequality x) (sq_pos_of_pos hq)

private lemma condExpAbove_sum_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (m : ℝ) :
    condExpAbove (fun ω ↦ M ω ^ 2) M P m =
      σ ^ 2 + σ * m / ProbabilityTheory.millsRatio (m / σ) := by
  have hM' : HasLaw M (gaussianReal 0 (nnrealSq σ)) P := hM
  have _ : IsProbabilityMeasure P := hM'.hasGaussianLaw.isProbabilityMeasure
  have hsub := condVarAbove_eq_sub
    (topQuantileEvent_measure_ne_zero hσ hM m) hM'.hasGaussianLaw.memLp_two
  rw [condVarAbove_sum_eq hσ hM m, condExpAbove_sum_eq hσ hM m] at hsub
  have hR : ProbabilityTheory.millsRatio (m / σ) ≠ 0 := (millsRatio_pos (m / σ)).ne'
  rw [show condExpAbove (fun ω ↦ M ω ^ 2) M P m =
    σ ^ 2 * (1 + (m / σ) / ProbabilityTheory.millsRatio (m / σ) -
      (ProbabilityTheory.millsRatio (m / σ))⁻¹ ^ 2) +
    (σ / ProbabilityTheory.millsRatio (m / σ)) ^ 2 by linarith]
  field_simp [hσ.ne', hR]; ring

private lemma condMoments_general_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨κ ^ 2, sq_nonneg κ⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) (m : ℝ) :
    let σ := √(δ ^ 2 + κ ^ 2)
    condExpAbove G M P m = (δ ^ 2 / σ ^ 2) * (σ / ProbabilityTheory.millsRatio (m / σ)) ∧
    condExpAbove ξ M P m = (κ ^ 2 / σ ^ 2) * (σ / ProbabilityTheory.millsRatio (m / σ)) ∧
    condExpAbove (fun ω ↦ G ω * ξ ω) M P m =
      (δ ^ 2 * κ ^ 2 / σ ^ 4) * (σ * m / ProbabilityTheory.millsRatio (m / σ)) ∧
    condExpAbove (fun ω ↦ G ω ^ 2) M P m =
      (δ ^ 4 / σ ^ 4) * (σ * m / ProbabilityTheory.millsRatio (m / σ)) + δ ^ 2 ∧
    condExpAbove (fun ω ↦ ξ ω ^ 2) M P m =
      (κ ^ 4 / σ ^ 4) * (σ * m / ProbabilityTheory.millsRatio (m / σ)) + κ ^ 2 ∧
    condVarAbove G M P m =
      (δ ^ 4 / σ ^ 4) * condVarAbove M M P m + δ ^ 2 * κ ^ 2 / σ ^ 2 ∧
    condVarAbove ξ M P m =
      (κ ^ 4 / σ ^ 4) * condVarAbove M M P m + δ ^ 2 * κ ^ 2 / σ ^ 2 ∧
    condCovAbove G ξ M P m =
      (δ ^ 2 * κ ^ 2 / σ ^ 4) * condVarAbove M M P m - δ ^ 2 * κ ^ 2 / σ ^ 2 ∧
    condCovAbove G M M P m = (δ ^ 2 / σ ^ 2) * condVarAbove M M P m := by
  intro σ
  have hG' : HasLaw G (gaussianReal 0 (nnrealSq δ)) P := hG
  have hξ' : HasLaw ξ (gaussianReal 0 (nnrealSq κ)) P := hξ
  have _ : IsProbabilityMeasure P := hG'.hasGaussianLaw.isProbabilityMeasure
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = δ ^ 2 + κ ^ 2 := Real.sq_sqrt (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_gaussianReal hIndep hG hξ
  have hM2_P : MemLp M 2 P := by
    rw [hM]; exact hG'.hasGaussianLaw.memLp_two.add hξ'.hasGaussianLaw.memLp_two
  let Z : Ω → ℝ := fun ω ↦ (κ ^ 2 * G ω - δ ^ 2 * ξ ω) / σ ^ 2
  let Pα := condMeasureAbove M P m
  obtain ⟨hpos, hPα_prob, hMZ_ind_raw, hZ_cond⟩ :=
    condMeasureAbove_orth_laws hδ hκ hIndep hG hξ hM m
  have hMZ_ind : IndepFun M Z Pα := hMZ_ind_raw
  let vZ : ℝ≥0 := ⟨δ ^ 2 * κ ^ 2 / σ ^ 2, by positivity⟩
  have hZ_cond' : HasLaw Z (gaussianReal 0 vZ) Pα := hZ_cond
  have hM2 : MemLp M 2 Pα :=
    (hM2_P.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.mpr hpos)
  have hM_int : Integrable M Pα := hM2.integrable one_le_two
  have hM_meas : AEMeasurable M Pα :=
    hM_law.aemeasurable.mono_ac (condMeasureAbove_absolutelyContinuous M P m)
  have hZ_int : Integrable Z Pα := hZ_cond'.hasGaussianLaw.integrable
  have hZ2 : MemLp Z 2 Pα := hZ_cond'.hasGaussianLaw.memLp_two
  have hEZ : ∫ ω, Z ω ∂Pα = 0 := by
    change ∫ ω, id (Z ω) ∂Pα = 0
    rw [← integral_map hZ_cond'.aemeasurable aestronglyMeasurable_id, hZ_cond'.map_eq]; simp
  have hVZ : Var[Z; Pα] = δ ^ 2 * κ ^ 2 / σ ^ 2 := by
    rw [← variance_id_map hZ_cond'.aemeasurable, hZ_cond'.map_eq, variance_id_gaussianReal]; rfl
  have hEZ2 : ∫ ω, Z ω ^ 2 ∂Pα = δ ^ 2 * κ ^ 2 / σ ^ 2 := by
    simpa [hVZ, hEZ] using (variance_eq_sub hZ2).symm
  have hEMZ : ∫ ω, M ω * Z ω ∂Pα = 0 := by
    have hmul := hMZ_ind.integral_mul_eq_mul_integral hM_int.aestronglyMeasurable
      hZ_int.aestronglyMeasurable
    change (∫ ω, M ω * Z ω ∂Pα) = (∫ ω, M ω ∂Pα) * (∫ ω, Z ω ∂Pα) at hmul
    rw [hmul, hEZ, mul_zero]
  have hcovMZ : cov[M, Z; Pα] = 0 := hMZ_ind.covariance_eq_zero hM2 hZ2
  have hcovZM : cov[Z, M; Pα] = 0 := hMZ_ind.symm.covariance_eq_zero hZ2 hM2
  have hG_decomp : G = fun ω ↦ (δ ^ 2 / σ ^ 2) * M ω + Z ω := by
    ext ω; rw [hM]; dsimp only [Z]; field_simp [hσ.ne']; rw [hσ2]; ring
  have hξ_decomp : ξ = fun ω ↦ (κ ^ 2 / σ ^ 2) * M ω - Z ω := by
    ext ω; rw [hM]; dsimp only [Z]; field_simp [hσ.ne']; rw [hσ2]; ring
  have hEM_val : ∫ ω, M ω ∂Pα = σ / ProbabilityTheory.millsRatio (m / σ) :=
    condExpAbove_sum_eq hσ hM_law m
  have hEM2_val : ∫ ω, M ω ^ 2 ∂Pα = σ ^ 2 + σ * m / ProbabilityTheory.millsRatio (m / σ) :=
    condExpAbove_sum_sq_eq hσ hM_law m
  have hM2_int : Integrable (fun ω ↦ M ω ^ 2) Pα := hM2.integrable_sq
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) Pα := hZ2.integrable_sq
  have hMZ_int : Integrable (fun ω ↦ M ω * Z ω) Pα := hM2.integrable_mul hZ2
  have hint_lin : ∀ a b c : ℝ,
      (∫ ω, (a * M ω ^ 2 + b * (M ω * Z ω) + c * Z ω ^ 2) ∂condMeasureAbove M P m) =
        a * (σ ^ 2 + σ * m / ProbabilityTheory.millsRatio (m / σ)) +
          c * (δ ^ 2 * κ ^ 2 / σ ^ 2) := by
    intro a b c
    have h12 : Integrable (fun ω ↦ a * M ω ^ 2 + b * (M ω * Z ω)) (condMeasureAbove M P m) :=
      (hM2_int.const_mul a).add (hMZ_int.const_mul b)
    rw [integral_add h12 (hZ2_int.const_mul c),
      integral_add (hM2_int.const_mul a) (hMZ_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, hEM2_val, hEMZ, hEZ2]; ring
  have hlin_sq : ∀ a b : ℝ,
      condExpAbove (fun ω ↦ (a * M ω + b * Z ω) ^ 2) M P m =
        a ^ 2 * (σ ^ 2 + σ * m / ProbabilityTheory.millsRatio (m / σ)) +
          b ^ 2 * (δ ^ 2 * κ ^ 2 / σ ^ 2) := by
    intro a b
    rw [condExpAbove_def, show (fun ω ↦ (a * M ω + b * Z ω) ^ 2) =
      fun ω ↦ a ^ 2 * M ω ^ 2 + (2 * a * b) * (M ω * Z ω) + b ^ 2 * Z ω ^ 2 by ext ω; ring,
      hint_lin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condExpAbove_def, hG_decomp, integral_add (hM_int.const_mul (δ ^ 2 / σ ^ 2)) hZ_int,
      integral_const_mul, hEZ, add_zero, hEM_val]
  · rw [condExpAbove_def, hξ_decomp, integral_sub (hM_int.const_mul (κ ^ 2 / σ ^ 2)) hZ_int,
      integral_const_mul, hEZ, sub_zero, hEM_val]
  · rw [condExpAbove_def, show (fun ω ↦ G ω * ξ ω) =
        fun ω ↦ (δ ^ 2 * κ ^ 2 / σ ^ 4) * M ω ^ 2 +
          ((κ ^ 2 - δ ^ 2) / σ ^ 2) * (M ω * Z ω) + (-1) * Z ω ^ 2 by
        ext ω; rw [hG_decomp, hξ_decomp]; ring, hint_lin]
    field_simp [hσ.ne']; ring
  · rw [show (fun ω ↦ G ω ^ 2) = fun ω ↦ ((δ ^ 2 / σ ^ 2) * M ω + 1 * Z ω) ^ 2 by
      ext ω; rw [hG_decomp]; ring, hlin_sq]
    field_simp [hσ.ne']
    rw [show δ ^ 2 * (σ + m / ProbabilityTheory.millsRatio (m / σ)) + σ * κ ^ 2 =
      δ ^ 2 * m / ProbabilityTheory.millsRatio (m / σ) + σ * (δ ^ 2 + κ ^ 2) by ring, ← hσ2]; ring
  · rw [show (fun ω ↦ ξ ω ^ 2) = fun ω ↦ ((κ ^ 2 / σ ^ 2) * M ω + (-1) * Z ω) ^ 2 by
      ext ω; rw [hξ_decomp]; ring, hlin_sq]
    field_simp [hσ.ne']
    rw [show κ ^ 2 * (σ + m / ProbabilityTheory.millsRatio (m / σ)) + σ * δ ^ 2 =
      κ ^ 2 * m / ProbabilityTheory.millsRatio (m / σ) + σ * (δ ^ 2 + κ ^ 2) by ring, ← hσ2]; ring
  · rw [condVarAbove_def, condVarAbove_def, hG_decomp,
      show (fun ω ↦ (δ ^ 2 / σ ^ 2) * M ω + Z ω) = (fun ω ↦ (δ ^ 2 / σ ^ 2) * M ω) + Z from rfl,
      variance_add (hM2.const_mul _) hZ2, variance_const_mul, covariance_const_mul_left,
      hcovMZ, hVZ]; ring
  · rw [condVarAbove_def, condVarAbove_def, hξ_decomp,
      show (fun ω ↦ (κ ^ 2 / σ ^ 2) * M ω - Z ω) = (fun ω ↦ (κ ^ 2 / σ ^ 2) * M ω) - Z from rfl,
      variance_sub (hM2.const_mul _) hZ2, variance_const_mul, covariance_const_mul_left,
      hcovMZ, hVZ]; ring
  · rw [condCovAbove_def, condVarAbove_def, hG_decomp, hξ_decomp,
      show (fun ω ↦ (δ ^ 2 / σ ^ 2) * M ω + Z ω) = (fun ω ↦ (δ ^ 2 / σ ^ 2) * M ω) + Z from rfl,
      show (fun ω ↦ (κ ^ 2 / σ ^ 2) * M ω - Z ω) = (fun ω ↦ (κ ^ 2 / σ ^ 2) * M ω) - Z from rfl,
      covariance_add_left (hM2.const_mul _) hZ2 ((hM2.const_mul _).sub hZ2),
      covariance_sub_right (hM2.const_mul _) (hM2.const_mul _) hZ2,
      covariance_sub_right hZ2 (hM2.const_mul _) hZ2,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_self hM_meas, covariance_self hZ_cond'.aemeasurable,
      hcovMZ, hcovZM, hVZ]; ring
  · rw [condCovAbove_def, condVarAbove_def, hG_decomp,
      show (fun ω ↦ (δ ^ 2 / σ ^ 2) * M ω + Z ω) = (fun ω ↦ (δ ^ 2 / σ ^ 2) * M ω) + Z from rfl,
      covariance_add_left (hM2.const_mul _) hZ2 hM2,
      covariance_const_mul_left, covariance_self hM_meas, hcovZM, add_zero]

/-- **Exact two-dimensional Gaussian quadrant second-moment identity**: for $\delta, \kappa > 0$,
$\sigma = \sqrt{\delta^2 + \kappa^2}$, and $m \in \mathbb{R}$,
$\iint_{u + v \ge m} u^2 e^{-\frac{u^2}{2\delta^2} - \frac{v^2}{2\kappa^2}}\,dv\,du =
\frac{\delta^5 \kappa m \sqrt{2\pi}}{\sigma^3} e^{-\frac{m^2}{2\sigma^2}} +
2\pi \delta^3 \kappa \, Q(m / \sigma)$. -/
theorem setIntegral_topQuantile_gaussian_sq_exact {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (m : ℝ) :
    let σ := √(δ ^ 2 + κ ^ 2)
    (∫ z : ℝ × ℝ in {z | m ≤ z.1 + z.2},
      z.1 ^ 2 * Real.exp (-z.1 ^ 2 / (2 * δ ^ 2) - z.2 ^ 2 / (2 * κ ^ 2))) =
      (δ ^ 5 * κ * m * √(2 * Real.pi) / σ ^ 3) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) +
        2 * Real.pi * δ ^ 3 * κ * ProbabilityTheory.gaussianQ (m / σ) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hvδ : nnrealSq δ ≠ 0 := nnrealSq_ne_zero hδ
  have hvκ : nnrealSq κ ≠ 0 := nnrealSq_ne_zero hκ
  let P₀ : Measure (ℝ × ℝ) :=
    canonicalModelMeasure (gaussianReal 0 (nnrealSq δ)) (gaussianReal 0 (nnrealSq κ))
  let M₀ : ℝ × ℝ → ℝ := fun z ↦ canonicalGoal z + canonicalNoise z
  have hIndep₀ := indepFun_canonicalGoal_canonicalNoise
    (gaussianReal 0 (nnrealSq δ)) (gaussianReal 0 (nnrealSq κ))
  have hG₀ := hasLaw_canonicalGoal (gaussianReal 0 (nnrealSq δ)) (gaussianReal 0 (nnrealSq κ))
  have hξ₀ := hasLaw_canonicalNoise (gaussianReal 0 (nnrealSq δ)) (gaussianReal 0 (nnrealSq κ))
  have hM₀_law : HasLaw M₀ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P₀ :=
    hasLaw_add_gaussianReal hIndep₀ hG₀ hξ₀
  have hsqrt_pi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdens_eq : ∀ u v : ℝ,
      gaussianPDFReal 0 (nnrealSq κ) v * gaussianPDFReal 0 (nnrealSq δ) u =
        (2 * Real.pi * δ * κ)⁻¹ * Real.exp (-u ^ 2 / (2 * δ ^ 2) - v ^ 2 / (2 * κ ^ 2)) := by
    intro u v
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 (nnrealSq δ) u,
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 (nnrealSq κ) v,
      coe_nnrealSq, coe_nnrealSq, Real.sqrt_sq hδ.le, Real.sqrt_sq hκ.le,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, sub_zero, sub_zero,
      show Real.exp (-((v / κ) ^ 2 / 2)) =
        Real.exp (-u ^ 2 / (2 * δ ^ 2) - v ^ 2 / (2 * κ ^ 2)) / Real.exp (-((u / δ) ^ 2 / 2)) by
        rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]; congr 1
        field_simp [hδ.ne', hκ.ne']; ring]
    field_simp [hsqrt_pi.ne', hδ.ne', hκ.ne', (Real.exp_pos _).ne']
    exact (Real.sq_sqrt (by positivity)).symm
  let A : Set (ℝ × ℝ) := {z | m ≤ z.1 + z.2}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_fst.add measurable_snd)
  let dens : ℝ × ℝ → ℝ :=
    fun z ↦ gaussianPDFReal 0 (nnrealSq κ) z.2 * gaussianPDFReal 0 (nnrealSq δ) z.1
  have hP₀_eq : P₀ = volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (dens z)) := by
    dsimp only [P₀]
    rw [canonicalModelMeasure_def, gaussianReal_of_var_ne_zero 0 hvδ,
      gaussianReal_of_var_ne_zero 0 hvκ, gaussianPDF_def, gaussianPDF_def,
      Measure.volume_eq_prod, prod_withDensity (by fun_prop) (by fun_prop)]
    congr 1 with z
    rw [mul_comm, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 (nnrealSq κ) z.2)]
  have hset_P₀ : (∫ z in A, z.1 ^ 2 ∂P₀) =
      (2 * Real.pi * δ * κ)⁻¹ *
        ∫ z in A, z.1 ^ 2 * Real.exp (-z.1 ^ 2 / (2 * δ ^ 2) - z.2 ^ 2 / (2 * κ ^ 2)) := by
    rw [← integral_indicator hA, hP₀_eq,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul, ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    change (ENNReal.ofReal (dens z)).toReal • A.indicator (fun z ↦ z.1 ^ 2) z = _
    rw [ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg 0 (nnrealSq κ) z.2)
      (gaussianPDFReal_nonneg 0 (nnrealSq δ) z.1)), smul_eq_mul]
    by_cases hz : z ∈ A
    · simp only [Set.indicator_of_mem hz]; rw [hdens_eq z.1 z.2]; ring
    · simp [hz]
  have hEG2 := (condMoments_general_gaussian hδ hκ hIndep₀ hG₀ hξ₀ rfl m).2.2.2.1
  have hP₀_event : P₀.real {ω | m ≤ M₀ ω} = ProbabilityTheory.gaussianQ (m / σ) :=
    measureReal_topQuantileEvent_gaussianReal hσ hM₀_law m
  have hset_val : (∫ z in A, z.1 ^ 2 ∂P₀) =
      (δ ^ 4 * m / (σ ^ 3 * √(2 * Real.pi))) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) +
        δ ^ 2 * ProbabilityTheory.gaussianQ (m / σ) := by
    have hq_pos : 0 < P₀.real {ω | m ≤ M₀ ω} := by rw [hP₀_event]; exact gaussianQ_pos (m / σ)
    have hset_eq : (∫ z in A, z.1 ^ 2 ∂P₀) = ∫ ω in {ω | m ≤ M₀ ω}, canonicalGoal ω ^ 2 ∂P₀ := rfl
    rw [hset_eq, ← div_mul_cancel₀ (∫ ω in {ω | m ≤ M₀ ω}, canonicalGoal ω ^ 2 ∂P₀) hq_pos.ne',
      ← condExpAbove_eq_div (fun ω ↦ canonicalGoal ω ^ 2) M₀ P₀ m]
    have hEG2' : condExpAbove (fun ω ↦ canonicalGoal ω ^ 2) M₀ P₀ m =
        (δ ^ 4 / σ ^ 4) * (σ * m / ProbabilityTheory.millsRatio (m / σ)) + δ ^ 2 := hEG2
    rw [hEG2', hP₀_event, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((m / σ) ^ 2 / 2) = -m ^ 2 / (2 * σ ^ 2) by field_simp [hσ.ne']]
    have hR : ProbabilityTheory.millsRatio (m / σ) ≠ 0 := (millsRatio_pos (m / σ)).ne'
    have hexp : Real.exp (-m ^ 2 / (2 * σ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
    rw [add_mul]; congr 1; field_simp [hσ.ne', hR, hsqrt_pi.ne', hexp]
  rw [show (∫ z : ℝ × ℝ in {z | m ≤ z.1 + z.2},
      z.1 ^ 2 * Real.exp (-z.1 ^ 2 / (2 * δ ^ 2) - z.2 ^ 2 / (2 * κ ^ 2))) =
    (2 * Real.pi * δ * κ) * ∫ z in A, z.1 ^ 2 ∂P₀ by
      rw [hset_P₀, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul], hset_val, mul_add]
  congr 1
  · field_simp [hσ.ne', hsqrt_pi.ne']; rw [Real.sq_sqrt (by positivity)]; ring
  · ring

/-- **Two-dimensional Gaussian quadrant second-moment asymptotic expansion**
(`\label{lemma:main_normal}`): for $\delta, \kappa > 0$ and $\sigma = \sqrt{\delta^2 + \kappa^2}$,
as $m \to +\infty$,
$\iint_{u + v \ge m} u^2 e^{-\frac{u^2}{2\delta^2} - \frac{v^2}{2\kappa^2}}\,dv\,du =
\frac{\delta^5 \kappa m \sqrt{2\pi} e^{-\frac{m^2}{2\sigma^2}}}{\sigma^3}
\left(1 + \frac{\sigma^4}{\delta^2 m^2} - \frac{\sigma^6}{\delta^2 m^4}\right) +
O\left(m^{-5} e^{-\frac{m^2}{2\sigma^2}}\right)$. -/
theorem setIntegral_topQuantile_gaussian_sq_asymptotic {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    let σ := √(δ ^ 2 + κ ^ 2)
    (fun m : ℝ ↦ (∫ z : ℝ × ℝ in {z | m ≤ z.1 + z.2},
        z.1 ^ 2 * Real.exp (-z.1 ^ 2 / (2 * δ ^ 2) - z.2 ^ 2 / (2 * κ ^ 2))) -
      (δ ^ 5 * κ * m * √(2 * Real.pi) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) / σ ^ 3) *
        (1 + σ ^ 4 / (δ ^ 2 * m ^ 2) - σ ^ 6 / (δ ^ 2 * m ^ 4)))
      =O[atTop] (fun m : ℝ ↦ (1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h1 : (fun m : ℝ ↦ (√(2 * Real.pi) * δ ^ 3 * κ / σ) *
      ((∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * σ ^ 2))) -
        (σ ^ 2 / m) * Real.exp (-m ^ 2 / (2 * σ ^ 2)) *
          (1 - σ ^ 2 / m ^ 2 + 3 * σ ^ 4 / m ^ 4)))
      =O[atTop] (fun m : ℝ ↦ (1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) := by
    refine ((integral_Ioi_exp_neg_sq_div_asymptotic hσ).const_mul_left
      (√(2 * Real.pi) * δ ^ 3 * κ / σ)).trans (IsBigO.of_bound (1 / σ ^ 2) ?_)
    filter_upwards [eventually_ge_atTop σ] with m hm_ge
    have hm0 : 0 < m := hσ.trans_le hm_ge
    have hm_sq : σ ^ 2 ≤ m ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hσ, abs_of_pos hm0]; exact hm_ge)
    rw [norm_eq_self_of_pos (mul_pos (one_div_pos.mpr (pow_pos hm0 7)) (Real.exp_pos _)),
      norm_eq_self_of_pos (mul_pos (one_div_pos.mpr (pow_pos hm0 5)) (Real.exp_pos _))]
    have hmul : 1 / m ^ 7 ≤ (1 / σ ^ 2) * (1 / m ^ 5) := by
      rw [one_div_mul_one_div,
        div_le_div_iff₀ (pow_pos hm0 7) (mul_pos (sq_pos_of_pos hσ) (pow_pos hm0 5))]
      nlinarith [pow_pos hm0 5]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have h2 : (fun m : ℝ ↦ (3 * √(2 * Real.pi) * δ ^ 3 * κ * σ ^ 5) *
      ((1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))))
      =O[atTop] (fun m : ℝ ↦ (1 / m ^ 5) * Real.exp (-m ^ 2 / (2 * σ ^ 2))) :=
    (isBigO_refl _ _).const_mul_left _
  refine (h1.add h2).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
  rw [setIntegral_topQuantile_gaussian_sq_exact hδ hκ m, gaussianQ_div_eq_inv_mul_integral hσ m]
  dsimp only [σ]
  generalize (∫ t in Set.Ioi m, Real.exp (-t ^ 2 / (2 * √(δ ^ 2 + κ ^ 2) ^ 2))) = I
  field_simp [hδ.ne', hκ.ne', hσ.ne', hm0.ne', hsqrt.ne']
  rw [show √(2 * Real.pi) ^ 2 = 2 * Real.pi from Real.sq_sqrt (by positivity)]; ring

private lemma condMoments_unit_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) (m : ℝ) :
    let σ := √(1 + ε ^ 2)
    condExpAbove G M P m = (1 / σ ^ 2) * (σ / ProbabilityTheory.millsRatio (m / σ)) ∧
    condExpAbove ξ M P m = (ε ^ 2 / σ ^ 2) * (σ / ProbabilityTheory.millsRatio (m / σ)) ∧
    condExpAbove (fun ω ↦ G ω * ξ ω) M P m =
      (ε ^ 2 / σ ^ 4) * (σ * m / ProbabilityTheory.millsRatio (m / σ)) ∧
    condExpAbove (fun ω ↦ G ω ^ 2) M P m =
      (1 / σ ^ 4) * (σ * m / ProbabilityTheory.millsRatio (m / σ)) + 1 ∧
    condExpAbove (fun ω ↦ ξ ω ^ 2) M P m =
      (ε ^ 4 / σ ^ 4) * (σ * m / ProbabilityTheory.millsRatio (m / σ)) + ε ^ 2 ∧
    condVarAbove G M P m = (1 / σ ^ 4) * condVarAbove M M P m + ε ^ 2 / σ ^ 2 ∧
    condVarAbove ξ M P m = (ε ^ 4 / σ ^ 4) * condVarAbove M M P m + ε ^ 2 / σ ^ 2 ∧
    condCovAbove G ξ M P m = (ε ^ 2 / σ ^ 4) * condVarAbove M M P m - ε ^ 2 / σ ^ 2 ∧
    condCovAbove G M M P m = (1 / σ ^ 2) * condVarAbove M M P m := by
  have hG' : HasLaw G (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) P := by
    change HasLaw G (gaussianReal 0 (nnrealSq 1)) P; rwa [nnrealSq_one]
  simpa only [one_pow, one_mul] using
    condMoments_general_gaussian zero_lt_one hε hIndep hG' hξ hM m

private lemma condExpAbove_eq_millsFactor_of_eq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε α m c val : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω)
    (hα : IsTopQuantileThreshold M P α m) (hm : m ≠ 0)
    (hval : val = c * (√(1 + ε ^ 2) / ProbabilityTheory.millsRatio (m / √(1 + ε ^ 2)))) :
    val = (c * m) * normalMillsFactor (√(1 + ε ^ 2)) α m := by
  have hσ : 0 < √(1 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨√(1 + ε ^ 2) ^ 2, sq_nonneg _⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  rw [hval, normalMillsFactor_eq_div_millsRatio hσ hM_law hα hm]
  have hR : ProbabilityTheory.millsRatio (m / √(1 + ε ^ 2)) ≠ 0 := (millsRatio_pos _).ne'
  field_simp [hσ.ne', hm, hR]

/-- **Conditioned expectation of discrepancy** (Lemma 9):
$\mathbb{E}_\alpha[\xi] = \frac{\varepsilon^2 m}{\sigma^2} \Delta$. -/
theorem condExpAbove_noise_eq_millsFactor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε α m : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω)
    (hα : IsTopQuantileThreshold M P α m) (hm : m ≠ 0) :
    let σ := √(1 + ε ^ 2)
    condExpAbove ξ M P m = (ε ^ 2 * m / σ ^ 2) * normalMillsFactor σ α m := by
  intro σ
  rw [condExpAbove_eq_millsFactor_of_eq_div hε hIndep hG hξ hM hα hm
    (condMoments_unit_gaussian hε hIndep hG hξ hM m).2.1]; ring

/-- **Conditioned expectation of goal** (Lemma 9):
$\mathbb{E}_\alpha[G] = \frac{m}{\sigma^2} \Delta$. -/
theorem condExpAbove_goal_eq_millsFactor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε α m : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω)
    (hα : IsTopQuantileThreshold M P α m) (hm : m ≠ 0) :
    let σ := √(1 + ε ^ 2)
    condExpAbove G M P m = (m / σ ^ 2) * normalMillsFactor σ α m := by
  intro σ
  rw [condExpAbove_eq_millsFactor_of_eq_div hε hIndep hG hξ hM hα hm
    (condMoments_unit_gaussian hε hIndep hG hξ hM m).1]; ring

/-- **Conditioned cross-moment of goal and discrepancy** (Lemma 9):
$\mathbb{E}_\alpha[G \xi] = \frac{\varepsilon^2 m^2}{\sigma^4} \Delta$. -/
theorem condExpAbove_goal_mul_noise_eq_millsFactor {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε α m : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω)
    (hα : IsTopQuantileThreshold M P α m) (hm : m ≠ 0) :
    let σ := √(1 + ε ^ 2)
    condExpAbove (fun ω ↦ G ω * ξ ω) M P m =
      (ε ^ 2 * m ^ 2 / σ ^ 4) * normalMillsFactor σ α m := by
  intro σ
  rw [condExpAbove_eq_millsFactor_of_eq_div (val := condExpAbove (fun ω ↦ G ω * ξ ω) M P m)
    hε hIndep hG hξ hM hα hm (c := ε ^ 2 * m / σ ^ 4)
    (by rw [(condMoments_unit_gaussian hε hIndep hG hξ hM m).2.2.1]; ring)]; ring

private lemma one_sub_normalMillsFactor_mul_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (fun m : ℝ ↦ 1 - normalMillsFactor σ (P.real {ω | m ≤ M ω}) m * (1 - σ ^ 2 / m ^ 2))
      =O[atTop] (fun m : ℝ ↦ 1 / m ^ 4) := by
  obtain ⟨C, hC⟩ := (normalMillsFactor_asymptotic hσ hM).bound
  let C' : ℝ := max C 0
  refine IsBigO.of_bound (5 * σ ^ 4 + C' / σ ^ 2) ?_
  filter_upwards [hC, eventually_ge_atTop σ] with m hm hm_ge
  have hm0 : 0 < m := hσ.trans_le hm_ge
  have hm_sq : σ ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hσ, abs_of_pos hm0]; exact hm_ge)
  set Δ : ℝ := normalMillsFactor σ (P.real {ω | m ≤ M ω}) m
  set Δ₀ : ℝ := 1 + σ ^ 2 / m ^ 2 - 2 * σ ^ 4 / m ^ 4
  have hpoly : 1 - Δ₀ * (1 - σ ^ 2 / m ^ 2) = 3 * (σ ^ 4 / m ^ 4) - 2 * (σ ^ 6 / m ^ 6) := by
    dsimp only [Δ₀]; field_simp [hm0.ne']; ring
  have h6to4 : σ ^ 6 / m ^ 6 ≤ σ ^ 4 / m ^ 4 := by
    rw [div_le_div_iff₀ (pow_pos hm0 6) (pow_pos hm0 4)]
    calc
      σ ^ 6 * m ^ 4 = σ ^ 4 * m ^ 4 * σ ^ 2 := by ring
      _ ≤ σ ^ 4 * m ^ 4 * m ^ 2 := mul_le_mul_of_nonneg_left hm_sq (by positivity)
      _ = σ ^ 4 * m ^ 6 := by ring
  have hfac_abs : |1 - σ ^ 2 / m ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;>
      linarith [show 0 ≤ σ ^ 2 / m ^ 2 by positivity, (div_le_one (sq_pos_of_pos hm0)).mpr hm_sq]
  have hm' : |Δ - Δ₀| ≤ C' * (1 / m ^ 6) := by
    rw [Real.norm_eq_abs, norm_eq_self_of_pos (one_div_pos.mpr (pow_pos hm0 6))] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have h6to4' : C' * (1 / m ^ 6) ≤ (C' / σ ^ 2) * (1 / m ^ 4) := by
    have h1 : 1 / m ^ 6 ≤ (1 / σ ^ 2) * (1 / m ^ 4) := by
      rw [one_div_mul_one_div,
        div_le_div_iff₀ (pow_pos hm0 6) (mul_pos (sq_pos_of_pos hσ) (pow_pos hm0 4))]
      nlinarith [pow_pos hm0 4]
    calc
      C' * (1 / m ^ 6) ≤ C' * ((1 / σ ^ 2) * (1 / m ^ 4)) :=
        mul_le_mul_of_nonneg_left h1 (le_max_right C 0)
      _ = (C' / σ ^ 2) * (1 / m ^ 4) := by ring
  rw [Real.norm_eq_abs, norm_eq_self_of_pos (one_div_pos.mpr (pow_pos hm0 4)),
    show 1 - Δ * (1 - σ ^ 2 / m ^ 2) =
      (1 - Δ₀ * (1 - σ ^ 2 / m ^ 2)) - (Δ - Δ₀) * (1 - σ ^ 2 / m ^ 2) by ring, add_mul]
  have habs1 : |3 * (σ ^ 4 / m ^ 4) - 2 * (σ ^ 6 / m ^ 6)| ≤ 5 * (σ ^ 4 / m ^ 4) := by
    rw [abs_le]; constructor <;>
      linarith [show 0 ≤ σ ^ 4 / m ^ 4 by positivity, show 0 ≤ σ ^ 6 / m ^ 6 by positivity]
  have habs2 : |Δ - Δ₀| * |1 - σ ^ 2 / m ^ 2| ≤ |Δ - Δ₀| :=
    mul_le_of_le_one_right (abs_nonneg _) hfac_abs
  calc
    |(1 - Δ₀ * (1 - σ ^ 2 / m ^ 2)) - (Δ - Δ₀) * (1 - σ ^ 2 / m ^ 2)|
      ≤ |1 - Δ₀ * (1 - σ ^ 2 / m ^ 2)| + |(Δ - Δ₀) * (1 - σ ^ 2 / m ^ 2)| := abs_sub _ _
    _ = |3 * (σ ^ 4 / m ^ 4) - 2 * (σ ^ 6 / m ^ 6)| + |Δ - Δ₀| * |1 - σ ^ 2 / m ^ 2| := by
        rw [hpoly, abs_mul]
    _ ≤ 5 * (σ ^ 4 / m ^ 4) + (C' / σ ^ 2) * (1 / m ^ 4) := by linarith
    _ = 5 * σ ^ 4 * (1 / m ^ 4) + C' / σ ^ 2 * (1 / m ^ 4) := by ring

private lemma isBigO_one_div_pow_four_of_pos_mills {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (fun m : ℝ ↦ 1 / m ^ 4)
      =O[atTop] (fun m : ℝ ↦
        c * m ^ 2 * normalMillsFactor σ (P.real {ω | m ≤ M ω}) m * (1 / m ^ 6)) := by
  refine IsBigO.of_bound (1 / c) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
  have hgt : 1 < normalMillsFactor σ (P.real {ω | m ≤ M ω}) m := by
    have hlt : m * ProbabilityTheory.millsRatio (m / σ) < σ := by
      rw [← div_lt_one hσ, ← div_mul_eq_mul_div]; exact mul_millsRatio_lt_one (m / σ)
    rw [normalMillsFactor_eq_div_millsRatio hσ hM rfl hm0.ne',
      one_lt_div (mul_pos hm0 (millsRatio_pos (m / σ)))]; exact hlt
  have hpos : 0 < c * m ^ 2 *
      normalMillsFactor σ (P.real {ω | m ≤ M ω}) m * (1 / m ^ 6) := by positivity
  rw [norm_eq_self_of_pos (one_div_pos.mpr (pow_pos hm0 4)), norm_eq_self_of_pos hpos]
  calc
    1 / m ^ 4 = (1 / c) * (c * m ^ 2 * 1 * (1 / m ^ 6)) := by field_simp [hc.ne', hm0.ne']
    _ ≤ (1 / c) * (c * m ^ 2 * normalMillsFactor σ (P.real {ω | m ≤ M ω}) m * (1 / m ^ 6)) := by
        gcongr

/-- **Conditioned second moment of discrepancy asymptotic expansion** (Lemma 9):
$\mathbb{E}_\alpha[\xi^2] = \frac{\varepsilon^4}{\sigma^4} m^2 \Delta
\left(1 + \frac{\sigma^4}{\varepsilon^2 m^2} - \frac{\sigma^6}{\varepsilon^2 m^4} +
O(m^{-6})\right)$. -/
theorem condExpAbove_noise_sq_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) :
    let σ := √(1 + ε ^ 2)
    (fun m : ℝ ↦ condExpAbove (fun ω ↦ ξ ω ^ 2) M P m -
      (ε ^ 4 / σ ^ 4) * m ^ 2 * normalMillsFactor σ (P.real {ω | m ≤ M ω}) m *
        (1 + σ ^ 4 / (ε ^ 2 * m ^ 2) - σ ^ 6 / (ε ^ 2 * m ^ 4)))
      =O[atTop] (fun m : ℝ ↦
        (ε ^ 4 / σ ^ 4) * m ^ 2 * normalMillsFactor σ (P.real {ω | m ≤ M ω}) m * (1 / m ^ 6)) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  refine (((one_sub_normalMillsFactor_mul_asymptotic hσ hM_law).const_mul_left (ε ^ 2)).trans
    (isBigO_one_div_pow_four_of_pos_mills hσ (by positivity) hM_law)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
  have hR : ProbabilityTheory.millsRatio (m / σ) ≠ 0 := (millsRatio_pos (m / σ)).ne'
  rw [(condMoments_unit_gaussian hε hIndep hG hξ hM m).2.2.2.2.1,
    normalMillsFactor_eq_div_millsRatio hσ hM_law rfl hm0.ne']; dsimp only [σ]
  field_simp [hε.ne', hσ.ne', hm0.ne', hR]; ring

/-- **Conditioned second moment of goal asymptotic expansion** (Lemma 9):
$\mathbb{E}_\alpha[G^2] = \frac{\Delta m^2}{\sigma^4}
\left(1 + \frac{\sigma^4}{m^2} - \frac{\sigma^6}{m^4} + O(m^{-6})\right)$. -/
theorem condExpAbove_goal_sq_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) :
    let σ := √(1 + ε ^ 2)
    (fun m : ℝ ↦ condExpAbove (fun ω ↦ G ω ^ 2) M P m -
      (normalMillsFactor σ (P.real {ω | m ≤ M ω}) m * m ^ 2 / σ ^ 4) *
        (1 + σ ^ 4 / m ^ 2 - σ ^ 6 / m ^ 4))
      =O[atTop] (fun m : ℝ ↦
        (normalMillsFactor σ (P.real {ω | m ≤ M ω}) m * m ^ 2 / σ ^ 4) * (1 / m ^ 6)) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  refine ((one_sub_normalMillsFactor_mul_asymptotic hσ hM_law).trans
    (isBigO_one_div_pow_four_of_pos_mills hσ (by positivity : 0 < 1 / σ ^ 4) hM_law)).congr' ?_
    (.of_forall fun m ↦ by ring)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
  have hR : ProbabilityTheory.millsRatio (m / σ) ≠ 0 := (millsRatio_pos (m / σ)).ne'
  rw [(condMoments_unit_gaussian hε hIndep hG hξ hM m).2.2.2.1,
    normalMillsFactor_eq_div_millsRatio hσ hM_law rfl hm0.ne']; dsimp only [σ]
  field_simp [hσ.ne', hm0.ne', hR]; ring

/-- **Conditioned proxy variance asymptotic expansion** (Lemma 10):
$\mathrm{Var}_\alpha(M) = \frac{\sigma^4}{m^2} + O(m^{-4})$. -/
theorem condVarAbove_sum_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (fun m : ℝ ↦ condVarAbove M M P m - σ ^ 4 / m ^ 2)
      =O[atTop] (fun m : ℝ ↦ 1 / m ^ 4) := by
  refine IsBigO.of_bound (2616 * σ ^ 6) ?_
  filter_upwards [eventually_ge_atTop σ] with m hm
  have hm0 : 0 < m := hσ.trans_le hm
  set x : ℝ := m / σ
  have hx1 : 1 ≤ x := (one_le_div hσ).mpr hm
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  set u : ℝ := x * ProbabilityTheory.millsRatio x
  set u₀ : ℝ := 1 - 1 / x ^ 2 + 3 / x ^ 4
  have hu_ge : (1 : ℝ) / 2 ≤ u := one_half_le_mul_millsRatio hx1
  have hu_pos : 0 < u := by linarith
  have hru : |u - u₀| ≤ 105 / x ^ 6 := abs_mul_millsRatio_sub_le hx1
  have hu₀_bounds : 0 ≤ u₀ ∧ u₀ ≤ 4 := by
    have h1 : 1 / x ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hx1) (sq_nonneg x)
    have h2 : 1 / x ^ 4 ≤ 1 / x ^ 2 := div_le_div_of_nonneg_left zero_le_one
      (sq_pos_of_pos hx0) (pow_le_pow_right₀ hx1 (by norm_num))
    dsimp only [u₀]; rw [show 3 / x ^ 4 = 3 * (1 / x ^ 4) by ring]
    constructor <;> linarith [show 0 ≤ 1 / x ^ 4 by positivity]
  have hsum_abs : |u + u₀| ≤ 5 := by
    rw [abs_of_pos (by linarith)]; linarith [mul_millsRatio_lt_one x, hu₀_bounds.2]
  have hfac_abs : |1 - 1 / x ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;>
      linarith [show 0 ≤ 1 / x ^ 2 by positivity, div_le_one_of_le₀ (one_le_pow₀ hx1) (sq_nonneg x)]
  have hpoly : x ^ 2 * (u₀ - 1) + u₀ ^ 2 * (1 - 1 / x ^ 2) =
      9 * (1 / x ^ 4) - 13 * (1 / x ^ 6) + 15 * (1 / x ^ 8) - 9 * (1 / x ^ 10) := by
    dsimp only [u₀]; field_simp [hx0.ne']; ring
  have hpoly_abs : |x ^ 2 * (u₀ - 1) + u₀ ^ 2 * (1 - 1 / x ^ 2)| ≤ 24 * (1 / x ^ 4) := by
    have hpow : ∀ k : ℕ, 4 ≤ k → 0 ≤ 1 / x ^ k ∧ 1 / x ^ k ≤ 1 / x ^ 4 := fun k hk ↦ ⟨by positivity,
      div_le_div_of_nonneg_left zero_le_one (pow_pos hx0 4) (pow_le_pow_right₀ hx1 hk)⟩
    rw [hpoly, abs_le]; constructor <;>
      linarith [show 0 ≤ 1 / x ^ 4 by positivity, hpow 6 (by norm_num),
        hpow 8 (by norm_num), hpow 10 (by norm_num)]
  have hcoeff_abs : |x ^ 2 + (u + u₀) * (1 - 1 / x ^ 2)| ≤ 6 * x ^ 2 := by
    have h1 : |(u + u₀) * (1 - 1 / x ^ 2)| ≤ 5 := by
      rw [abs_mul]; nlinarith [abs_nonneg (u + u₀), abs_nonneg (1 - 1 / x ^ 2)]
    exact (abs_add_le _ _).trans
      (by rw [abs_of_pos (sq_pos_of_pos hx0)]; linarith [one_le_pow₀ hx1 (n := 2)])
  have hnum_abs : |x ^ 2 * (u - 1) + u ^ 2 * (1 - 1 / x ^ 2)| ≤ 654 / x ^ 4 := by
    rw [show x ^ 2 * (u - 1) + u ^ 2 * (1 - 1 / x ^ 2) =
      (x ^ 2 * (u₀ - 1) + u₀ ^ 2 * (1 - 1 / x ^ 2)) +
        (x ^ 2 + (u + u₀) * (1 - 1 / x ^ 2)) * (u - u₀) by ring,
      show (654 : ℝ) / x ^ 4 = 24 * (1 / x ^ 4) + 630 * (1 / x ^ 4) by ring]
    have hprod : |(x ^ 2 + (u + u₀) * (1 - 1 / x ^ 2)) * (u - u₀)| ≤ 630 * (1 / x ^ 4) := by
      rw [abs_mul, show 630 * (1 / x ^ 4) = (6 * x ^ 2) * (105 / x ^ 6) by
        field_simp [hx0.ne']; ring]
      exact mul_le_mul hcoeff_abs hru (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add hpoly_abs hprod)
  have hvar_ident : condVarAbove M M P m - σ ^ 4 / m ^ 2 =
      σ ^ 2 * ((x ^ 2 * (u - 1) + u ^ 2 * (1 - 1 / x ^ 2)) / u ^ 2) := by
    rw [condVarAbove_sum_eq hσ hM m]
    have hR : ProbabilityTheory.millsRatio (m / σ) ≠ 0 := (millsRatio_pos (m / σ)).ne'
    dsimp only [u, x]; field_simp [hσ.ne', hm0.ne', hR]; ring
  have hu2_ge : (1 : ℝ) / 4 ≤ u ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, norm_eq_self_of_pos (one_div_pos.mpr (pow_pos hm0 4)),
    hvar_ident, abs_mul, abs_of_pos (sq_pos_of_pos hσ), abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
  calc
    σ ^ 2 * (|x ^ 2 * (u - 1) + u ^ 2 * (1 - 1 / x ^ 2)| / u ^ 2)
      ≤ σ ^ 2 * ((654 / x ^ 4) / (1 / 4)) := by gcongr
    _ = (2616 * σ ^ 6) * (1 / m ^ 4) := by dsimp only [x]; field_simp [hσ.ne', hm0.ne']; ring

private lemma isBigO_of_sub_eq_const_mul_sum_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε c : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {f target : ℝ → ℝ}
    (hf : ∀ m : ℝ, f m - target m =
      c * (condVarAbove M M P m - √(1 + ε ^ 2) ^ 4 / m ^ 2)) :
    (fun m : ℝ ↦ f m - target m) =O[atTop] (fun m : ℝ ↦ 1 / m ^ 4) := by
  have hσ : 0 < √(1 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨√(1 + ε ^ 2) ^ 2, sq_nonneg _⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  exact ((condVarAbove_sum_asymptotic hσ hM_law).const_mul_left c).congr'
    (.of_forall fun m ↦ (hf m).symm) .rfl

/-- **Conditioned variance of goal asymptotic expansion** (Lemma 10):
$\mathrm{Var}_\alpha(G) = \frac{\varepsilon^2}{\sigma^2} + \frac{1}{m^2} + O(m^{-4})$. -/
theorem condVarAbove_goal_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) :
    let σ := √(1 + ε ^ 2)
    (fun m : ℝ ↦ condVarAbove G M P m - (ε ^ 2 / σ ^ 2 + 1 / m ^ 2))
      =O[atTop] (fun m : ℝ ↦ 1 / m ^ 4) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  refine isBigO_of_sub_eq_const_mul_sum_var hε hIndep hG hξ hM (c := 1 / σ ^ 4) fun m ↦ ?_
  rw [(condMoments_unit_gaussian hε hIndep hG hξ hM m).2.2.2.2.2.1]; dsimp only [σ]
  field_simp [hσ.ne']; ring

/-- **Conditioned variance of discrepancy asymptotic expansion** (Lemma 10):
$\mathrm{Var}_\alpha(\xi) = \frac{\varepsilon^2}{\sigma^2} + \frac{\varepsilon^4}{m^2} +
O(m^{-4})$. -/
theorem condVarAbove_noise_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) :
    let σ := √(1 + ε ^ 2)
    (fun m : ℝ ↦ condVarAbove ξ M P m - (ε ^ 2 / σ ^ 2 + ε ^ 4 / m ^ 2))
      =O[atTop] (fun m : ℝ ↦ 1 / m ^ 4) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  refine isBigO_of_sub_eq_const_mul_sum_var hε hIndep hG hξ hM (c := ε ^ 4 / σ ^ 4) fun m ↦ ?_
  rw [(condMoments_unit_gaussian hε hIndep hG hξ hM m).2.2.2.2.2.2.1]; dsimp only [σ]
  field_simp [hσ.ne']; ring

/-- **Conditioned covariance of goal and discrepancy asymptotic expansion** (Lemma 10):
$\mathrm{Cov}_\alpha(G, \xi) = -\frac{\varepsilon^2}{\sigma^2} + \frac{\varepsilon^2}{m^2} +
O(m^{-4})$. -/
theorem condCovAbove_goal_noise_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) :
    let σ := √(1 + ε ^ 2)
    (fun m : ℝ ↦ condCovAbove G ξ M P m - (-ε ^ 2 / σ ^ 2 + ε ^ 2 / m ^ 2))
      =O[atTop] (fun m : ℝ ↦ 1 / m ^ 4) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  refine isBigO_of_sub_eq_const_mul_sum_var hε hIndep hG hξ hM (c := ε ^ 2 / σ ^ 4) fun m ↦ ?_
  rw [(condMoments_unit_gaussian hε hIndep hG hξ hM m).2.2.2.2.2.2.2.1]; dsimp only [σ]
  field_simp [hσ.ne']; ring

/-- **Conditioned covariance of goal and proxy measure asymptotic expansion** (Lemma 10):
$\mathrm{Cov}_\alpha(G, M) = \frac{\sigma^2}{m^2} + O(m^{-4})$. -/
theorem condCovAbove_goal_measure_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) :
    let σ := √(1 + ε ^ 2)
    (fun m : ℝ ↦ condCovAbove G M M P m - σ ^ 2 / m ^ 2)
      =O[atTop] (fun m : ℝ ↦ 1 / m ^ 4) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  refine isBigO_of_sub_eq_const_mul_sum_var hε hIndep hG hξ hM (c := 1 / σ ^ 2) fun m ↦ ?_
  rw [(condMoments_unit_gaussian hε hIndep hG hξ hM m).2.2.2.2.2.2.2.2]; dsimp only [σ]
  field_simp [hσ.ne']

/-- **Exact conditioned Pearson correlation in the normal model**: for $G \sim \mathcal{N}(0, 1)$
independent of $\xi \sim \mathcal{N}(0, \varepsilon^2)$ ($\varepsilon > 0$), $M = G + \xi$, and
$\sigma = \sqrt{1 + \varepsilon^2}$, for every $m \in \mathbb{R}$,
$\rho_\alpha = \frac{1}{\sqrt{1 + \varepsilon^2 \sigma^2 / \mathrm{Var}_\alpha(M)}}$. -/
theorem condCorrAbove_normal_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) (m : ℝ) :
    let σ := √(1 + ε ^ 2)
    condCorrAbove G M P m = 1 / √(1 + ε ^ 2 * σ ^ 2 / condVarAbove M M P m) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  have hVM : 0 < condVarAbove M M P m := condVarAbove_sum_pos hσ hM_law m
  have hmoms := condMoments_unit_gaussian hε hIndep hG hξ hM m
  rw [condCorrAbove_eq, hmoms.2.2.2.2.2.2.2.2, hmoms.2.2.2.2.2.1]; dsimp only [σ]
  have hσ' : 0 < √(1 + ε ^ 2) := hσ
  have hden_pos : 0 < √(1 + ε ^ 2 * √(1 + ε ^ 2) ^ 2 / condVarAbove M M P m) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [show (1 / √(1 + ε ^ 2) ^ 4) * condVarAbove M M P m + ε ^ 2 / √(1 + ε ^ 2) ^ 2 =
      (1 / √(1 + ε ^ 2) ^ 2) ^ 2 * condVarAbove M M P m *
        (1 + ε ^ 2 * √(1 + ε ^ 2) ^ 2 / condVarAbove M M P m) by
      field_simp [hσ'.ne', hVM.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    mul_right_comm _ (√(condVarAbove M M P m)), mul_assoc _ (√(condVarAbove M M P m)),
    Real.mul_self_sqrt hVM.le]
  field_simp [hσ'.ne', hVM.ne', hden_pos.ne']

/-- **Strict positivity of conditioned correlation for all thresholds**: in the normal model
$G \sim \mathcal{N}(0, 1)$, $\xi \sim \mathcal{N}(0, \varepsilon^2)$ independent, $M = G + \xi$,
the top-quantile correlation $\rho_\alpha = \mathrm{Corr}_\alpha(G, M)$ is strictly positive for
every threshold $m \in \mathbb{R}$. -/
theorem condCorrAbove_normal_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) (m : ℝ) :
    0 < condCorrAbove G M P m := by
  have hσ : 0 < √(1 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hVM : 0 < condVarAbove M M P m := condVarAbove_sum_pos hσ
    (by rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ) m
  rw [condCorrAbove_normal_eq hε hIndep hG hξ hM m]; positivity

/-- **Threshold-scaled correlation limit** (Lemma 10): as $m \to +\infty$,
$m \, \mathrm{Corr}_\alpha(G, M) \to \sigma / \varepsilon$. -/
theorem tendsto_mul_condCorrAbove_normal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) :
    let σ := √(1 + ε ^ 2)
    Tendsto (fun m : ℝ ↦ m * condCorrAbove G M P m) atTop (𝓝 (σ / ε)) := by
  intro σ
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  have hvar_lim : Tendsto (fun m : ℝ ↦ m ^ 2 * condVarAbove M M P m) atTop (𝓝 (σ ^ 4)) := by
    have hdiff : Tendsto (fun m : ℝ ↦ m ^ 2 * condVarAbove M M P m - σ ^ 4) atTop (𝓝 0) := by
      have ho : (fun m : ℝ ↦ m ^ 2 * (condVarAbove M M P m - σ ^ 4 / m ^ 2))
          =O[atTop] (fun m : ℝ ↦ 1 / m ^ 2) := by
        refine ((condVarAbove_sum_asymptotic hσ hM_law).mul
          (isBigO_refl (fun m : ℝ ↦ m ^ 2) atTop)).congr'
          (.of_forall fun m ↦ by dsimp only; ring) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0; field_simp [hm0.ne']
      refine (ho.trans_tendsto (tendsto_const_div_pow_atTop 1 (by norm_num : 1 ≤ 2))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0; field_simp [hm0.ne']
    simpa using (hdiff.add (tendsto_const_nhds (x := σ ^ 4))).congr fun m ↦ by ring
  have hden_lim : Tendsto
      (fun m : ℝ ↦ √(1 / m ^ 2 + ε ^ 2 * σ ^ 2 / (m ^ 2 * condVarAbove M M P m)))
      atTop (𝓝 (ε / σ)) := by
    have hsum := (tendsto_const_div_pow_atTop 1 (by norm_num : 1 ≤ 2)).add
      ((tendsto_const_nhds (x := ε ^ 2 * σ ^ 2)).div hvar_lim (pow_ne_zero 4 hσ.ne'))
    rw [zero_add, show ε ^ 2 * σ ^ 2 / σ ^ 4 = (ε / σ) ^ 2 by field_simp [hσ.ne']] at hsum
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / σ)] using hsum.sqrt
  have hres := (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim (by positivity : ε / σ ≠ 0)
  rw [one_div_div] at hres
  refine hres.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm0
  have hVM : 0 < condVarAbove M M P m := condVarAbove_sum_pos hσ hM_law m
  change 1 / √(1 / m ^ 2 + ε ^ 2 * σ ^ 2 / (m ^ 2 * condVarAbove M M P m)) = _
  rw [condCorrAbove_normal_eq hε hIndep hG hξ hM m, mul_one_div,
    show m / √(1 + ε ^ 2 * √(1 + ε ^ 2) ^ 2 / condVarAbove M M P m) =
      1 / (√(1 + ε ^ 2 * √(1 + ε ^ 2) ^ 2 / condVarAbove M M P m) / m) by
      field_simp [(Real.sqrt_pos.mpr (by positivity :
        0 < 1 + ε ^ 2 * √(1 + ε ^ 2) ^ 2 / condVarAbove M M P m)).ne']]
  congr 1
  rw [div_eq_mul_inv _ m, show m⁻¹ = (√(m ^ 2))⁻¹ by rw [Real.sqrt_sq hm0.le],
    ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  congr 1; dsimp only [σ]; field_simp [hm0.ne', hVM.ne']

end OrthogonalDecomposition

/-! ### 2. Top-Quantile Threshold Asymptotic and Slow Correlation Decay -/

section NormalThresholdAndTheorem

/-- Closed-form top-$\alpha$ quantile threshold
$m_\alpha = \sigma \sqrt{2} \, \mathrm{erf}^{-1}(1 - 2\alpha)$ for $M \sim \mathcal{N}(0, \sigma^2)$
with $\sigma > 0$ and $\alpha \in (0, 1)$. -/
def normalQuantileThreshold (σ α : ℝ) : ℝ :=
  σ * (√2 * Real.erfInv (1 - 2 * α))

/-- Definitional unfolding of `normalQuantileThreshold`. -/
theorem normalQuantileThreshold_def (σ α : ℝ) :
    normalQuantileThreshold σ α = σ * (√2 * Real.erfInv (1 - 2 * α)) := rfl

/-- `normalQuantileThreshold σ α` satisfies `IsTopQuantileThreshold M P α` whenever
$M \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$ and $\alpha \in (0, 1)$. -/
theorem isTopQuantileThreshold_normalQuantileThreshold {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ α : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) (hα : α ∈ Set.Ioo 0 1) :
    IsTopQuantileThreshold M P α (normalQuantileThreshold σ α) := by
  rw [isTopQuantileThreshold_iff, measureReal_topQuantileEvent_gaussianReal hσ hM,
    normalQuantileThreshold_def, mul_div_cancel_left₀ _ hσ.ne',
    gaussianQ_eq_one_sub_cdf, TauCeti.Probability.cdf_gaussianReal_zero_one,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne',
    Real.erf_erfInv ⟨by linarith [hα.2], by linarith [hα.1]⟩]
  ring

/-- Leading asymptotic expression
$\sigma \sqrt{2 \ln(1 / \alpha) - \ln \ln(1 / \alpha^2) - \ln(2\pi)}$ for the top-$\alpha$
normal quantile threshold as $\alpha \to 0^+$. -/
def normalThresholdAsymptotic (σ α : ℝ) : ℝ :=
  σ * √(2 * Real.log (1 / α) - Real.log (Real.log (1 / α ^ 2)) - Real.log (2 * Real.pi))

/-- Definitional unfolding of `normalThresholdAsymptotic`. -/
theorem normalThresholdAsymptotic_def (σ α : ℝ) :
    normalThresholdAsymptotic σ α =
      σ * √(2 * Real.log (1 / α) - Real.log (Real.log (1 / α ^ 2)) - Real.log (2 * Real.pi)) :=
  rfl

/-- Divergence $m_\alpha \to +\infty$ of any top-$\alpha$ threshold family as $\alpha \to 0^+$. -/
theorem tendsto_normal_threshold_atTop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto m (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  filter_upwards [hm, Ioo_mem_nhdsGT (gaussianQ_pos (B / σ))] with α hα hα_lt
  have hq : ProbabilityTheory.gaussianQ (m α / σ) = α := by
    rw [← measureReal_topQuantileEvent_gaussianReal hσ hM (m α)]
    simpa only [topQuantileEvent_def] using hα.measureReal_eq
  exact (div_le_div_iff_of_pos_right hσ).mp
    (strictAnti_gaussianQ.lt_iff_gt.mp (hq.trans_lt hα_lt.2)).le

/-- **Normal top-quantile threshold asymptotic expansion** (Lemma 10):
if $M \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$ and $\mathbb{P}[M \ge m_\alpha] = \alpha$
near $\alpha = 0^+$, then
$m_\alpha - \sigma \sqrt{2 \ln(1/\alpha) - \ln\ln(1/\alpha^2) - \ln(2\pi)} \to 0$ as
$\alpha \to 0^+$. -/
theorem tendsto_normal_threshold_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦ m α - normalThresholdAsymptotic σ α) (𝓝[>] 0) (𝓝 0) := by
  let x : ℝ → ℝ := fun α ↦ m α / σ
  have hx_top : Tendsto x (𝓝[>] 0) atTop :=
    ((tendsto_normal_threshold_atTop hσ hM hm).atTop_mul_const (inv_pos.mpr hσ)).congr
      fun α ↦ (div_eq_mul_inv (m α) σ).symm
  let L : ℝ → ℝ := fun α ↦
    2 * Real.log (1 / α) - Real.log (Real.log (1 / α ^ 2)) - Real.log (2 * Real.pi)
  have hlog_alpha : ∀ᶠ α in 𝓝[>] 0,
      2 * Real.log (1 / α) =
        x α ^ 2 + Real.log (2 * Real.pi) + 2 * Real.log (x α) -
          2 * Real.log (x α * ProbabilityTheory.millsRatio (x α)) := by
    filter_upwards [hm, eventually_mem_nhdsWithin, hx_top.eventually_gt_atTop 1] with α hα hα0 hx1
    have hx0 : 0 < x α := zero_lt_one.trans hx1
    have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hmeas : P.real {ω | m α ≤ M ω} = α := by
      simpa only [topQuantileEvent_def] using hα.measureReal_eq
    have hq : α = (√(2 * Real.pi))⁻¹ * Real.exp (-(x α) ^ 2 / 2) *
        ProbabilityTheory.millsRatio (x α) := by
      calc
        α = P.real {ω | m α ≤ M ω} := hmeas.symm
        _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(x α) ^ 2 / 2) *
              ProbabilityTheory.millsRatio (x α) := by
          rw [measureReal_topQuantileEvent_gaussianReal hσ hM (m α),
            gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
            TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]
          dsimp only [x]; ring
    have h1 : α * √(2 * Real.pi) =
        Real.exp (-(x α) ^ 2 / 2) * ProbabilityTheory.millsRatio (x α) := by
      calc
        α * √(2 * Real.pi)
          = ((√(2 * Real.pi))⁻¹ * Real.exp (-(x α) ^ 2 / 2) *
              ProbabilityTheory.millsRatio (x α)) * √(2 * Real.pi) :=
            congrArg (· * √(2 * Real.pi)) hq
        _ = Real.exp (-(x α) ^ 2 / 2) * ProbabilityTheory.millsRatio (x α) := by
            field_simp [hsqrt.ne']
    have hprod_eq : α * √(2 * Real.pi) * x α =
        Real.exp (-(x α) ^ 2 / 2) * (x α * ProbabilityTheory.millsRatio (x α)) := by
      rw [h1]; ring
    have hlog_eq := congrArg Real.log hprod_eq
    rw [Real.log_mul (mul_pos hα0 hsqrt).ne' hx0.ne', Real.log_mul hα0.ne' hsqrt.ne',
      Real.log_sqrt (by positivity), Real.log_mul (Real.exp_pos _).ne'
        (mul_pos hx0 (millsRatio_pos (x α))).ne', Real.log_exp] at hlog_eq
    rw [one_div, Real.log_inv]; linarith
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y ^ 2) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _; simp [Real.rpow_ofNat]
  have hlogR_div : Tendsto (fun y : ℝ ↦ Real.log (y * ProbabilityTheory.millsRatio y) / y ^ 2)
      atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun y : ℝ ↦ Real.log (y * ProbabilityTheory.millsRatio y))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_mul_millsRatio_atTop
    simpa using hlog1.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hratio_x2 : Tendsto (fun α : ℝ ↦ 2 * Real.log (1 / α) / x α ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun y : ℝ ↦
        1 + Real.log (2 * Real.pi) / y ^ 2 + 2 * (Real.log y / y ^ 2) -
          2 * (Real.log (y * ProbabilityTheory.millsRatio y) / y ^ 2)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).add
        (hlog_div.const_mul 2) |>.sub (hlogR_div.const_mul 2)
    refine (hlim.comp hx_top).congr' ?_
    filter_upwards [hlog_alpha, hx_top.eventually_gt_atTop 1] with α hα hx1
    have hx0 : 0 < x α := zero_lt_one.trans hx1
    dsimp only [Function.comp_apply]; rw [hα]; field_simp [hx0.ne']
  have hdiff_x2 : Tendsto (fun α : ℝ ↦ x α ^ 2 - L α) (𝓝[>] 0) (𝓝 0) := by
    have hlog_ratio : Tendsto (fun α : ℝ ↦ Real.log (2 * Real.log (1 / α) / x α ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_x2
    have hlimR : Tendsto (fun α : ℝ ↦ 2 * Real.log (x α * ProbabilityTheory.millsRatio (x α)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (((Real.continuousAt_log one_ne_zero).tendsto.comp
        tendsto_mul_millsRatio_atTop).comp hx_top).const_mul 2
    have hsum0 : Tendsto (fun α : ℝ ↦
        Real.log (2 * Real.log (1 / α) / x α ^ 2) +
          2 * Real.log (x α * ProbabilityTheory.millsRatio (x α))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog_ratio.add hlimR
    refine hsum0.congr' ?_
    filter_upwards [hlog_alpha, hx_top.eventually_gt_atTop 1,
      hratio_x2.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with α hα hx1 hr_pos
    have hx0 : 0 < x α := zero_lt_one.trans hx1
    have hlog_x2_pos : 0 < 2 * Real.log (1 / α) :=
      (div_pos_iff_of_pos_right (sq_pos_of_pos hx0)).mp (by linarith)
    rw [Real.log_div hlog_x2_pos.ne' (sq_pos_of_pos hx0).ne', Real.log_pow]
    dsimp only [L]; rw [show 1 / α ^ 2 = (1 / α) ^ 2 by ring, Real.log_pow]; push_cast; linarith
  have hL_top : Tendsto L (𝓝[>] 0) atTop :=
    (((tendsto_pow_atTop two_ne_zero).comp hx_top).atTop_add hdiff_x2.neg).congr fun _ ↦ by simp
  have hquot : Tendsto (fun α : ℝ ↦ (x α ^ 2 - L α) / (x α + √(L α))) (𝓝[>] 0) (𝓝 0) :=
    hdiff_x2.div_atTop
      (tendsto_atTop_mono (fun α ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)) hx_top)
  have hmul_quot : Tendsto (fun α : ℝ ↦ σ * ((x α ^ 2 - L α) / (x α + √(L α))))
      (𝓝[>] 0) (𝓝 0) := by simpa using hquot.const_mul σ
  refine hmul_quot.congr' ?_
  filter_upwards [hx_top.eventually_gt_atTop 0, hL_top.eventually_gt_atTop 0] with α hx0 hL0
  have hden_pos : 0 < x α + √(L α) := by positivity
  have hident : x α - √(L α) = (x α ^ 2 - L α) / (x α + √(L α)) := by
    rw [eq_div_iff hden_pos.ne']; nlinarith [Real.sq_sqrt hL0.le]
  have hx_eq : σ * x α = m α := mul_div_cancel₀ (m α) hσ.ne'
  rw [normalThresholdAsymptotic_def, ← hx_eq]
  change σ * ((x α ^ 2 - L α) / (x α + √(L α))) = σ * x α - σ * √(L α)
  rw [← hident]; ring

private lemma tendsto_normal_threshold_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hM : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦ normalThresholdAsymptotic σ α / m α) (𝓝[>] 0) (𝓝 1) := by
  have hm_top := tendsto_normal_threshold_atTop hσ hM hm
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_normal_threshold_sub hσ hM hm).div_atTop hm_top)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0; field_simp [hm0.ne']; ring

/-- **Theorem 2 (`\label{th:normal}`, `results.tex`, lines 36–41) — Slow Correlation Decay under
Normal Goal and Discrepancy**: if $G \sim \mathcal{N}(0, 1)$ and
$\xi \sim \mathcal{N}(0, \varepsilon^2)$ ($\varepsilon > 0$) are independent, $M = G + \xi$, and
$m_\alpha$ is a top-$\alpha$ quantile threshold family for $M$ near $\alpha = 0^+$, then
$\rho_\alpha \cdot \varepsilon \sqrt{2 \ln(1/\alpha) - \ln\ln(1/\alpha^2) - \ln(2\pi)} \to 1$ as
$\alpha \to 0^+$. -/
theorem theorem_normal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦
      condCorrAbove G M P (m α) *
        (ε * √(2 * Real.log (1 / α) - Real.log (Real.log (1 / α ^ 2)) - Real.log (2 * Real.pi))))
      (𝓝[>] 0) (𝓝 1) := by
  let σ : ℝ := √(1 + ε ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  have hm_top := tendsto_normal_threshold_atTop hσ hM_law hm
  have h3 := (((tendsto_mul_condCorrAbove_normal hε hIndep hG hξ hM).comp hm_top).mul
    (tendsto_normal_threshold_div hσ hM_law hm)).const_mul (ε / σ)
  rw [show (ε / σ) * ((σ / ε) * 1) = 1 by field_simp [hε.ne', hσ.ne']] at h3
  refine h3.congr' ?_
  filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0
  dsimp only [Function.comp_apply]
  rw [normalThresholdAsymptotic_def]; field_simp [hε.ne', hσ.ne', hm0.ne']

/-- **Vanishing correlation limit** (Theorem 2, second sentence): under the hypotheses of
`theorem_normal`, $\rho_\alpha \to 0$ as $\alpha \to 0^+$. -/
theorem tendsto_condCorrAbove_normal_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G ξ M : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hIndep : IndepFun G ξ P)
    (hG : HasLaw G (gaussianReal 0 1) P)
    (hξ : HasLaw ξ (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩) P)
    (hM : M = fun ω ↦ G ω + ξ ω) {m : ℝ → ℝ}
    (hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α)) :
    Tendsto (fun α : ℝ ↦ condCorrAbove G M P (m α)) (𝓝[>] 0) (𝓝 0) := by
  let σ : ℝ := √(1 + ε ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hM_law : HasLaw M (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    rw [hM]; exact hasLaw_add_unit_gaussianReal hIndep hG hξ
  have hm_top := tendsto_normal_threshold_atTop hσ hM_law hm
  refine (((tendsto_mul_condCorrAbove_normal hε hIndep hG hξ hM).comp hm_top).div_atTop
    hm_top).congr' ?_
  filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0
  dsimp only [Function.comp_apply]; field_simp [hm0.ne']

/-- **Canonical product-space instantiation of Theorem 2**: on
`canonicalModelMeasure (gaussianReal 0 1) (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩)` with
`canonicalGoal`, `canonicalNoise`, and closed-form Gaussian quantile threshold
`normalQuantileThreshold √(1 + ε ^ 2) α`, the scaled correlation converges to $1$ and the
conditioned correlation converges to $0$ as $\alpha \to 0^+$. -/
theorem theorem_normal_canonical {ε : ℝ} (hε : 0 < ε) :
    let P := canonicalModelMeasure (gaussianReal 0 1) (gaussianReal 0 ⟨ε ^ 2, sq_nonneg ε⟩)
    let M : ℝ × ℝ → ℝ := fun ω ↦ canonicalGoal ω + canonicalNoise ω
    let m : ℝ → ℝ := normalQuantileThreshold √(1 + ε ^ 2)
    Tendsto (fun α : ℝ ↦
      condCorrAbove canonicalGoal M P (m α) *
        (ε * √(2 * Real.log (1 / α) - Real.log (Real.log (1 / α ^ 2)) - Real.log (2 * Real.pi))))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun α : ℝ ↦ condCorrAbove canonicalGoal M P (m α)) (𝓝[>] 0) (𝓝 0) := by
  intro P M m
  have hIndep := indepFun_canonicalGoal_canonicalNoise
    (gaussianReal 0 1) (gaussianReal 0 (nnrealSq ε))
  have hG := hasLaw_canonicalGoal (gaussianReal 0 1) (gaussianReal 0 (nnrealSq ε))
  have hξ := hasLaw_canonicalNoise (gaussianReal 0 1) (gaussianReal 0 (nnrealSq ε))
  have hm : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold M P α (m α) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    exact isTopQuantileThreshold_normalQuantileThreshold
      (Real.sqrt_pos.mpr (by positivity)) (hasLaw_add_unit_gaussianReal hIndep hG hξ) hα
  exact ⟨theorem_normal hε hIndep hG hξ rfl hm,
    tendsto_condCorrAbove_normal_zero hε hIndep hG hξ rfl hm⟩

/-- **Errata witness for Lemma 8** (`\label{lemma:alpha_normal}`, `appendix.tex` line 255):
when $\sigma \ne 1$ (e.g. $\sigma = 2$), replacing $3\sigma^4 / m^4$ by $3\sigma^2 / m^4$ leaves
an error of order $m^{-4}$ rather than $O(m^{-6})$. -/
theorem not_lemma_alpha_normal_typo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : Ω → ℝ}
    (hM : HasLaw M (gaussianReal 0 ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩) P) :
    ¬ ((fun m : ℝ ↦ P.real {ω | m ≤ M ω} -
        (2 * Real.exp (-m ^ 2 / (2 * 2 ^ 2)) / (m * √(2 * Real.pi))) *
          (1 - 2 ^ 2 / m ^ 2 + 3 * 2 ^ 2 / m ^ 4))
        =O[atTop] (fun m : ℝ ↦ (1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * 2 ^ 2)))) := by
  intro htypo
  have hsim : (fun m : ℝ ↦
      (2 * Real.exp (-m ^ 2 / (2 * 2 ^ 2)) / (m * √(2 * Real.pi))) *
        ((3 * 2 ^ 4 - 3 * 2 ^ 2) / m ^ 4))
      =O[atTop] (fun m : ℝ ↦ (1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * 2 ^ 2))) :=
    (htypo.sub (measureReal_topQuantileEvent_gaussianReal_asymptotic (by norm_num : (0 : ℝ) < 2)
      hM)).congr' (.of_forall fun m ↦ by dsimp only; ring) .rfl
  obtain ⟨C, hC⟩ := hsim.bound
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hev : ∀ᶠ m : ℝ in atTop, (72 / √(2 * Real.pi)) * m ^ 2 ≤ C := by
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with m hm hm0
    have hexp : 0 < Real.exp (-m ^ 2 / (2 * 2 ^ 2)) := Real.exp_pos _
    rw [norm_eq_self_of_pos (by positivity : 0 < (2 * Real.exp (-m ^ 2 / (2 * 2 ^ 2)) /
        (m * √(2 * Real.pi))) * ((3 * 2 ^ 4 - 3 * 2 ^ 2) / m ^ 4)),
      norm_eq_self_of_pos (mul_pos (one_div_pos.mpr (pow_pos hm0 7)) hexp)] at hm
    have hmul := mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ m ^ 7 / Real.exp (-m ^ 2 / (2 * 2 ^ 2)))
    rw [show ((2 * Real.exp (-m ^ 2 / (2 * 2 ^ 2)) / (m * √(2 * Real.pi))) *
        ((3 * 2 ^ 4 - 3 * 2 ^ 2) / m ^ 4)) * (m ^ 7 / Real.exp (-m ^ 2 / (2 * 2 ^ 2))) =
        (72 / √(2 * Real.pi)) * m ^ 2 by field_simp [hm0.ne', hsqrt.ne', hexp.ne']; ring,
      show (C * ((1 / m ^ 7) * Real.exp (-m ^ 2 / (2 * 2 ^ 2)))) *
        (m ^ 7 / Real.exp (-m ^ 2 / (2 * 2 ^ 2))) = C by field_simp [hm0.ne', hexp.ne']] at hmul
    exact hmul
  obtain ⟨m, hm1, hm2⟩ := (hev.and (((tendsto_pow_atTop two_ne_zero).const_mul_atTop
    (by positivity : 0 < 72 / √(2 * Real.pi))).eventually (eventually_gt_atTop C))).exists
  linarith

end NormalThresholdAndTheorem

end Papers.arxiv_2410_09638
