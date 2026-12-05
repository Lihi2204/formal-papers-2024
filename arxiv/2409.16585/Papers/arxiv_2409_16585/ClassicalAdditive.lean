module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Statistics.Nonparametric.LocalPolynomial
public import Papers.arxiv_2409_16585.BumpAndHypotheses

import PaperLib.Statistics.HighDimensional.MetricFano
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Classical Additive Regression: LPE Bounds, Zero-Noise Lower Bounds, and `L^2` Minimax Risk

Local polynomial estimation bias and variance bounds (`lem:tsybakov:result`), uniform zero-noise
minimax lower bounds for both `L^2` and `L^\infty`, and full minimax risk bounds for the classical
additive Gaussian regression model `\widetilde{Y}_i = f(i / n) + w_i` with `w_i ~ N(0, σ_n^2)`
over the bounded `β`-Hölder class `Σ_h(β, L)` (`0 < h < 1`) in `L^2` (`\widetilde{R}_2`,
`L178–183`). The companion `L^\infty` theorem (`\widetilde{R}_\infty`, `L184–193`) is formalized in
`Papers.arxiv_2409_16585.ClassicalAdditiveLInfty` reusing the public noise-coordinate, KL, and
`σ = 0` lower-bound APIs exported here.

## Main declarations

* Additive LPE (`lem:tsybakov:result`): `additiveLpeEstimator`, `additiveLpeEstimator_def`,
  `additiveLpeEstimator_apply`, `measurable_additiveLpeEstimator`, `integral_additiveLpeEstimator`,
  `variance_additiveLpeEstimator`, `additiveLpe_bias_sq_le`, `additiveLpe_variance_le`,
  `additiveLpe_bias_var_bounds`.
* Reusable additive Gaussian noise & KL API: `gridPoint_eq_lpeGridPoint`,
  `additiveSampleMeasure_eq_abs`, `additiveMinimaxRiskL2_eq_abs`, `additiveMinimaxRiskLInf_eq_abs`,
  `additiveNoiseCoord`, `additiveNoiseCoord_def`, `additiveNoiseCoord_apply`,
  `hasLaw_additiveCoord`, `hasLaw_additiveNoiseCoord`, `iIndepFun_additiveNoiseCoord`,
  `hasSubgaussianMGF_additiveNoiseCoord`, `integral_abs_additiveNoiseCoord_le`,
  `klDiv_additiveSampleMeasure`.
* Zero-noise lower bounds: `additiveMinimaxRiskL2_ge_rpow_neg_two_mul`,
  `additiveMinimaxRiskLInf_ge_rpow_neg`.
* Classical additive `L^2` minimax risk (`R̃_2`): `additiveMinimaxRiskL2_uniform_bounds`,
  `additiveMinimaxRiskL2_bounds`, `additiveMinimaxRiskL2_isTheta`.
* Non-vacuity witness: `additiveMinimaxRiskL2_nonvacuity_witness`.

## Source correspondence & errata

`\label{lem:tsybakov:result}` (`L1728–1736`) and the `L^2` part of
`\label{mimimax error for the classical additive noise model}` (`L178–183`, `L1605–1790`), plus
the `n ^ (-β)` small-noise `L^\infty` lower bound (`L1796–1811`), of `arXiv:2409.16585`
(`ex_article_ReviewPhase2.tex`).
Errata repaired (see `Counterexamples.lean`): (1) `h_low < 1` is required on `Σ_h(β, L)`; (2) the
rate in `\label{eq:addtive:minimax:2}` (`L190`) is `n ^ (-β)` rather than `n ^ (-2β)`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2409_16585

/-! ### 1. Additive Gaussian Noise and Local Polynomial Estimator (`lem:tsybakov:result`) -/
section AdditiveLpe

/-- Equispaced rectangular local polynomial estimator `localPolynomialEstimator k n h` applied to
observations `y : Fin n → ℝ` at `x : ℝ`. -/
def additiveLpeEstimator (k n : ℕ) (h : ℝ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  localPolynomialEstimator k n h y x

/-- Definitional unfolding of `additiveLpeEstimator`. -/
theorem additiveLpeEstimator_def (k n : ℕ) (h : ℝ) :
    additiveLpeEstimator k n h = localPolynomialEstimator k n h := rfl

/-- Pointwise evaluation of `additiveLpeEstimator`. -/
@[simp, grind =]
theorem additiveLpeEstimator_apply (k n : ℕ) (h : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    additiveLpeEstimator k n h y x = localPolynomialEstimator k n h y x := rfl

/-- Joint Borel measurability of `(y, x) ↦ additiveLpeEstimator k n h y x`. -/
theorem measurable_additiveLpeEstimator (k n : ℕ) (h : ℝ) :
    Measurable (Function.uncurry (additiveLpeEstimator k n h)) :=
  measurable_localPolynomialEstimator k n h

/-- Coincidence between `Model.gridPoint` and `LocalPolynomial.lpeGridPoint`. -/
theorem gridPoint_eq_lpeGridPoint (n : ℕ) (i : Fin n) :
    gridPoint n i = lpeGridPoint n i := by
  rw [gridPoint_apply, lpeGridPoint_apply]

/-- Sign invariance of `additiveSampleMeasure` in `σ` (`(-σ)^2 = σ^2`). -/
theorem additiveSampleMeasure_eq_abs (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    additiveSampleMeasure n σ f = additiveSampleMeasure n |σ| f := by
  rw [additiveSampleMeasure_def, additiveSampleMeasure_def]
  simp only [sq_abs]

/-- Sign invariance of `additiveMinimaxRiskL2` in `σ`. -/
theorem additiveMinimaxRiskL2_eq_abs (n : ℕ) (σ h_low β L : ℝ) :
    additiveMinimaxRiskL2 n σ h_low β L = additiveMinimaxRiskL2 n |σ| h_low β L := by
  rw [additiveMinimaxRiskL2_def, additiveMinimaxRiskL2_def]
  refine iInf_congr fun νHat ↦ iInf_congr fun _ ↦ iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
  rw [additiveSampleMeasure_eq_abs]

/-- Sign invariance of `additiveMinimaxRiskLInf` in `σ`. -/
theorem additiveMinimaxRiskLInf_eq_abs (n : ℕ) (σ h_low β L : ℝ) :
    additiveMinimaxRiskLInf n σ h_low β L = additiveMinimaxRiskLInf n |σ| h_low β L := by
  rw [additiveMinimaxRiskLInf_def, additiveMinimaxRiskLInf_def]
  refine iInf_congr fun νHat ↦ iInf_congr fun _ ↦ iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
  rw [additiveSampleMeasure_eq_abs]

/-- Centered additive Gaussian noise coordinate `w_i(y) = y_i - f(gridPoint n i)`. -/
def additiveNoiseCoord (n : ℕ) (f : ℝ → ℝ) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  y i - f (gridPoint n i)

/-- Definitional unfolding of `additiveNoiseCoord`. -/
theorem additiveNoiseCoord_def (n : ℕ) (f : ℝ → ℝ) (i : Fin n) :
    additiveNoiseCoord n f i = fun y ↦ y i - f (gridPoint n i) := rfl

/-- Pointwise evaluation of `additiveNoiseCoord`. -/
@[simp, grind =]
theorem additiveNoiseCoord_apply (n : ℕ) (f : ℝ → ℝ) (i : Fin n) (y : Fin n → ℝ) :
    additiveNoiseCoord n f i y = y i - f (gridPoint n i) := rfl

/-- Coordinate law `y ↦ y i` under `additiveSampleMeasure n σ f`. -/
theorem hasLaw_additiveCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    HasLaw (fun y : Fin n → ℝ ↦ y i)
      (gaussianReal (f (gridPoint n i)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (additiveSampleMeasure n σ f) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := by
    rw [additiveSampleMeasure_def]
    exact (measurePreserving_eval
      (fun j : Fin n ↦ gaussianReal (f (gridPoint n j)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      i).map_eq

/-- Centered Gaussian law `N(0, σ^2)` of `additiveNoiseCoord n f i` under
`additiveSampleMeasure n σ f`. -/
theorem hasLaw_additiveNoiseCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    HasLaw (additiveNoiseCoord n f i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (additiveSampleMeasure n σ f) := by
  have hsub := ProbabilityTheory.gaussianReal_sub_const (hasLaw_additiveCoord n σ f i)
    (f (gridPoint n i))
  change HasLaw (fun y : Fin n → ℝ ↦ y i - f (gridPoint n i)) _ _
  simpa only [sub_self] using hsub

/-- Mutual independence of the additive noise coordinates `additiveNoiseCoord n f i` under
`additiveSampleMeasure n σ f`. -/
theorem iIndepFun_additiveNoiseCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    iIndepFun (additiveNoiseCoord n f) (additiveSampleMeasure n σ f) := by
  rw [additiveSampleMeasure_def]
  exact iIndepFun_pi (X := fun i t ↦ t - f (gridPoint n i))
    fun i ↦ (measurable_id.sub_const _).aemeasurable

/-- Sub-Gaussian MGF bound with variance proxy `σ^2` for `additiveNoiseCoord n f i` under
`additiveSampleMeasure n σ f`. -/
theorem hasSubgaussianMGF_additiveNoiseCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    HasSubgaussianMGF (additiveNoiseCoord n f i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
      (additiveSampleMeasure n σ f) := by
  have hlaw := hasLaw_additiveNoiseCoord n σ f i
  refine (HasSubgaussianMGF.id_map_iff hlaw.aemeasurable).mp ?_
  rw [hlaw.map_eq]
  exact ⟨fun t ↦ by simpa using
      (integrable_exp_mul_gaussianReal t :
        Integrable _ (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))),
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

private lemma memLp_additiveNoiseCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    MemLp (additiveNoiseCoord n f i) 2 (additiveSampleMeasure n σ f) :=
  (hasSubgaussianMGF_additiveNoiseCoord n σ f i).memLp 2

private lemma integral_additiveNoiseCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    ∫ y, additiveNoiseCoord n f i y ∂(additiveSampleMeasure n σ f) = 0 := by
  have hlaw := hasLaw_additiveNoiseCoord n σ f i
  change ∫ y, id (additiveNoiseCoord n f i y) ∂(additiveSampleMeasure n σ f) = 0
  rw [← integral_map hlaw.aemeasurable aestronglyMeasurable_id, hlaw.map_eq]
  exact integral_id_gaussianReal

private lemma integral_sq_additiveNoiseCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    ∫ y, additiveNoiseCoord n f i y ^ 2 ∂(additiveSampleMeasure n σ f) = σ ^ 2 := by
  have hlaw := hasLaw_additiveNoiseCoord n σ f i
  have hm : Measurable (fun t : ℝ ↦ t ^ 2) := measurable_id.pow_const 2
  rw [← integral_map hlaw.aemeasurable hm.aestronglyMeasurable, hlaw.map_eq,
    TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Absolute first-moment bound `E|w_i| ≤ |σ|` for `additiveNoiseCoord n f i` under
`additiveSampleMeasure n σ f`. -/
theorem integral_abs_additiveNoiseCoord_le (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    ∫ y, |additiveNoiseCoord n f i y| ∂(additiveSampleMeasure n σ f) ≤ |σ| := by
  have hlaw := hasLaw_additiveNoiseCoord n σ f i
  have hm : Measurable (fun t : ℝ ↦ |t|) := continuous_abs.measurable
  rw [← integral_map hlaw.aemeasurable hm.aestronglyMeasurable, hlaw.map_eq,
    TauCeti.Probability.integral_abs_gaussianReal]
  have hcoe : ((NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ≥0) : ℝ) = σ ^ 2 := rfl
  rw [hcoe]
  have hpi : (2 : ℝ) * σ ^ 2 / Real.pi ≤ σ ^ 2 := by
    have h2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have h1 : (2 : ℝ) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr h2
    calc (2 : ℝ) * σ ^ 2 / Real.pi = (2 / Real.pi) * σ ^ 2 := by ring
      _ ≤ 1 * σ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
      _ = σ ^ 2 := one_mul _
  exact (Real.sqrt_le_sqrt hpi).trans_eq (Real.sqrt_sq_eq_abs σ)

private lemma integrable_additiveCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    Integrable (fun y : Fin n → ℝ ↦ y i) (additiveSampleMeasure n σ f) := by
  have hlaw := hasLaw_additiveCoord n σ f i
  have h := (memLp_id_gaussianReal (μ := f (gridPoint n i))
    (v := NNReal.mk (σ ^ 2) (sq_nonneg σ)) 1).integrable le_rfl
  exact (integrable_map_measure aestronglyMeasurable_id hlaw.aemeasurable).mp
    (hlaw.map_eq ▸ h)

private lemma integral_additiveCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    ∫ y : Fin n → ℝ, y i ∂(additiveSampleMeasure n σ f) = f (gridPoint n i) := by
  have hlaw := hasLaw_additiveCoord n σ f i
  change ∫ y : Fin n → ℝ, id (y i) ∂(additiveSampleMeasure n σ f) = f (gridPoint n i)
  rw [← integral_map hlaw.aemeasurable aestronglyMeasurable_id, hlaw.map_eq]
  exact integral_id_gaussianReal

private lemma integral_sq_weighted_additiveNoiseCoord (n : ℕ) (σ : ℝ) (f : ℝ → ℝ)
    (a : Fin n → ℝ) :
    ∫ y, (∑ i : Fin n, a i * additiveNoiseCoord n f i y) ^ 2
        ∂(additiveSampleMeasure n σ f) = σ ^ 2 * ∑ i : Fin n, a i ^ 2 := by
  let P := additiveSampleMeasure n σ f
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let X : Fin n → ℝ → ℝ := fun i t ↦ a i * (t - f (gridPoint n i))
  have hX_mem : ∀ i : Fin n, MemLp (X i) 2 (gaussianReal (f (gridPoint n i)) v) := fun i ↦
    ((memLp_id_gaussianReal 2).sub (memLp_const _)).const_mul _
  have hW_mem : ∀ i : Fin n, MemLp (fun y ↦ a i * additiveNoiseCoord n f i y) 2 P := fun i ↦
    (memLp_additiveNoiseCoord n σ f i).const_mul (a i)
  have hsum_mem : MemLp (∑ i : Fin n, fun y ↦ a i * additiveNoiseCoord n f i y) 2 P :=
    Finset.sum_induction _ (fun g ↦ MemLp g 2 P) (fun _ _ ha hb ↦ ha.add hb)
      MemLp.zero (fun i _ ↦ hW_mem i)
  have hsum_mean : ∫ y, (∑ i : Fin n, a i * additiveNoiseCoord n f i y) ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hW_mem i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_additiveNoiseCoord, mul_zero]
  have hvar_eq : ∫ y, (∑ i : Fin n, a i * additiveNoiseCoord n f i y) ^ 2 ∂P =
      Var[∑ i : Fin n, fun y ↦ a i * additiveNoiseCoord n f i y; P] := by
    rw [variance_eq_integral hsum_mem.aemeasurable]
    simp only [Finset.sum_apply, hsum_mean, sub_zero]
  rw [hvar_eq]
  have hpi := variance_sum_pi (μ := fun i : Fin n ↦ gaussianReal (f (gridPoint n i)) v) hX_mem
  have hvar_i : ∀ i : Fin n, Var[X i; gaussianReal (f (gridPoint n i)) v] = σ ^ 2 * a i ^ 2 :=
    fun i ↦ by
      have hvar_sub : Var[fun t ↦ t - f (gridPoint n i);
          gaussianReal (f (gridPoint n i)) v] = (v : ℝ) := by
        rw [variance_sub_const (X := fun t : ℝ ↦ t) continuous_id.aestronglyMeasurable,
          variance_fun_id_gaussianReal]
      change Var[fun t ↦ a i * (t - f (gridPoint n i)); gaussianReal (f (gridPoint n i)) v] = _
      rw [variance_const_mul, hvar_sub]; dsimp [v]; ring
  calc Var[∑ i : Fin n, fun y ↦ a i * additiveNoiseCoord n f i y; P]
      = ∑ i : Fin n, Var[X i; gaussianReal (f (gridPoint n i)) v] := by
          simpa [P, additiveSampleMeasure_def, X, additiveNoiseCoord] using hpi
    _ = ∑ i : Fin n, σ ^ 2 * a i ^ 2 := Finset.sum_congr rfl fun i _ ↦ hvar_i i
    _ = σ ^ 2 * ∑ i : Fin n, a i ^ 2 := (Finset.mul_sum ..).symm

/-- Exact expectation of `additiveLpeEstimator k n h` under `additiveSampleMeasure n σ f`:
`E_P[LPE y x] = ∑ i, f(gridPoint n i) * equispacedRectWeight k n h x i`. -/
theorem integral_additiveLpeEstimator (k n : ℕ) (σ h x : ℝ) (f : ℝ → ℝ) :
    ∫ y, additiveLpeEstimator k n h y x ∂(additiveSampleMeasure n σ f) =
      ∑ i : Fin n, f (gridPoint n i) * equispacedRectWeight k n h x i := by
  let P := additiveSampleMeasure n σ f
  have hint : ∀ i : Fin n, Integrable (fun y ↦ y i * equispacedRectWeight k n h x i) P :=
    fun i ↦ (integrable_additiveCoord n σ f i).mul_const _
  simp_rw [additiveLpeEstimator_apply, localPolynomialEstimator_apply]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, integral_additiveCoord]

/-- Exact pointwise variance of `additiveLpeEstimator k n h` under `additiveSampleMeasure n σ f`:
`∫ y, (LPE y x - E_P[LPE · x])^2 ∂P = σ^2 * ∑ i, equispacedRectWeight k n h x i ^ 2`. -/
theorem variance_additiveLpeEstimator (k n : ℕ) (σ h x : ℝ) (f : ℝ → ℝ) :
    ∫ y, (additiveLpeEstimator k n h y x -
        ∫ y', additiveLpeEstimator k n h y' x ∂(additiveSampleMeasure n σ f)) ^ 2
        ∂(additiveSampleMeasure n σ f) =
      σ ^ 2 * ∑ i : Fin n, equispacedRectWeight k n h x i ^ 2 := by
  have hsub : ∀ y : Fin n → ℝ, additiveLpeEstimator k n h y x -
      ∫ y', additiveLpeEstimator k n h y' x ∂(additiveSampleMeasure n σ f) =
      ∑ i : Fin n, equispacedRectWeight k n h x i * additiveNoiseCoord n f i y := fun y ↦ by
    rw [integral_additiveLpeEstimator, additiveLpeEstimator_apply, localPolynomialEstimator_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [additiveNoiseCoord]; ring
  simp_rw [hsub]
  exact integral_sq_weighted_additiveNoiseCoord n σ f (fun i ↦ equispacedRectWeight k n h x i)

/-- Squared bias bound for `additiveLpeEstimator`. -/
theorem additiveLpe_bias_sq_le {β L : ℝ} (hβ : 0 < β) {f : ℝ → ℝ} (hf : f ∈ holderClass β L)
    {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h x : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2)
    (hnh : lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1) :
    |∫ y, additiveLpeEstimator (Real.holderOrder β) n h y x ∂(additiveSampleMeasure n σ f) -
        f x| ^ 2 ≤
      (lpeWeightBound (Real.holderOrder β) * L / ((Real.holderOrder β).factorial : ℝ)) ^ 2 *
        h ^ (2 * β) := by
  set k : ℕ := Real.holderOrder β
  have hf' : Real.IsBetaHolderOn β L 0 1 f := mem_holderClass_iff.mp hf
  have hL : 0 ≤ L := hf'.nonneg_const zero_lt_one
  have hbias := abs_localPolynomialEstimator_sub_le_of_isBetaHolderOn hβ hf' hn hh₀ hh₁ hnh hx
  have heq : ∫ y, additiveLpeEstimator k n h y x ∂(additiveSampleMeasure n σ f) =
      localPolynomialEstimator k n h (fun i ↦ f (lpeGridPoint n i)) x := by
    rw [integral_additiveLpeEstimator, localPolynomialEstimator_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [gridPoint_eq_lpeGridPoint]
  rw [heq]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbias 2
  rw [mul_pow, ← Real.rpow_natCast (h ^ β) 2, ← Real.rpow_mul hh₀.le, Nat.cast_ofNat,
    mul_comm β 2] at hsq
  exact hsq

/-- Pointwise variance bound for `additiveLpeEstimator`. -/
theorem additiveLpe_variance_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h x : ℝ} (hh₀ : 0 < h)
    (hh₁ : h ≤ 1 / 2) (hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h) (hx : x ∈ Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) :
    ∫ y, (additiveLpeEstimator k n h y x -
        ∫ y', additiveLpeEstimator k n h y' x ∂(additiveSampleMeasure n σ f)) ^ 2
        ∂(additiveSampleMeasure n σ f) ≤
      lpeWeightBound k ^ 2 * σ ^ 2 / ((n : ℝ) * h) := by
  rw [variance_additiveLpeEstimator]
  have hsum := sum_equispacedRectWeight_sq_le hn hh₀ hh₁ hnh hx
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg σ)).trans_eq (by ring)

/-- **Uniform LPE bias and variance bound**:
for any `β > 0` and `L : ℝ`, there exist positive constants `q₁, q₂ > 0` depending only on
`β, L` such that for all `f ∈ holderClass β L`, `n ≥ 1`, `σ : ℝ`, `0 < h ≤ 1 / 2` with
`lpeMinEffectiveSample (Real.holderOrder β) ≤ n * h`, and `x ∈ [0, 1]`, the squared bias is at
most `q₁ * h ^ (2 * β)` and the pointwise variance is at most `q₂ * σ ^ 2 / (n * h)`. -/
theorem additiveLpe_bias_var_bounds {β L : ℝ} (hβ : 0 < β) :
    ∃ q₁ > 0, ∃ q₂ > 0, ∀ {f : ℝ → ℝ} {n : ℕ} {σ h x : ℝ},
      f ∈ holderClass β L → 1 ≤ n → 0 < h → h ≤ 1 / 2 →
      lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h → x ∈ Icc (0 : ℝ) 1 →
      |∫ y, additiveLpeEstimator (Real.holderOrder β) n h y x ∂(additiveSampleMeasure n σ f) -
          f x| ^ 2 ≤ q₁ * h ^ (2 * β) ∧
      ∫ y, (additiveLpeEstimator (Real.holderOrder β) n h y x -
          ∫ y', additiveLpeEstimator (Real.holderOrder β) n h y' x
            ∂(additiveSampleMeasure n σ f)) ^ 2
          ∂(additiveSampleMeasure n σ f) ≤ q₂ * σ ^ 2 / ((n : ℝ) * h) := by
  set k : ℕ := Real.holderOrder β
  set q₁ : ℝ := (lpeWeightBound k * max L 1 / (k.factorial : ℝ)) ^ 2
  set q₂ : ℝ := lpeWeightBound k ^ 2
  have hwb : 0 < lpeWeightBound k := lpeWeightBound_pos k
  have hq₁ : 0 < q₁ := sq_pos_of_pos (div_pos (mul_pos hwb (lt_of_lt_of_le zero_lt_one
    (le_max_right L 1))) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  have hq₂ : 0 < q₂ := sq_pos_of_pos hwb
  refine ⟨q₁, hq₁, q₂, hq₂, fun {f n σ h x} hf hn hh₀ hh₁ hnh hx ↦ ?_⟩
  have hf' : Real.IsBetaHolderOn β L 0 1 f := mem_holderClass_iff.mp hf
  have hL : 0 ≤ L := hf'.nonneg_const zero_lt_one
  refine ⟨?_, additiveLpe_variance_le k hn σ hh₀ hh₁ hnh hx f⟩
  have hbase : lpeWeightBound k * L / (k.factorial : ℝ) ≤
      lpeWeightBound k * max L 1 / (k.factorial : ℝ) := by
    gcongr; exact le_max_left L 1
  refine (additiveLpe_bias_sq_le hβ hf hn σ hh₀ hh₁ hnh hx).trans ?_
  dsimp only [q₁]
  gcongr

private lemma l2RiskOnUnit_additiveLpeEstimator_le {β L q₁ q₂ : ℝ}
    {f : ℝ → ℝ} {n : ℕ} {σ h : ℝ}
    (hf : f ∈ holderClass β L)
    (hbias : ∀ x ∈ Icc (0 : ℝ) 1,
      |∫ y, additiveLpeEstimator (Real.holderOrder β) n h y x
          ∂(additiveSampleMeasure n σ f) - f x| ^ 2 ≤ q₁ * h ^ (2 * β))
    (hvar : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ y, (additiveLpeEstimator (Real.holderOrder β) n h y x -
          ∫ y', additiveLpeEstimator (Real.holderOrder β) n h y' x
            ∂(additiveSampleMeasure n σ f)) ^ 2
          ∂(additiveSampleMeasure n σ f) ≤ q₂ * σ ^ 2 / ((n : ℝ) * h)) :
    l2RiskOnUnit (additiveSampleMeasure n σ f)
        (additiveLpeEstimator (Real.holderOrder β) n h) f ≤
      ENNReal.ofReal (q₁ * h ^ (2 * β) + q₂ * σ ^ 2 / ((n : ℝ) * h)) := by
  set k : ℕ := Real.holderOrder β
  let P := additiveSampleMeasure n σ f
  let est := additiveLpeEstimator k n h
  let ν₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hf' : Real.IsBetaHolderOn β L 0 1 f := mem_holderClass_iff.mp hf
  have hfa := hf'.contDiffOn.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
  let f' : ℝ → ℝ := hfa.mk f
  have hf'm : Measurable f' := hfa.measurable_mk
  have hf_ae : f =ᵐ[ν₀] f' := hfa.ae_eq_mk
  have hm_est := measurable_additiveLpeEstimator k n h
  have hrew : l2RiskOnUnit P est f =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal ((est y x - f' x) ^ 2) ∂ν₀) ∂P := by
    rw [l2RiskOnUnit_def]
    refine lintegral_congr fun y ↦ lintegral_congr_ae (hf_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  have hm_prod : Measurable (Function.uncurry fun y x ↦ ENNReal.ofReal ((est y x - f' x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hm_est.sub (hf'm.comp measurable_snd)).pow_const 2)
  rw [hrew, lintegral_lintegral_swap hm_prod.aemeasurable]
  have hinner : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal ((est y x - f x) ^ 2) ∂P ≤
        ENNReal.ofReal (q₁ * h ^ (2 * β) + q₂ * σ ^ 2 / ((n : ℝ) * h)) := fun x hx ↦ by
    let m : ℝ := ∫ y, est y x ∂P
    have hest_mem : MemLp (fun y ↦ est y x) 2 P := by
      have hcoord_mem : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ ↦ y i) 2 P := fun i ↦ by
        have hsum : MemLp (fun y : Fin n → ℝ ↦
            additiveNoiseCoord n f i y + f (gridPoint n i)) 2 P :=
          (memLp_additiveNoiseCoord n σ f i).add (memLp_const _)
        exact hsum.ae_eq (ae_of_all _ fun y ↦ by dsimp [additiveNoiseCoord]; ring)
      have hsum_mem : MemLp (∑ i : Fin n, fun y ↦ equispacedRectWeight k n h x i * y i) 2 P :=
        Finset.sum_induction _ (fun g ↦ MemLp g 2 P) (fun _ _ ha hb ↦ ha.add hb)
          MemLp.zero (fun i _ ↦ (hcoord_mem i).const_mul _)
      exact hsum_mem.ae_eq (ae_of_all _ fun y ↦ by
        simp only [Finset.sum_apply, est, additiveLpeEstimator_apply,
          localPolynomialEstimator_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    have hdiff_mem : MemLp (fun y ↦ est y x - f x) 2 P := hest_mem.sub (memLp_const (f x))
    have hctr_mem : MemLp (fun y ↦ est y x - m) 2 P := hest_mem.sub (memLp_const m)
    have hctr_int : Integrable (fun y ↦ est y x - m) P := hctr_mem.integrable one_le_two
    have hest_int : Integrable (fun y ↦ est y x) P := hest_mem.integrable one_le_two
    have hctr_mean : ∫ y, (est y x - m) ∂P = 0 := by
      rw [integral_sub hest_int (integrable_const m), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self]
    have hexpand : (fun y ↦ (est y x - f x) ^ 2) =
        fun y ↦ ((est y x - m) ^ 2 + 2 * (m - f x) * (est y x - m)) + (m - f x) ^ 2 := by
      ext y; ring
    have hint_sq : Integrable (fun y ↦ (est y x - f x) ^ 2) P := hdiff_mem.integrable_sq
    have hsplit : ∫ y, (est y x - f x) ^ 2 ∂P =
        (∫ y, (est y x - m) ^ 2 ∂P) + (m - f x) ^ 2 := by
      rw [hexpand,
        integral_add (f := fun y ↦ (est y x - m) ^ 2 + 2 * (m - f x) * (est y x - m))
          (g := fun _ ↦ (m - f x) ^ 2) ((hctr_mem.integrable_sq).add (hctr_int.const_mul _))
          (integrable_const _),
        integral_add (f := fun y ↦ (est y x - m) ^ 2) (g := fun y ↦ 2 * (m - f x) * (est y x - m))
          hctr_mem.integrable_sq (hctr_int.const_mul _),
        integral_const_mul, hctr_mean, mul_zero, add_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _), hsplit]
    have hbv : (∫ y, (est y x - m) ^ 2 ∂P) + (m - f x) ^ 2 ≤
        q₁ * h ^ (2 * β) + q₂ * σ ^ 2 / ((n : ℝ) * h) := by
      have hm_sq : (m - f x) ^ 2 = |m - f x| ^ 2 := (sq_abs _).symm
      rw [hm_sq]
      linarith [hbias x hx, hvar x hx]
    exact ENNReal.ofReal_le_ofReal hbv
  have hpt_ae : ∀ᵐ x ∂ν₀, ∫⁻ y, ENNReal.ofReal ((est y x - f' x) ^ 2) ∂P ≤
      ENNReal.ofReal (q₁ * h ^ (2 * β) + q₂ * σ ^ 2 / ((n : ℝ) * h)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae] with x hx hfx
    simpa only [← hfx] using hinner x hx
  calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal ((est y x - f' x) ^ 2) ∂P) ∂ν₀
      ≤ ∫⁻ _, ENNReal.ofReal (q₁ * h ^ (2 * β) + q₂ * σ ^ 2 / ((n : ℝ) * h)) ∂ν₀ :=
        lintegral_mono_ae hpt_ae
    _ = ENNReal.ofReal (q₁ * h ^ (2 * β) + q₂ * σ ^ 2 / ((n : ℝ) * h)) := by
        simp [ν₀, Measure.restrict_apply, Real.volume_Icc]

end AdditiveLpe

/-! ### 2. Uniform `σ = 0` Two-Point Lower Bounds (`L^2` and `L^\infty`) -/
section ZeroNoiseLower

private lemma exists_small_scaledBasicBump {h_low β L : ℝ} (hh₁ : h_low < 1) (hL : 0 < L) :
    ∃ φ : ℝ → ℝ, IsBasicFunction β (L / 2) φ ∧ bumpSup φ ≤ 1 - h_low := by
  let φ₁ : ℝ → ℝ := basicBump β L
  have hφ₁ : IsBasicFunction β (L / 2) φ₁ := isBasicFunction_basicBump hL
  have hsup₁ : 0 < bumpSup φ₁ := bumpSup_pos hφ₁
  set c : ℝ := min 1 ((1 - h_low) / (2 * bumpSup φ₁))
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos (sub_pos.mpr hh₁) (mul_pos zero_lt_two hsup₁))
  have hc_mem : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨hc_pos, min_le_left _ _⟩
  let φ : ℝ → ℝ := scaledBasicBump β L c
  have hφ : IsBasicFunction β (L / 2) φ := isBasicFunction_scaledBasicBump hL hc_mem
  have hφ_eq : ∀ x : ℝ, φ x = c * φ₁ x := fun x ↦ by
    simp only [φ, φ₁, scaledBasicBump_apply, basicBump_apply, Real.normalizedSmoothBump_apply]
    ring
  have hsup_le : bumpSup φ ≤ 1 - h_low := by
    rw [bumpSup_def]
    refine csSup_le (Set.Nonempty.image φ ⟨0, by norm_num, by norm_num⟩) ?_
    rintro _ ⟨x, _, rfl⟩
    rw [hφ_eq x]
    have hx₁ : φ₁ x ≤ bumpSup φ₁ := (le_abs_self _).trans (abs_le_bumpSup hφ₁ x)
    have hc_le : c ≤ (1 - h_low) / (2 * bumpSup φ₁) := min_le_right _ _
    calc c * φ₁ x ≤ c * bumpSup φ₁ := mul_le_mul_of_nonneg_left hx₁ hc_pos.le
      _ ≤ ((1 - h_low) / (2 * bumpSup φ₁)) * bumpSup φ₁ :=
          mul_le_mul_of_nonneg_right hc_le hsup₁.le
      _ = (1 - h_low) / 2 := by field_simp [hsup₁.ne']
      _ ≤ 1 - h_low := by linarith [sub_pos.mpr hh₁]
  exact ⟨φ, hφ, hsup_le⟩

private lemma additiveSampleMeasure_zero_hypercube_allOnes {n : ℕ} (hn : 1 ≤ n)
    {β L' : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ) :
    additiveSampleMeasure n 0
        (hypercubePerturbedFn n β ((n : ℝ)⁻¹) φ (fun _ ↦ 1)) =
      additiveSampleMeasure n 0 (fun _ ↦ 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  rw [additiveSampleMeasure_def, additiveSampleMeasure_def]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  have hval : hypercubePerturbedFn n β ((n : ℝ)⁻¹) φ (fun _ ↦ 1) (gridPoint n i) = 1 := by
    rw [hypercubePerturbedFn_apply, sub_eq_self]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : (gridPoint n i - bumpCenter ((n : ℝ)⁻¹) j) / (n : ℝ)⁻¹ ∉
        Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun hmem ↦ by
      have harg : (gridPoint n i - bumpCenter ((n : ℝ)⁻¹) j) / (n : ℝ)⁻¹ =
          (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℝ) + 1 / 2 := by
        rw [gridPoint_apply, bumpCenter_apply]
        push_cast; field_simp [hn_pos.ne']; ring
      rw [harg, Set.mem_Ioo] at hmem
      have hd_lt : (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℝ) < 0 := by linarith [hmem.2]
      have hd_gt : (-1 : ℝ) < (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℝ) := by linarith [hmem.1]
      have hd_lt' : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) < 0 := by exact_mod_cast hd_lt
      have hd_gt' : -1 < ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by exact_mod_cast hd_gt
      omega
    rw [rescaledBump_apply, hφ.2.1 _ hnot, mul_zero, mul_zero]
  rw [hval]

/-- Uniform `σ = 0` two-point minimax lower bound `c * n ^ (-2β)` for
`additiveMinimaxRiskL2 n σ h_low β L`, valid for all `n ≥ 1` and all `σ : ℝ`. -/
theorem additiveMinimaxRiskL2_ge_rpow_neg_two_mul {h_low β L : ℝ}
    (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ,
      ENNReal.ofReal (c * (n : ℝ) ^ (-2 * β)) ≤ additiveMinimaxRiskL2 n σ h_low β L := by
  obtain ⟨φ, hφ, hsup_le⟩ := exists_small_scaledBasicBump (β := β) hh₁ hL
  have hL2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  refine ⟨bumpL2NormSq φ / 4, by positivity, fun n hn σ ↦ ?_⟩
  rw [additiveMinimaxRiskL2_eq_abs]
  refine le_trans ?_ (additiveMinimaxRiskL2_mono le_rfl (abs_nonneg σ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hδ_le_one : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hsmall : ((n : ℝ)⁻¹) ^ β * bumpSup φ ≤ 1 - h_low := by
    have hrpow : ((n : ℝ)⁻¹) ^ β ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le_one hβ.le
    calc ((n : ℝ)⁻¹) ^ β * bumpSup φ ≤ 1 * bumpSup φ :=
          mul_le_mul_of_nonneg_right hrpow (bumpSup_pos hφ).le
      _ = bumpSup φ := one_mul _
      _ ≤ 1 - h_low := hsup_le
  let f₀ : ℝ → ℝ := fun _ ↦ 1
  let f₁ : ℝ → ℝ := hypercubePerturbedFn n β ((n : ℝ)⁻¹) φ (fun _ ↦ 1)
  have hf₀_mem : f₀ ∈ boundedHolderClass h_low β L :=
    const_one_mem_boundedHolderClass hh₁.le hL.le
  have hf₁_mem : f₁ ∈ boundedHolderClass h_low β L :=
    hypercubePerturbedFn_mem_boundedHolderClass hφ hβ hδ_pos hsmall _
  have hmeas_eq : additiveSampleMeasure n 0 f₁ = additiveSampleMeasure n 0 f₀ :=
    additiveSampleMeasure_zero_hypercube_allOnes hn hφ
  have hdiff_sq : ∫ x in Icc (0 : ℝ) 1, (f₀ x - f₁ x) ^ 2 =
      bumpL2NormSq φ * (n : ℝ) ^ (-2 * β) := by
    have hpt : ∀ x : ℝ, (f₀ x - f₁ x) ^ 2 =
        ∑ j : Fin n, rescaledBump β ((n : ℝ)⁻¹) φ j x ^ 2 := fun x ↦ by
      have hsub : f₀ x - f₁ x = ∑ j : Fin n, rescaledBump β ((n : ℝ)⁻¹) φ j x := by
        simp [f₀, f₁, hypercubePerturbedFn_apply]
      rw [hsub, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j (fun k _ hkj ↦
        rescaledBump_mul_eq_zero_of_ne hφ hδ_pos (Fin.val_ne_of_ne hkj.symm) x)
        (fun h ↦ absurd (Finset.mem_univ j) h), sq]
    have hint : ∀ j : Fin n, IntegrableOn (fun x ↦ rescaledBump β ((n : ℝ)⁻¹) φ j x ^ 2)
        (Icc (0 : ℝ) 1) := fun j ↦
      ((continuous_const.mul (hφ.1.continuous.comp
        ((continuous_id.sub continuous_const).div_const _))).pow 2).continuousOn.integrableOn_Icc
    rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hpt x,
      integral_finsetSum _ fun j _ ↦ hint j]
    have heach : ∀ j : Fin n,
        ∫ x in Icc (0 : ℝ) 1, rescaledBump β ((n : ℝ)⁻¹) φ j x ^ 2 =
          ((n : ℝ)⁻¹) ^ (2 * β + 1) * bumpL2NormSq φ := fun j ↦ by
      refine integral_sq_rescaledBump_on_unit hφ hδ_pos ?_
      have hj1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      calc (j : ℝ) * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ = ((j : ℝ) + 1) * (n : ℝ)⁻¹ := by ring
        _ ≤ (n : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hj1 hδ_pos.le
        _ = 1 := mul_inv_cancel₀ hn_pos.ne'
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
      show -(2 * β + 1) = (-2 * β) + (-1 : ℝ) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one]
    calc (n : ℝ) * (((n : ℝ) ^ (-2 * β) * (n : ℝ)⁻¹) * bumpL2NormSq φ) =
          ((n : ℝ) * (n : ℝ)⁻¹) * (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β)) := by ring
      _ = bumpL2NormSq φ * (n : ℝ) ^ (-2 * β) := by rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hdiff_int : IntegrableOn (fun x ↦ (f₀ x - f₁ x) ^ 2) (Icc (0 : ℝ) 1) := by
    have hf₁_cont : Continuous f₁ :=
      continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_const.mul (hφ.1.continuous.comp
          ((continuous_id.sub continuous_const).div_const _))))
    exact ((continuous_const.sub hf₁_cont).pow 2).continuousOn.integrableOn_Icc
  have hlint_diff : ENNReal.ofReal (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β)) =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((f₀ x - f₁ x) ^ 2) := by
    rw [← hdiff_sq, ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  rw [additiveMinimaxRiskL2_def]
  refine le_iInf₂ fun νHat hν ↦ ?_
  let P := additiveSampleMeasure n 0 f₀
  let S := ⨆ g ∈ boundedHolderClass h_low β L, l2RiskOnUnit (additiveSampleMeasure n 0 g) νHat g
  have h0 : l2RiskOnUnit P νHat f₀ ≤ S :=
    le_iSup₂ (f := fun g (_ : g ∈ boundedHolderClass h_low β L) ↦
      l2RiskOnUnit (additiveSampleMeasure n 0 g) νHat g) f₀ hf₀_mem
  have h1 : l2RiskOnUnit P νHat f₁ ≤ S := by
    dsimp only [P]; rw [← hmeas_eq]
    exact le_iSup₂ (f := fun g (_ : g ∈ boundedHolderClass h_low β L) ↦
      l2RiskOnUnit (additiveSampleMeasure n 0 g) νHat g) f₁ hf₁_mem
  have hm_f₀ : Measurable fun y ↦
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f₀ x) ^ 2) :=
    (ENNReal.measurable_ofReal.comp ((hν.sub measurable_const).pow_const 2)).lintegral_prod_right'
  have htri_y : ∀ y : Fin n → ℝ,
      ENNReal.ofReal (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β)) ≤
        2 * (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f₀ x) ^ 2)) +
        2 * (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f₁ x) ^ 2)) := fun y ↦ by
    have hm0s : Measurable fun x ↦ ENNReal.ofReal ((νHat y x - f₀ x) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((hν.comp measurable_prodMk_left).sub measurable_const).pow_const 2)
    have hf₁m : Measurable f₁ := (continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_const.mul (hφ.1.continuous.comp
        ((continuous_id.sub continuous_const).div_const _))))).measurable
    have hm1s : Measurable fun x ↦ ENNReal.ofReal ((νHat y x - f₁ x) ^ 2) :=
      ENNReal.measurable_ofReal.comp (((hν.comp measurable_prodMk_left).sub hf₁m).pow_const 2)
    rw [hlint_diff, ← lintegral_const_mul _ hm0s, ← lintegral_const_mul _ hm1s,
      ← lintegral_add_left (hm0s.const_mul 2)]
    refine lintegral_mono fun x ↦ ?_
    have hpt : ENNReal.ofReal ((f₀ x - f₁ x) ^ 2) ≤
        ENNReal.ofReal (2 * (νHat y x - f₀ x) ^ 2 + 2 * (νHat y x - f₁ x) ^ 2) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((νHat y x - f₀ x) + (νHat y x - f₁ x))])
    rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hpt
  have hm_f₁ : Measurable fun y ↦
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f₁ x) ^ 2) := by
    have hf₁m : Measurable f₁ := (continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_const.mul (hφ.1.continuous.comp
        ((continuous_id.sub continuous_const).div_const _))))).measurable
    exact (ENNReal.measurable_ofReal.comp
      ((hν.sub (hf₁m.comp measurable_snd)).pow_const 2)).lintegral_prod_right'
  have h4S : ENNReal.ofReal (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β)) ≤ 4 * S := calc
    ENNReal.ofReal (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β))
        = ∫⁻ _, ENNReal.ofReal (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β)) ∂P := by simp
    _ ≤ ∫⁻ y, (2 * (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f₀ x) ^ 2)) +
          2 * (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f₁ x) ^ 2))) ∂P :=
        lintegral_mono htri_y
    _ = 2 * l2RiskOnUnit P νHat f₀ + 2 * l2RiskOnUnit P νHat f₁ := by
        rw [lintegral_add_left (hm_f₀.const_mul 2), lintegral_const_mul _ hm_f₀,
          lintegral_const_mul _ hm_f₁, l2RiskOnUnit_def, l2RiskOnUnit_def]
    _ ≤ 2 * S + 2 * S := add_le_add (mul_le_mul_of_nonneg_left h0 zero_le)
          (mul_le_mul_of_nonneg_left h1 zero_le)
    _ = 4 * S := by ring
  rw [show (bumpL2NormSq φ / 4) * (n : ℝ) ^ (-2 * β) =
      (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β)) / 4 by ring]
  rw [show bumpL2NormSq φ * (n : ℝ) ^ (-2 * β) =
      4 * (bumpL2NormSq φ * (n : ℝ) ^ (-2 * β) / 4) by ring,
    ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat] at h4S
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h4S

private lemma essSup_ge_of_measure_pos {α : Type*} [MeasurableSpace α] (ν₀ : Measure α)
    (h : α → ℝ≥0∞) (c : ℝ≥0∞) (hc : ν₀ {x | c ≤ h x} ≠ 0) : c ≤ essSup h ν₀ := by
  rw [essSup_eq_sInf]
  exact le_sInf fun a ha ↦ not_lt.mp fun hac ↦
    hc (measure_mono_null (fun x hx ↦ hac.trans_le hx) ha)

/-- Uniform `σ = 0` two-point minimax lower bound `c * n ^ (-β)` for
`additiveMinimaxRiskLInf n σ h_low β L`, valid for all `n ≥ 1` and all `σ : ℝ`. -/
theorem additiveMinimaxRiskLInf_ge_rpow_neg {h_low β L : ℝ}
    (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ,
      ENNReal.ofReal (c * (n : ℝ) ^ (-β)) ≤ additiveMinimaxRiskLInf n σ h_low β L := by
  obtain ⟨φ, hφ, hsup_le⟩ := exists_small_scaledBasicBump (β := β) hh₁ hL
  have hφ0 : 0 < φ 0 := hφ.2.2.1 0 ⟨by norm_num, by norm_num⟩
  have hφ_cont : Continuous φ := hφ.1.continuous
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := 0))
    (φ 0 / 2) (half_pos hφ0)
  simp only [Real.dist_eq, sub_zero] at hr_ball
  let s : ℝ := min (r / 2) (1 / 4)
  have hs_pos : 0 < s := lt_min (half_pos hr_pos) (by norm_num)
  have hs_lt_r : s < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hs_le_q : s ≤ 1 / 4 := min_le_right _ _
  refine ⟨φ 0 / 4, by positivity, fun n hn σ ↦ ?_⟩
  rw [additiveMinimaxRiskLInf_eq_abs]
  refine le_trans ?_ (additiveMinimaxRiskLInf_mono le_rfl (abs_nonneg σ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hδ_le_one : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hsmall : ((n : ℝ)⁻¹) ^ β * bumpSup φ ≤ 1 - h_low := by
    have hrpow : ((n : ℝ)⁻¹) ^ β ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le_one hβ.le
    exact (mul_le_mul_of_nonneg_right hrpow (bumpSup_pos hφ).le).trans
      ((one_mul _).trans_le hsup_le)
  let f₀ : ℝ → ℝ := fun _ ↦ 1
  let f₁ : ℝ → ℝ := hypercubePerturbedFn n β ((n : ℝ)⁻¹) φ (fun _ ↦ 1)
  have hf₀_mem : f₀ ∈ boundedHolderClass h_low β L :=
    const_one_mem_boundedHolderClass hh₁.le hL.le
  have hf₁_mem : f₁ ∈ boundedHolderClass h_low β L :=
    hypercubePerturbedFn_mem_boundedHolderClass hφ hβ hδ_pos hsmall _
  have hmeas_eq : additiveSampleMeasure n 0 f₁ = additiveSampleMeasure n 0 f₀ :=
    additiveSampleMeasure_zero_hypercube_allOnes hn hφ
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hf₁_cont : Continuous f₁ :=
    continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_const.mul (hφ_cont.comp
        ((continuous_id.sub continuous_const).div_const _))))
  have hdiff_cont : Continuous (fun x ↦ f₀ x - f₁ x) := continuous_const.sub hf₁_cont
  have hctr0 : bumpCenter ((n : ℝ)⁻¹) 0 = (1 / 2 : ℝ) * (n : ℝ)⁻¹ := by
    rw [bumpCenter_apply]; simp; ring
  let a : ℝ := (1 / 2 - s) * (n : ℝ)⁻¹
  let b : ℝ := (1 / 2 + s) * (n : ℝ)⁻¹
  have hab : a < b := by dsimp [a, b]; nlinarith [hs_pos, hδ_pos]
  have hIoo_sub : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ by
    have ha0 : 0 ≤ a := by dsimp [a]; nlinarith [hs_le_q, hδ_pos]
    have hb1 : b ≤ (n : ℝ)⁻¹ := by dsimp [b]; nlinarith [hs_le_q, hδ_pos]
    exact ⟨ha0.trans hx.1.le, hx.2.le.trans (hb1.trans hδ_le_one)⟩
  have hpt_ge : ∀ x ∈ Ioo a b, ENNReal.ofReal ((φ 0 / 2) * (n : ℝ) ^ (-β)) ≤ ‖f₀ x - f₁ x‖ₑ := by
    intro x hx
    have hx_lt_inv : x < (n : ℝ)⁻¹ :=
      hx.2.trans_le (by dsimp [b]; nlinarith [hs_le_q, hδ_pos])
    have hsum_single : ∑ j : Fin n, (if (1 : ZMod 2) = 0 then (0 : ℝ) else 1) *
          rescaledBump β ((n : ℝ)⁻¹) φ j x =
        rescaledBump β ((n : ℝ)⁻¹) φ 0 x := by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [h10]
      · intro j _ hne
        have hj1 : (1 : ℝ) ≤ (j : ℕ) := by
          have hne0 : (j : ℕ) ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
          exact_mod_cast Nat.pos_of_ne_zero hne0
        have hnot : x ∉ Ioo ((j : ℝ) * (n : ℝ)⁻¹) (((j : ℝ) + 1) * (n : ℝ)⁻¹) := fun hm ↦ by
          have : (n : ℝ)⁻¹ ≤ (j : ℝ) * (n : ℝ)⁻¹ := le_mul_of_one_le_left hδ_pos.le hj1
          linarith [hm.1, hx_lt_inv]
        rw [rescaledBump_eq_zero_of_notMem hφ hδ_pos j.1 hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiff_eq : f₀ x - f₁ x =
        (n : ℝ) ^ (-β) * φ ((x - bumpCenter ((n : ℝ)⁻¹) 0) / (n : ℝ)⁻¹) := by
      simp only [f₀, f₁, hypercubePerturbedFn_apply, sub_sub_cancel]
      rw [hsum_single, rescaledBump_apply, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
    have hu_abs : |(x - bumpCenter ((n : ℝ)⁻¹) 0) / (n : ℝ)⁻¹| < r := by
      rw [abs_div, abs_of_pos hδ_pos, div_lt_iff₀ hδ_pos, hctr0]
      have hx1 : |x - (1 / 2 : ℝ) * (n : ℝ)⁻¹| < s * (n : ℝ)⁻¹ :=
        abs_sub_lt_iff.mpr ⟨by dsimp [b] at hx; linarith [hx.2],
          by dsimp [a] at hx; linarith [hx.1]⟩
      exact hx1.trans (mul_lt_mul_of_pos_right hs_lt_r hδ_pos)
    have hφu : φ 0 / 2 ≤ φ ((x - bumpCenter ((n : ℝ)⁻¹) 0) / (n : ℝ)⁻¹) := by
      linarith [(abs_lt.mp (hr_ball hu_abs)).1]
    rw [Real.eNorm_eq_ofReal_abs, hdiff_eq]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
    calc (φ 0 / 2) * (n : ℝ) ^ (-β) = (n : ℝ) ^ (-β) * (φ 0 / 2) := mul_comm _ _
      _ ≤ (n : ℝ) ^ (-β) * φ ((x - bumpCenter ((n : ℝ)⁻¹) 0) / (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hφu (Real.rpow_nonneg hn_pos.le _)
  have hvol_pos : ν {x | ENNReal.ofReal ((φ 0 / 2) * (n : ℝ) ^ (-β)) ≤ ‖f₀ x - f₁ x‖ₑ} ≠ 0 := by
    have hpos : 0 < ν {x | ENNReal.ofReal ((φ 0 / 2) * (n : ℝ) ^ (-β)) ≤ ‖f₀ x - f₁ x‖ₑ} := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦ ⟨hpt_ge x hx, hIoo_sub hx⟩)
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
    exact hpos.ne'
  have heLp_ge : ENNReal.ofReal ((φ 0 / 2) * (n : ℝ) ^ (-β)) ≤
      eLpNorm (fun x ↦ f₀ x - f₁ x) ⊤ ν := by
    rw [eLpNorm_exponent_top hdiff_cont.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    exact essSup_ge_of_measure_pos ν _ _ hvol_pos
  rw [additiveMinimaxRiskLInf_def]; refine le_iInf₂ fun νHat hν ↦ ?_
  let P := additiveSampleMeasure n 0 f₀
  let S := ⨆ g ∈ boundedHolderClass h_low β L, lInfRiskOnUnit (additiveSampleMeasure n 0 g) νHat g
  have h0 : lInfRiskOnUnit P νHat f₀ ≤ S :=
    le_iSup₂ (f := fun g (_ : g ∈ boundedHolderClass h_low β L) ↦
      lInfRiskOnUnit (additiveSampleMeasure n 0 g) νHat g) f₀ hf₀_mem
  have h1 : lInfRiskOnUnit P νHat f₁ ≤ S := by
    dsimp only [P]; rw [← hmeas_eq]
    exact le_iSup₂ (f := fun g (_ : g ∈ boundedHolderClass h_low β L) ↦
      lInfRiskOnUnit (additiveSampleMeasure n 0 g) νHat g) f₁ hf₁_mem
  have htri_y : ∀ y : Fin n → ℝ, eLpNorm (fun x ↦ f₀ x - f₁ x) ⊤ ν ≤
      eLpNorm (fun x ↦ νHat y x - f₀ x) ⊤ ν + eLpNorm (fun x ↦ νHat y x - f₁ x) ⊤ ν := fun y ↦
    (show (fun x ↦ f₀ x - f₁ x) = -(fun x ↦ νHat y x - f₀ x) +
      (fun x ↦ νHat y x - f₁ x) from funext fun x ↦ by dsimp; ring) ▸
      (eLpNorm_add_le le_top).trans_eq (by rw [eLpNorm_neg])
  have h2S : ENNReal.ofReal ((φ 0 / 2) * (n : ℝ) ^ (-β)) ≤ 2 * S := heLp_ge.trans (calc
    eLpNorm (fun x ↦ f₀ x - f₁ x) ⊤ ν = ∫⁻ _, eLpNorm (fun x ↦ f₀ x - f₁ x) ⊤ ν ∂P := by simp
    _ ≤ ∫⁻ y, (eLpNorm (fun x ↦ νHat y x - f₀ x) ⊤ ν +
          eLpNorm (fun x ↦ νHat y x - f₁ x) ⊤ ν) ∂P := lintegral_mono htri_y
    _ = lInfRiskOnUnit P νHat f₀ + lInfRiskOnUnit P νHat f₁ := by
        rw [lintegral_add_left (measurable_eLpNorm_restrict_Icc hν measurable_const),
          lInfRiskOnUnit_def, lInfRiskOnUnit_def]
    _ ≤ S + S := add_le_add h0 h1
    _ = 2 * S := (two_mul S).symm)
  rw [show (φ 0 / 2) * (n : ℝ) ^ (-β) = 2 * ((φ 0 / 4) * (n : ℝ) ^ (-β)) by ring,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2S
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2S

end ZeroNoiseLower

/-! ### 3. Classical Additive `L^2` Minimax Risk (`R̃_2`, `L178–183`) -/
section AdditiveL2

/-- Closed-form Kullback–Leibler divergence between two additive Gaussian sample measures
`additiveSampleMeasure n σ f₁` and `additiveSampleMeasure n σ f₀` when `0 < σ`. -/
theorem klDiv_additiveSampleMeasure {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (f₀ f₁ : ℝ → ℝ) :
    InformationTheory.klDiv (additiveSampleMeasure n σ f₁) (additiveSampleMeasure n σ f₀) =
      ENNReal.ofReal ((1 / (2 * σ ^ 2)) *
        ∑ i : Fin n, (f₁ (gridPoint n i) - f₀ (gridPoint n i)) ^ 2) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := by rw [← NNReal.coe_ne_zero]; exact (sq_pos_of_pos hσ).ne'
  have hv' : (v : ℝ) = σ ^ 2 := rfl
  have hv_pos : (0 : ℝ) < v := sq_pos_of_pos hσ
  rw [additiveSampleMeasure_def, additiveSampleMeasure_def,
    InformationTheory.klDiv_pi_gaussianReal _ _ (fun _ ↦ hv) (fun _ ↦ hv)]
  congr 1
  have hterm : ∀ i : Fin n, Real.log ((v : ℝ) / v) +
        ((v : ℝ) + (f₁ (gridPoint n i) - f₀ (gridPoint n i)) ^ 2) / v - 1 =
      (f₁ (gridPoint n i) - f₀ (gridPoint n i)) ^ 2 / σ ^ 2 := fun i ↦ by
    rw [div_self hv_pos.ne', Real.log_one, zero_add, hv']
    field_simp [(sq_pos_of_pos hσ).ne']; ring
  simp_rw [hterm, ← Finset.sum_div]
  ring

private lemma hypercubePerturbedFn_sub_const_one_sq_le {m : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (ω : Fin m → ZMod 2) (x : ℝ) :
    (1 - hypercubePerturbedFn m β δ φ ω x) ^ 2 ≤ δ ^ (2 * β) * bumpSup φ ^ 2 := by
  have hpos_bd : 0 ≤ δ ^ β * bumpSup φ := mul_nonneg (Real.rpow_nonneg hδ.le β) (bumpSup_pos hφ).le
  have hsum_bd : 0 ≤ 1 - hypercubePerturbedFn m β δ φ ω x ∧
      1 - hypercubePerturbedFn m β δ φ ω x ≤ δ ^ β * bumpSup φ := by
    rw [hypercubePerturbedFn_apply, sub_sub_cancel]
    refine ⟨Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (rescaledBump_nonneg hφ hδ.le j x), ?_⟩
    by_cases hex : ∃ j₀ : Fin m, rescaledBump β δ φ j₀ x ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsingle : ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x =
          (if ω j₀ = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j₀ x :=
        Finset.sum_eq_single j₀ (fun j _ hne ↦ by
          rw [(mul_eq_zero.mp (rescaledBump_mul_eq_zero_of_ne hφ hδ
            (Fin.val_ne_of_ne hne) x)).resolve_right hj₀, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
      rw [hsingle]
      exact (mul_le_of_le_one_left (rescaledBump_nonneg hφ hδ.le j₀ x)
        (by split_ifs <;> norm_num)).trans (rescaledBump_le hφ hδ.le j₀ x)
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [hex j, mul_zero]]
      exact hpos_bd
  have hsq : (1 - hypercubePerturbedFn m β δ φ ω x) ^ 2 ≤ (δ ^ β * bumpSup φ) ^ 2 :=
    pow_le_pow_left₀ hsum_bd.1 hsum_bd.2 2
  rwa [mul_pow, ← Real.rpow_natCast (δ ^ β) 2, ← Real.rpow_mul hδ.le, Nat.cast_ofNat,
    mul_comm β 2] at hsq

private lemma additiveMinimaxRiskL2_ge_of_delta_le {h_low β L : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L)
    {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (hδ_le : ((Real.log 2 / (32 * bumpSup (basicBump β L) ^ 2)) ^ (1 / (2 * β + 1))) *
        (σ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1)) ≤
      min (1 / 16) (((1 - h_low) / bumpSup (basicBump β L)) ^ (1 / β))) :
    ENNReal.ofReal ((bumpL2NormSq (basicBump β L) / 2048) *
        ((Real.log 2 / (32 * bumpSup (basicBump β L) ^ 2)) ^ (1 / (2 * β + 1))) ^ (2 * β) *
        (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) ≤
      additiveMinimaxRiskL2 n σ h_low β L := by
  let φ : ℝ → ℝ := basicBump β L
  have hφ : IsBasicFunction β (L / 2) φ := isBasicFunction_basicBump hL
  have hsup_pos : 0 < bumpSup φ := bumpSup_pos hφ
  have hL2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₀ : ℝ := (Real.log 2 / (32 * bumpSup φ ^ 2)) ^ (1 / (2 * β + 1))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hlog2_pos (by positivity)) _
  have hc₀_pow : c₀ ^ (2 * β + 1) = Real.log 2 / (32 * bumpSup φ ^ 2) := by
    dsimp only [c₀]
    rw [← Real.rpow_mul (div_pos hlog2_pos (by positivity)).le, one_div_mul_cancel (by linarith),
      Real.rpow_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let δ : ℝ := c₀ * (σ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1))
  have hδ_pos : 0 < δ :=
    mul_pos hc₀_pos (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hσ) hn_pos) _)
  have hδ_pow : δ ^ (2 * β + 1) = (Real.log 2 / (32 * bumpSup φ ^ 2)) * (σ ^ 2 / (n : ℝ)) := by
    dsimp only [δ]
    rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg (div_nonneg (sq_nonneg σ) hn_pos.le) _),
      hc₀_pow, ← Real.rpow_mul (div_nonneg (sq_nonneg σ) hn_pos.le),
      one_div_mul_cancel (by linarith), Real.rpow_one]
  have hδ_16 : δ ≤ 1 / 16 := hδ_le.trans (min_le_left _ _)
  have hδ_bd : δ ≤ ((1 - h_low) / bumpSup φ) ^ (1 / β) := hδ_le.trans (min_le_right _ _)
  let m : ℕ := Nat.floor (1 / δ)
  have hinv_ge : 16 ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
  have hm16 : 16 ≤ m := Nat.le_floor (by exact_mod_cast hinv_ge)
  have hm8 : 8 ≤ m := by omega
  have hmδ : (m : ℝ) * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hδ_pos.le).trans_eq
      (one_div_mul_cancel hδ_pos.ne')
  have hm_ge_half : 1 / (2 * δ) ≤ (m : ℝ) := by
    have hlt : 1 / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
    have h8 : (8 : ℝ) ≤ 1 / (2 * δ) := by
      rw [show 1 / (2 * δ) = (1 / δ) / 2 by ring]; linarith
    have hhalf : 1 / δ = 1 / (2 * δ) + 1 / (2 * δ) := by ring
    linarith
  have hsmall : δ ^ β * bumpSup φ ≤ 1 - h_low := by
    have hpow := Real.rpow_le_rpow hδ_pos.le hδ_bd hβ.le
    rw [← Real.rpow_mul (div_pos (sub_pos.mpr hh₁) hsup_pos).le,
      one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
    calc δ ^ β * bumpSup φ ≤ ((1 - h_low) / bumpSup φ) * bumpSup φ :=
          mul_le_mul_of_nonneg_right hpow hsup_pos.le
      _ = 1 - h_low := div_mul_cancel₀ _ hsup_pos.ne'
  obtain ⟨M, ω, hM2, hMcard, hω0, hnorm, hdist⟩ := exists_gv_hypercube_family hm8
  let g : Fin (M + 1) → ℝ → ℝ := fun k ↦ hypercubePerturbedFn m β δ φ (ω k)
  have hg_mem : ∀ k : Fin (M + 1), g k ∈ boundedHolderClass h_low β L := fun k ↦
    hypercubePerturbedFn_mem_boundedHolderClass hφ hβ hδ_pos hsmall (ω k)
  let P : Fin (M + 1) → Measure (Fin n → ℝ) := fun k ↦ additiveSampleMeasure n σ (g k)
  let θ : Fin (M + 1) → EuclideanSpace ℝ (Fin m) := fun k ↦ l2BumpProjection m β δ φ (g k)
  let α : ℝ := Real.sqrt (bumpL2NormSq φ / 32) * δ ^ β
  have hα_nn : 0 ≤ α := by positivity
  have hsep : ∀ j k : Fin (M + 1), j ≠ k → ENNReal.ofReal α ≤ ENNReal.ofReal (dist (θ j) (θ k)) :=
    fun j k hjk ↦ ENNReal.ofReal_le_ofReal <| by
      have hsq := dist_sq_l2BumpProjection_hypercube_ge hφ hδ_pos hmδ hω0 hnorm hdist hjk
      have hmul : α ^ 2 ≤ dist (θ j) (θ k) ^ 2 := by
        have hstep : α ^ 2 = (1 / (2 * δ)) / 16 * δ ^ (2 * β + 1) * bumpL2NormSq φ := by
          dsimp only [α]
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (δ ^ β) 2,
            ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat, mul_comm β 2,
            Real.rpow_add_one hδ_pos.ne']
          field_simp [hδ_pos.ne']; ring
        refine hstep.trans_le (le_trans ?_ hsq)
        gcongr
      exact (sq_le_sq₀ hα_nn dist_nonneg).mp hmul
  let β_kl : ℝ := (m : ℝ) * (Real.log 2 / 32)
  have hβ_nn : 0 ≤ β_kl := by positivity
  have hkl : ∀ k : Fin (M + 1),
      InformationTheory.klDiv (P k) (P 0) ≤ ENNReal.ofReal β_kl := fun k ↦ by
    have hg0 : g 0 = fun _ ↦ 1 := by simp only [g, hω0, hypercubePerturbedFn_zero]
    rw [show P k = additiveSampleMeasure n σ (g k) from rfl,
      show P 0 = additiveSampleMeasure n σ (g 0) from rfl, klDiv_additiveSampleMeasure hσ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_le : ∑ i : Fin n, (g k (gridPoint n i) - g 0 (gridPoint n i)) ^ 2 ≤
        (n : ℝ) * (δ ^ (2 * β) * bumpSup φ ^ 2) := by
      have hpt : ∀ i : Fin n, (g k (gridPoint n i) - g 0 (gridPoint n i)) ^ 2 ≤
          δ ^ (2 * β) * bumpSup φ ^ 2 := fun i ↦ by
        rw [hg0, show (g k (gridPoint n i) - 1) ^ 2 = (1 - g k (gridPoint n i)) ^ 2 by ring]
        exact hypercubePerturbedFn_sub_const_one_sq_le hφ hδ_pos (ω k) (gridPoint n i)
      exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp)
    have hdiv_le : (1 / (2 * σ ^ 2)) *
        ∑ i : Fin n, (g k (gridPoint n i) - g 0 (gridPoint n i)) ^ 2 ≤ Real.log 2 / (64 * δ) := by
      calc (1 / (2 * σ ^ 2)) * ∑ i : Fin n, (g k (gridPoint n i) - g 0 (gridPoint n i)) ^ 2
          ≤ (1 / (2 * σ ^ 2)) * ((n : ℝ) * (δ ^ (2 * β) * bumpSup φ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((n : ℝ) * δ ^ (2 * β + 1) * bumpSup φ ^ 2) / (2 * σ ^ 2 * δ) := by
            rw [Real.rpow_add_one hδ_pos.ne']; field_simp [hσ.ne', hδ_pos.ne']
        _ = ((n : ℝ) * ((Real.log 2 / (32 * bumpSup φ ^ 2)) * (σ ^ 2 / (n : ℝ))) *
              bumpSup φ ^ 2) / (2 * σ ^ 2 * δ) := by rw [hδ_pow]
        _ = Real.log 2 / (64 * δ) := by
            field_simp [hn_pos.ne', hsup_pos.ne', hσ.ne', hδ_pos.ne']; norm_num
    calc (1 / (2 * σ ^ 2)) * ∑ i : Fin n, (g k (gridPoint n i) - g 0 (gridPoint n i)) ^ 2
        ≤ Real.log 2 / (64 * δ) := hdiv_le
      _ = (1 / (2 * δ)) * (Real.log 2 / 32) := by ring
      _ ≤ (m : ℝ) * (Real.log 2 / 32) := mul_le_mul_of_nonneg_right hm_ge_half (by positivity)
  have h4_le_M : (4 : ℝ) ≤ (M : ℝ) := by
    have h16_8 : (4 : ℝ) = (2 : ℝ) ^ ((16 : ℝ) / 8) := by norm_num
    have hm_r : (16 : ℝ) / 8 ≤ (m : ℝ) / 8 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hm16) (by norm_num)
    exact (h16_8 ▸ Real.rpow_le_rpow_of_exponent_le one_le_two hm_r).trans hMcard
  have hlogMp1_pos : 0 < Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_pos (by push_cast; linarith)
  have hlog_ge_two : 2 * Real.log 2 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have h4_lt : (4 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    exact hlog4 ▸ Real.log_le_log (by norm_num) h4_lt
  have hlog_ge_m : (m : ℝ) / 8 * Real.log 2 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have hM_lt : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hM_pos : (0 : ℝ) < M := by linarith
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 8) := Real.rpow_pos_of_pos two_pos _
    calc (m : ℝ) / 8 * Real.log 2 = Real.log ((2 : ℝ) ^ ((m : ℝ) / 8)) := by
          rw [Real.log_rpow two_pos]
      _ ≤ Real.log (M : ℝ) := Real.log_le_log h2m_pos hMcard
      _ ≤ Real.log ((M + 1 : ℕ) : ℝ) := Real.log_le_log hM_pos hM_lt
  have hfrac_le : (β_kl + Real.log 2) / Real.log ((M + 1 : ℕ) : ℝ) ≤ 3 / 4 := by
    have h1 : β_kl / Real.log ((M + 1 : ℕ) : ℝ) ≤ 1 / 4 :=
      (div_le_iff₀ hlogMp1_pos).mpr (by dsimp only [β_kl]; linarith)
    have h2 : Real.log 2 / Real.log ((M + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ hlogMp1_pos).mpr (by linarith)
    rw [add_div]; linarith
  have hα8_eq : (α / 8) ^ 2 = (bumpL2NormSq φ / 2048) * c₀ ^ (2 * β) *
      (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
    have hδ2 : δ ^ (2 * β) = c₀ ^ (2 * β) * (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
      dsimp only [δ]
      rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg (div_nonneg (sq_nonneg σ) hn_pos.le) _),
        ← Real.rpow_mul (div_nonneg (sq_nonneg σ) hn_pos.le), one_div_mul_eq_div]
    dsimp only [α]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (δ ^ β) 2,
      ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat, mul_comm β 2, hδ2]
    ring
  rw [← hα8_eq, additiveMinimaxRiskL2_def]
  refine le_iInf₂ fun νHat hν ↦ ?_
  let S := ⨆ f ∈ boundedHolderClass h_low β L, l2RiskOnUnit (additiveSampleMeasure n σ f) νHat f
  let est : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ l2BumpProjection m β δ φ (fun x ↦ max 0 (min 1 (νHat y x)))
  have hest : Measurable est :=
    measurable_l2BumpProjection_clamp m β δ hφ.1.continuous.measurable hν
  have hmeas_ρ : ∀ k : Fin (M + 1), Measurable fun y : EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (dist (θ k) y) := fun k ↦
    (continuous_const.dist continuous_id).measurable.ennreal_ofReal
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (dist x y) = ENNReal.ofReal (dist y x) := fun _ _ ↦ by rw [dist_comm]
  have htri : ∀ x y z : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal (dist x y) + ENNReal.ofReal (dist y z) :=
    fun x y z ↦ (ENNReal.ofReal_le_ofReal (dist_triangle x y z)).trans_eq
      (ENNReal.ofReal_add dist_nonneg dist_nonneg)
  have hfano := fano_fin_anchor_det_max_erisk_ge (r := M + 1) (by omega) hsymm htri hmeas_ρ
    hα_nn hβ_nn hsep (P 0) hkl hest
  have hmin_ge : ENNReal.ofReal (α / 8) ≤
      ENNReal.ofReal ((α / 2) * max (1 - (β_kl + Real.log 2) / Real.log ((M + 1 : ℕ) : ℝ)) 0) :=
    ENNReal.ofReal_le_ofReal (by
      have hmax : (1 / 4 : ℝ) ≤ max (1 - (β_kl + Real.log 2) / Real.log ((M + 1 : ℕ) : ℝ)) 0 :=
        (by linarith : (1 / 4 : ℝ) ≤ 1 - (β_kl + Real.log 2) / Real.log ((M + 1 : ℕ) : ℝ)).trans
          (le_max_left _ _)
      calc α / 8 = (α / 2) * (1 / 4) := by ring
        _ ≤ (α / 2) * max (1 - (β_kl + Real.log 2) / Real.log ((M + 1 : ℕ) : ℝ)) 0 :=
            mul_le_mul_of_nonneg_left hmax (by positivity))
  have hsup_le : ⨆ k : Fin (M + 1), ∫⁻ y, ENNReal.ofReal (dist (θ k) (est y)) ∂(P k) ≤
      S ^ (1 / 2 : ℝ) := iSup_le fun k ↦ by
    have hae_d : AEStronglyMeasurable (fun y ↦ dist (θ k) (est y)) (P k) :=
      ((continuous_const.dist continuous_id).measurable.comp hest).aestronglyMeasurable
    have hk_le : l2RiskOnUnit (P k) νHat (g k) ≤ S :=
      le_iSup₂ (f := fun f (_ : f ∈ boundedHolderClass h_low β L) ↦
        l2RiskOnUnit (additiveSampleMeasure n σ f) νHat f) (g k) (hg_mem k)
    have hgk_bd : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g k x ∧ g k x ≤ 1 := fun x hx ↦
      ⟨hh₀.le.trans ((hg_mem k).2 x hx).1, ((hg_mem k).2 x hx).2⟩
    have hgk_meas : AEStronglyMeasurable (g k) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (hg_mem k).1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
    have h_l1_eq : ∫⁻ y, ENNReal.ofReal (dist (θ k) (est y)) ∂(P k) =
        eLpNorm (fun y ↦ dist (θ k) (est y)) 1 (P k) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hae_d]
      refine lintegral_congr fun y ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg]
    have h_l2_sq : eLpNorm (fun y ↦ dist (θ k) (est y)) 2 (P k) ^ (2 : ℝ) =
        ∫⁻ y, ENNReal.ofReal (dist (est y) (θ k) ^ 2) ∂(P k) := by
      change eLpNorm (fun y ↦ dist (θ k) (est y)) ((2 : ℝ≥0) : ℝ≥0∞) (P k) ^ ((2 : ℝ≥0) : ℝ) = _
      rw [eLpNorm_nnreal_pow_eq_lintegral two_ne_zero hae_d]
      refine lintegral_congr fun y ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg, dist_comm,
        show ((2 : ℝ≥0) : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow dist_nonneg 2]
    have h_l2_le : ∫⁻ y, ENNReal.ofReal (dist (est y) (θ k) ^ 2) ∂(P k) ≤ S := by
      calc ∫⁻ y, ENNReal.ofReal (dist (est y) (θ k) ^ 2) ∂(P k)
          ≤ ∫⁻ y, (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - g k x) ^ 2)) ∂(P k) :=
            lintegral_mono fun y ↦ dist_sq_l2BumpProjection_clamp_le hφ hδ_pos hmδ hν
              hgk_meas hgk_bd y
        _ = l2RiskOnUnit (P k) νHat (g k) := (l2RiskOnUnit_def (P k) νHat (g k)).symm
        _ ≤ S := hk_le
    have h_l2_root : eLpNorm (fun y ↦ dist (θ k) (est y)) 2 (P k) ≤ S ^ (1 / 2 : ℝ) := by
      have h1 := ENNReal.rpow_le_rpow (h_l2_sq ▸ h_l2_le) (by positivity : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h1
    calc ∫⁻ y, ENNReal.ofReal (dist (θ k) (est y)) ∂(P k)
        = eLpNorm (fun y ↦ dist (θ k) (est y)) 1 (P k) := h_l1_eq
      _ ≤ eLpNorm (fun y ↦ dist (θ k) (est y)) 2 (P k) :=
          eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ ≤ S ^ (1 / 2 : ℝ) := h_l2_root
  have hsq := pow_le_pow_left' (hmin_ge.trans (hfano.trans hsup_le)) 2
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast (S ^ (1 / 2 : ℝ)) 2,
    ← ENNReal.rpow_mul, Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at hsq
  exact hsq

private lemma additiveMinimaxRiskL2_ge_noise_rate {h_low β L : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      ENNReal.ofReal (c * min 1 ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) ≤
        additiveMinimaxRiskL2 n σ h_low β L := by
  let φ : ℝ → ℝ := basicBump β L
  have hφ : IsBasicFunction β (L / 2) φ := isBasicFunction_basicBump hL
  have hsup_pos : 0 < bumpSup φ := bumpSup_pos hφ
  have hL2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₀ : ℝ := (Real.log 2 / (32 * bumpSup φ ^ 2)) ^ (1 / (2 * β + 1))
  let c_star : ℝ := min (1 / 16) (((1 - h_low) / bumpSup φ) ^ (1 / β))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hlog2_pos (by positivity)) _
  have hcstar_pos : 0 < c_star :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hh₁) hsup_pos) _)
  let A : ℝ := (bumpL2NormSq φ / 2048) * c₀ ^ (2 * β)
  let B : ℝ := (bumpL2NormSq φ / 2048) * c_star ^ (2 * β)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  refine ⟨min A B, lt_min hA_pos hB_pos, fun n hn σ hσ ↦ ?_⟩
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hr : (0 ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) = 0 := by
      rw [zero_pow two_ne_zero, zero_div, Real.zero_rpow (by positivity)]
    rw [hr, min_eq_right zero_le_one, mul_zero, ENNReal.ofReal_zero]; exact zero_le
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let δ : ℝ := c₀ * (σ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1))
    by_cases hδ : δ ≤ c_star
    · have hge := additiveMinimaxRiskL2_ge_of_delta_le hh₀ hh₁ hβ hL hn hσ_pos hδ
      have hmin_le : min A B * min 1 ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) ≤
          A * (σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) :=
        mul_le_mul (min_le_left A B) (min_le_right _ _)
          (le_min zero_le_one (Real.rpow_nonneg (div_nonneg (sq_nonneg σ) hn_pos.le) _)) hA_pos.le
      exact (ENNReal.ofReal_le_ofReal hmin_le).trans hge
    · have hδ_gt : c_star < δ := not_le.mp hδ
      let σ_star : ℝ := Real.sqrt ((c_star / c₀) ^ (2 * β + 1) * (n : ℝ))
      have hσ_star_pos : 0 < σ_star := Real.sqrt_pos.mpr (by positivity)
      have hσ_star_sq : σ_star ^ 2 = (c_star / c₀) ^ (2 * β + 1) * (n : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hσ_star_lt : σ_star < σ := by
        have h1 : c_star / c₀ < (σ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1)) :=
          (div_lt_iff₀' hc₀_pos).mpr hδ_gt
        have h2 := Real.rpow_lt_rpow (div_pos hcstar_pos hc₀_pos).le h1
          (by positivity : 0 < 2 * β + 1)
        rw [← Real.rpow_mul (div_nonneg (sq_nonneg σ) hn_pos.le),
          one_div_mul_cancel (by linarith), Real.rpow_one] at h2
        have h3 : σ_star ^ 2 < σ ^ 2 := by
          rw [hσ_star_sq]; exact (lt_div_iff₀ hn_pos).mp h2
        exact (sq_lt_sq₀ hσ_star_pos.le hσ).mp h3
      have hδ_star : c₀ * (σ_star ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1)) = c_star := by
        rw [hσ_star_sq, mul_div_cancel_right₀ _ hn_pos.ne',
          ← Real.rpow_mul (div_pos hcstar_pos hc₀_pos).le, mul_one_div_cancel (by linarith),
          Real.rpow_one, mul_div_cancel₀ _ hc₀_pos.ne']
      have hge := additiveMinimaxRiskL2_ge_of_delta_le hh₀ hh₁ hβ hL hn hσ_star_pos hδ_star.le
      have hB_eq : A * (σ_star ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) = B := by
        have hexp : (2 * β + 1) * (2 * β / (2 * β + 1)) = 2 * β := by
          field_simp [(by linarith : 2 * β + 1 ≠ 0)]
        rw [hσ_star_sq, mul_div_cancel_right₀ _ hn_pos.ne',
          ← Real.rpow_mul (div_pos hcstar_pos hc₀_pos).le, hexp,
          Real.div_rpow hcstar_pos.le hc₀_pos.le]
        dsimp only [A, B]
        field_simp [(Real.rpow_pos_of_pos hc₀_pos _).ne']
      rw [hB_eq] at hge
      have hmin_le : min A B * min 1 ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) ≤ B := by
        calc min A B * min 1 ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))
            ≤ B * 1 := mul_le_mul (min_le_right A B) (min_le_left _ _)
                (le_min zero_le_one (Real.rpow_nonneg (by positivity) _)) hB_pos.le
          _ = B := mul_one B
      exact (ENNReal.ofReal_le_ofReal hmin_le).trans
        (hge.trans (additiveMinimaxRiskL2_mono hσ_star_pos.le hσ_star_lt.le))

private lemma additiveMinimaxRiskL2_le_uniform {h_low β L : ℝ}
    (hh₀ : 0 < h_low) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      additiveMinimaxRiskL2 n σ h_low β L ≤
        ENNReal.ofReal (C * min 1 (max ((n : ℝ) ^ (-2 * β))
          ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))))) := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hlpe⟩ := additiveLpe_bias_var_bounds (L := L) hβ
  set k : ℕ := Real.holderOrder β
  set c_lpe : ℝ := lpeMinEffectiveSample k
  have hc_pos : 0 < c_lpe := lpeMinEffectiveSample_pos k
  let N₀ : ℕ := max 1 (Nat.ceil (2 * c_lpe))
  let C₁ : ℝ := (N₀ : ℝ) ^ (2 * β)
  let C₂ : ℝ := max 1 (q₁ * c_lpe ^ (2 * β) + q₂ / c_lpe)
  let C₃ : ℝ := (2 * c_lpe) ^ (2 * β)
  let C : ℝ := max C₁ (max C₂ C₃)
  have hC₁_ge1 : 1 ≤ C₁ := Real.one_le_rpow (by exact_mod_cast le_max_left 1 (Nat.ceil (2 * c_lpe)))
    (by positivity)
  have hC₂_ge1 : 1 ≤ C₂ := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (hC₁_ge1.trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun n hn σ hσ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrate_nn : 0 ≤ min 1 (max ((n : ℝ) ^ (-2 * β))
      ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) :=
    le_min zero_le_one (le_max_of_le_left (Real.rpow_nonneg hn_pos.le _))
  by_cases hn_small : n < N₀
  · have h_n_le : (n : ℝ) ≤ N₀ := by exact_mod_cast hn_small.le
    have hinv_le : 1 ≤ C₁ * (n : ℝ) ^ (-2 * β) := by
      have hrpow : (n : ℝ) ^ (2 * β) ≤ C₁ := Real.rpow_le_rpow hn_pos.le h_n_le (by positivity)
      rw [show (-2 * β) = -(2 * β) by ring, Real.rpow_neg hn_pos.le]
      exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr (by simpa using hrpow)
    have h1_le : 1 ≤ C * min 1 (max ((n : ℝ) ^ (-2 * β))
        ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) := by
      rcases le_total 1 (max ((n : ℝ) ^ (-2 * β))
          ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) with hmax | hmax
      · rw [min_eq_left hmax, mul_one]
        exact hC₁_ge1.trans (le_max_left _ _)
      · rw [min_eq_right hmax]
        calc 1 ≤ C₁ * (n : ℝ) ^ (-2 * β) := hinv_le
          _ ≤ C * (n : ℝ) ^ (-2 * β) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)
          _ ≤ C * max ((n : ℝ) ^ (-2 * β)) ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le
    exact (additiveMinimaxRiskL2_le_one n σ hh₀.le).trans
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1_le)
  · have hn_ge : N₀ ≤ n := not_lt.mp hn_small
    have hn_ge_lpe : 2 * c_lpe ≤ (n : ℝ) :=
      (Nat.le_ceil (2 * c_lpe)).trans (by exact_mod_cast (le_max_right 1 _).trans hn_ge)
    have h_large_sigma : ∀ {τ : ℝ}, (n : ℝ) ^ (-β) ≤ τ →
        additiveMinimaxRiskL2 n τ h_low β L ≤
          ENNReal.ofReal (C * min 1 ((τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) :=
      fun {τ} hτ ↦ by
        have hτ_pos : 0 < τ := (Real.rpow_pos_of_pos hn_pos _).trans_le hτ
        let h : ℝ := c_lpe * (τ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1))
        have hh₀_pos : 0 < h :=
          mul_pos hc_pos (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hτ_pos) hn_pos) _)
        by_cases hh₁ : h ≤ 1 / 2
        · have hnh : c_lpe ≤ (n : ℝ) * h := by
            have hτ_sq : (n : ℝ) ^ (-2 * β) ≤ τ ^ 2 := by
              have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hτ 2
              rwa [← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul hn_pos.le,
                Nat.cast_ofNat, mul_comm (-β) 2, show (2 : ℝ) * -β = -2 * β by ring] at h1
            have hdiv_ge : (n : ℝ) ^ (-(2 * β + 1)) ≤ τ ^ 2 / (n : ℝ) := by
              rw [show -(2 * β + 1) = (-2 * β) + (-1 : ℝ) by ring, Real.rpow_add hn_pos,
                Real.rpow_neg_one, ← div_eq_mul_inv]
              exact div_le_div_of_nonneg_right hτ_sq hn_pos.le
            have hrpow_ge := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hdiv_ge
              (by positivity : 0 ≤ 1 / (2 * β + 1))
            rw [← Real.rpow_mul hn_pos.le, neg_mul, mul_one_div_cancel
              (by linarith : 2 * β + 1 ≠ 0), Real.rpow_neg_one] at hrpow_ge
            calc c_lpe = (n : ℝ) * (c_lpe * (n : ℝ)⁻¹) := by field_simp [hn_pos.ne']
              _ ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hrpow_ge hc_pos.le) hn_pos.le
          have h_risk_est : ∀ f ∈ boundedHolderClass h_low β L,
              l2RiskOnUnit (additiveSampleMeasure n τ f) (additiveLpeEstimator k n h) f ≤
                ENNReal.ofReal ((q₁ * c_lpe ^ (2 * β) + q₂ / c_lpe) *
                  (τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) := fun f hf ↦ by
            have hf_h : f ∈ holderClass β L := boundedHolderClass_subset_holderClass h_low β L hf
            have hlpe_f := l2RiskOnUnit_additiveLpeEstimator_le hf_h
              (fun x hx ↦ (hlpe (σ := τ) hf_h hn hh₀_pos hh₁ hnh hx).1)
              (fun x hx ↦ (hlpe (σ := τ) hf_h hn hh₀_pos hh₁ hnh hx).2)
            refine hlpe_f.trans_eq (congrArg ENNReal.ofReal ?_)
            have hpow_bias : h ^ (2 * β) =
                c_lpe ^ (2 * β) * (τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
              dsimp only [h]
              rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
            have hpow_var : τ ^ 2 / ((n : ℝ) * h) =
                c_lpe⁻¹ * (τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
              have hbase : 0 < τ ^ 2 / (n : ℝ) := div_pos (sq_pos_of_pos hτ_pos) hn_pos
              have hsub_exp : (1 : ℝ) - 1 / (2 * β + 1) = 2 * β / (2 * β + 1) := by
                field_simp [(by linarith : 2 * β + 1 ≠ 0)]; ring
              calc τ ^ 2 / ((n : ℝ) * h) =
                    c_lpe⁻¹ * ((τ ^ 2 / (n : ℝ)) ^ (1 : ℝ) *
                      ((τ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1)))⁻¹) := by
                    dsimp only [h]; rw [Real.rpow_one]; ring
                _ = c_lpe⁻¹ * ((τ ^ 2 / (n : ℝ)) ^ (1 : ℝ) *
                      (τ ^ 2 / (n : ℝ)) ^ (-(1 / (2 * β + 1)))) := by
                    rw [Real.rpow_neg hbase.le]
                _ = c_lpe⁻¹ * (τ ^ 2 / (n : ℝ)) ^ (1 - 1 / (2 * β + 1)) := by
                    rw [← Real.rpow_add hbase, sub_eq_add_neg]
                _ = c_lpe⁻¹ * (τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by rw [hsub_exp]
            rw [hpow_bias, mul_div_assoc q₂, hpow_var, div_eq_mul_inv q₂ c_lpe]
            ring
          have hrisk_le : additiveMinimaxRiskL2 n τ h_low β L ≤
              ENNReal.ofReal (C₂ * (τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
            (additiveMinimaxRiskL2_def n τ h_low β L).symm ▸
              iInf₂_le_of_le (additiveLpeEstimator k n h) (measurable_additiveLpeEstimator k n h)
                (iSup₂_le fun f hf ↦ (h_risk_est f hf).trans (ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (le_max_right _ _)
                    (Real.rpow_nonneg (by positivity) _))))
          rcases le_total 1 ((τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) with hge1 | hle1
          · rw [min_eq_left hge1, mul_one]
            exact (additiveMinimaxRiskL2_le_one n τ hh₀.le).trans
              (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
                (hC₂_ge1.trans ((le_max_left C₂ C₃).trans (le_max_right C₁ _))))
          · rw [min_eq_right hle1]
            exact hrisk_le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
              (Real.rpow_nonneg (by positivity) _)))
        · have hh_gt : 1 / 2 < h := not_le.mp hh₁
          have hpow_gt : (2 * c_lpe)⁻¹ ≤ (τ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1)) := by
            have h1 : 1 / (2 * c_lpe) ≤ (τ ^ 2 / (n : ℝ)) ^ (1 / (2 * β + 1)) := by
              rw [div_le_iff₀' (by positivity)]; dsimp only [h] at hh_gt; linarith
            simpa only [one_div] using h1
          have hrate_ge : 1 ≤ C₃ * (τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
            have h1 := Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hpow_gt
              (by positivity : 0 ≤ 2 * β)
            rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
              one_div_mul_eq_div] at h1
            have hC₃_pos : 0 < C₃ := Real.rpow_pos_of_pos (by positivity) _
            exact ((inv_le_iff_one_le_mul₀ hC₃_pos).mp h1).trans_eq (mul_comm _ C₃)
          have h1_le : 1 ≤ C * min 1 ((τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) := by
            rcases le_total 1 ((τ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) with hge1 | hle1
            · rw [min_eq_left hge1, mul_one]
              exact hC₁_ge1.trans (le_max_left _ _)
            · rw [min_eq_right hle1]
              exact hrate_ge.trans (mul_le_mul_of_nonneg_right
                ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
                (Real.rpow_nonneg (by positivity) _))
          exact (additiveMinimaxRiskL2_le_one n τ hh₀.le).trans
            (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1_le)
    by_cases hσ_ge : (n : ℝ) ^ (-β) ≤ σ
    · refine (h_large_sigma hσ_ge).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (le_max_right _ _)) hC_pos.le
    · have hσ_lt : σ ≤ (n : ℝ) ^ (-β) := (not_le.mp hσ_ge).le
      have hτ_val : (((n : ℝ) ^ (-β)) ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) =
          (n : ℝ) ^ (-2 * β) := by
        have h1 : ((n : ℝ) ^ (-β)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-(2 * β + 1)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
            div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
          congr 1; ring
        have hexp : -(2 * β + 1) * (2 * β / (2 * β + 1)) = -2 * β := by
          field_simp [(by linarith : 2 * β + 1 ≠ 0)]
        rw [h1, ← Real.rpow_mul hn_pos.le, hexp]
      have hmono := additiveMinimaxRiskL2_mono (n := n) (h_low := h_low) (β := β) (L := L) hσ hσ_lt
      have h_at := h_large_sigma (le_rfl : (n : ℝ) ^ (-β) ≤ (n : ℝ) ^ (-β))
      rw [hτ_val] at h_at
      exact hmono.trans (h_at.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_min le_rfl (le_max_left _ _)) hC_pos.le)))

/-- **Uniform minimax bounds for classical additive `L^2` regression**: for `0 < h_low < 1`,
`0 < β`, and `0 < L`, there exist `c, C > 0` depending only on `h_low, β, L` such that for all
`n ≥ 1` and `σ ≥ 0`,
`ENNReal.ofReal (c * rate) ≤ additiveMinimaxRiskL2 n σ h_low β L ≤ ENNReal.ofReal (C * rate)`,
where `rate = min 1 (max (n ^ (-2 * β)) ((σ ^ 2 / n) ^ (2 * β / (2 * β + 1))))`. -/
theorem additiveMinimaxRiskL2_uniform_bounds {h_low β L : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      ENNReal.ofReal (c * min 1 (max ((n : ℝ) ^ (-2 * β))
          ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))))) ≤
        additiveMinimaxRiskL2 n σ h_low β L ∧
      additiveMinimaxRiskL2 n σ h_low β L ≤
        ENNReal.ofReal (C * min 1 (max ((n : ℝ) ^ (-2 * β))
          ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))))) := by
  obtain ⟨c₁, hc₁, hlb₁⟩ := additiveMinimaxRiskL2_ge_rpow_neg_two_mul hh₁ hβ hL
  obtain ⟨c₂, hc₂, hlb₂⟩ := additiveMinimaxRiskL2_ge_noise_rate hh₀ hh₁ hβ hL
  obtain ⟨C, hC, hub⟩ := additiveMinimaxRiskL2_le_uniform (L := L) hh₀ hβ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C, hC, fun n hn σ hσ ↦ ⟨?_, hub n hn σ hσ⟩⟩
  have h1 : ENNReal.ofReal (min c₁ c₂ * min 1 ((n : ℝ) ^ (-2 * β))) ≤
      additiveMinimaxRiskL2 n σ h_low β L := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlb₁ n hn σ)
    exact mul_le_mul (min_le_left c₁ c₂) (min_le_right _ _)
      (le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hc₁.le
  have h2 : ENNReal.ofReal (min c₁ c₂ * min 1 ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) ≤
      additiveMinimaxRiskL2 n σ h_low β L := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlb₂ n hn σ hσ)
    exact mul_le_mul (min_le_right c₁ c₂) le_rfl
      (le_min zero_le_one (Real.rpow_nonneg (by positivity) _)) hc₂.le
  rw [min_max_distrib_left]
  rcases le_total (min 1 ((n : ℝ) ^ (-2 * β)))
      (min 1 ((σ ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) with hle | hle
  · simpa only [max_eq_right hle] using h2
  · simpa only [max_eq_left hle] using h1

/-- **Sequence-form real bounds for classical additive `L^2` minimax risk**:
with constants `c, C > 0` depending only on `h_low, β, L` (uniform over all sequences `σ : ℕ → ℝ`),
for every `n ≥ 1`,
`c * rate n ≤ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal ≤ C * rate n`. -/
theorem additiveMinimaxRiskL2_bounds {h_low β L : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∃ C > 0, ∀ (σ : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      c * min 1 (max ((n : ℝ) ^ (-2 * β))
          ((σ n ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) ≤
        (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal ∧
      (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal ≤
        C * min 1 (max ((n : ℝ) ^ (-2 * β))
          ((σ n ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) := by
  obtain ⟨c, hc, C, hC, hunif⟩ := additiveMinimaxRiskL2_uniform_bounds hh₀ hh₁ hβ hL
  refine ⟨c, hc, C, hC, fun σ n hn ↦ ?_⟩
  obtain ⟨hlb, hub⟩ := hunif n hn |σ n| (abs_nonneg (σ n))
  rw [← additiveMinimaxRiskL2_eq_abs, sq_abs] at hlb hub
  have hne_top : additiveMinimaxRiskL2 n (σ n) h_low β L ≠ ⊤ :=
    ((additiveMinimaxRiskL2_le_one n (σ n) hh₀.le).trans_lt ENNReal.one_lt_top).ne
  have hrate_nn : 0 ≤ min 1 (max ((n : ℝ) ^ (-2 * β))
      ((σ n ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) :=
    le_min zero_le_one (le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  refine ⟨?_, ?_⟩
  · exact (ENNReal.toReal_ofReal (mul_nonneg hc.le hrate_nn)).symm.trans_le
      (ENNReal.toReal_mono hne_top hlb)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hub).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hrate_nn))

/-- **Asymptotic `Θ_{β, L}` rate for classical additive `L^2` minimax risk**:
for any noise sequence `σ : ℕ → ℝ`, `(additiveMinimaxRiskL2 n (σ n) h_low β L).toReal`
is `Θ(min 1 (max (n ^ (-2 * β)) ((σ n ^ 2 / n) ^ (2 * β / (2 * β + 1)))))` along `atTop`. -/
theorem additiveMinimaxRiskL2_isTheta {h_low β L : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (σ : ℕ → ℝ) :
    (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ min 1 (max ((n : ℝ) ^ (-2 * β))
        ((σ n ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))))) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := additiveMinimaxRiskL2_bounds hh₀ hh₁ hβ hL
  refine ⟨IsBigOWith.isBigO (c := C)
      (IsBigOWith.of_bound (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)),
    IsBigOWith.isBigO (c := c⁻¹)
      (IsBigOWith.of_bound (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))⟩
  · have hrate_nn : 0 ≤ min 1 (max ((n : ℝ) ^ (-2 * β))
        ((σ n ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) :=
      le_min zero_le_one (le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrate_nn]
    exact (hbd σ n hn).2
  · have hrate_nn : 0 ≤ min 1 (max ((n : ℝ) ^ (-2 * β))
        ((σ n ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) :=
      le_min zero_le_one (le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    rw [Real.norm_of_nonneg hrate_nn, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (le_inv_mul_iff₀ hc).mpr (by linarith [(hbd σ n hn).1])

end AdditiveL2

/-! ### 4. Intended-Domain Non-Vacuity Witness (`h_low = 1/4`, `β = 3/2`, `L = 1`) -/
section Witnesses

/-- Concrete intended-domain non-vacuity witness at `h_low = 1 / 4`, `β = 3 / 2`, `L = 1`, and
`σ n = (n : ℝ) ^ (1 / 8 : ℝ)`: `linearHolderWitness` is a non-constant inhabitant of
`boundedHolderClass (1 / 4) (3 / 2) 1`, `additiveLpe_bias_var_bounds` gives positive constants,
`additiveMinimaxRiskL2_uniform_bounds` holds with strictly positive rates for all `n ≥ 1`, and
`additiveMinimaxRiskL2_isTheta` establishes the `Θ` asymptotic rate. -/
theorem additiveMinimaxRiskL2_nonvacuity_witness :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 1 ∧
      (linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
        linearHolderWitness 0 ≠ linearHolderWitness 1) ∧
      (∃ q₁ > 0, ∃ q₂ > 0, ∀ {f : ℝ → ℝ} {n : ℕ} {σ h x : ℝ},
        f ∈ holderClass (3 / 2) 1 → 1 ≤ n → 0 < h → h ≤ 1 / 2 →
        lpeMinEffectiveSample (Real.holderOrder (3 / 2)) ≤ (n : ℝ) * h → x ∈ Icc (0 : ℝ) 1 →
        |∫ y, additiveLpeEstimator (Real.holderOrder (3 / 2)) n h y x
            ∂(additiveSampleMeasure n σ f) - f x| ^ 2 ≤ q₁ * h ^ (2 * (3 / 2 : ℝ)) ∧
        ∫ y, (additiveLpeEstimator (Real.holderOrder (3 / 2)) n h y x -
            ∫ y', additiveLpeEstimator (Real.holderOrder (3 / 2)) n h y' x
              ∂(additiveSampleMeasure n σ f)) ^ 2
            ∂(additiveSampleMeasure n σ f) ≤ q₂ * σ ^ 2 / ((n : ℝ) * h)) ∧
      (∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        0 < min 1 (max ((n : ℝ) ^ (-2 * (3 / 2 : ℝ)))
            ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ)) ^
              (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))) ∧
          ENNReal.ofReal (c * min 1 (max ((n : ℝ) ^ (-2 * (3 / 2 : ℝ)))
              ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ)) ^
                (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1))))) ≤
            additiveMinimaxRiskL2 n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1 ∧
          additiveMinimaxRiskL2 n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1 ≤
            ENNReal.ofReal (C * min 1 (max ((n : ℝ) ^ (-2 * (3 / 2 : ℝ)))
              ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ)) ^
                (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))))) ∧
      ((fun n : ℕ ↦
          (additiveMinimaxRiskL2 n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1).toReal)
        =Θ[Filter.atTop]
        (fun n : ℕ ↦ min 1 (max ((n : ℝ) ^ (-2 * (3 / 2 : ℝ)))
          ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ)) ^
            (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))))) := by
  have hh₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hh₁ : (1 / 4 : ℝ) < 1 := by norm_num
  have hβ : (0 : ℝ) < 3 / 2 := by norm_num
  have hL : (0 : ℝ) < 1 := by norm_num
  obtain ⟨c, hc, C, hC, hunif⟩ := additiveMinimaxRiskL2_uniform_bounds hh₀ hh₁ hβ hL
  refine ⟨hh₀, hh₁, hβ, hL, linearHolderWitness_mem_boundedHolderClass,
    additiveLpe_bias_var_bounds hβ, ⟨c, hc, C, hC, fun n hn ↦ ?_⟩,
    additiveMinimaxRiskL2_isTheta hh₀ hh₁ hβ hL (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ))⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_nn : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hn_pos.le _
  have hr_pos : 0 < min 1 (max ((n : ℝ) ^ (-2 * (3 / 2 : ℝ)))
      ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / (n : ℝ)) ^
        (2 * (3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))) :=
    lt_min zero_lt_one (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (le_max_left _ _))
  exact ⟨hr_pos, hunif n hn _ hσ_nn⟩

end Witnesses

end Papers.arxiv_2409_16585

end
