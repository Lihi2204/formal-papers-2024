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

public import PaperLib.InformationTheory.Coding.BinaryGilbertVarshamov
public import PaperLib.Probability.GaussianTail.WeightedChiSquared
public import PaperLib.Statistics.HighDimensional.LikelihoodFano
public import PaperLib.Statistics.Nonparametric.LocalPolynomial
public import Papers.arxiv_2409_16585.ClassicalAdditiveLInfty
public import Papers.arxiv_2409_16585.SpeckleLowerLInfty
public import Papers.arxiv_2409_16585.SpeckleUpperL2

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Speckle vs. Additive Regime Comparisons, Scaling Equivalence, and Model Identifiability

Formalizes the three-regime asymptotic comparison between speckle and classical additive minimax
risks (`L88`, `L258–273`, `L302`), the general speckle variance-scaling minimax equivalence
(`\label{remark: scaling}`, `L130–137`), the positivity and sign-identifiability analysis of
Appendix A (`\label{app:model_justification}`, `L1573–1598`), and paper-namespace bridges for the
weighted chi-squared, Gilbert–Varshamov, Tsybakov Fano, and local-polynomial weight propositions
from `arXiv:2409.16585` (`ex_article_ReviewPhase2.tex`).

## Main declarations

* General speckle variance scaling (`\label{remark: scaling}`, `L130–137`):
  `generalSpeckleVariance`, `generalSpeckleSampleMeasure`, `generalSpeckleMinimaxRiskL2`,
  `generalSpeckleMinimaxRiskLInf`, `map_generalSpeckleGenerator_pi_gaussianReal`,
  `map_div_generalSpeckleSampleMeasure_eq_speckleSampleMeasure`,
  `map_mul_speckleSampleMeasure_eq_generalSpeckleSampleMeasure`,
  `generalSpeckleMinimaxRiskL2_eq_speckleMinimaxRiskL2`,
  `generalSpeckleMinimaxRiskLInf_eq_speckleMinimaxRiskLInf`.
* Sign non-identifiability without positivity (`\label{app:model_justification}`, `L1573–1598`):
  `speckleSampleMeasure_eq_of_abs_eq`, `speckleSampleMeasure_neg`, `speckleSampleMeasure_abs`,
  `sub_half_mem_holderClass_of_one_lt`, `abs_sub_half_notMem_holderClass_of_one_lt`,
  `speckleSampleMeasure_sub_half_eq_abs_sub_half`, `speckle_nonidentifiability_sub_half_l2_lower`.
* Paper-namespace auxiliary propositions: `laurentMassart_chiSq_strict_tails`,
  `laurentMassart_chiSq_weak_tails`, `exists_gv_hypercube_family_eighth`,
  `tsybakov_fano_likelihoodRatio_lower`, `localPolynomial_rectWeight_properties`.
* Speckle vs. additive noise regimes (`L88`, `L258–273`, `L302`):
  `speckleMinimaxRiskL2_isTheta_of_strong_noise`,
  `additiveMinimaxRiskL2_isTheta_of_strong_noise`,
  `additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_strong_noise`,
  `speckleMinimaxRiskLInf_isTheta_of_strong_noise`,
  `additiveMinimaxRiskLInf_isTheta_of_strong_noise`,
  `additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_strong_noise`,
  `speckleMinimaxRiskL2_isTheta_of_bounded_noise`,
  `additiveMinimaxRiskL2_isTheta_of_medium_noise`,
  `speckleMinimaxRiskL2_isTheta_additiveMinimaxRiskL2_of_medium_noise`,
  `speckleMinimaxRiskLInf_isTheta_of_bounded_noise`,
  `additiveMinimaxRiskLInf_isTheta_of_medium_noise`,
  `speckleMinimaxRiskLInf_isTheta_additiveMinimaxRiskLInf_of_medium_noise`,
  `speckleMinimaxRiskL2_isTheta_of_weak_noise`,
  `speckleMinimaxRiskL2_isTheta_zero_of_weak_noise`,
  `additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_weak_noise`,
  `speckleMinimaxRiskLInf_isTheta_of_weak_noise`,
  `speckleMinimaxRiskLInf_isTheta_zero_of_weak_noise`,
  `additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_weak_noise`,
  `speckle_vs_additive_regimes_nonvacuity_witness`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_16585

/-! ### 1. General Speckle Variance Scaling (`\label{remark: scaling}`, `L130–137`) -/

section GeneralSpeckleScaling

/-- Coordinate-wise variance `f(i / n)^2 * σ_ξ^2 + σ_n^2` of the general speckle observation
`Y_i = f(i / n) ξ_i + τ_i` with `ξ_i ~ N(0, σ_ξ^2)` and `τ_i ~ N(0, σ_n^2)`. -/
def generalSpeckleVariance (n : ℕ) (σ_ξ σ_n : ℝ) (f : ℝ → ℝ) (i : Fin n) : ℝ≥0 :=
  NNReal.mk (f (gridPoint n i) ^ 2 * σ_ξ ^ 2 + σ_n ^ 2) (by positivity)

/-- Definitional unfolding of `generalSpeckleVariance`. -/
theorem generalSpeckleVariance_def (n : ℕ) (σ_ξ σ_n : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    generalSpeckleVariance n σ_ξ σ_n f i =
      NNReal.mk (f (gridPoint n i) ^ 2 * σ_ξ ^ 2 + σ_n ^ 2) (by positivity) := rfl

/-- Real coercion of `generalSpeckleVariance`. -/
@[simp, grind =]
theorem coe_generalSpeckleVariance (n : ℕ) (σ_ξ σ_n : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    (generalSpeckleVariance n σ_ξ σ_n f i : ℝ) =
      f (gridPoint n i) ^ 2 * σ_ξ ^ 2 + σ_n ^ 2 := rfl

/-- At unit speckle scale `σ_ξ = 1`, `generalSpeckleVariance` agrees with `speckleVariance`. -/
@[simp]
theorem generalSpeckleVariance_one (n : ℕ) (σ_n : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    generalSpeckleVariance n 1 σ_n f i = speckleVariance n σ_n f i :=
  NNReal.coe_injective (by simp)

/-- Product Gaussian law `⨂_{i=1}^n N(0, f(i / n)^2 σ_ξ^2 + σ_n^2)` of general speckle
observations `Y_i = f(i / n) ξ_i + τ_i`. -/
def generalSpeckleSampleMeasure (n : ℕ) (σ_ξ σ_n : ℝ) (f : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (generalSpeckleVariance n σ_ξ σ_n f i)

/-- Definitional unfolding of `generalSpeckleSampleMeasure`. -/
theorem generalSpeckleSampleMeasure_def (n : ℕ) (σ_ξ σ_n : ℝ) (f : ℝ → ℝ) :
    generalSpeckleSampleMeasure n σ_ξ σ_n f =
      Measure.pi fun i ↦ gaussianReal 0 (generalSpeckleVariance n σ_ξ σ_n f i) := rfl

/-- `generalSpeckleSampleMeasure n σ_ξ σ_n f` is a probability measure. -/
instance instIsProbabilityMeasureGeneralSpeckleSampleMeasure (n : ℕ) (σ_ξ σ_n : ℝ) (f : ℝ → ℝ) :
    IsProbabilityMeasure (generalSpeckleSampleMeasure n σ_ξ σ_n f) := by
  rw [generalSpeckleSampleMeasure_def]; infer_instance

/-- Generative law equivalence for general speckle noise `Y_i = f(i / n) ξ_i + τ_i` with
`ξ_i ~ N(0, σ_ξ^2)` and `τ_i ~ N(0, σ_n^2)`. -/
theorem map_generalSpeckleGenerator_pi_gaussianReal (n : ℕ) (σ_ξ σ_n : ℝ) (f : ℝ → ℝ) :
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ_ξ ^ 2) (sq_nonneg σ_ξ))).prod
        (Measure.pi fun _ : Fin n ↦
          gaussianReal 0 (NNReal.mk (σ_n ^ 2) (sq_nonneg σ_n)))).map
      (fun p i ↦ f (gridPoint n i) * p.1 i + p.2 i) =
      generalSpeckleSampleMeasure n σ_ξ σ_n f := by
  let v_ξ := NNReal.mk (σ_ξ ^ 2) (sq_nonneg σ_ξ)
  let v_n := NNReal.mk (σ_n ^ 2) (sq_nonneg σ_n)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let g : Fin n → ℝ × ℝ → ℝ := fun i q ↦ f (gridPoint n i) * q.1 + q.2
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      fun i ↦ f (gridPoint n i) * p.1 i + p.2 i) := measurable_pi_iff.mpr fun i ↦
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ ↦ gaussianReal 0 v_ξ) (fun _ ↦ gaussianReal 0 v_n)).map_eq,
    Measure.map_map hm e.measurable]
  change (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 v_ξ).prod (gaussianReal 0 v_n)).map
    (fun z i ↦ g i (z i)) = generalSpeckleSampleMeasure n σ_ξ σ_n f
  rw [Measure.pi_map_pi (f := g) (fun _ ↦ ((measurable_const.mul measurable_fst).add
    measurable_snd).aemeasurable), generalSpeckleSampleMeasure_def]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [show g i = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (f (gridPoint n i) * ·) id from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id]
  change ((gaussianReal 0 v_ξ).map (f (gridPoint n i) * ·)) ∗ (gaussianReal 0 v_n) =
    gaussianReal 0 (generalSpeckleVariance n σ_ξ σ_n f i)
  rw [gaussianReal_map_const_mul, mul_zero, gaussianReal_conv_gaussianReal, zero_add]
  exact congrArg (gaussianReal 0) (NNReal.coe_injective
    (by simp [v_ξ, v_n, coe_generalSpeckleVariance]))

/-- Dividing coordinates by `σ_ξ > 0` pushes `generalSpeckleSampleMeasure n σ_ξ σ_n f` forward
to `speckleSampleMeasure n (σ_n / σ_ξ) f`. -/
theorem map_div_generalSpeckleSampleMeasure_eq_speckleSampleMeasure (n : ℕ) {σ_ξ : ℝ}
    (hσ_ξ : 0 < σ_ξ) (σ_n : ℝ) (f : ℝ → ℝ) :
    (generalSpeckleSampleMeasure n σ_ξ σ_n f).map (fun y i ↦ y i / σ_ξ) =
      speckleSampleMeasure n (σ_n / σ_ξ) f := by
  rw [generalSpeckleSampleMeasure_def, speckleSampleMeasure_def,
    show (fun y : Fin n → ℝ ↦ fun i ↦ y i / σ_ξ) = fun y i ↦ σ_ξ⁻¹ * y i by
      ext y i; rw [div_eq_inv_mul],
    Measure.pi_map_pi (f := fun _ x ↦ σ_ξ⁻¹ * x) (fun _ ↦ by fun_prop)]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [gaussianReal_map_const_mul, mul_zero]
  refine congrArg (gaussianReal 0) (NNReal.coe_injective ?_)
  push_cast
  rw [coe_generalSpeckleVariance, coe_speckleVariance]
  field_simp [hσ_ξ.ne']

/-- Multiplying coordinates by `σ_ξ > 0` pushes `speckleSampleMeasure n (σ_n / σ_ξ) f` forward
to `generalSpeckleSampleMeasure n σ_ξ σ_n f`. -/
theorem map_mul_speckleSampleMeasure_eq_generalSpeckleSampleMeasure (n : ℕ) {σ_ξ : ℝ}
    (hσ_ξ : 0 < σ_ξ) (σ_n : ℝ) (f : ℝ → ℝ) :
    (speckleSampleMeasure n (σ_n / σ_ξ) f).map (fun z i ↦ σ_ξ * z i) =
      generalSpeckleSampleMeasure n σ_ξ σ_n f := by
  rw [speckleSampleMeasure_def, generalSpeckleSampleMeasure_def,
    Measure.pi_map_pi (f := fun _ x ↦ σ_ξ * x) (fun _ ↦ by fun_prop)]
  refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [gaussianReal_map_const_mul, mul_zero]
  refine congrArg (gaussianReal 0) (NNReal.coe_injective ?_)
  push_cast
  rw [coe_speckleVariance, coe_generalSpeckleVariance]
  field_simp [hσ_ξ.ne']

/-- Minimax `L^2` risk under `generalSpeckleSampleMeasure n σ_ξ σ_n`. -/
def generalSpeckleMinimaxRiskL2 (n : ℕ) (σ_ξ σ_n h_low β L : ℝ) : ℝ≥0∞ :=
  ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)),
    ⨆ f ∈ boundedHolderClass h_low β L,
      l2RiskOnUnit (generalSpeckleSampleMeasure n σ_ξ σ_n f) νHat f

/-- Definitional unfolding of `generalSpeckleMinimaxRiskL2`. -/
theorem generalSpeckleMinimaxRiskL2_def (n : ℕ) (σ_ξ σ_n h_low β L : ℝ) :
    generalSpeckleMinimaxRiskL2 n σ_ξ σ_n h_low β L =
      ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)),
        ⨆ f ∈ boundedHolderClass h_low β L,
          l2RiskOnUnit (generalSpeckleSampleMeasure n σ_ξ σ_n f) νHat f := rfl

/-- Minimax `L^\infty` risk under `generalSpeckleSampleMeasure n σ_ξ σ_n`. -/
def generalSpeckleMinimaxRiskLInf (n : ℕ) (σ_ξ σ_n h_low β L : ℝ) : ℝ≥0∞ :=
  ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)),
    ⨆ f ∈ boundedHolderClass h_low β L,
      lInfRiskOnUnit (generalSpeckleSampleMeasure n σ_ξ σ_n f) νHat f

/-- Definitional unfolding of `generalSpeckleMinimaxRiskLInf`. -/
theorem generalSpeckleMinimaxRiskLInf_def (n : ℕ) (σ_ξ σ_n h_low β L : ℝ) :
    generalSpeckleMinimaxRiskLInf n σ_ξ σ_n h_low β L =
      ⨅ (νHat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry νHat)),
        ⨆ f ∈ boundedHolderClass h_low β L,
          lInfRiskOnUnit (generalSpeckleSampleMeasure n σ_ξ σ_n f) νHat f := rfl

private lemma measurable_l2LossOnUnit {n : ℕ} {νHat : (Fin n → ℝ) → ℝ → ℝ}
    (hν : Measurable (Function.uncurry νHat)) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun y : Fin n → ℝ ↦
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2) := by
  have hprod : Measurable fun p : (Fin n → ℝ) × ℝ ↦ ENNReal.ofReal ((νHat p.1 p.2 - f p.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hν.sub (hf.comp measurable_snd)).pow_const 2)
  exact hprod.lintegral_prod_right'

/-- **Exact `L^2` minimax risk equivalence (`\label{remark: scaling}`, `L130–137`)**: for any
known speckle scale `σ_ξ > 0`, estimating `f ∈ Σ_h(β, L)` under `Y_i = f(x_i) ξ_i + τ_i`
(`ξ_i ~ N(0, σ_ξ^2)`, `τ_i ~ N(0, σ_n^2)`) has the exact same minimax `L^2` risk as the unit-scale
speckle model with additive noise level `σ_n / σ_ξ`. -/
theorem generalSpeckleMinimaxRiskL2_eq_speckleMinimaxRiskL2 (n : ℕ) {σ_ξ : ℝ} (hσ_ξ : 0 < σ_ξ)
    (σ_n h_low β L : ℝ) :
    generalSpeckleMinimaxRiskL2 n σ_ξ σ_n h_low β L =
      speckleMinimaxRiskL2 n (σ_n / σ_ξ) h_low β L := by
  let S_div : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ y i / σ_ξ
  let S_mul : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ σ_ξ * z i
  have hS_div : Measurable S_div :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).mul measurable_const
  have hS_mul : Measurable S_mul :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun νHat hν ↦ ?_
    let νGen : (Fin n → ℝ) → ℝ → ℝ := fun y x ↦ νHat (S_div y) x
    have hνGen : Measurable (Function.uncurry νGen) := hν.comp (hS_div.prodMap measurable_id)
    refine iInf₂_le_of_le νGen hνGen (iSup₂_mono fun f hf ↦ le_of_eq ?_)
    have hfm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) :=
      hf.1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hl_eq : ∀ y : Fin n → ℝ,
        (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2)) =
          ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - hfm.mk f x) ^ 2) :=
      fun y ↦ lintegral_congr_ae (hfm.ae_eq_mk.mono fun x hx ↦ by simp [hx])
    have hloss_meas : Measurable fun z : Fin n → ℝ ↦
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat z x - f x) ^ 2) := by
      simp_rw [hl_eq]; exact measurable_l2LossOnUnit hν hfm.measurable_mk
    rw [l2RiskOnUnit_def, l2RiskOnUnit_def,
      ← map_div_generalSpeckleSampleMeasure_eq_speckleSampleMeasure n hσ_ξ σ_n f,
      lintegral_map hloss_meas hS_div]
  · refine le_iInf₂ fun νGen hνGen ↦ ?_
    let νHat : (Fin n → ℝ) → ℝ → ℝ := fun z x ↦ νGen (S_mul z) x
    have hν : Measurable (Function.uncurry νHat) := hνGen.comp (hS_mul.prodMap measurable_id)
    refine iInf₂_le_of_le νHat hν (iSup₂_mono fun f hf ↦ le_of_eq ?_)
    have hfm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) :=
      hf.1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hl_eq : ∀ y : Fin n → ℝ,
        (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νGen y x - f x) ^ 2)) =
          ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νGen y x - hfm.mk f x) ^ 2) :=
      fun y ↦ lintegral_congr_ae (hfm.ae_eq_mk.mono fun x hx ↦ by simp [hx])
    have hloss_meas : Measurable fun y : Fin n → ℝ ↦
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νGen y x - f x) ^ 2) := by
      simp_rw [hl_eq]; exact measurable_l2LossOnUnit hνGen hfm.measurable_mk
    rw [l2RiskOnUnit_def, l2RiskOnUnit_def,
      ← map_mul_speckleSampleMeasure_eq_generalSpeckleSampleMeasure n hσ_ξ σ_n f,
      lintegral_map hloss_meas hS_mul]

/-- **Exact `L^\infty` minimax risk equivalence (`\label{remark: scaling}`, `L130–137`)**: for any
known speckle scale `σ_ξ > 0`, estimating `f ∈ Σ_h(β, L)` under `Y_i = f(x_i) ξ_i + τ_i` has the
exact same minimax `L^\infty` risk as the unit-scale speckle model with additive noise `σ_n / σ_ξ`.
-/
theorem generalSpeckleMinimaxRiskLInf_eq_speckleMinimaxRiskLInf (n : ℕ) {σ_ξ : ℝ}
    (hσ_ξ : 0 < σ_ξ) (σ_n h_low β L : ℝ) :
    generalSpeckleMinimaxRiskLInf n σ_ξ σ_n h_low β L =
      speckleMinimaxRiskLInf n (σ_n / σ_ξ) h_low β L := by
  let S_div : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ y i / σ_ξ
  let S_mul : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ σ_ξ * z i
  have hS_div : Measurable S_div :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).mul measurable_const
  have hS_mul : Measurable S_mul :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun νHat hν ↦ ?_
    let νGen : (Fin n → ℝ) → ℝ → ℝ := fun y x ↦ νHat (S_div y) x
    have hνGen : Measurable (Function.uncurry νGen) := hν.comp (hS_div.prodMap measurable_id)
    refine iInf₂_le_of_le νGen hνGen (iSup₂_mono fun f hf ↦ le_of_eq ?_)
    have hfm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) :=
      hf.1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
    rw [lInfRiskOnUnit_def, lInfRiskOnUnit_def,
      ← map_div_generalSpeckleSampleMeasure_eq_speckleSampleMeasure n hσ_ξ σ_n f,
      lintegral_map (measurable_eLpNorm_restrict_Icc_of_ae hν hfm) hS_div]
  · refine le_iInf₂ fun νGen hνGen ↦ ?_
    let νHat : (Fin n → ℝ) → ℝ → ℝ := fun z x ↦ νGen (S_mul z) x
    have hν : Measurable (Function.uncurry νHat) := hνGen.comp (hS_mul.prodMap measurable_id)
    refine iInf₂_le_of_le νHat hν (iSup₂_mono fun f hf ↦ le_of_eq ?_)
    have hfm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) :=
      hf.1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
    rw [lInfRiskOnUnit_def, lInfRiskOnUnit_def,
      ← map_mul_speckleSampleMeasure_eq_generalSpeckleSampleMeasure n hσ_ξ σ_n f,
      lintegral_map (measurable_eLpNorm_restrict_Icc_of_ae hνGen hfm) hS_mul]

end GeneralSpeckleScaling

/-! ### 2. Sign Non-Identifiability Without Positivity -/

section SignIdentifiability

/-- Any two functions `f, g : ℝ → ℝ` with identical absolute values on the sampling grid induce
identical speckle observation laws `speckleSampleMeasure n σ f = speckleSampleMeasure n σ g`. -/
theorem speckleSampleMeasure_eq_of_abs_eq (n : ℕ) (σ : ℝ) {f g : ℝ → ℝ}
    (hfg : ∀ i : Fin n, |f (gridPoint n i)| = |g (gridPoint n i)|) :
    speckleSampleMeasure n σ f = speckleSampleMeasure n σ g := by
  rw [speckleSampleMeasure_def, speckleSampleMeasure_def]
  refine congrArg Measure.pi (funext fun i ↦ congrArg (gaussianReal 0) (NNReal.coe_injective ?_))
  simp only [coe_speckleVariance]
  rw [← sq_abs (f (gridPoint n i)), hfg i, sq_abs]

/-- **Sign non-identifiability (`L1579`)**: `-f` and `f` induce identical speckle sample laws. -/
@[simp]
theorem speckleSampleMeasure_neg (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    speckleSampleMeasure n σ (-f) = speckleSampleMeasure n σ f :=
  speckleSampleMeasure_eq_of_abs_eq n σ fun i ↦ by simp

/-- **Modulus non-identifiability (`L1579`)**: `|f|` and `f` induce identical speckle sample laws.
-/
@[simp]
theorem speckleSampleMeasure_abs (n : ℕ) (σ : ℝ) (f : ℝ → ℝ) :
    speckleSampleMeasure n σ (fun x ↦ |f x|) = speckleSampleMeasure n σ f :=
  speckleSampleMeasure_eq_of_abs_eq n σ fun _ ↦ abs_abs _

/-- For every smoothness `β > 1` and radius `L ≥ 0`, `x ↦ x - 1 / 2` belongs to `holderClass β L`
(`L1579–1580`). -/
theorem sub_half_mem_holderClass_of_one_lt {β L : ℝ} (hβ : 1 < β) (hL : 0 ≤ L) :
    (fun x : ℝ ↦ x - 1 / 2) ∈ holderClass β L := by
  have hk1 : 1 ≤ Real.holderOrder β := by
    have hceil : (2 : ℤ) ≤ Int.ceil β := by
      have hlt : (1 : ℤ) < Int.ceil β := Int.lt_ceil.mpr (by simpa using hβ)
      omega
    rw [Real.holderOrder_def]; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Real.holderOrder β ≠ 0)
  have hcd_k : ContDiff ℝ (Real.holderOrder β) (fun x : ℝ ↦ x - 1 / 2) :=
    contDiff_id.sub contDiff_const
  refine ⟨hcd_k.contDiffOn, fun x hx y hy ↦ ?_⟩
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [iteratedDerivWithin_eq_iteratedDeriv hU hcd_k.contDiffAt hx,
    iteratedDerivWithin_eq_iteratedDeriv hU hcd_k.contDiffAt hy, hm]
  have hconst : ∀ z : ℝ,
      iteratedDeriv (m + 1) (fun t : ℝ ↦ t - 1 / 2) z = if m = 0 then 1 else 0 := fun z ↦ by
    rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ t - 1 / 2) = fun _ : ℝ ↦ (1 : ℝ) by
      ext t; simp]
    cases m with
    | zero => simp
    | succ r => rw [iteratedDeriv_succ']; simp
  rw [hconst x, hconst y, sub_self, abs_zero]
  exact mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)

/-- For every smoothness `β > 1` and radius `L : ℝ`, `x ↦ |x - 1 / 2|` does not belong to
`holderClass β L` because it is non-differentiable at `1 / 2 ∈ (0, 1)` (`L1579–1580`). -/
theorem abs_sub_half_notMem_holderClass_of_one_lt {β : ℝ} (hβ : 1 < β) (L : ℝ) :
    (fun x : ℝ ↦ |x - 1 / 2|) ∉ holderClass β L := by
  intro h
  have hk1 : 1 ≤ Real.holderOrder β := by
    have hceil : (2 : ℤ) ≤ Int.ceil β := by
      have hlt : (1 : ℤ) < Int.ceil β := Int.lt_ceil.mpr (by simpa using hβ)
      omega
    rw [Real.holderOrder_def]; omega
  have hcd1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (fun x : ℝ ↦ |x - 1 / 2|) (Icc (0 : ℝ) 1) :=
    h.1.of_le (by exact_mod_cast hk1)
  have hdiffOn : DifferentiableOn ℝ (fun x : ℝ ↦ |x - 1 / 2|) (Icc (0 : ℝ) 1) :=
    hcd1.differentiableOn (by simp)
  have hdiffAt : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
    rw [zero_add]
    exact (hdiffOn (1 / 2) ⟨by norm_num, by norm_num⟩).differentiableAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    have hadd : DifferentiableAt ℝ (fun t : ℝ ↦ t + 1 / 2) 0 := by fun_prop
    simpa [Function.comp_def] using hdiffAt.comp (0 : ℝ) hadd
  exact not_differentiableAt_abs_zero hcomp

/-- Explicit Appendix A indistinguishability (`L1579–1580`): `x ↦ x - 1 / 2` and `x ↦ |x - 1 / 2|`
induce the exact same speckle sample distribution for all `n` and `σ`. -/
theorem speckleSampleMeasure_sub_half_eq_abs_sub_half (n : ℕ) (σ : ℝ) :
    speckleSampleMeasure n σ (fun x ↦ x - 1 / 2) =
      speckleSampleMeasure n σ (fun x ↦ |x - 1 / 2|) :=
  (speckleSampleMeasure_abs n σ (fun x ↦ x - 1 / 2)).symm

/-- **Non-vanishing minimax error without positivity (`L1579–1580`)**: because `f(x) = x - 1 / 2`
and `g(x) = |x - 1 / 2|` have identical speckle sample laws for all `n : ℕ` and `σ : ℝ`, every
jointly measurable estimator `νHat` incurs `L^2([0, 1])` risk at least `1 / 64` on one of them. -/
theorem speckle_nonidentifiability_sub_half_l2_lower (n : ℕ) (σ : ℝ)
    {νHat : (Fin n → ℝ) → ℝ → ℝ} (hν : Measurable (Function.uncurry νHat)) :
    ENNReal.ofReal (1 / 64) ≤
      max (l2RiskOnUnit (speckleSampleMeasure n σ (fun x ↦ x - 1 / 2)) νHat (fun x ↦ x - 1 / 2))
        (l2RiskOnUnit (speckleSampleMeasure n σ (fun x ↦ |x - 1 / 2|)) νHat
          (fun x ↦ |x - 1 / 2|)) := by
  let f : ℝ → ℝ := fun x ↦ x - 1 / 2
  let g : ℝ → ℝ := fun x ↦ |x - 1 / 2|
  let P : Measure (Fin n → ℝ) := speckleSampleMeasure n σ f
  have hPg : speckleSampleMeasure n σ g = P := (speckleSampleMeasure_abs n σ f)
  have hpoint : ∀ y : Fin n → ℝ, ENNReal.ofReal (1 / 16) ≤
      2 * (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2)) +
        2 * (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - g x) ^ 2)) := fun y ↦ by
    have hsub : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc le_rfl (by norm_num)
    have hquarter : ENNReal.ofReal (1 / 16) =
        ∫⁻ _x in Icc (0 : ℝ) (1 / 4), ENNReal.ofReal (1 / 4) := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    have hgf : ∫⁻ _x in Icc (0 : ℝ) (1 / 4), ENNReal.ofReal (1 / 4) ≤
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((g x - f x) ^ 2) :=
      (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
        rw [mem_Icc] at hx
        have habs : |x - 1 / 2| = -(x - 1 / 2) := abs_of_nonpos (by linarith [hx.2])
        dsimp [f, g]; rw [habs]; nlinarith [hx.2]).trans
        (lintegral_mono_set hsub)
    have htri : ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((g x - f x) ^ 2) ≤
        ∫⁻ x in Icc (0 : ℝ) 1,
          (ENNReal.ofReal (2 * (νHat y x - f x) ^ 2) +
            ENNReal.ofReal (2 * (νHat y x - g x) ^ 2)) :=
      lintegral_mono fun x ↦ by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (by nlinarith [sq_nonneg ((νHat y x - f x) + (νHat y x - g x))])
    have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal (2 * (νHat y x - f x) ^ 2) := by fun_prop
    have hmf : Measurable fun x : ℝ ↦ ENNReal.ofReal ((νHat y x - f x) ^ 2) := by fun_prop
    have hmg : Measurable fun x : ℝ ↦ ENNReal.ofReal ((νHat y x - g x) ^ 2) := by fun_prop
    rw [hquarter]
    refine hgf.trans (htri.trans (le_of_eq ?_))
    rw [lintegral_add_left hm1]
    simp_rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [lintegral_const_mul 2 hmf, lintegral_const_mul 2 hmg]
  have hLf : Measurable fun y : Fin n → ℝ ↦
      2 * ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2) :=
    measurable_const.mul (measurable_l2LossOnUnit hν (by fun_prop))
  have hint := lintegral_mono (μ := P) hpoint
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left hLf,
    lintegral_const_mul _ (measurable_l2LossOnUnit hν (by fun_prop)),
    lintegral_const_mul _ (measurable_l2LossOnUnit hν (by fun_prop)),
    ← l2RiskOnUnit_def, ← l2RiskOnUnit_def] at hint
  set Rf := l2RiskOnUnit (speckleSampleMeasure n σ f) νHat f
  set Rg := l2RiskOnUnit (speckleSampleMeasure n σ g) νHat g
  have hg_eq : l2RiskOnUnit P νHat g = Rg := by dsimp [Rg]; rw [hPg]
  rw [hg_eq] at hint
  have h4 : 2 * Rf + 2 * Rg ≤ 4 * max Rf Rg := by
    calc 2 * Rf + 2 * Rg ≤ 2 * max Rf Rg + 2 * max Rf Rg :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)
      _ = 4 * max Rf Rg := by rw [← add_mul]; norm_num
  have h16 : ENNReal.ofReal (1 / 16) = 4 * ENNReal.ofReal (1 / 64) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h16] at hint
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp (hint.trans h4)

end SignIdentifiability

/-! ### 3. Paper-Namespace Auxiliary Lemmas -/

section AuxiliaryBridges

-- Source correspondence: \label{lM} (L392–399).
/-- **Laurent–Massart weighted chi-squared strict tail bounds (`\label{lM}`, `L392–399`)**: for
mutually independent standard Gaussian variables `Z_1, ..., Z_n`, nonnegative weights
`a : Fin n → ℝ`, and all `t ≥ 0`, both strict upper and lower exponential tail inequalities hold
unconditionally (including `a = 0`). -/
theorem laurentMassart_chiSq_strict_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : Fin n → ℝ) (ha : ∀ i : Fin n, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i : Fin n, a i ^ 2) * √t + 2 * ‖a‖ * t <
        (∑ i : Fin n, a i * Z i ω ^ 2) - ∑ i : Fin n, a i} ≤ Real.exp (-t) ∧
      P.real {ω | (∑ i : Fin n, a i * Z i ω ^ 2) - ∑ i : Fin n, a i <
        -2 * √(∑ i : Fin n, a i ^ 2) * √t} ≤ Real.exp (-t) :=
  ⟨hindep.measureReal_sum_mul_sq_sub_gt_norm_gaussianReal_le hZ a ha ht,
    hindep.measureReal_sum_mul_sq_sub_lt_gaussianReal_le hZ a Finset.univ (fun i _ ↦ ha i) ht⟩

-- Source correspondence: \label{lM} (L392–399).
/-- **Laurent–Massart weighted chi-squared weak tail bounds (`\label{lM}`, `L392–399`)**: when
`a : Fin n → ℝ` is nonnegative and not identically zero (`0 < ∑ i, a i ^ 2`), both weak (`≥` and
`≤`) centered tail bounds hold for all `t ≥ 0`. -/
theorem laurentMassart_chiSq_weak_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : Fin n → ℝ) (ha : ∀ i : Fin n, 0 ≤ a i) (ha_pos : 0 < ∑ i : Fin n, a i ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i : Fin n, a i ^ 2) * √t + 2 * ‖a‖ * t ≤
        (∑ i : Fin n, a i * Z i ω ^ 2) - ∑ i : Fin n, a i} ≤ Real.exp (-t) ∧
      P.real {ω | (∑ i : Fin n, a i * Z i ω ^ 2) - ∑ i : Fin n, a i ≤
        -2 * √(∑ i : Fin n, a i ^ 2) * √t} ≤ Real.exp (-t) :=
  ⟨hindep.measureReal_sum_mul_sq_sub_ge_norm_gaussianReal_le hZ a ha ha_pos ht,
    hindep.measureReal_sum_mul_sq_sub_le_gaussianReal_le hZ a Finset.univ (fun i _ ↦ ha i)
      ha_pos ht⟩

-- Source correspondence: \label{GV} (L424–428).
/-- **Varshamov–Gilbert binary hypercube packing at distance `m / 8` (`\label{GV}`, `L424–428`)**:
for `8 ≤ m`, there exist `M ≥ 2` with `2 ^ (m / 8) ≤ M` and `ω : Fin (M + 1) → (Fin m → ZMod 2)`
with `ω 0 = 0`, Hamming weights `≥ m / 8` for `j ≠ 0`, and pairwise Hamming distances `≥ m / 8`
for all `j ≠ k`. -/
theorem exists_gv_hypercube_family_eighth {m : ℕ} (hm : 8 ≤ m) :
    ∃ (M : ℕ) (ω : Fin (M + 1) → (Fin m → ZMod 2)),
      2 ≤ M ∧ (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (M : ℝ) ∧ ω 0 = 0 ∧
      (∀ j : Fin (M + 1), j ≠ 0 → (m : ℝ) / 8 ≤ (hammingNorm (ω j) : ℝ)) ∧
      (∀ j k : Fin (M + 1), j ≠ k → (m : ℝ) / 8 ≤ (hammingDist (ω j) (ω k) : ℝ)) := by
  obtain ⟨M, ω', hM2, hMcard, _, hnorm', hdist'⟩ :=
    InformationTheory.exists_binary_gilbert_varshamov_indexed_zmod_two hm
  refine ⟨M, Fin.cons 0 ω', hM2, hMcard, rfl, fun j hj ↦ ?_, fun j k hjk ↦ ?_⟩
  · cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ j' => simpa [Fin.cons_succ] using hnorm' j'
  · cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact absurd rfl hjk
      | succ k' => simpa [Fin.cons_zero, Fin.cons_succ, hammingDist_zero_left] using hnorm' k'
    | succ j' =>
      cases k using Fin.cases with
      | zero => simpa [Fin.cons_zero, Fin.cons_succ, hammingDist_zero_right] using hnorm' j'
      | succ k' =>
        simpa [Fin.cons_succ] using hdist' j' k' fun h ↦ hjk (congrArg Fin.succ h)

-- Source correspondence: \label{thm1} (L601–608).
/-- **Tsybakov likelihood-ratio Fano minimax lower bound (`\label{thm1}`, `L601–608`)**: for
`1 ≤ m`, `m + 1` hypotheses `θ : Fin (m + 1) → Θ` in a `PseudoMetricSpace` separated by `2 * s`,
exponents `lamj j < lam < 1`, and likelihood-ratio lower tail
`pStar < P_{θ_{j+1}}((dP_{θ_0} / dP_{θ_{j+1}}) > m^{-lamj j})`, every estimator `νHat : X → Θ`
with measurable distances satisfies both the sharp lower bound
`m ^ (1 - lam) / (1 + m ^ (1 - lam)) * pStar` and `pStar / 2` on worst-case miss probability. -/
theorem tsybakov_fano_likelihoodRatio_lower {X Θ : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Θ] {m : ℕ} (hm : 1 ≤ m)
    {P : Fin (m + 1) → Measure X} [∀ j, IsProbabilityMeasure (P j)]
    {θ : Fin (m + 1) → Θ} {s : ℝ}
    (hsep : ∀ j k : Fin (m + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k))
    {lam : ℝ} (hlam : lam < 1) {lamj : Fin m → ℝ} (hlamj : ∀ j : Fin m, lamj j < lam)
    {pStar : ℝ}
    (hpStar : ∀ j : Fin m, pStar <
      (P j.succ).real {x | ENNReal.ofReal ((m : ℝ) ^ (-lamj j)) < (P 0).rnDeriv (P j.succ) x})
    (νHat : X → Θ) (hmeas : ∀ j : Fin (m + 1), Measurable fun x ↦ dist (νHat x) (θ j)) :
    (m : ℝ) ^ (1 - lam) / (1 + (m : ℝ) ^ (1 - lam)) * pStar ≤
        (⨆ j : Fin (m + 1), (P j).real {x : X | s ≤ dist (νHat x) (θ j)}) ∧
      pStar / 2 ≤ ⨆ j : Fin (m + 1), (P j).real {x : X | s ≤ dist (νHat x) (θ j)} :=
  ⟨PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_miss_ge_sharp hm hsep
      (fun j ↦ (hlamj j).le) (fun j ↦ (hpStar j).le) νHat hmeas,
    PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_miss_ge hm hsep hlam hlamj hpStar
      νHat hmeas⟩

-- Source correspondence: \label{basic properties of W} (L1026–1036).
/-- **Properties 1–4 of the normalized rectangular local-polynomial weights
(`\label{basic properties of W}`, `L1026–1036`)**: for every polynomial degree `k : ℕ`, there exist
positive constants `c_k, λ_0, C_*, C_W > 0` depending only on `k` such that whenever `1 ≤ n`,
`0 < h ≤ 1 / 2`, `c_k ≤ n * h`, and `x ∈ [0, 1]`:
(1) `∑ i, W_{ni}^*(x) = 1` and `∑ i, (gridPoint n i - x)^r W_{ni}^*(x) = 0` for `1 ≤ r ≤ k`;
(2) `|W_{ni}^*(x)| ≤ C_W / (n * h)` for all `i : Fin n`;
(3) `∑ i, |W_{ni}^*(x)| ≤ C_W`;
(4) `B_{nx}` is positive definite with `λ_0 ‖v‖_2^2 ≤ v^T B_{nx} v` and
`‖B_{nx}^{-1} v‖_2 ≤ C_* ‖v‖_2`. -/
theorem localPolynomial_rectWeight_properties (k : ℕ) :
    ∃ (c_k lam_0 C_star C_W : ℝ), 0 < c_k ∧ 0 < lam_0 ∧ 0 < C_star ∧ 0 < C_W ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {h x : ℝ}, 0 < h → h ≤ 1 / 2 → c_k ≤ (n : ℝ) * h →
        x ∈ Icc (0 : ℝ) 1 →
        (∑ i : Fin n, equispacedRectWeight k n h x i = 1) ∧
        (∀ r : ℕ, 1 ≤ r → r ≤ k →
          ∑ i : Fin n, (gridPoint n i - x) ^ r * equispacedRectWeight k n h x i = 0) ∧
        (∀ i : Fin n, |equispacedRectWeight k n h x i| ≤ C_W / ((n : ℝ) * h)) ∧
        (∑ i : Fin n, |equispacedRectWeight k n h x i| ≤ C_W) ∧
        (equispacedRectGramMatrix k n h x).PosDef ∧
        (∀ v : Fin (k + 1) → ℝ,
          lam_0 * ∑ r : Fin (k + 1), v r ^ 2 ≤
            v ⬝ᵥ (equispacedRectGramMatrix k n h x *ᵥ v)) ∧
        (∀ v : Fin (k + 1) → ℝ,
          √(∑ r : Fin (k + 1), ((equispacedRectGramMatrix k n h x)⁻¹ *ᵥ v) r ^ 2) ≤
            C_star * √(∑ r : Fin (k + 1), v r ^ 2)) := by
  refine ⟨lpeMinEffectiveSample k, lpeEigenLower k, (lpeEigenLower k)⁻¹, lpeWeightBound k,
    lpeMinEffectiveSample_pos k, lpeEigenLower_pos k, inv_pos.mpr (lpeEigenLower_pos k),
    lpeWeightBound_pos k, fun {n} hn {h x} hh0 hh1 hnh hx ↦ ?_⟩
  refine ⟨sum_equispacedRectWeight_eq_one hn hh0 hh1 hnh hx,
    fun r hr1 hrk ↦ ?_,
    fun i ↦ abs_equispacedRectWeight_le hn hh0 hh1 hnh hx i,
    sum_abs_equispacedRectWeight_le hn hh0 hh1 hnh hx,
    equispacedRectGramMatrix_posDef hn hh0 hh1 hnh hx,
    fun v ↦ lpeEigenLower_mul_sum_sq_le_dotProduct_mulVec hn hh0 hh1 hnh hx v,
    fun v ↦ ?_⟩
  · simp_rw [gridPoint_eq_lpeGridPoint]
    exact sum_sub_pow_mul_equispacedRectWeight_eq_zero hn hh0 hh1 hnh hx hr1 hrk
  · have hsq := sum_inv_mulVec_sq_le hn hh0 hh1 hnh hx v
    have hlam_nn : 0 ≤ (lpeEigenLower k)⁻¹ := (inv_pos.mpr (lpeEigenLower_pos k)).le
    have hsum_nn : 0 ≤ ∑ r : Fin (k + 1), v r ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_nn])

end AuxiliaryBridges

/-! ### 4. Speckle vs. Classical Additive Noise Regimes (`L88`, `L258–273`, `L302`) -/

section RegimeComparisons

private lemma eventually_one_le_abs_of_isLittleO {σ : ℕ → ℝ}
    (hσ : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ |σ n| := by
  filter_upwards [hσ.bound zero_lt_one] with n hn
  simpa using hn

private lemma tendsto_inv_abs_zero_of_isLittleO {σ : ℕ → ℝ}
    (hσ : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ) :
    Tendsto (fun n : ℕ ↦ |σ n|⁻¹) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hσ.bound (half_pos hε), eventually_one_le_abs_of_isLittleO hσ] with n hn h1
  have hpos : 0 < |σ n| := zero_lt_one.trans_le h1
  simp only [norm_one, Real.norm_eq_abs] at hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)]
  have hle : |σ n|⁻¹ ≤ ε / 2 := (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)
  linarith

private lemma tendsto_rpow_zero_of_tendsto_zero {u : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hu : Tendsto u Filter.atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ u n ^ p) Filter.atTop (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hu
  simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using h

private lemma isTheta_min_one_of_eventually_le {r : ℕ → ℝ} {B : ℝ} (hB1 : 1 ≤ B)
    (hnn : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ r n) (hle : ∀ᶠ n : ℕ in Filter.atTop, r n ≤ B) :
    (fun n : ℕ ↦ min 1 (r n)) =Θ[Filter.atTop] r := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound B ?_⟩
  · filter_upwards [hnn] with n hn
    rw [Real.norm_of_nonneg (le_min zero_le_one hn), Real.norm_of_nonneg hn, one_mul]
    exact min_le_right 1 (r n)
  · filter_upwards [hnn, hle] with n hn hrB
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (le_min zero_le_one hn)]
    rcases le_total (r n) 1 with hr1 | hr1
    · rw [min_eq_right hr1]; nlinarith
    · rw [min_eq_left hr1]; linarith

private lemma rpow_neg_two_mul_le_div_rpow {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 1 ≤ s) :
    (n : ℝ) ^ (-2 * β) ≤ (s / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hexp_le : -2 * β ≤ -(2 * β / (2 * β + 1)) := by
    have hden : 1 ≤ 2 * β + 1 := by linarith
    have hdiv : 2 * β / (2 * β + 1) ≤ 2 * β := div_le_self (by positivity) hden
    linarith
  calc (n : ℝ) ^ (-2 * β)
      ≤ (n : ℝ) ^ (-(2 * β / (2 * β + 1))) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    _ = (1 / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
        rw [one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
    _ ≤ (s / (n : ℝ)) ^ (2 * β / (2 * β + 1)) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hs hn_pos.le) (by positivity)

private lemma eventually_one_le_log_natCast : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he3 : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by positivity)).mpr he3

private lemma rpow_neg_le_log_div_rpow {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n)
    (hlog : 1 ≤ Real.log (n : ℝ)) {s : ℝ} (hs : 1 ≤ s) :
    (n : ℝ) ^ (-β) ≤ (s * Real.log (n : ℝ) / (n : ℝ)) ^ (β / (2 * β + 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hexp_le : -β ≤ -(β / (2 * β + 1)) := by
    have hdiv : β / (2 * β + 1) ≤ β := div_le_self hβ.le (by linarith)
    linarith
  have hprod1 : 1 ≤ s * Real.log (n : ℝ) := by nlinarith
  calc (n : ℝ) ^ (-β)
      ≤ (n : ℝ) ^ (-(β / (2 * β + 1))) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    _ = (1 / (n : ℝ)) ^ (β / (2 * β + 1)) := by
        rw [one_div, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
    _ ≤ (s * Real.log (n : ℝ) / (n : ℝ)) ^ (β / (2 * β + 1)) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hprod1 hn_pos.le)
          (by positivity)

-- Source correspondence: Section 2.1, Regime (i) (L259–261).
/-- **Strong-noise `L^2` speckle rate (`L259–260`)**: when `1 =o[atTop] σ` and `σ^4 =O[atTop] n`,
`(speckleMinimaxRiskL2 n (σ n) h_low β L).toReal =Θ[atTop] (σ n ^ 4 / n) ^ (2β / (2β + 1))`. -/
theorem speckleMinimaxRiskL2_isTheta_of_strong_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ)
    (hO : (fun n : ℕ ↦ σ n ^ 4) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (σ n ^ 4 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) := by
  have hbase := speckleMinimaxRiskL2_isTheta hh0 hh1 hβ hL σ
  obtain ⟨C, hC_pos, hC⟩ := hO.exists_pos
  set α : ℝ := 2 * β / (2 * β + 1)
  have hα_pos : 0 < α := by positivity
  set B : ℝ := (max 1 C) ^ α
  have hB1 : 1 ≤ B := Real.one_le_rpow (le_max_left 1 C) hα_pos.le
  have hmax_eq : (fun n : ℕ ↦ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ α)) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ min 1 ((σ n ^ 4 / (n : ℝ)) ^ α) := by
    filter_upwards [eventually_one_le_abs_of_isLittleO hstrong] with n hn
    have h4 : 1 ≤ σ n ^ 4 := by
      have hsq : 1 ≤ σ n ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith
    simp [max_eq_right h4]
  have hmin_theta : (fun n : ℕ ↦ min 1 ((σ n ^ 4 / (n : ℝ)) ^ α)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (σ n ^ 4 / (n : ℝ)) ^ α) := by
    refine isTheta_min_one_of_eventually_le hB1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact Real.rpow_nonneg (by positivity) _
    · filter_upwards [eventually_ge_atTop 1, hC.bound] with n hn hCn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hn_pos.le] at hCn
      have hdiv : σ n ^ 4 / (n : ℝ) ≤ max 1 C :=
        ((div_le_iff₀ hn_pos).mpr hCn).trans (le_max_right 1 C)
      exact Real.rpow_le_rpow (by positivity) hdiv hα_pos.le
  exact (hbase.trans hmax_eq.isTheta).trans hmin_theta

-- Source correspondence: Section 2.1, Regime (i) (L259–261).
/-- **Strong-noise `L^2` classical additive rate (`L259–260`)**: when `1 =o[atTop] σ` and
`σ^2 =O[atTop] n`, `(additiveMinimaxRiskL2 n (σ n) h_low β L).toReal =Θ[atTop]
(σ n ^ 2 / n) ^ (2β / (2β + 1))`. -/
theorem additiveMinimaxRiskL2_isTheta_of_strong_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ)
    (hO : (fun n : ℕ ↦ σ n ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (σ n ^ 2 / (n : ℝ)) ^ (2 * β / (2 * β + 1))) := by
  have hbase := additiveMinimaxRiskL2_isTheta hh0 hh1 hβ hL σ
  obtain ⟨C, _, hC⟩ := hO.exists_pos
  set α : ℝ := 2 * β / (2 * β + 1)
  have hα_pos : 0 < α := by positivity
  set B : ℝ := (max 1 C) ^ α
  have hB1 : 1 ≤ B := Real.one_le_rpow (le_max_left 1 C) hα_pos.le
  have hmax_eq : (fun n : ℕ ↦ min 1 (max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α)))
      =ᶠ[Filter.atTop] fun n : ℕ ↦ min 1 ((σ n ^ 2 / (n : ℝ)) ^ α) := by
    filter_upwards [eventually_ge_atTop 1, eventually_one_le_abs_of_isLittleO hstrong] with n hn hs
    have hsq : 1 ≤ σ n ^ 2 := by rw [← sq_abs]; nlinarith
    rw [max_eq_right (rpow_neg_two_mul_le_div_rpow hβ hn hsq)]
  have hmin_theta : (fun n : ℕ ↦ min 1 ((σ n ^ 2 / (n : ℝ)) ^ α)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (σ n ^ 2 / (n : ℝ)) ^ α) := by
    refine isTheta_min_one_of_eventually_le hB1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact Real.rpow_nonneg (by positivity) _
    · filter_upwards [eventually_ge_atTop 1, hC.bound] with n hn hCn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hn_pos.le] at hCn
      have hdiv : σ n ^ 2 / (n : ℝ) ≤ max 1 C :=
        ((div_le_iff₀ hn_pos).mpr hCn).trans (le_max_right 1 C)
      exact Real.rpow_le_rpow (by positivity) hdiv hα_pos.le
  exact (hbase.trans hmax_eq.isTheta).trans hmin_theta

-- Source correspondence: Section 2.1, Regime (i) (L261).
/-- **Strong-noise `L^2` gap (`L261`)**: whenever `1 =o[atTop] σ` and `σ^2 =o[atTop] n` (without
requiring `σ^4 = O(n)`), classical additive `L^2` risk is strictly smaller in order than speckle
`L^2` risk: `R̃_2 =o[atTop] R_2`. -/
theorem additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_strong_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ)
    (hsub : (fun n : ℕ ↦ σ n ^ 2) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal) =o[Filter.atTop]
      (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) := by
  have hadd := additiveMinimaxRiskL2_isTheta_of_strong_noise hh0 hh1 hβ hL hstrong hsub.isBigO
  have hsp := speckleMinimaxRiskL2_isTheta hh0 hh1 hβ hL σ
  set α : ℝ := 2 * β / (2 * β + 1)
  have hα_pos : 0 < α := by positivity
  have hlim1 : Tendsto (fun n : ℕ ↦ (σ n ^ 2 / (n : ℝ)) ^ α) Filter.atTop (𝓝 0) :=
    tendsto_rpow_zero_of_tendsto_zero hα_pos hsub.tendsto_div_nhds_zero
  have hlim2 : Tendsto (fun n : ℕ ↦ (|σ n|⁻¹) ^ (2 * α)) Filter.atTop (𝓝 0) :=
    tendsto_rpow_zero_of_tendsto_zero (by positivity) (tendsto_inv_abs_zero_of_isLittleO hstrong)
  have hmax_lim : Tendsto (fun n : ℕ ↦ max ((σ n ^ 2 / (n : ℝ)) ^ α) ((|σ n|⁻¹) ^ (2 * α)))
      Filter.atTop (𝓝 0) := by
    simpa using hlim1.max hlim2
  have hcore : (fun n : ℕ ↦ (σ n ^ 2 / (n : ℝ)) ^ α) =o[Filter.atTop]
      (fun n : ℕ ↦ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ α)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 1, eventually_one_le_abs_of_isLittleO hstrong,
      hmax_lim.eventually (gt_mem_nhds hc)] with n hn hs hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq1 : 1 ≤ σ n ^ 2 := by rw [← sq_abs]; nlinarith
    have h4 : 1 ≤ σ n ^ 4 := by nlinarith
    have hnum_nn : 0 ≤ (σ n ^ 2 / (n : ℝ)) ^ α := Real.rpow_nonneg (by positivity) _
    have hden_nn : 0 ≤ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ α) :=
      le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg hnum_nn, Real.norm_of_nonneg hden_nn, max_eq_right h4]
    rcases le_total 1 ((σ n ^ 4 / (n : ℝ)) ^ α) with hge1 | hle1
    · rw [min_eq_left hge1, mul_one]
      exact (le_max_left _ _).trans hlt.le
    · rw [min_eq_right hle1]
      have hprod : (σ n ^ 2 / (n : ℝ)) ^ α =
          ((|σ n|⁻¹) ^ (2 * α)) * ((σ n ^ 4 / (n : ℝ)) ^ α) := by
        have habs_pos : 0 < |σ n| := zero_lt_one.trans_le hs
        rw [Real.rpow_mul (inv_nonneg.mpr habs_pos.le),
          show ((|σ n|⁻¹) ^ (2 : ℝ)) = (σ n ^ 2)⁻¹ by rw [Real.rpow_two, inv_pow, sq_abs],
          ← Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) (by positivity)]
        congr 1; field_simp [habs_pos.ne', hn_pos.ne']
      rw [hprod]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlt.le)
        (Real.rpow_nonneg (by positivity) _)
  exact hadd.isBigO.trans_isLittleO (hcore.trans_isBigO hsp.symm.isBigO)

-- Source correspondence: Section 2.2, Regime (i) (L294–302).
/-- **Strong-noise `L^\infty` speckle rate (`L294–302`)**: under `1 =o[atTop] σ`, `0 < η`, and
`σ^4 =o[atTop] n ^ (1 - η)`, `(speckleMinimaxRiskLInf n (σ n) h_low β L).toReal =Θ[atTop]
(σ n ^ 4 * log n / n) ^ (β / (2β + 1))`. -/
theorem speckleMinimaxRiskLInf_isTheta_of_strong_noise {h_low β L η : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η)
    {σ : ℕ → ℝ} (hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ)
    (hσ : (fun n : ℕ ↦ σ n ^ 4) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (σ n ^ 4 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) := by
  refine (speckleMinimaxRiskLInf_isTheta hh0 hh1 hβ hL hη hσ).trans
    (Filter.EventuallyEq.isTheta ?_)
  filter_upwards [eventually_one_le_abs_of_isLittleO hstrong] with n hs
  have h4 : 1 ≤ σ n ^ 4 := by
    have hsq : 1 ≤ σ n ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith
  simp [max_eq_right h4]

-- Source correspondence: Section 2.2, Regime (i) (L184–193, L302).
/-- **Strong-noise `L^\infty` classical additive rate (`L184–193`, `L302`)**: under
`1 =o[atTop] σ`, `0 < η`, and `σ^2 =O[atTop] n ^ (1 - η)`,
`(additiveMinimaxRiskLInf n (σ n) h_low β L).toReal =Θ[atTop]
(σ n ^ 2 * log n / n) ^ (β / (2β + 1))`. -/
theorem additiveMinimaxRiskLInf_isTheta_of_strong_noise {h_low β L η : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η)
    {σ : ℕ → ℝ} (hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ)
    (hσ : (fun n : ℕ ↦ σ n ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (σ n ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) := by
  refine (additiveMinimaxRiskLInf_isTheta hh0 hh1 hβ hL hη hσ).trans
    (Filter.EventuallyEq.isTheta ?_)
  filter_upwards [eventually_ge_atTop 1, eventually_one_le_log_natCast,
    eventually_one_le_abs_of_isLittleO hstrong] with n hn hlog hs
  have hsq : 1 ≤ σ n ^ 2 := by rw [← sq_abs]; nlinarith
  exact max_eq_right (rpow_neg_le_log_div_rpow hβ hn hlog hsq)

-- Source correspondence: Section 2.2, Regime (i) (L302).
/-- **Strong-noise `L^\infty` gap (`L302`)**: for `0 < η < 1`, `1 =o[atTop] σ`, and
`σ^4 =o[atTop] n ^ (1 - η)`, classical additive `L^\infty` risk is strictly smaller in order than
speckle `L^\infty` risk: `R̃_∞ =o[atTop] R_∞`. -/
theorem additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_strong_noise
    {h_low β L η : ℝ} (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L)
    (hη0 : 0 < η) (hη1 : η < 1) {σ : ℕ → ℝ}
    (hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] σ)
    (hσ : (fun n : ℕ ↦ σ n ^ 4) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal) =o[Filter.atTop]
      (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) := by
  have _ := hη1
  have hσ2 : (fun n : ℕ ↦ σ n ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1, eventually_one_le_abs_of_isLittleO hstrong,
      hσ.bound zero_lt_one] with n _ hs h4
    have hsq1 : 1 ≤ σ n ^ 2 := by rw [← sq_abs]; nlinarith
    have hle : σ n ^ 2 ≤ σ n ^ 4 := by nlinarith
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul]
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul] at h4
    exact hle.trans h4
  have hadd := additiveMinimaxRiskLInf_isTheta_of_strong_noise hh0 hh1 hβ hL hη0 hstrong hσ2
  have hsp := speckleMinimaxRiskLInf_isTheta_of_strong_noise hh0 hh1 hβ hL hη0 hstrong hσ
  set γ : ℝ := β / (2 * β + 1)
  have h2γ : 0 < 2 * γ := by positivity
  have hlim : Tendsto (fun n : ℕ ↦ (|σ n|⁻¹) ^ (2 * γ)) Filter.atTop (𝓝 0) :=
    tendsto_rpow_zero_of_tendsto_zero h2γ (tendsto_inv_abs_zero_of_isLittleO hstrong)
  have hcore : (fun n : ℕ ↦ (σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ) =o[Filter.atTop]
      (fun n : ℕ ↦ (σ n ^ 4 * Real.log n / (n : ℝ)) ^ γ) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 3, eventually_one_le_log_natCast,
      eventually_one_le_abs_of_isLittleO hstrong, hlim.eventually (gt_mem_nhds hc)]
      with n _ hlog hs hlt
    have hn_pos : (0 : ℝ) < n := by positivity
    have habs_pos : 0 < |σ n| := zero_lt_one.trans_le hs
    have hnum_nn : 0 ≤ (σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ :=
      Real.rpow_nonneg (by positivity) _
    have hden_nn : 0 ≤ (σ n ^ 4 * Real.log n / (n : ℝ)) ^ γ :=
      Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hnum_nn, Real.norm_of_nonneg hden_nn]
    have hprod : (σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ =
        ((|σ n|⁻¹) ^ (2 * γ)) * ((σ n ^ 4 * Real.log n / (n : ℝ)) ^ γ) := by
      rw [Real.rpow_mul (inv_nonneg.mpr habs_pos.le),
        show ((|σ n|⁻¹) ^ (2 : ℝ)) = (σ n ^ 2)⁻¹ by rw [Real.rpow_two, inv_pow, sq_abs],
        ← Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) (by positivity)]
      congr 1; field_simp [habs_pos.ne', hn_pos.ne']
    rw [hprod]
    exact mul_le_mul_of_nonneg_right hlt.le hden_nn
  exact hadd.isBigO.trans_isLittleO (hcore.trans_isBigO hsp.symm.isBigO)

-- Source correspondence: Section 2.1, Regimes (ii)–(iii) (L262–266).
/-- **Bounded-noise `L^2` speckle rate (`L262–266`)**: whenever `σ =O[atTop] 1` (covering both
medium and weak additive noise), `(speckleMinimaxRiskL2 n (σ n) h_low β L).toReal =Θ[atTop]
n ^ (-2β / (2β + 1))`. -/
theorem speckleMinimaxRiskL2_isTheta_of_bounded_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hbdd : σ =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β / (2 * β + 1)))) := by
  have hbase := speckleMinimaxRiskL2_isTheta hh0 hh1 hβ hL σ
  obtain ⟨M, _, hM⟩ := hbdd.exists_pos
  set α : ℝ := 2 * β / (2 * β + 1)
  have hα_pos : 0 < α := by positivity
  set K : ℝ := max 1 (M ^ 4)
  have hK1 : 1 ≤ K := le_max_left 1 (M ^ 4)
  have hmin : (fun n : ℕ ↦ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ α)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (max 1 (σ n ^ 4) / (n : ℝ)) ^ α) := by
    refine isTheta_min_one_of_eventually_le (Real.one_le_rpow hK1 hα_pos.le) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact Real.rpow_nonneg (by positivity) _
    · filter_upwards [eventually_ge_atTop 1, hM.bound] with n hn hMn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
      have h4 : σ n ^ 4 ≤ M ^ 4 := by
        rw [show σ n ^ 4 = |σ n| ^ 4 by rw [show |σ n| ^ 4 = (|σ n| ^ 2) ^ 2 by ring, sq_abs]; ring]
        exact pow_le_pow_left₀ (abs_nonneg _) hMn 4
      have hdiv : max 1 (σ n ^ 4) / (n : ℝ) ≤ K :=
        (div_le_self (by positivity) hn1).trans (max_le_max le_rfl h4)
      exact Real.rpow_le_rpow (by positivity) hdiv hα_pos.le
  have hscale : (fun n : ℕ ↦ (max 1 (σ n ^ 4) / (n : ℝ)) ^ α) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
    refine ⟨IsBigO.of_bound (K ^ α) ?_, IsBigO.of_bound 1 ?_⟩
    · filter_upwards [eventually_ge_atTop 1, hM.bound] with n hn hMn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
      have h4 : σ n ^ 4 ≤ M ^ 4 := by
        rw [show σ n ^ 4 = |σ n| ^ 4 by rw [show |σ n| ^ 4 = (|σ n| ^ 2) ^ 2 by ring, sq_abs]; ring]
        exact pow_le_pow_left₀ (abs_nonneg _) hMn 4
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hn_pos.le]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (max_le_max le_rfl h4) hn_pos.le) hα_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul,
        Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le, inv_eq_one_div]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (le_max_left 1 _) hn_pos.le) hα_pos.le
  exact (hbase.trans hmin).trans hscale

-- Source correspondence: Section 2.1, Regime (ii) (L262–263).
/-- **Medium-noise `L^2` classical additive rate (`L262–263`)**: when `σ =Θ[atTop] 1`,
`(additiveMinimaxRiskL2 n (σ n) h_low β L).toReal =Θ[atTop] n ^ (-2β / (2β + 1))`. -/
theorem additiveMinimaxRiskL2_isTheta_of_medium_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hmed : σ =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β / (2 * β + 1)))) := by
  have hbase := additiveMinimaxRiskL2_isTheta hh0 hh1 hβ hL σ
  obtain ⟨M, hM_pos, hM⟩ := hmed.1.exists_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hmed.2.exists_pos
  set m₀ : ℝ := C₀⁻¹
  have hm₀_pos : 0 < m₀ := inv_pos.mpr hC₀_pos
  set α : ℝ := 2 * β / (2 * β + 1)
  have hα_pos : 0 < α := by positivity
  have hgap : 0 < 2 * β - α := by
    have h1 : α < 2 * β := div_lt_self (by positivity) (by linarith)
    linarith
  have hlim_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β - α))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop
  have hev_dom : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (-2 * β) ≤ ((m₀ ^ 2 / (n : ℝ)) ^ α) := by
    filter_upwards [eventually_ge_atTop 1,
      hlim_neg.eventually (Iic_mem_nhds (Real.rpow_pos_of_pos (sq_pos_of_pos hm₀_pos) α))]
      with n hn hsmall
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrew : (n : ℝ) ^ (-2 * β) = (n : ℝ) ^ (-(2 * β - α)) * (n : ℝ) ^ (-α) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hrew, Real.div_rpow (sq_nonneg m₀) hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    exact mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn_pos.le _)
  set B : ℝ := (max 1 (M ^ 2)) ^ α
  have hB1 : 1 ≤ B := Real.one_le_rpow (le_max_left 1 _) hα_pos.le
  have hmin : (fun n : ℕ ↦ min 1 (max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α)))
      =Θ[Filter.atTop] (fun n : ℕ ↦ max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α)) := by
    refine isTheta_min_one_of_eventually_le hB1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · filter_upwards [eventually_ge_atTop 1, hM.bound] with n hn hMn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
      have hsq : σ n ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hMn 2
      have h1 : (n : ℝ) ^ (-2 * β) ≤ B :=
        (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)).trans hB1
      have h2 : (σ n ^ 2 / (n : ℝ)) ^ α ≤ B :=
        Real.rpow_le_rpow (by positivity)
          ((div_le_self (sq_nonneg _) hn1).trans (hsq.trans (le_max_right 1 _))) hα_pos.le
      exact max_le h1 h2
  have hscale : (fun n : ℕ ↦ max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
    refine ⟨IsBigO.of_bound ((max (m₀ ^ 2) (M ^ 2)) ^ α) ?_,
      IsBigO.of_bound ((m₀ ^ 2) ^ α)⁻¹ ?_⟩
    · filter_upwards [eventually_ge_atTop 1, hM.bound, hev_dom] with n hn hMn hdom
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
      have hsq : σ n ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hMn 2
      have hnn : 0 ≤ max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α) :=
        le_max_of_le_left (Real.rpow_nonneg hn_pos.le _)
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hn_pos.le]
      refine max_le ?_ ?_
      · exact hdom.trans (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le) hα_pos.le)
      · exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (hsq.trans (le_max_right _ _)) hn_pos.le) hα_pos.le
    · filter_upwards [eventually_ge_atTop 1, hC₀.bound] with n hn hCn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [norm_one, Real.norm_eq_abs] at hCn
      have hm_le : m₀ ≤ |σ n| := (inv_le_iff_one_le_mul₀' hC₀_pos).mpr hCn
      have hm_sq : m₀ ^ 2 ≤ σ n ^ 2 := by
        rw [← sq_abs (σ n)]; exact pow_le_pow_left₀ hm₀_pos.le hm_le 2
      have hnn : 0 ≤ max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α) :=
        le_max_of_le_left (Real.rpow_nonneg hn_pos.le _)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.norm_of_nonneg hnn]
      refine (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hm₀_pos) α)).mpr ?_
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
        ← Real.div_rpow (sq_nonneg m₀) hn_pos.le]
      exact (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right hm_sq hn_pos.le) hα_pos.le).trans (le_max_right _ _)
  exact (hbase.trans hmin).trans hscale

-- Source correspondence: Section 2.1, Regime (ii) (L262–263).
/-- **Medium-noise `L^2` comparability (`L262–263`)**: when `σ =Θ[atTop] 1`, speckle and classical
additive `L^2` minimax risks have identical asymptotic order: `R_2 =Θ[atTop] R̃_2`. -/
theorem speckleMinimaxRiskL2_isTheta_additiveMinimaxRiskL2_of_medium_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hmed : σ =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal) :=
  (speckleMinimaxRiskL2_isTheta_of_bounded_noise hh0 hh1 hβ hL hmed.1).trans
    (additiveMinimaxRiskL2_isTheta_of_medium_noise hh0 hh1 hβ hL hmed).symm

-- Source correspondence: Section 2.2, Regimes (ii)–(iii) (L302).
/-- **Bounded-noise `L^\infty` speckle rate (`L302`)**: whenever `σ =O[atTop] 1`,
`(speckleMinimaxRiskLInf n (σ n) h_low β L).toReal =Θ[atTop] (log n / n) ^ (β / (2β + 1))`. -/
theorem speckleMinimaxRiskLInf_isTheta_of_bounded_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hbdd : σ =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) := by
  obtain ⟨M, _, hM⟩ := hbdd.exists_pos
  have hσ4 : (fun n : ℕ ↦ σ n ^ 4) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have hlim : Tendsto (fun n : ℕ ↦ M ^ 4 * (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (M ^ 4)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 1, hM.bound,
      hlim.eventually (gt_mem_nhds hc)] with n hn hMn hsmall
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
    have h4 : σ n ^ 4 ≤ M ^ 4 := by
      rw [show σ n ^ 4 = |σ n| ^ 4 by rw [show |σ n| ^ 4 = (|σ n| ^ 2) ^ 2 by ring, sq_abs]; ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hMn 4
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hmul := mul_le_mul_of_nonneg_right hsmall.le
      (Real.rpow_nonneg hn_pos.le (1 - (1 / 2 : ℝ)))
    rw [mul_assoc, ← Real.rpow_add hn_pos,
      show -(1 / 2 : ℝ) + (1 - 1 / 2) = 0 by norm_num, Real.rpow_zero, mul_one] at hmul
    exact h4.trans hmul
  have hbase := speckleMinimaxRiskLInf_isTheta hh0 hh1 hβ hL (by norm_num : (0 : ℝ) < 1 / 2) hσ4
  set γ : ℝ := β / (2 * β + 1)
  have hγ_pos : 0 < γ := by positivity
  set K : ℝ := max 1 (M ^ 4)
  refine hbase.trans ⟨IsBigO.of_bound (K ^ γ) ?_, IsBigO.of_bound 1 ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hM.bound] with n hn hMn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
    have h4 : σ n ^ 4 ≤ M ^ 4 := by
      rw [show σ n ^ 4 = |σ n| ^ 4 by rw [show |σ n| ^ 4 = (|σ n| ^ 2) ^ 2 by ring, sq_abs]; ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hMn 4
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.mul_rpow (by positivity) (by positivity), mul_div_assoc']
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le_max le_rfl h4) hlog_nn)
        hn_pos.le) hγ_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (σ n ^ 4)) hlog_nn)
        hn_pos.le) hγ_pos.le

-- Source correspondence: Section 2.2, Regime (ii) (L302).
/-- **Medium-noise `L^\infty` classical additive rate (`L302`)**: when `σ =Θ[atTop] 1`,
`(additiveMinimaxRiskLInf n (σ n) h_low β L).toReal =Θ[atTop] (log n / n) ^ (β / (2β + 1))`. -/
theorem additiveMinimaxRiskLInf_isTheta_of_medium_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hmed : σ =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) := by
  obtain ⟨M, _, hM⟩ := hmed.1.exists_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hmed.2.exists_pos
  set m₀ : ℝ := C₀⁻¹
  have hm₀_pos : 0 < m₀ := inv_pos.mpr hC₀_pos
  have hσ2 : (fun n : ℕ ↦ σ n ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    refine IsBigO.of_bound (M ^ 2) ?_
    filter_upwards [eventually_ge_atTop 1, hM.bound] with n hn hMn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
    have hsq : σ n ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hMn 2
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg M)
      (Real.one_le_rpow hn1 (by norm_num)))
  have hbase := additiveMinimaxRiskLInf_isTheta hh0 hh1 hβ hL (by norm_num : (0 : ℝ) < 1 / 2) hσ2
  set γ : ℝ := β / (2 * β + 1)
  have hγ_pos : 0 < γ := by positivity
  have hgap : 0 < β - γ := by
    have h1 : γ < β := div_lt_self hβ (by linarith)
    linarith
  have hlim_neg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(β - γ))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop
  have hev_dom : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (-β) ≤ (m₀ ^ 2 * Real.log n / (n : ℝ)) ^ γ := by
    filter_upwards [eventually_ge_atTop 3, eventually_one_le_log_natCast,
      hlim_neg.eventually (Iic_mem_nhds (Real.rpow_pos_of_pos (sq_pos_of_pos hm₀_pos) γ))]
      with n _ hlog hsmall
    have hn_pos : (0 : ℝ) < n := by positivity
    have hrew : (n : ℝ) ^ (-β) = (n : ℝ) ^ (-(β - γ)) * (n : ℝ) ^ (-γ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1 : (n : ℝ) ^ (-β) ≤ (m₀ ^ 2 / (n : ℝ)) ^ γ := by
      rw [hrew, Real.div_rpow (sq_nonneg m₀) hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      exact mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn_pos.le _)
    exact h1.trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg m₀) hlog) hn_pos.le)
      hγ_pos.le)
  refine hbase.trans ⟨IsBigO.of_bound ((max (m₀ ^ 2) (M ^ 2)) ^ γ) ?_,
    IsBigO.of_bound ((m₀ ^ 2) ^ γ)⁻¹ ?_⟩
  · filter_upwards [eventually_ge_atTop 3, eventually_one_le_log_natCast, hM.bound, hev_dom]
      with n _ hlog hMn hdom
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
    have hsq : σ n ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hMn 2
    have hnn : 0 ≤ max ((n : ℝ) ^ (-β)) ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ) :=
      le_max_of_le_left (Real.rpow_nonneg hn_pos.le _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.mul_rpow (by positivity) (by positivity), mul_div_assoc']
    refine max_le ?_ ?_
    · exact hdom.trans (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hn_pos.le) hγ_pos.le)
    · exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hsq.trans (le_max_right _ _)) (by positivity)) hn_pos.le)
        hγ_pos.le
  · filter_upwards [eventually_ge_atTop 3, eventually_one_le_log_natCast, hC₀.bound]
      with n _ hlog hCn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [norm_one, Real.norm_eq_abs] at hCn
    have hm_le : m₀ ≤ |σ n| := (inv_le_iff_one_le_mul₀' hC₀_pos).mpr hCn
    have hm_sq : m₀ ^ 2 ≤ σ n ^ 2 := by
      rw [← sq_abs (σ n)]; exact pow_le_pow_left₀ hm₀_pos.le hm_le 2
    have hnn : 0 ≤ max ((n : ℝ) ^ (-β)) ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ) :=
      le_max_of_le_left (Real.rpow_nonneg hn_pos.le _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_of_nonneg hnn]
    refine (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hm₀_pos) γ)).mpr ?_
    rw [← Real.mul_rpow (sq_nonneg m₀) (by positivity), mul_div_assoc']
    exact (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_sq (by positivity)) hn_pos.le)
      hγ_pos.le).trans (le_max_right _ _)

-- Source correspondence: Section 2.2, Regime (ii) (L302).
/-- **Medium-noise `L^\infty` comparability (`L302`)**: when `σ =Θ[atTop] 1`, speckle and classical
additive `L^\infty` minimax risks have identical asymptotic order: `R_∞ =Θ[atTop] R̃_∞`. -/
theorem speckleMinimaxRiskLInf_isTheta_additiveMinimaxRiskLInf_of_medium_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hmed : σ =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal) :=
  (speckleMinimaxRiskLInf_isTheta_of_bounded_noise hh0 hh1 hβ hL hmed.1).trans
    (additiveMinimaxRiskLInf_isTheta_of_medium_noise hh0 hh1 hβ hL hmed).symm

-- Source correspondence: Section 2.1, Regime (iii) (L264–265).
/-- **Weak-noise `L^2` speckle rate (`L264–265`)**: when `σ =o[atTop] 1`,
`(speckleMinimaxRiskL2 n (σ n) h_low β L).toReal =Θ[atTop] n ^ (-2β / (2β + 1))`. -/
theorem speckleMinimaxRiskL2_isTheta_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β / (2 * β + 1)))) :=
  speckleMinimaxRiskL2_isTheta_of_bounded_noise hh0 hh1 hβ hL hweak.isBigO

-- Source correspondence: Section 2.1, Regime (iii) (L264–265).
/-- **Weak-noise `L^2` speckle invariance (`L264–265`)**: when `σ =o[atTop] 1`, the speckle `L^2`
minimax risk has the same asymptotic order as pure multiplicative speckle noise (`σ = 0`). -/
theorem speckleMinimaxRiskL2_isTheta_zero_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (speckleMinimaxRiskL2 n 0 h_low β L).toReal) :=
  (speckleMinimaxRiskL2_isTheta_of_weak_noise hh0 hh1 hβ hL hweak).trans
    (speckleMinimaxRiskL2_isTheta_of_weak_noise hh0 hh1 hβ hL
      (by simp : (fun _ : ℕ ↦ (0 : ℝ)) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))).symm

-- Source correspondence: Section 2.1, Regime (iii) (L266, repaired direction).
/-- **Weak-noise `L^2` gap (`L266`, repaired direction)**: when `σ =o[atTop] 1`, classical additive
`L^2` risk decays strictly faster than speckle `L^2` risk: `R̃_2 =o[atTop] R_2` (repairing the
reversed `R_2 ≪ R̃_2` display at `ex_article_ReviewPhase2.tex:266`). -/
theorem additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskL2 n (σ n) h_low β L).toReal) =o[Filter.atTop]
      (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) := by
  have hadd := additiveMinimaxRiskL2_isTheta hh0 hh1 hβ hL σ
  have hsp := speckleMinimaxRiskL2_isTheta_of_weak_noise hh0 hh1 hβ hL hweak
  set α : ℝ := 2 * β / (2 * β + 1)
  have hα_pos : 0 < α := by positivity
  have hgap : 0 < 2 * β - α := by
    have h1 : α < 2 * β := div_lt_self (by positivity) (by linarith)
    linarith
  have hlim1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β - α))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ (σ n ^ 2) ^ α) Filter.atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n : ℕ ↦ σ n ^ 2) Filter.atTop (𝓝 0) := by
      simpa using (hweak.tendsto_div_nhds_zero.pow 2)
    exact tendsto_rpow_zero_of_tendsto_zero hα_pos hsq0
  have hmax_lim : Tendsto (fun n : ℕ ↦ max ((n : ℝ) ^ (-(2 * β - α))) ((σ n ^ 2) ^ α))
      Filter.atTop (𝓝 0) := by
    simpa using hlim1.max hlim2
  have hcore : (fun n : ℕ ↦ min 1 (max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α)))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 1, hmax_lim.eventually (gt_mem_nhds hc)] with n hn hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnn : 0 ≤ min 1 (max ((n : ℝ) ^ (-2 * β)) ((σ n ^ 2 / (n : ℝ)) ^ α)) :=
      le_min zero_le_one (le_max_of_le_left (Real.rpow_nonneg hn_pos.le _))
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    refine (min_le_right 1 _).trans (max_le ?_ ?_)
    · have hrew : (n : ℝ) ^ (-2 * β) = (n : ℝ) ^ (-(2 * β - α)) * (n : ℝ) ^ (-α) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlt.le)
        (Real.rpow_nonneg hn_pos.le _)
    · have hrew : (σ n ^ 2 / (n : ℝ)) ^ α = (σ n ^ 2) ^ α * (n : ℝ) ^ (-α) := by
        rw [Real.div_rpow (sq_nonneg _) hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlt.le)
        (Real.rpow_nonneg hn_pos.le _)
  exact hadd.isBigO.trans_isLittleO (hcore.trans_isBigO hsp.symm.isBigO)

-- Source correspondence: Section 2.2, Regime (iii) (L302).
/-- **Weak-noise `L^\infty` speckle rate (`L302`)**: when `σ =o[atTop] 1`,
`(speckleMinimaxRiskLInf n (σ n) h_low β L).toReal =Θ[atTop] (log n / n) ^ (β / (2β + 1))`. -/
theorem speckleMinimaxRiskLInf_isTheta_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) :=
  speckleMinimaxRiskLInf_isTheta_of_bounded_noise hh0 hh1 hβ hL hweak.isBigO

-- Source correspondence: Section 2.2, Regime (iii) (L302).
/-- **Weak-noise `L^\infty` speckle invariance (`L302`)**: when `σ =o[atTop] 1`, the speckle
`L^\infty` minimax risk has the same asymptotic order as pure speckle noise (`σ = 0`). -/
theorem speckleMinimaxRiskLInf_isTheta_zero_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (speckleMinimaxRiskLInf n 0 h_low β L).toReal) :=
  (speckleMinimaxRiskLInf_isTheta_of_weak_noise hh0 hh1 hβ hL hweak).trans
    (speckleMinimaxRiskLInf_isTheta_of_weak_noise hh0 hh1 hβ hL
      (by simp : (fun _ : ℕ ↦ (0 : ℝ)) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))).symm

-- Source correspondence: Section 2.2, Regime (iii) (L302).
/-- **Weak-noise `L^\infty` gap (`L302`)**: when `σ =o[atTop] 1`, classical additive `L^\infty`
risk decays strictly faster than speckle `L^\infty` risk: `R̃_∞ =o[atTop] R_∞`. -/
theorem additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_weak_noise {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ}
    (hweak : σ =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal) =o[Filter.atTop]
      (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) := by
  obtain ⟨M, _, hM⟩ := hweak.isBigO.exists_pos
  have hσ2 : (fun n : ℕ ↦ σ n ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    refine IsBigO.of_bound (M ^ 2) ?_
    filter_upwards [eventually_ge_atTop 1, hM.bound] with n hn hMn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, norm_one, mul_one] at hMn
    have hsq : σ n ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hMn 2
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg M)
      (Real.one_le_rpow hn1 (by norm_num)))
  have hadd := additiveMinimaxRiskLInf_isTheta hh0 hh1 hβ hL (by norm_num : (0 : ℝ) < 1 / 2) hσ2
  have hsp := speckleMinimaxRiskLInf_isTheta_of_weak_noise hh0 hh1 hβ hL hweak
  set γ : ℝ := β / (2 * β + 1)
  have hγ_pos : 0 < γ := by positivity
  have hgap : 0 < β - γ := by
    have h1 : γ < β := div_lt_self hβ (by linarith)
    linarith
  have hlim1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(β - γ))) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ ↦ (σ n ^ 2) ^ γ) Filter.atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n : ℕ ↦ σ n ^ 2) Filter.atTop (𝓝 0) := by
      simpa using (hweak.tendsto_div_nhds_zero.pow 2)
    exact tendsto_rpow_zero_of_tendsto_zero hγ_pos hsq0
  have hmax_lim : Tendsto (fun n : ℕ ↦ max ((n : ℝ) ^ (-(β - γ))) ((σ n ^ 2) ^ γ))
      Filter.atTop (𝓝 0) := by
    simpa using hlim1.max hlim2
  have hcore : (fun n : ℕ ↦ max ((n : ℝ) ^ (-β)) ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ))
      =o[Filter.atTop] (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ γ) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 3, eventually_one_le_log_natCast,
      hmax_lim.eventually (gt_mem_nhds hc)] with n _ hlog hlt
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnn : 0 ≤ max ((n : ℝ) ^ (-β)) ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ) :=
      le_max_of_le_left (Real.rpow_nonneg hn_pos.le _)
    have hden_nn : 0 ≤ (Real.log n / (n : ℝ)) ^ γ := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hden_nn]
    refine max_le ?_ ?_
    · have hrew : (n : ℝ) ^ (-β) = (n : ℝ) ^ (-(β - γ)) * (1 / (n : ℝ)) ^ γ := by
        rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1; ring
      have hlog_ge : (1 / (n : ℝ)) ^ γ ≤ (Real.log n / (n : ℝ)) ^ γ :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hlog hn_pos.le) hγ_pos.le
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlt.le)
        (Real.rpow_nonneg (by positivity) _)).trans
        (mul_le_mul_of_nonneg_left hlog_ge hc.le)
    · have hrew : (σ n ^ 2 * Real.log n / (n : ℝ)) ^ γ =
          (σ n ^ 2) ^ γ * (Real.log n / (n : ℝ)) ^ γ := by
        rw [mul_div_assoc, Real.mul_rpow (sq_nonneg _) (by positivity)]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlt.le) hden_nn
  exact hadd.isBigO.trans_isLittleO (hcore.trans_isBigO hsp.symm.isBigO)

/-- **Joint three-regime non-vacuity witness** on `boundedHolderClass (1 / 4) (3 / 2) 1`
instantiating strong (`σ n = n ^ (1 / 16)`), medium (`σ n = 1`), and weak (`σ n = (n + 1)⁻¹`)
additive noise simultaneously in both `L^2` and `L^\infty`. -/
theorem speckle_vs_additive_regimes_nonvacuity_witness :
    linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
      linearHolderWitness 0 ≠ linearHolderWitness 1 ∧
      ((fun n : ℕ ↦ (additiveMinimaxRiskL2 n ((n : ℝ) ^ (1 / 16 : ℝ)) (1 / 4) (3 / 2) 1).toReal)
        =o[Filter.atTop]
        (fun n : ℕ ↦
          (speckleMinimaxRiskL2 n ((n : ℝ) ^ (1 / 16 : ℝ)) (1 / 4) (3 / 2) 1).toReal)) ∧
      ((fun n : ℕ ↦ (additiveMinimaxRiskLInf n ((n : ℝ) ^ (1 / 16 : ℝ)) (1 / 4) (3 / 2) 1).toReal)
        =o[Filter.atTop]
        (fun n : ℕ ↦
          (speckleMinimaxRiskLInf n ((n : ℝ) ^ (1 / 16 : ℝ)) (1 / 4) (3 / 2) 1).toReal)) ∧
      ((fun n : ℕ ↦ (speckleMinimaxRiskL2 n 1 (1 / 4) (3 / 2) 1).toReal) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (additiveMinimaxRiskL2 n 1 (1 / 4) (3 / 2) 1).toReal)) ∧
      ((fun n : ℕ ↦ (speckleMinimaxRiskLInf n 1 (1 / 4) (3 / 2) 1).toReal) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (additiveMinimaxRiskLInf n 1 (1 / 4) (3 / 2) 1).toReal)) ∧
      ((fun n : ℕ ↦
          (additiveMinimaxRiskL2 n (((n + 1 : ℕ) : ℝ)⁻¹) (1 / 4) (3 / 2) 1).toReal)
        =o[Filter.atTop]
        (fun n : ℕ ↦
          (speckleMinimaxRiskL2 n (((n + 1 : ℕ) : ℝ)⁻¹) (1 / 4) (3 / 2) 1).toReal)) ∧
      ((fun n : ℕ ↦
          (additiveMinimaxRiskLInf n (((n + 1 : ℕ) : ℝ)⁻¹) (1 / 4) (3 / 2) 1).toReal)
        =o[Filter.atTop]
        (fun n : ℕ ↦
          (speckleMinimaxRiskLInf n (((n + 1 : ℕ) : ℝ)⁻¹) (1 / 4) (3 / 2) 1).toReal)) := by
  have hh0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hh1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hβ : (0 : ℝ) < 3 / 2 := by norm_num
  have hL : (0 : ℝ) < 1 := by norm_num
  have hstrong : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 16 : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 16 : ℝ))) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
    · refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]
  have hsub2 : (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 2) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 8 : ℝ))) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp tendsto_natCast_atTop_atTop
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Nat.cast_pos.mpr hn).ne'
    · refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        Nat.cast_ofNat, ← Real.rpow_sub_one hn_pos.ne']
      congr 1; norm_num
  have hsub4 : (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 4) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := speckleMinimaxRiskLInf_nonvacuity_witness.2.2.1
  have hmed : (fun _ : ℕ ↦ (1 : ℝ)) =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    Asymptotics.isTheta_rfl
  have hweak : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact ⟨linearHolderWitness_mem_boundedHolderClass.1,
    linearHolderWitness_mem_boundedHolderClass.2,
    additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_strong_noise hh0 hh1 hβ hL hstrong
      hsub2,
    additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_strong_noise hh0 hh1 hβ hL
      (by norm_num) (by norm_num) hstrong hsub4,
    speckleMinimaxRiskL2_isTheta_additiveMinimaxRiskL2_of_medium_noise hh0 hh1 hβ hL hmed,
    speckleMinimaxRiskLInf_isTheta_additiveMinimaxRiskLInf_of_medium_noise hh0 hh1 hβ hL hmed,
    additiveMinimaxRiskL2_isLittleO_speckleMinimaxRiskL2_of_weak_noise hh0 hh1 hβ hL hweak,
    additiveMinimaxRiskLInf_isLittleO_speckleMinimaxRiskLInf_of_weak_noise hh0 hh1 hβ hL hweak⟩

end RegimeComparisons

end Papers.arxiv_2409_16585

end
