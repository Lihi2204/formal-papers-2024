module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.LongRangeDependence.StationaryGaussian
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2410_11546.Defs
public import Papers.arxiv_2410_11546.WienerHalfLine
public import Papers.arxiv_2410_11546.WienerConstruction

import PaperLib.Probability.Ergodic.ParzenCriterion
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_11546.MandelbrotIntegral
import Papers.arxiv_2410_11546.Preliminaries
import TauCeti.Probability.Moments.Covariance

/-!
# Fractional Brownian Motion with Random Hurst Exponent (`arXiv:2410.11546`, Section IV.A)

This module formalizes Section IV.A of Woszczek, Wyłomańska, and Chechkin (`arXiv:2410.11546v1`)
for Mandelbrot–van Ness fractional Brownian motion with random Hurst exponent `fbmRE B₁ B₂ H`,
where `B₁, B₂` are independent pre-Brownian motions independent of the `(0, 1)`-valued random
variable `H`. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* Conditional fixed-exponent `mvnFbm` Gaussianity, moments, covariance, Gaussian process law, and
  fractional Gaussian noise path law (`hasLaw_mvnFbm`, `covariance_mvnFbm`,
  `isGaussianProcess_mvnFbm`, `map_unitIncrementSeq_mvnFbm`,
  `isErgodicProcess_unitIncrementSeq_mvnFbm`).
* Disintegration bridges (`integral_fun_fbmRE`, `integral_pair_fbmRE`) and strict stationarity of
  increments (`map_processIncrement_shift_fbmRE`, `isStationaryProcess_unitIncrementSeq_fbmRE`).
* Marginal law and mixture PDF (`map_fbmRE`, `hasLaw_fbmRE`, `map_fbmRE_eq_withDensity`,
  `hasPDF_fbmRE`, `pdf_fbmRE_ae_eq`, `measureReal_fbmRE_mem_eq_integral`,
  `measureReal_fbmRE_mem_eq_setIntegral`, `pdf_fbmRE_eq_integral_gaussianDensity`,
  `pdf_fbmRE_ae_eq_integral_gaussianDensity`, `measureReal_fbmRE_mem_eq_integral_density`).
* Absolute `q`-th moments, second moment, variance, and autocovariance
  (`integral_abs_rpow_fbmRE_sub`, `integral_abs_rpow_fbmRE`, `integral_abs_rpow_fbmRE_mgf`,
  `integral_fbmRE_sq`, `variance_fbmRE`, `covariance_fbmRE`, `covariance_fbmRE_mgf`).
* TAMSD expectation and second moment of increments (`integrable_tamsd_fbmRE`,
  `integral_tamsd_fbmRE`, `integral_increment_sq_fbmRE`, `integral_increment_sq_fbmRE_mgf`).
* Unit-increment ergodicity dichotomy (`isErgodicProcess_unitIncrementSeq_fbmRE_iff`,
  `not_isErgodicProcess_unitIncrementSeq_fbmRE_of_pdf`) and simultaneous `κ < H₁` Hölder-continuous
  modification (`exists_holder_modification_fbmRE`).

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Definition IV.1 (`\label{fbmredef11}`, `main.tex:333-352`):
    `hasLaw_mvnFbm`, `isGaussianProcess_mvnFbm`, `map_processIncrement_shift_fbmRE`,
    `isStationaryProcess_unitIncrementSeq_fbmRE`.
  - Proposition IV.1 (`\label{pdffbmreeq}`, `main.tex:356-361`): `map_fbmRE`, `hasLaw_fbmRE`,
    `hasPDF_fbmRE`, `map_fbmRE_eq_withDensity`, `measureReal_fbmRE_mem_eq_integral`,
    `pdf_fbmRE_eq_integral_gaussianDensity`.
  - Proposition IV.2 (`\label{msdfbmre}`, `main.tex:364-371`):
    `integral_abs_rpow_fbmRE`, `integral_abs_rpow_fbmRE_mgf`, `integral_fbmRE_sq`,
    `variance_fbmRE`.
  - Proposition IV.3 (`\label{acvffbmre}`, `main.tex:374-387`): `covariance_fbmRE`,
    `covariance_fbmRE_mgf`.
  - Proposition IV.4 (`\label{tamsdfbmre}`, `main.tex:390-406`): `integrable_tamsd_fbmRE`,
    `integral_tamsd_fbmRE`.
  - Proposition IV.5 (`main.tex:412-425`): `integral_increment_sq_fbmRE`,
    `integral_increment_sq_fbmRE_mgf`.
  - Theorem IV.1 (`main.tex:427-447`): `isErgodicProcess_unitIncrementSeq_fbmRE_iff`,
    `not_isErgodicProcess_unitIncrementSeq_fbmRE_of_pdf`.
  - Theorem IV.2 (`\label{fbmrecontinuity}`, `main.tex:449-462`):
    `exists_holder_modification_fbmRE`.

## Formalization Notes

None. Totalized boundary note: formulas using `momentGenFun P H (q * Real.log t)` or
`momentGenFun P H (2 * Real.log τ)` require strict positivity `0 < t` / `0 < τ`
(`Real.log 0 = 0`), while the general `0 ≤ t` / `0 ≤ τ` expectations are proved via `rpow`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_11546

/-! ### 1. Measurable Dyadic Bridge and Fixed-Exponent `mvnFbm` Gaussianity -/

private abbrev DyadicPair := (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)

private noncomputable def dyadicMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) (ω : Ω) (p : ℕ × ℕ) : ℝ :=
  (hB.aemeasurable (dyadicGridPt p.1 p.2)).mk (B (dyadicGridPt p.1 p.2)) ω

private lemma measurable_dyadicMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) : Measurable (dyadicMk B hB) :=
  Measurable.of_eval fun p ↦ (hB.aemeasurable (dyadicGridPt p.1 p.2)).measurable_mk

private noncomputable def dyadicPairMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B₁ B₂ : ℝ≥0 → Ω → ℝ) (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (ω : Ω) : DyadicPair :=
  (dyadicMk B₁ hB₁ ω, dyadicMk B₂ hB₂ ω)

private lemma measurable_dyadicPairMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B₁ B₂ : ℝ≥0 → Ω → ℝ) (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P) :
    Measurable (dyadicPairMk B₁ B₂ hB₁ hB₂) :=
  (measurable_dyadicMk B₁ hB₁).prodMk (measurable_dyadicMk B₂ hB₂)

private lemma dyadicSample_pair_ae_eq_dyadicPairMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B₁ B₂ : ℝ≥0 → Ω → ℝ) (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P) :
    (fun ω ↦ (dyadicSample B₁ ω, dyadicSample B₂ ω)) =ᵐ[P] dyadicPairMk B₁ B₂ hB₁ hB₂ := by
  have hae (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) :
      dyadicSample B =ᵐ[P] dyadicMk B hB := by
    have hpt : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, B (dyadicGridPt p.1 p.2) ω = dyadicMk B hB ω p :=
      ae_all_iff.mpr fun p ↦ (hB.aemeasurable (dyadicGridPt p.1 p.2)).ae_eq_mk
    exact hpt.mono fun _ hω ↦ funext fun p ↦ by rw [dyadicSample_apply]; exact hω p
  filter_upwards [hae B₁ hB₁, hae B₂ hB₂] with _ h1 h2; exact Prod.ext h1 h2

/-- Independence of `(ω ↦ (t ↦ (B₁ t ω, B₂ t ω)))` and `H` follows from independence of the pair
of paths `(ω ↦ (t ↦ B₁ t ω, t ↦ B₂ t ω))` and `H`. -/
theorem indepFun_prod_of_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ}
    (hindep : IndepFun (fun ω ↦ (fun t ↦ B₁ t ω, fun t ↦ B₂ t ω)) H P) :
    IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P :=
  hindep.comp (Measurable.of_eval fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)) measurable_id

/-- Independence of `(ω ↦ (t ↦ B₁ t ω, t ↦ B₂ t ω))` and `H` follows from independence of the
paired path `(ω ↦ (t ↦ (B₁ t ω, B₂ t ω)))` and `H`. -/
theorem indepFun_pair_of_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ}
    (hindep : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) :
    IndepFun (fun ω ↦ (fun t ↦ B₁ t ω, fun t ↦ B₂ t ω)) H P :=
  hindep.comp ((Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)).prodMk
    (Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t))) measurable_id

private lemma indepFun_dyadicPairMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P) :
    IndepFun (dyadicPairMk B₁ B₂ hB₁ hB₂) H P :=
  (indepFun_dyadicSample_pair_of_prod hindepH).congr
    (dyadicSample_pair_ae_eq_dyadicPairMk B₁ B₂ hB₁ hB₂) EventuallyEq.rfl

private noncomputable def fbmREMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B₁ B₂ : ℝ≥0 → Ω → ℝ) (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (H : Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mvnFbmFromPath (H ω) t (dyadicMk B₁ hB₁ ω) (dyadicMk B₂ hB₂ ω)

private lemma measurable_mvnFbmFromPath_curried (t : ℝ≥0) :
    Measurable (fun q : DyadicPair × ℝ ↦ mvnFbmFromPath q.2 t q.1.1 q.1.2) :=
  measurable_mvnFbmFromPath.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))

private lemma measurable_uncurry_fbmREMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hH : Measurable H) :
    Measurable (fun p : ℝ≥0 × Ω ↦ fbmREMk B₁ B₂ hB₁ hB₂ H p.1 p.2) :=
  measurable_mvnFbmFromPath.comp ((hH.comp measurable_snd).prodMk
    (measurable_fst.prodMk ((measurable_dyadicPairMk B₁ B₂ hB₁ hB₂).comp measurable_snd)))

private lemma measurable_fbmREMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hH : Measurable H) (t : ℝ≥0) :
    Measurable (fbmREMk B₁ B₂ hB₁ hB₂ H t) :=
  (measurable_uncurry_fbmREMk hB₁ hB₂ hH).comp (measurable_const.prodMk measurable_id)

private lemma fbmRE_ae_eq_fbmREMk_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (H : Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, fbmRE B₁ B₂ H t ω = fbmREMk B₁ B₂ hB₁ hB₂ H t ω := by
  filter_upwards [dyadicSample_pair_ae_eq_dyadicPairMk B₁ B₂ hB₁ hB₂] with ω hω t
  have h1 : dyadicSample B₁ ω = dyadicMk B₁ hB₁ ω := congrArg Prod.fst hω
  have h2 : dyadicSample B₂ ω = dyadicMk B₂ hB₂ ω := congrArg Prod.snd hω
  simp only [fbmRE_apply, mvnFbm_apply, fbmREMk, h1, h2]

private lemma mvnFbm_ae_eq_fbmREMk_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (h : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, mvnFbm B₁ B₂ h t ω = fbmREMk B₁ B₂ hB₁ hB₂ (fun _ ↦ h) t ω :=
  (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ (fun _ ↦ h)).mono fun _ hω t ↦ by
    simpa only [fbmRE_apply] using hω t

/-- Almost-everywhere measurability of `mvnFbm B₁ B₂ h t` when `B₁, B₂` are pre-Brownian. -/
theorem aemeasurable_mvnFbm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (h : ℝ) (t : ℝ≥0) : AEMeasurable (mvnFbm B₁ B₂ h t) P :=
  (measurable_fbmREMk hB₁ hB₂ (H := fun _ ↦ h) measurable_const t).aemeasurable.congr
    ((mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ (hω t).symm)

/-- Almost-everywhere measurability of `fbmRE B₁ B₂ H t` when `B₁, B₂` are pre-Brownian and
`H` is measurable. -/
theorem aemeasurable_fbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hH : Measurable H) (t : ℝ≥0) : AEMeasurable (fbmRE B₁ B₂ H t) P :=
  (measurable_fbmREMk hB₁ hB₂ hH t).aemeasurable.congr
    ((fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ (hω t).symm)

section MvnFbm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
  (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
  (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
include hB₁ hB₂ hindepB hh0 hh1

/-- For fixed `h ∈ (0, 1)`, `mvnFbm B₁ B₂ h t` has centered Gaussian law
`gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)` under `P`. -/
theorem hasLaw_mvnFbm (t : ℝ≥0) :
    HasLaw (mvnFbm B₁ B₂ h t) (gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) P := by
  have hlaw := hasLaw_add_wienerIntegralHalfLine hB₁ hB₂ hindepB
    ((mvnPosKernel_memLp hh0 t).toLp (mvnPosKernel h t))
    ((mvnNegKernel_memLp hh0 hh1 t).toLp (mvnNegKernel h t))
  have hvar : ‖(mvnPosKernel_memLp hh0 t).toLp (mvnPosKernel h t)‖₊ ^ 2 +
      ‖(mvnNegKernel_memLp hh0 hh1 t).toLp (mvnNegKernel h t)‖₊ ^ 2 =
      ((t : ℝ) ^ (2 * h)).toNNReal := NNReal.coe_injective <| by
    simp only [NNReal.coe_add, NNReal.coe_pow, coe_nnNorm,
      Real.coe_toNNReal _ (Real.rpow_nonneg t.coe_nonneg _), norm_sq_toLp_halfLineMeasure]
    exact integral_mvnKernel_sq hh0 hh1 t
  exact (hvar ▸ hlaw).congr (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hh0 hh1 t)

/-- For fixed `h ∈ (0, 1)`, `mvnFbm B₁ B₂ h t` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_mvnFbm (t : ℝ≥0) : HasGaussianLaw (mvnFbm B₁ B₂ h t) P :=
  (hasLaw_mvnFbm hB₁ hB₂ hindepB hh0 hh1 t).hasGaussianLaw

/-- Membership of `mvnFbm B₁ B₂ h t` in `L^2(P)` for fixed `h ∈ (0, 1)`. -/
theorem memLp_two_mvnFbm (t : ℝ≥0) : MemLp (mvnFbm B₁ B₂ h t) 2 P :=
  (hasGaussianLaw_mvnFbm hB₁ hB₂ hindepB hh0 hh1 t).memLp_two

/-- Integrability of `mvnFbm B₁ B₂ h t` under `P` for fixed `h ∈ (0, 1)`. -/
theorem integrable_mvnFbm (t : ℝ≥0) : Integrable (mvnFbm B₁ B₂ h t) P :=
  (hasGaussianLaw_mvnFbm hB₁ hB₂ hindepB hh0 hh1 t).integrable

/-- Mean-zero property `∫ ω, mvnFbm B₁ B₂ h t ω ∂P = 0` for fixed `h ∈ (0, 1)`. -/
theorem integral_mvnFbm_eq_zero (t : ℝ≥0) : ∫ ω, mvnFbm B₁ B₂ h t ω ∂P = 0 := by
  rw [(hasLaw_mvnFbm hB₁ hB₂ hindepB hh0 hh1 t).integral_eq, integral_id_gaussianReal]

/-- Covariance `cov[mvnFbm B₁ B₂ h s, mvnFbm B₁ B₂ h t; P] = fbmCov h s t` for fixed
`h ∈ (0, 1)`. -/
theorem covariance_mvnFbm (s t : ℝ≥0) :
    cov[mvnFbm B₁ B₂ h s, mvnFbm B₁ B₂ h t; P] = fbmCov h s t := by
  rw [TauCeti.covariance_congr_ae (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hh0 hh1 s)
      (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hh0 hh1 t),
    covariance_add_wienerIntegralHalfLine hB₁ hB₂ hindepB,
    inner_toLp_halfLineMeasure, inner_toLp_halfLineMeasure]
  exact integral_mvnKernel_mul hh0 hh1 s t

/-- Variance `Var[mvnFbm B₁ B₂ h t; P] = (t : ℝ) ^ (2 * h)` for fixed `h ∈ (0, 1)`. -/
theorem variance_mvnFbm (t : ℝ≥0) : Var[mvnFbm B₁ B₂ h t; P] = (t : ℝ) ^ (2 * h) := by
  rw [← covariance_self (aemeasurable_mvnFbm hB₁ hB₂ h t),
    covariance_mvnFbm hB₁ hB₂ hindepB hh0 hh1 t t, fbmCov_self hh0.ne']

/-- Centered Gaussian law of an increment `mvnFbm B₁ B₂ h t - mvnFbm B₁ B₂ h s` for fixed
`h ∈ (0, 1)`. -/
theorem hasLaw_mvnFbm_sub (s t : ℝ≥0) :
    HasLaw (fun ω ↦ mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω)
      (gaussianReal 0 ((|(t : ℝ) - (s : ℝ)| ^ (2 * h)).toNNReal)) P := by
  let hp_t := mvnPosKernel_memLp hh0 t; let hp_s := mvnPosKernel_memLp hh0 s
  let hn_t := mvnNegKernel_memLp hh0 hh1 t; let hn_s := mvnNegKernel_memLp hh0 hh1 s
  have hlaw := hasLaw_add_wienerIntegralHalfLine hB₁ hB₂ hindepB
    (hp_t.toLp _ - hp_s.toLp _) (hn_t.toLp _ - hn_s.toLp _)
  have hvar : ‖hp_t.toLp _ - hp_s.toLp _‖₊ ^ 2 + ‖hn_t.toLp _ - hn_s.toLp _‖₊ ^ 2 =
      (|(t : ℝ) - (s : ℝ)| ^ (2 * h)).toNNReal := NNReal.coe_injective <| by
    simp only [NNReal.coe_add, NNReal.coe_pow, coe_nnNorm,
      Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _),
      ← hp_t.toLp_sub hp_s, ← hn_t.toLp_sub hn_s, norm_sq_toLp_halfLineMeasure]
    exact integral_mvnKernel_sub_sq hh0 hh1 s t
  refine (hvar ▸ hlaw).congr ?_
  filter_upwards [mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hh0 hh1 t,
    mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hh0 hh1 s,
    show ⇑(wienerIntegralHalfLine hB₁ (hp_t.toLp _ - hp_s.toLp _)) =ᵐ[P] fun ω ↦
        ⇑(wienerIntegralHalfLine hB₁ (hp_t.toLp _)) ω -
          ⇑(wienerIntegralHalfLine hB₁ (hp_s.toLp _)) ω by rw [map_sub]; exact Lp.coeFn_sub _ _,
    show ⇑(wienerIntegralHalfLine hB₂ (hn_t.toLp _ - hn_s.toLp _)) =ᵐ[P] fun ω ↦
        ⇑(wienerIntegralHalfLine hB₂ (hn_t.toLp _)) ω -
          ⇑(wienerIntegralHalfLine hB₂ (hn_s.toLp _)) ω by rw [map_sub]; exact Lp.coeFn_sub _ _]
    with _ ht hs h1 h2
  rw [ht, hs, h1, h2]; ring

/-- `q`-th absolute moment (`0 < q`) of an increment `mvnFbm B₁ B₂ h t - mvnFbm B₁ B₂ h s` for
fixed `h ∈ (0, 1)`. -/
theorem integral_abs_rpow_mvnFbm_sub {q : ℝ} (hq : 0 < q) (s t : ℝ≥0) :
    Integrable (fun ω ↦ |mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q) P ∧
      ∫ ω, |mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q ∂P =
        absMomentConst q * |(t : ℝ) - (s : ℝ)| ^ (q * h) := by
  let σ : ℝ := |(t : ℝ) - (s : ℝ)| ^ h
  have hσ2 : (σ ^ 2).toNNReal = (|(t : ℝ) - (s : ℝ)| ^ (2 * h)).toNNReal := by
    congr 1; dsimp only [σ]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), mul_comm h]; norm_num
  obtain ⟨hint, heq⟩ := integral_abs_rpow_gaussianReal (Real.rpow_nonneg (abs_nonneg _) _) hq
    (hσ2 ▸ hasLaw_mvnFbm_sub hB₁ hB₂ hindepB hh0 hh1 s t)
  exact ⟨hint, by rwa [← Real.rpow_mul (abs_nonneg _), mul_comm h q] at heq⟩

/-- `mvnFbm B₁ B₂ h` is a Gaussian process on `ℝ≥0` for fixed `h ∈ (0, 1)`. -/
theorem isGaussianProcess_mvnFbm : IsGaussianProcess (mvnFbm B₁ B₂ h) P :=
  (isGaussianProcess_add_wienerIntegralHalfLine hB₁ hB₂ hindepB
    (fun t ↦ (mvnPosKernel_memLp hh0 t).toLp (mvnPosKernel h t))
    (fun t ↦ (mvnNegKernel_memLp hh0 hh1 t).toLp (mvnNegKernel h t))).congr
    fun t ↦ (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hh0 hh1 t).symm

omit hindepB hh0 hh1 in
private lemma aemeasurable_unitIncrementSeq_mvnFbm (n : ℕ) :
    AEMeasurable (unitIncrementSeq (mvnFbm B₁ B₂ h) n) P := by
  rw [unitIncrementSeq_def, processIncrement_def]
  exact (aemeasurable_mvnFbm hB₁ hB₂ h _).sub (aemeasurable_mvnFbm hB₁ hB₂ h _)

private lemma map_fbmREMk_diff_eq_gaussianProcessLaw {ι : Type*} (a b : ι → ℝ≥0)
    (C : ι → ι → ℝ) (hC : ∀ i j,
      C i j = fbmCov h (a i) (a j) - fbmCov h (a i) (b j) -
        fbmCov h (b i) (a j) + fbmCov h (b i) (b j)) :
    let Xmk : ℝ≥0 → Ω → ℝ := fbmREMk B₁ B₂ hB₁ hB₂ (fun _ ↦ h)
    ∃ hC_k : IsCovarianceKernel C,
      P.map (fun ω (i : ι) ↦ Xmk (a i) ω - Xmk (b i) ω) =
        gaussianProcessLaw (0 : ι → ℝ) C hC_k := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  let Xmk : ℝ≥0 → Ω → ℝ := fbmREMk B₁ B₂ hB₁ hB₂ (fun _ ↦ h)
  let Z : ι → Ω → ℝ := fun i ω ↦ Xmk (a i) ω - Xmk (b i) ω
  have hXmk_ae (r : ℝ≥0) : Xmk r =ᵐ[P] mvnFbm B₁ B₂ h r :=
    (mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ (hω r).symm
  have hZ_meas (i : ι) : Measurable (Z i) :=
    (measurable_fbmREMk hB₁ hB₂ measurable_const _).sub
      (measurable_fbmREMk hB₁ hB₂ measurable_const _)
  have hZ_gp : IsGaussianProcess Z P :=
    ((isGaussianProcess_mvnFbm hB₁ hB₂ hindepB hh0 hh1).congr
      fun r ↦ (hXmk_ae r).symm).of_isGaussianProcess fun i ↦
      ⟨{a i, b i}, ContinuousLinearMap.proj ⟨a i, by simp⟩ -
        ContinuousLinearMap.proj ⟨b i, by simp⟩, fun ω ↦ by simp [Z]⟩
  have hZ_hae (i : ι) : Z i =ᵐ[P] fun ω ↦ mvnFbm B₁ B₂ h (a i) ω - mvnFbm B₁ B₂ h (b i) ω := by
    filter_upwards [hXmk_ae _, hXmk_ae _] with _ h1 h0; simp only [Z]; rw [h1, h0]
  have hZ_mean (i : ι) : ∫ ω, Z i ω ∂P = (0 : ι → ℝ) i := by
    rw [integral_congr_ae (hZ_hae i), integral_sub (integrable_mvnFbm hB₁ hB₂ hindepB hh0 hh1 _)
        (integrable_mvnFbm hB₁ hB₂ hindepB hh0 hh1 _),
      integral_mvnFbm_eq_zero hB₁ hB₂ hindepB hh0 hh1,
      integral_mvnFbm_eq_zero hB₁ hB₂ hindepB hh0 hh1, sub_zero, Pi.zero_apply]
  have hZ_cov (i j : ι) : cov[Z i, Z j; P] = C i j := by
    rw [TauCeti.covariance_congr_ae (hZ_hae i) (hZ_hae j)]
    have hm (k : ℝ≥0) : MemLp (mvnFbm B₁ B₂ h k) 2 P := memLp_two_mvnFbm hB₁ hB₂ hindepB hh0 hh1 k
    change cov[mvnFbm B₁ B₂ h (a i) - mvnFbm B₁ B₂ h (b i),
        mvnFbm B₁ B₂ h (a j) - mvnFbm B₁ B₂ h (b j); P] = _
    rw [covariance_sub_left (hm _) (hm _) ((hm _).sub (hm _)),
      covariance_sub_right (hm _) (hm _) (hm _), covariance_sub_right (hm _) (hm _) (hm _),
      covariance_mvnFbm hB₁ hB₂ hindepB hh0 hh1, covariance_mvnFbm hB₁ hB₂ hindepB hh0 hh1,
      covariance_mvnFbm hB₁ hB₂ hindepB hh0 hh1, covariance_mvnFbm hB₁ hB₂ hindepB hh0 hh1, hC]
    ring
  exact map_eq_gaussianProcessLaw_of_isGaussianProcess hZ_meas hZ_gp hZ_mean hZ_cov

/-- For fixed `h ∈ (0, 1)`, the unit-increment sequence `unitIncrementSeq (mvnFbm B₁ B₂ h)` has
canonical fractional Gaussian noise path law `fbmIncrementLaw h hh0 hh1.le`. -/
theorem map_unitIncrementSeq_mvnFbm :
    P.map (fun ω n ↦ unitIncrementSeq (mvnFbm B₁ B₂ h) n ω) = fbmIncrementLaw h hh0 hh1.le := by
  have hpath_ae : (fun ω n ↦ unitIncrementSeq (mvnFbm B₁ B₂ h) n ω) =ᵐ[P]
      fun ω (n : ℕ) ↦ fbmREMk B₁ B₂ hB₁ hB₂ (fun _ ↦ h) ((n : ℝ≥0) + 1) ω -
        fbmREMk B₁ B₂ hB₁ hB₂ (fun _ ↦ h) (n : ℝ≥0) ω :=
    (mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ funext fun n ↦ by
      simp only [unitIncrementSeq_apply]; rw [hω ((n : ℝ≥0) + 1), hω (n : ℝ≥0)]
  obtain ⟨hK, hmap⟩ := map_fbmREMk_diff_eq_gaussianProcessLaw hB₁ hB₂ hindepB hh0 hh1
    (fun n : ℕ ↦ (n : ℝ≥0) + 1) (fun n : ℕ ↦ (n : ℝ≥0))
    (fun i j ↦ fbmIncrementCorr h ((i : ℤ) - j).natAbs) fun i j ↦ by
      have hre (a : ℕ) : ((a : ℝ≥0) + 1) = ((a + 1 : ℕ) : ℝ≥0) := by push_cast; rfl
      rw [hre i, hre j, fbmIncrementCorr_eq_fbmCov_diff]
  rw [Measure.map_congr hpath_ae, fbmIncrementLaw_def]; exact hmap

/-- Strict stationarity of `unitIncrementSeq (mvnFbm B₁ B₂ h)` for fixed `h ∈ (0, 1)`. -/
theorem isStationaryProcess_unitIncrementSeq_mvnFbm :
    IsStationaryProcess (unitIncrementSeq (mvnFbm B₁ B₂ h)) P := by
  rw [isStationaryProcess_iff_measurePreserving_pathShiftBy_one
      (aemeasurable_unitIncrementSeq_mvnFbm hB₁ hB₂ (h := h)),
    map_unitIncrementSeq_mvnFbm hB₁ hB₂ hindepB hh0 hh1]
  simpa only [show (fun (ω : ℕ → ℝ) s ↦ ω s) = id from rfl, Measure.map_id] using
    (isStationaryProcess_iff_measurePreserving_pathShiftBy_one fun n ↦
      (measurable_pi_apply n).aemeasurable).mp
      (isStationaryCenteredGaussianSeq_eval_fbmIncrementLaw hh0 hh1.le).isStationaryProcess

/-- Ergodicity of `unitIncrementSeq (mvnFbm B₁ B₂ h)` for fixed `h ∈ (0, 1)`. -/
theorem isErgodicProcess_unitIncrementSeq_mvnFbm :
    IsErgodicProcess (unitIncrementSeq (mvnFbm B₁ B₂ h)) P := by
  rw [isErgodicProcess_iff_ergodic_pathShiftBy_one
      (aemeasurable_unitIncrementSeq_mvnFbm hB₁ hB₂ (h := h)),
    map_unitIncrementSeq_mvnFbm hB₁ hB₂ hindepB hh0 hh1]
  simpa only [show (fun (ω : ℕ → ℝ) s ↦ ω s) = id from rfl, Measure.map_id] using
    (isErgodicProcess_iff_ergodic_pathShiftBy_one fun n ↦
      (measurable_pi_apply n).aemeasurable).mp (isErgodicProcess_eval_fbmIncrementLaw hh0 hh1)

end MvnFbm

/-! ### 2. Disintegration Bridges and Strictly Stationary Increments (Definition IV.1) -/

private lemma measurable_rpow_mul_H {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ}
    (hH_meas : Measurable H) (a q : ℝ) : Measurable (fun ω ↦ a ^ (q * H ω)) :=
  measurable_const.pow (measurable_const.mul hH_meas)

private lemma rpow_mul_H_le_max {a q h : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) : a ^ (q * h) ≤ max 1 (a ^ q) := by
  rcases eq_or_lt_of_le ha with rfl | _
  · rw [Real.zero_rpow (mul_pos hq hh.1).ne']; exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_or_gt a 1 with ha1 | ha1
    · exact (Real.rpow_le_one ha ha1 (mul_pos hq hh.1).le).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le ha1.le
        (mul_le_of_le_one_right hq.le hh.2.le)).trans (le_max_right _ _)

private lemma integrable_rpow_mul_H {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : Ω → ℝ} (hH_meas : Measurable H)
    (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    Integrable (fun ω ↦ a ^ (q * H ω)) P :=
  Integrable.mono' (integrable_const (max 1 (a ^ q)))
    (measurable_rpow_mul_H hH_meas a q).aestronglyMeasurable
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ha _)]; exact rpow_mul_H_le_max ha hq (hH_mem ω))

private lemma ae_mem_Ioo_map_H {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ h ∂(P.map H), h ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff, show {a | ¬a ∈ Set.Ioo (0 : ℝ) 1} = (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
    Measure.map_apply hH_meas measurableSet_Ioo.compl,
    show H ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ = ∅ by ext ω; simp [hH_mem ω], measure_empty]

private lemma lintegral_comp_dyadicPairMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P)
    {Ψ : DyadicPair × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) ∂P =
      ∫⁻ h, (∫⁻ ω, Ψ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, h) ∂P) ∂(P.map H) :=
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  lintegral_comp_indepFun (measurable_dyadicPairMk B₁ B₂ hB₁ hB₂) hH_meas
    (indepFun_dyadicPairMk hB₁ hB₂ hindepH) hΨ

private lemma integral_comp_dyadicPairMk {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P)
    {Φ : DyadicPair × ℝ → G} (hΦ : Measurable Φ)
    (hint : Integrable (fun ω ↦ Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω)) P) :
    ∫ ω, Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) ∂P =
      ∫ h, (∫ ω, Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, h) ∂P) ∂(P.map H) :=
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  integral_comp_indepFun (measurable_dyadicPairMk B₁ B₂ hB₁ hB₂) hH_meas
    (indepFun_dyadicPairMk hB₁ hB₂ hindepH) hΦ hint

/-- Disintegration (law of total expectation) for a measurable single-time observable
`φ (fbmRE B₁ B₂ H t ω)` when `(B₁, B₂)` is independent of `H`. -/
theorem integral_fun_fbmRE {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P)
    {t : ℝ≥0} {φ : ℝ → G} (hφ : Measurable φ)
    (hint : Integrable (fun ω ↦ φ (fbmRE B₁ B₂ H t ω)) P) :
    ∫ ω, φ (fbmRE B₁ B₂ H t ω) ∂P =
      ∫ h, (∫ ω, φ (mvnFbm B₁ B₂ h t ω) ∂P) ∂(P.map H) := by
  let Φ : DyadicPair × ℝ → G := fun q ↦ φ (mvnFbmFromPath q.2 t q.1.1 q.1.2)
  have hΦ : Measurable Φ := hφ.comp (measurable_mvnFbmFromPath_curried t)
  have hae : (fun ω ↦ φ (fbmRE B₁ B₂ H t ω)) =ᵐ[P]
      fun ω ↦ Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ congrArg φ (hω t)
  rw [integral_congr_ae hae,
    integral_comp_dyadicPairMk hB₁ hB₂ hH_meas hindepH hΦ (hint.congr hae)]
  exact integral_congr_ae (ae_of_all _ fun h ↦ integral_congr_ae
    ((mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ congrArg φ (hω t).symm))

/-- Disintegration (law of total expectation) for a measurable two-time observable
`φ (fbmRE B₁ B₂ H s ω) (fbmRE B₁ B₂ H t ω)` when `(B₁, B₂)` is independent of `H`. -/
theorem integral_pair_fbmRE {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P)
    {s t : ℝ≥0} {φ : ℝ → ℝ → G} (hφ : Measurable (Function.uncurry φ))
    (hint : Integrable (fun ω ↦ φ (fbmRE B₁ B₂ H s ω) (fbmRE B₁ B₂ H t ω)) P) :
    ∫ ω, φ (fbmRE B₁ B₂ H s ω) (fbmRE B₁ B₂ H t ω) ∂P =
      ∫ h, (∫ ω, φ (mvnFbm B₁ B₂ h s ω) (mvnFbm B₁ B₂ h t ω) ∂P) ∂(P.map H) := by
  let Φ : DyadicPair × ℝ → G := fun q ↦
    φ (mvnFbmFromPath q.2 s q.1.1 q.1.2) (mvnFbmFromPath q.2 t q.1.1 q.1.2)
  have hΦ : Measurable Φ :=
    hφ.comp ((measurable_mvnFbmFromPath_curried s).prodMk (measurable_mvnFbmFromPath_curried t))
  have hae : (fun ω ↦ φ (fbmRE B₁ B₂ H s ω) (fbmRE B₁ B₂ H t ω)) =ᵐ[P]
      fun ω ↦ Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ congrArg₂ φ (hω s) (hω t)
  rw [integral_congr_ae hae,
    integral_comp_dyadicPairMk hB₁ hB₂ hH_meas hindepH hΦ (hint.congr hae)]
  exact integral_congr_ae (ae_of_all _ fun h ↦ integral_congr_ae
    ((mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ congrArg₂ φ (hω s).symm (hω t).symm))

private lemma map_processIncrement_shift_mvnFbm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (τ s : ℝ≥0) (K : ℕ) (t : Fin K → ℝ≥0) :
    P.map (fun ω (i : Fin K) ↦ processIncrement (mvnFbm B₁ B₂ h) τ (t i + s) ω) =
      P.map (fun ω (i : Fin K) ↦ processIncrement (mvnFbm B₁ B₂ h) τ (t i) ω) := by
  let C : Fin K → Fin K → ℝ := fun i j ↦ fbmCov h (t i + τ) (t j + τ) -
    fbmCov h (t i + τ) (t j) - fbmCov h (t i) (t j + τ) + fbmCov h (t i) (t j)
  have hcov (r : ℝ≥0) (i j : Fin K) : fbmCov h (t i + r + τ) (t j + r + τ) -
      fbmCov h (t i + r + τ) (t j + r) - fbmCov h (t i + r) (t j + r + τ) +
      fbmCov h (t i + r) (t j + r) = C i j := by
    simp only [C, fbmCov_apply, NNReal.coe_add]
    have hsub (a b c d : ℝ) : (a + r + c) - (b + r + d) = (a + c) - (b + d) := by ring
    have hsub1 (a b c : ℝ) : (a + r + c) - (b + r) = (a + c) - b := by ring
    have hsub2 (a b d : ℝ) : (a + r) - (b + r + d) = a - (b + d) := by ring
    simp only [add_sub_add_right_eq_sub, hsub, hsub1, hsub2]
    ring
  have hae (r : ℝ≥0) : (fun ω (i : Fin K) ↦ processIncrement (mvnFbm B₁ B₂ h) τ (t i + r) ω) =ᵐ[P]
      fun ω (i : Fin K) ↦ fbmREMk B₁ B₂ hB₁ hB₂ (fun _ ↦ h) (t i + r + τ) ω -
        fbmREMk B₁ B₂ hB₁ hB₂ (fun _ ↦ h) (t i + r) ω :=
    (mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ funext fun i ↦ by
      simp only [processIncrement_apply]; rw [hω (t i + r + τ), hω (t i + r)]
  obtain ⟨hKs, h1⟩ := map_fbmREMk_diff_eq_gaussianProcessLaw hB₁ hB₂ hindepB hh0 hh1
    (fun i ↦ t i + s + τ) (fun i ↦ t i + s) C fun i j ↦ (hcov s i j).symm
  obtain ⟨hK0, h0⟩ := map_fbmREMk_diff_eq_gaussianProcessLaw hB₁ hB₂ hindepB hh0 hh1
    (fun i ↦ t i + 0 + τ) (fun i ↦ t i + 0) C fun i j ↦ (hcov 0 i j).symm
  rw [Measure.map_congr (hae s), h1, Subsingleton.elim hKs hK0, ← h0, ← Measure.map_congr (hae 0)]
  simp only [add_zero]

private lemma gaussianDensity_eq_gaussianPDFReal (h : ℝ) (t : ℝ≥0) (x : ℝ) :
    gaussianDensity h (t : ℝ) x = gaussianPDFReal 0 (((t : ℝ) ^ (2 * h)).toNNReal) x := by
  simp only [gaussianDensity_apply, gaussianPDFReal_def, sub_zero, one_div,
    Real.coe_toNNReal _ (Real.rpow_nonneg t.coe_nonneg _), neg_div]

private lemma measurable_gaussianDensity_uncurry (t : ℝ≥0) :
    Measurable (fun q : ℝ × ℝ ↦ gaussianDensity q.1 (t : ℝ) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ gaussianDensity q.1 (t : ℝ) q.2) =
      fun q : ℝ × ℝ ↦ (1 / Real.sqrt (2 * Real.pi * (t : ℝ) ^ (2 * q.1))) *
        Real.exp (-q.2 ^ 2 / (2 * (t : ℝ) ^ (2 * q.1))) := by
    ext q; simp [gaussianDensity_apply]
  have htpow : Measurable (fun q : ℝ × ℝ ↦ (t : ℝ) ^ (2 * q.1)) :=
    measurable_const.pow (measurable_const.mul measurable_fst)
  rw [heq]
  exact (measurable_const.div (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul htpow))).mul (Real.continuous_exp.measurable.comp
      (((measurable_snd.pow_const 2).neg).div (measurable_const.mul htpow)))

private lemma gaussianDensity_le_const {t : ℝ≥0} (ht : 0 < (t : ℝ)) {h : ℝ}
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    gaussianDensity h (t : ℝ) x ≤ (Real.sqrt (2 * Real.pi * min 1 ((t : ℝ) ^ 2)))⁻¹ := by
  have hpow_ge : min 1 ((t : ℝ) ^ 2) ≤ (t : ℝ) ^ (2 * h) := by
    rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
    · refine (min_le_right _ _).trans ?_; rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [hh.2])
    · exact (min_le_left _ _).trans (Real.one_le_rpow ht1.le (by linarith [hh.1]))
  have hm_pos : 0 < min 1 ((t : ℝ) ^ 2) := lt_min zero_lt_one (sq_pos_of_pos ht)
  have hsqrt_le : Real.sqrt (2 * Real.pi * min 1 ((t : ℝ) ^ 2)) ≤
      Real.sqrt (2 * Real.pi * (t : ℝ) ^ (2 * h)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
  have hexp_le : Real.exp (-x ^ 2 / (2 * (t : ℝ) ^ (2 * h))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
  rw [gaussianDensity_apply, one_div]
  exact ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (mul_one _)).trans
    (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le)

private lemma gaussianDensity_nonneg (h : ℝ) (t : ℝ≥0) (x : ℝ) :
    0 ≤ gaussianDensity h (t : ℝ) x := by rw [gaussianDensity_apply]; positivity

private lemma measurable_integral_gaussianDensity_H {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {H : Ω → ℝ} (hH_meas : Measurable H) (t : ℝ≥0) :
    Measurable (fun x : ℝ ↦ ∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P) :=
  (((measurable_gaussianDensity_uncurry t).comp
    ((hH_meas.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable.integral_prod_left'
    (μ := P)).measurable

private lemma measurable_gaussianReal_rpow (t : ℝ≥0) :
    Measurable (fun h : ℝ ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) :=
  measurable_gaussianReal.comp (measurable_const.prodMk
    (continuous_real_toNNReal.measurable.comp
      (measurable_const.pow (measurable_const.mul measurable_id))))

section FbmRE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ}
  (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
  (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
  {H : Ω → ℝ} (hH_meas : Measurable H) (hH_mem : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1)
  (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P)
include hB₁ hB₂ hindepB hH_meas hH_mem hindepH

/-- Continuous-time strict stationarity of finite-dimensional increment laws of `fbmRE B₁ B₂ H`
(Definition IV.1): for any lag `τ : ℝ≥0` and time shift `s : ℝ≥0`, the law of
`(processIncrement (fbmRE B₁ B₂ H) τ (t i + s))_{i : Fin K}` coincides with that of
`(processIncrement (fbmRE B₁ B₂ H) τ (t i))_{i : Fin K}`. -/
theorem map_processIncrement_shift_fbmRE (τ s : ℝ≥0) (K : ℕ) (t : Fin K → ℝ≥0) :
    P.map (fun ω (i : Fin K) ↦ processIncrement (fbmRE B₁ B₂ H) τ (t i + s) ω) =
      P.map (fun ω (i : Fin K) ↦ processIncrement (fbmRE B₁ B₂ H) τ (t i) ω) := by
  let Zmk (h : ℝ) (r : ℝ≥0) (w : DyadicPair) (i : Fin K) : ℝ :=
    mvnFbmFromPath h (t i + r + τ) w.1 w.2 - mvnFbmFromPath h (t i + r) w.1 w.2
  have hZmk (r : ℝ≥0) : Measurable (fun q : DyadicPair × ℝ ↦ Zmk q.2 r q.1) :=
    Measurable.of_eval fun _ ↦
      (measurable_mvnFbmFromPath_curried _).sub (measurable_mvnFbmFromPath_curried _)
  have hae (r : ℝ≥0) : (fun ω (i : Fin K) ↦ processIncrement (fbmRE B₁ B₂ H) τ (t i + r) ω) =ᵐ[P]
      fun ω ↦ Zmk (H ω) r (dyadicPairMk B₁ B₂ hB₁ hB₂ ω) :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦
      funext fun i ↦ by simp only [Zmk, fbmREMk, dyadicPairMk, processIncrement_apply, hω]
  have hae0 : (fun ω (i : Fin K) ↦ processIncrement (fbmRE B₁ B₂ H) τ (t i) ω) =ᵐ[P]
      fun ω ↦ Zmk (H ω) 0 (dyadicPairMk B₁ B₂ hB₁ hB₂ ω) :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ funext fun i ↦ by
      simp only [Zmk, fbmREMk, dyadicPairMk, add_zero, processIncrement_apply, hω]
  have hmap_m (r : ℝ≥0) : Measurable (fun ω ↦ Zmk (H ω) r (dyadicPairMk B₁ B₂ hB₁ hB₂ ω)) :=
    (hZmk r).comp ((measurable_dyadicPairMk B₁ B₂ hB₁ hB₂).prodMk hH_meas)
  rw [Measure.map_congr (hae s), Measure.map_congr hae0]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (hmap_m s) hA, Measure.map_apply (hmap_m 0) hA]
  let Ψ (r : ℝ≥0) : DyadicPair × ℝ → ℝ≥0∞ := fun q ↦ A.indicator (fun _ ↦ 1) (Zmk q.2 r q.1)
  have hΨ (r : ℝ≥0) : Measurable (Ψ r) := (measurable_const.indicator hA).comp (hZmk r)
  rw [← lintegral_indicator_one (hA.preimage (hmap_m s)),
    ← lintegral_indicator_one (hA.preimage (hmap_m 0)),
    show ((fun ω ↦ Zmk (H ω) s (dyadicPairMk B₁ B₂ hB₁ hB₂ ω)) ⁻¹' A).indicator 1 =
      fun ω ↦ Ψ s (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) from rfl,
    show ((fun ω ↦ Zmk (H ω) 0 (dyadicPairMk B₁ B₂ hB₁ hB₂ ω)) ⁻¹' A).indicator 1 =
      fun ω ↦ Ψ 0 (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) from rfl,
    lintegral_comp_dyadicPairMk hB₁ hB₂ hH_meas hindepH (hΨ s),
    lintegral_comp_dyadicPairMk hB₁ hB₂ hH_meas hindepH (hΨ 0)]
  refine lintegral_congr_ae ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h hh ↦ ?_)
  dsimp only
  have hm (r : ℝ≥0) : Measurable (fun ω ↦ Zmk h r (dyadicPairMk B₁ B₂ hB₁ hB₂ ω)) :=
    (hZmk r).comp ((measurable_dyadicPairMk B₁ B₂ hB₁ hB₂).prodMk measurable_const)
  have hae_h (r : ℝ≥0) : (fun ω ↦ Zmk h r (dyadicPairMk B₁ B₂ hB₁ hB₂ ω)) =ᵐ[P]
      fun ω i ↦ processIncrement (mvnFbm B₁ B₂ h) τ (t i + r) ω :=
    (mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ funext fun i ↦ by
      dsimp only [Zmk, dyadicPairMk]; simp only [processIncrement_apply, mvnFbm_apply, fbmREMk] at *
      rw [hω (t i + r + τ), hω (t i + r)]
  have hid (r : ℝ≥0) : ∫⁻ ω, Ψ r (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, h) ∂P =
      P.map (fun ω (i : Fin K) ↦ processIncrement (mvnFbm B₁ B₂ h) τ (t i + r) ω) A := by
    rw [Measure.map_congr (hae_h r).symm, Measure.map_apply (hm r) hA,
      ← lintegral_indicator_one (hA.preimage (hm r))]; rfl
  rw [hid s, hid 0]
  simpa only [add_zero] using congrFun (congrArg DFunLike.coe
    (map_processIncrement_shift_mvnFbm hB₁ hB₂ hindepB hh.1 hh.2 τ s K t)) A

/-- Strict stationarity of the discrete-time unit-increment sequence
`unitIncrementSeq (fbmRE B₁ B₂ H)` (Definition IV.1). -/
theorem isStationaryProcess_unitIncrementSeq_fbmRE :
    IsStationaryProcess (unitIncrementSeq (fbmRE B₁ B₂ H)) P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hae : ∀ n, AEMeasurable (unitIncrementSeq (fbmRE B₁ B₂ H) n) P := fun n ↦ by
    rw [unitIncrementSeq_def, processIncrement_def]
    exact (aemeasurable_fbmRE hB₁ hB₂ hH_meas _).sub (aemeasurable_fbmRE hB₁ hB₂ hH_meas _)
  refine (isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw hae).mpr fun n m ↦ ?_
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def,
    show (fun ω (i : Fin n) ↦ unitIncrementSeq (fbmRE B₁ B₂ H) (m + i.val) ω) =
      fun ω (i : Fin n) ↦
        processIncrement (fbmRE B₁ B₂ H) 1 ((i.val : ℝ≥0) + (m : ℝ≥0)) ω by
      ext ω i; simp only [unitIncrementSeq_apply, processIncrement_apply, Nat.cast_add, add_comm],
    show (fun ω (i : Fin n) ↦ unitIncrementSeq (fbmRE B₁ B₂ H) i.val ω) =
      fun ω (i : Fin n) ↦ processIncrement (fbmRE B₁ B₂ H) 1 (i.val : ℝ≥0) ω by
      ext ω i; simp only [unitIncrementSeq_apply, processIncrement_apply]]
  exact map_processIncrement_shift_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH
    1 (m : ℝ≥0) n (fun i ↦ (i.val : ℝ≥0))

/-! ### 3. Proposition IV.1: Marginal Law and Mixture Density -/

/-- Exact mixture marginal law of `fbmRE B₁ B₂ H t` for every `t : ℝ≥0`:
`P.map (fbmRE B₁ B₂ H t) = (P.map H).bind (fun h ↦ gaussianReal 0 ((t ^ (2 * h)).toNNReal))`. -/
theorem map_fbmRE (t : ℝ≥0) :
    P.map (fbmRE B₁ B₂ H t) =
      (P.map H).bind fun h ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal) := by
  have hmk_meas : Measurable (fbmREMk B₁ B₂ hB₁ hB₂ H t) := measurable_fbmREMk hB₁ hB₂ hH_meas t
  rw [Measure.map_congr ((fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ hω t)]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmk_meas hs,
    Measure.bind_apply hs (measurable_gaussianReal_rpow t).aemeasurable]
  let Ψ : DyadicPair × ℝ → ℝ≥0∞ :=
    fun q ↦ s.indicator (fun _ ↦ 1) (mvnFbmFromPath q.2 t q.1.1 q.1.2)
  have hΨ : Measurable Ψ :=
    (measurable_const.indicator hs).comp (measurable_mvnFbmFromPath_curried t)
  rw [← lintegral_indicator_one (hs.preimage hmk_meas),
    show ((fbmREMk B₁ B₂ hB₁ hB₂ H t) ⁻¹' s).indicator 1 =
      fun ω ↦ Ψ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) from rfl,
    lintegral_comp_dyadicPairMk hB₁ hB₂ hH_meas hindepH hΨ]
  refine lintegral_congr_ae ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h hh ↦ ?_)
  dsimp only
  have hm := measurable_fbmREMk hB₁ hB₂ (H := fun _ ↦ h) measurable_const t
  have hae_h := (mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦ hω t
  rw [← (hasLaw_mvnFbm hB₁ hB₂ hindepB hh.1 hh.2 t).map_eq, Measure.map_congr hae_h,
    Measure.map_apply hm hs, ← lintegral_indicator_one (hs.preimage hm)]; rfl

/-- `HasLaw` version of `map_fbmRE`. -/
theorem hasLaw_fbmRE (t : ℝ≥0) :
    HasLaw (fbmRE B₁ B₂ H t)
      ((P.map H).bind fun h ↦ gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal)) P :=
  ⟨aemeasurable_fbmRE hB₁ hB₂ hH_meas t, map_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t⟩

/-- Explicit Lebesgue-density mixture representation of the marginal law of `fbmRE B₁ B₂ H t`
for `0 < t` (Proposition IV.1). -/
theorem map_fbmRE_eq_withDensity {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    P.map (fbmRE B₁ B₂ H t) =
      volume.withDensity fun x ↦ ENNReal.ofReal (∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  rw [map_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs (measurable_gaussianReal_rpow t).aemeasurable, withDensity_apply _ hs]
  have hstep1 : ∫⁻ h, gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal) s ∂(P.map H) =
      ∫⁻ h, (∫⁻ x in s, ENNReal.ofReal (gaussianDensity h (t : ℝ) x)) ∂(P.map H) := by
    refine lintegral_congr_ae ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h _ ↦ ?_)
    dsimp only
    have hv : (((t : ℝ) ^ (2 * h)).toNNReal) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact (Real.rpow_pos_of_pos ht _).not_ge
    rw [gaussianReal_apply 0 hv s]
    exact setLIntegral_congr_fun hs fun x _ ↦ by
      rw [gaussianPDF_def, gaussianDensity_eq_gaussianPDFReal]
  have hswap : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (gaussianDensity q.1 (t : ℝ) q.2)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_gaussianDensity_uncurry t)
  rw [hstep1, lintegral_lintegral_swap hswap.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  have hmg : Measurable (fun h ↦ gaussianDensity h (t : ℝ) x) :=
    (measurable_gaussianDensity_uncurry t).comp (measurable_id.prodMk measurable_const)
  have hint_P : Integrable (fun ω ↦ gaussianDensity (H ω) (t : ℝ) x) P :=
    Integrable.mono' (integrable_const ((Real.sqrt (2 * Real.pi * min 1 ((t : ℝ) ^ 2)))⁻¹))
      (hmg.comp hH_meas).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (gaussianDensity_nonneg _ _ _)]
        exact gaussianDensity_le_const ht (hH_mem ω) x)
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_map_measure hmg.aestronglyMeasurable hH_meas.aemeasurable).mpr hint_P)
      (ae_of_all _ fun h ↦ gaussianDensity_nonneg h t x)]
  congr 1; exact integral_map hH_meas.aemeasurable hmg.aestronglyMeasurable

/-- For `0 < t`, `fbmRE B₁ B₂ H t` admits a probability density function with respect to
Lebesgue measure `volume` (Proposition IV.1). -/
theorem hasPDF_fbmRE {t : ℝ≥0} (ht : 0 < (t : ℝ)) : HasPDF (fbmRE B₁ B₂ H t) P volume :=
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  hasPDF_of_map_eq_withDensity (aemeasurable_fbmRE hB₁ hB₂ hH_meas t)
    (fun x ↦ ENNReal.ofReal (∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P))
    (ENNReal.continuous_ofReal.measurable.comp
      (measurable_integral_gaussianDensity_H P hH_meas t)).aemeasurable
    (map_fbmRE_eq_withDensity hB₁ hB₂ hindepB hH_meas hH_mem hindepH ht)

/-- Almost-everywhere identification of the Radon–Nikodym density `pdf (fbmRE B₁ B₂ H t) P volume`
with `x ↦ ENNReal.ofReal (∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P)` for `0 < t`. -/
theorem pdf_fbmRE_ae_eq {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    pdf (fbmRE B₁ B₂ H t) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  rw [pdf_def, map_fbmRE_eq_withDensity hB₁ hB₂ hindepB hH_meas hH_mem hindepH ht]
  exact Measure.rnDeriv_withDensity volume
    (ENNReal.continuous_ofReal.measurable.comp (measurable_integral_gaussianDensity_H P hH_meas t))

/-- Mixture density set-integral formula for `fbmRE B₁ B₂ H t` (`0 < t`):
`P.real {ω | fbmRE B₁ B₂ H t ω ∈ s} = ∫ x in s, ∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P`. -/
theorem measureReal_fbmRE_mem_eq_setIntegral {t : ℝ≥0} (ht : 0 < (t : ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) :
    P.real {ω | fbmRE B₁ B₂ H t ω ∈ s} =
      ∫ x in s, ∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  let p : ℝ → ℝ := fun x ↦ ∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ integral_nonneg fun _ ↦ gaussianDensity_nonneg _ _ _
  have hmap_eq := map_fbmRE_eq_withDensity hB₁ hB₂ hindepB hH_meas hH_mem hindepH ht
  have hae_meas := aemeasurable_fbmRE hB₁ hB₂ hH_meas t
  have : IsProbabilityMeasure (P.map (fbmRE B₁ B₂ H t)) :=
    (Measure.isProbabilityMeasure_map_iff hae_meas).mpr inferInstance
  have hp_int : Integrable p volume :=
    ⟨(measurable_integral_gaussianDensity_H P hH_meas t).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hp_nn), ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ, ← hmap_eq, measure_univ]
      exact ENNReal.one_lt_top⟩
  have hreal_map : P.real {ω | fbmRE B₁ B₂ H t ω ∈ s} = (P.map (fbmRE B₁ B₂ H t) s).toReal := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hae_meas hs]; rfl
  rw [hreal_map, hmap_eq, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (ae_of_all _ hp_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hp_nn x)]

/-- Set-integral mixture probability formula for `fbmRE B₁ B₂ H t` (`0 < t`):
`P.real {ω | fbmRE B₁ B₂ H t ω ∈ s} = ∫ ω, (∫ x in s, gaussianDensity (H ω) (t : ℝ) x) ∂P`. -/
theorem measureReal_fbmRE_mem_eq_integral {t : ℝ≥0} (ht : 0 < (t : ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) :
    P.real {ω | fbmRE B₁ B₂ H t ω ∈ s} =
      ∫ ω, (∫ x in s, gaussianDensity (H ω) (t : ℝ) x) ∂P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  have hae_meas := aemeasurable_fbmRE hB₁ hB₂ hH_meas t
  have hreal_map : P.real {ω | fbmRE B₁ B₂ H t ω ∈ s} = (P.map (fbmRE B₁ B₂ H t) s).toReal := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hae_meas hs]; rfl
  rw [hreal_map, map_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t,
    Measure.bind_apply hs (measurable_gaussianReal_rpow t).aemeasurable]
  let g : ℝ → ℝ := fun h ↦ ∫ x in s, gaussianDensity h (t : ℝ) x
  have hg_sm : StronglyMeasurable g :=
    (measurable_gaussianDensity_uncurry t).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict s)
  have hg_bdd : ∀ h ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g h ∧ g h ≤ 1 := fun h _ ↦ by
    refine ⟨setIntegral_nonneg hs fun x _ ↦ gaussianDensity_nonneg h t x, ?_⟩
    have hv : (((t : ℝ) ^ (2 * h)).toNNReal) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact (Real.rpow_pos_of_pos ht _).not_ge
    change ∫ x in s, gaussianDensity h (t : ℝ) x ≤ 1
    simp_rw [gaussianDensity_eq_gaussianPDFReal]
    exact (setIntegral_le_integral (integrable_gaussianPDFReal _ _)
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg _ _ x)).trans_eq
      (integral_gaussianPDFReal_eq_one 0 hv)
  have hg_int : Integrable g (P.map H) := Integrable.mono' (integrable_const (1 : ℝ))
    hg_sm.aestronglyMeasurable ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h hh ↦ by
      rw [Real.norm_of_nonneg (hg_bdd h hh).1]; exact (hg_bdd h hh).2)
  have hcongr : ∫⁻ h, gaussianReal 0 (((t : ℝ) ^ (2 * h)).toNNReal) s ∂(P.map H) =
      ∫⁻ h, ENNReal.ofReal (g h) ∂(P.map H) := by
    refine lintegral_congr_ae ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h _ ↦ ?_)
    dsimp only
    have hv : (((t : ℝ) ^ (2 * h)).toNNReal) ≠ 0 := by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact (Real.rpow_pos_of_pos ht _).not_ge
    rw [gaussianReal_apply_eq_integral 0 hv s]
    exact congrArg ENNReal.ofReal (setIntegral_congr_fun hs fun x _ ↦
      (gaussianDensity_eq_gaussianPDFReal h t x).symm)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h hh ↦ (hg_bdd h hh).1),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae
      ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h hh ↦ (hg_bdd h hh).1)),
    integral_map hH_meas.aemeasurable hg_sm.aestronglyMeasurable]

omit hB₁ hB₂ hindepB hindepH in
private lemma integral_gaussianDensity_H_eq
    {fH : ℝ → ℝ} (hfH_meas : Measurable fH) (hfH_nn : ∀ h, 0 ≤ fH h)
    (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h)) (t : ℝ≥0) (x : ℝ) :
    ∫ ω, gaussianDensity (H ω) (t : ℝ) x ∂P =
      ∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h := by
  have hmeas_g : Measurable (fun h ↦ gaussianDensity h (t : ℝ) x) :=
    (measurable_gaussianDensity_uncurry t).comp (measurable_id.prodMk measurable_const)
  rw [← integral_map hH_meas.aemeasurable hmeas_g.aestronglyMeasurable,
    ← Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioo_map_H P hH_meas hH_mem)]
  change ∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x ∂(P.map H) = _
  rw [hmapH]
  refine (setIntegral_withDensity_eq_setIntegral_toReal_smul (f := fun h ↦ ENNReal.ofReal (fH h))
    (ENNReal.continuous_ofReal.measurable.comp hfH_meas)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioo).trans ?_
  exact setIntegral_congr_fun measurableSet_Ioo fun h _ ↦ by
    rw [ENNReal.toReal_ofReal (hfH_nn h), smul_eq_mul, mul_comm]

/-- Proposition IV.1: when `H` has probability density `fH` with respect
to Lebesgue measure on `ℝ`, the marginal law of `fbmRE B₁ B₂ H t` (`0 < t`) has Lebesgue density
`x ↦ ∫ h in Set.Ioo 0 1, gaussianDensity h (t : ℝ) x * fH h`. -/
theorem pdf_fbmRE_eq_integral_gaussianDensity {t : ℝ≥0} (ht : 0 < (t : ℝ))
    {fH : ℝ → ℝ} (hfH_meas : Measurable fH) (hfH_nn : ∀ h, 0 ≤ fH h)
    (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h)) :
    P.map (fbmRE B₁ B₂ H t) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h) := by
  rw [map_fbmRE_eq_withDensity hB₁ hB₂ hindepB hH_meas hH_mem hindepH ht]
  congr 1; ext x; congr 1
  exact integral_gaussianDensity_H_eq hH_meas hH_mem hfH_meas hfH_nn hmapH t x

/-- Almost-everywhere `pdf` form of Proposition IV.1. -/
theorem pdf_fbmRE_ae_eq_integral_gaussianDensity {t : ℝ≥0} (ht : 0 < (t : ℝ))
    {fH : ℝ → ℝ} (hfH_meas : Measurable fH) (hfH_nn : ∀ h, 0 ≤ fH h)
    (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h)) :
    pdf (fbmRE B₁ B₂ H t) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h) := by
  have hsm : StronglyMeasurable (fun q : ℝ × ℝ ↦ gaussianDensity q.2 (t : ℝ) q.1 * fH q.2) :=
    (((measurable_gaussianDensity_uncurry t).comp
      (measurable_snd.prodMk measurable_fst)).mul (hfH_meas.comp measurable_snd)).stronglyMeasurable
  rw [pdf_def, pdf_fbmRE_eq_integral_gaussianDensity hB₁ hB₂ hindepB hH_meas hH_mem hindepH ht
    hfH_meas hfH_nn hmapH]
  exact Measure.rnDeriv_withDensity volume (ENNReal.continuous_ofReal.measurable.comp
    (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).measurable)

/-- Borel set-integral form of Proposition IV.1. -/
theorem measureReal_fbmRE_mem_eq_integral_density {t : ℝ≥0} (ht : 0 < (t : ℝ))
    {fH : ℝ → ℝ} (hfH_meas : Measurable fH) (hfH_nn : ∀ h, 0 ≤ fH h)
    (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h))
    {s : Set ℝ} (hs : MeasurableSet s) :
    P.real {ω | fbmRE B₁ B₂ H t ω ∈ s} =
      ∫ x in s, ∫ h in Set.Ioo (0 : ℝ) 1, gaussianDensity h (t : ℝ) x * fH h := by
  rw [measureReal_fbmRE_mem_eq_setIntegral hB₁ hB₂ hindepB hH_meas hH_mem hindepH ht hs]
  exact setIntegral_congr_fun hs fun x _ ↦
    integral_gaussianDensity_H_eq hH_meas hH_mem hfH_meas hfH_nn hmapH t x

/-! ### 4. Propositions IV.2–IV.5: Moments, Autocovariance, TAMSD, and Increments -/

/-- `P`-integrability of `|fbmRE B₁ B₂ H t ω - fbmRE B₁ B₂ H s ω| ^ q` for every `0 < q`. -/
theorem integrable_abs_rpow_fbmRE_sub {q : ℝ} (hq : 0 < q) (s t : ℝ≥0) :
    Integrable (fun ω ↦ |fbmRE B₁ B₂ H t ω - fbmRE B₁ B₂ H s ω| ^ q) P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  let Φ : DyadicPair × ℝ → ℝ := fun u ↦
    |mvnFbmFromPath u.2 t u.1.1 u.1.2 - mvnFbmFromPath u.2 s u.1.1 u.1.2| ^ q
  have hΦ : Measurable Φ := (continuous_abs.measurable.comp
    ((measurable_mvnFbmFromPath_curried t).sub (measurable_mvnFbmFromPath_curried s))).pow_const q
  have hae : (fun ω ↦ |fbmRE B₁ B₂ H t ω - fbmRE B₁ B₂ H s ω| ^ q) =ᵐ[P]
      fun ω ↦ Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦
      congrArg (fun d ↦ |d| ^ q) (congrArg₂ (· - ·) (hω t) (hω s))
  refine (integrable_congr hae).mpr ?_
  rw [integrable_comp_indepFun_iff (measurable_dyadicPairMk B₁ B₂ hB₁ hB₂) hH_meas
    (indepFun_dyadicPairMk hB₁ hB₂ hindepH) hΦ]
  have hbound : ∀ᵐ h ∂(P.map H), (∫⁻ ω, ‖Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, h)‖ₑ ∂P) ≤
      ENNReal.ofReal (absMomentConst q * max 1 (|(t : ℝ) - (s : ℝ)| ^ q)) := by
    filter_upwards [ae_mem_Ioo_map_H P hH_meas hH_mem] with h hh
    obtain ⟨hint_h, heq_h⟩ := integral_abs_rpow_mvnFbm_sub hB₁ hB₂ hindepB hh.1 hh.2 hq s t
    have hae_h : (fun ω ↦ Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, h)) =ᵐ[P]
        fun ω ↦ |mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q :=
      (mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ h).mono fun _ hω ↦
        congrArg (fun d ↦ |d| ^ q) (congrArg₂ (· - ·) (hω t).symm (hω s).symm)
    have hnn_h (ω) : 0 ≤ |mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q :=
      Real.rpow_nonneg (abs_nonneg _) _
    have hcongr : ∫⁻ ω, ‖Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, h)‖ₑ ∂P =
        ∫⁻ ω, ENNReal.ofReal (|mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q) ∂P :=
      lintegral_congr_ae (hae_h.mono fun ω hω ↦ by
        dsimp only; rw [show Φ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, h) =
          |mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q from hω,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_h ω)])
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ hnn_h), heq_h]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (rpow_mul_H_le_max (abs_nonneg _) hq hh) (absMomentConst_pos (by linarith)).le)
  exact (lintegral_mono_ae hbound).trans_lt
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)

/-- `q`-th absolute increment moment (`0 < q`) of `fbmRE B₁ B₂ H`:
`∫ ω, |fbmRE B₁ B₂ H t ω - fbmRE B₁ B₂ H s ω| ^ q ∂P` equals
`absMomentConst q * ∫ ω, |t - s| ^ (q * H ω) ∂P`. -/
theorem integral_abs_rpow_fbmRE_sub {q : ℝ} (hq : 0 < q) (s t : ℝ≥0) :
    ∫ ω, |fbmRE B₁ B₂ H t ω - fbmRE B₁ B₂ H s ω| ^ q ∂P =
      absMomentConst q * ∫ ω, |(t : ℝ) - (s : ℝ)| ^ (q * H ω) ∂P := by
  have hint := integrable_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH hq s t
  have hφ : Measurable (Function.uncurry fun y x : ℝ ↦ |y - x| ^ q) :=
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const q
  rw [integral_pair_fbmRE hB₁ hB₂ hH_meas hindepH hφ hint]
  have hcongr : (fun h : ℝ ↦ ∫ ω, |mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q ∂P) =ᵐ[P.map H]
      fun h ↦ absMomentConst q * |(t : ℝ) - (s : ℝ)| ^ (q * h) :=
    (ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h hh ↦
      (integral_abs_rpow_mvnFbm_sub hB₁ hB₂ hindepB hh.1 hh.2 hq s t).2
  change ∫ h, (∫ ω, |mvnFbm B₁ B₂ h t ω - mvnFbm B₁ B₂ h s ω| ^ q ∂P) ∂(P.map H) = _
  rw [integral_congr_ae hcongr, integral_const_mul]
  exact congrArg (absMomentConst q * ·) (integral_map hH_meas.aemeasurable
    (measurable_rpow_mul_H measurable_id _ q).aestronglyMeasurable)

/-- `P`-integrability of `|fbmRE B₁ B₂ H t ω| ^ q` for every `0 < q` (Proposition IV.2). -/
theorem integrable_abs_rpow_fbmRE {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    Integrable (fun ω ↦ |fbmRE B₁ B₂ H t ω| ^ q) P := by
  simpa only [fbmRE_zero, sub_zero] using
    integrable_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH hq 0 t

/-- `q`-th absolute moment of `fbmRE B₁ B₂ H t` (`0 < q`, general `0 ≤ t` form):
`∫ ω, |fbmRE B₁ B₂ H t ω| ^ q ∂P = absMomentConst q * ∫ ω, (t : ℝ) ^ (q * H ω) ∂P`. -/
theorem integral_abs_rpow_fbmRE {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    ∫ ω, |fbmRE B₁ B₂ H t ω| ^ q ∂P = absMomentConst q * ∫ ω, (t : ℝ) ^ (q * H ω) ∂P := by
  simpa only [fbmRE_zero, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] using
    integral_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH hq 0 t

/-- Proposition IV.2: for `0 < q` and `0 < (t : ℝ)`,
`∫ ω, |fbmRE B₁ B₂ H t ω| ^ q ∂P = absMomentConst q * momentGenFun P H (q * Real.log t)`. -/
theorem integral_abs_rpow_fbmRE_mgf {q : ℝ} (hq : 0 < q) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∫ ω, |fbmRE B₁ B₂ H t ω| ^ q ∂P =
      absMomentConst q * momentGenFun P H (q * Real.log (t : ℝ)) := by
  rw [integral_abs_rpow_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH hq t, momentGenFun_apply]
  congr 1; refine integral_congr_ae (ae_of_all P fun _ ↦ by
    dsimp only; rw [Real.rpow_def_of_pos ht]; congr 1; ring)

/-- Membership of `fbmRE B₁ B₂ H t` in `L^2(P)`. -/
theorem memLp_two_fbmRE (t : ℝ≥0) : MemLp (fbmRE B₁ B₂ H t) 2 P := by
  rw [memLp_two_iff_integrable_sq (aemeasurable_fbmRE hB₁ hB₂ hH_meas t).aestronglyMeasurable]
  simpa only [Real.rpow_two, sq_abs] using
    integrable_abs_rpow_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two t

/-- `P`-integrability of `fbmRE B₁ B₂ H t`. -/
theorem integrable_fbmRE (t : ℝ≥0) : Integrable (fbmRE B₁ B₂ H t) P :=
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  (memLp_two_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t).integrable one_le_two

/-- Mean-zero property `∫ ω, fbmRE B₁ B₂ H t ω ∂P = 0` for every `t : ℝ≥0`. -/
theorem integral_fbmRE_eq_zero (t : ℝ≥0) : ∫ ω, fbmRE B₁ B₂ H t ω ∂P = 0 := by
  have hint := integrable_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t
  change ∫ ω, id (fbmRE B₁ B₂ H t ω) ∂P = 0
  rw [integral_fun_fbmRE hB₁ hB₂ hH_meas hindepH measurable_id hint]
  exact integral_eq_zero_of_ae ((ae_mem_Ioo_map_H P hH_meas hH_mem).mono fun h hh ↦
    integral_mvnFbm_eq_zero hB₁ hB₂ hindepB hh.1 hh.2 t)

/-- Second moment of `fbmRE B₁ B₂ H t` (general `0 ≤ t` form):
`∫ ω, (fbmRE B₁ B₂ H t ω) ^ 2 ∂P = ∫ ω, (t : ℝ) ^ (2 * H ω) ∂P`. -/
theorem integral_fbmRE_sq (t : ℝ≥0) :
    ∫ ω, (fbmRE B₁ B₂ H t ω) ^ 2 ∂P = ∫ ω, (t : ℝ) ^ (2 * H ω) ∂P := by
  simpa only [absMomentConst_two, one_mul, Real.rpow_two, sq_abs] using
    integral_abs_rpow_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two t

/-- Second moment of `fbmRE B₁ B₂ H t` (`0 < t` MGF form, Proposition IV.2 `\label{msdfbmre}`):
`∫ ω, (fbmRE B₁ B₂ H t ω) ^ 2 ∂P = momentGenFun P H (2 * Real.log (t : ℝ))`. -/
theorem integral_fbmRE_sq_mgf {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    ∫ ω, (fbmRE B₁ B₂ H t ω) ^ 2 ∂P = momentGenFun P H (2 * Real.log (t : ℝ)) := by
  simpa only [absMomentConst_two, one_mul, Real.rpow_two, sq_abs] using
    integral_abs_rpow_fbmRE_mgf hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two ht

/-- Variance of `fbmRE B₁ B₂ H t` (general `0 ≤ t` form). -/
theorem variance_fbmRE (t : ℝ≥0) : Var[fbmRE B₁ B₂ H t; P] = ∫ ω, (t : ℝ) ^ (2 * H ω) ∂P := by
  rw [variance_of_integral_eq_zero (aemeasurable_fbmRE hB₁ hB₂ hH_meas t)
    (integral_fbmRE_eq_zero hB₁ hB₂ hindepB hH_meas hH_mem hindepH t)]
  exact integral_fbmRE_sq hB₁ hB₂ hindepB hH_meas hH_mem hindepH t

/-- Variance of `fbmRE B₁ B₂ H t` (`0 < t` MGF form). -/
theorem variance_fbmRE_mgf {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    Var[fbmRE B₁ B₂ H t; P] = momentGenFun P H (2 * Real.log (t : ℝ)) := by
  rw [variance_of_integral_eq_zero (aemeasurable_fbmRE hB₁ hB₂ hH_meas t)
    (integral_fbmRE_eq_zero hB₁ hB₂ hindepB hH_meas hH_mem hindepH t)]
  exact integral_fbmRE_sq_mgf hB₁ hB₂ hindepB hH_meas hH_mem hindepH ht

/-- Autocovariance kernel formula
`cov[fbmRE B₁ B₂ H s, fbmRE B₁ B₂ H t; P] = ∫ ω, fbmCov (H ω) s t ∂P` for `s, t : ℝ≥0`. -/
theorem covariance_fbmRE_eq (s t : ℝ≥0) :
    cov[fbmRE B₁ B₂ H s, fbmRE B₁ B₂ H t; P] = ∫ ω, fbmCov (H ω) s t ∂P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hm_s := memLp_two_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH s
  have hm_t := memLp_two_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t
  rw [covariance_eq_sub hm_s hm_t,
    integral_fbmRE_eq_zero hB₁ hB₂ hindepB hH_meas hH_mem hindepH s,
    integral_fbmRE_eq_zero hB₁ hB₂ hindepB hH_meas hH_mem hindepH t, mul_zero, sub_zero]
  change ∫ ω, fbmRE B₁ B₂ H s ω * fbmRE B₁ B₂ H t ω ∂P = _
  rw [integral_pair_fbmRE hB₁ hB₂ hH_meas hindepH (φ := (· * ·))
    (measurable_fst.mul measurable_snd) (hm_s.integrable_mul hm_t)]
  have hcongr : (fun h : ℝ ↦ ∫ ω, mvnFbm B₁ B₂ h s ω * mvnFbm B₁ B₂ h t ω ∂P) =ᵐ[P.map H]
      fun h ↦ fbmCov h s t := by
    filter_upwards [ae_mem_Ioo_map_H P hH_meas hH_mem] with h hh
    have hcov := covariance_eq_sub (memLp_two_mvnFbm hB₁ hB₂ hindepB hh.1 hh.2 s)
      (memLp_two_mvnFbm hB₁ hB₂ hindepB hh.1 hh.2 t)
    rw [integral_mvnFbm_eq_zero hB₁ hB₂ hindepB hh.1 hh.2 s,
      integral_mvnFbm_eq_zero hB₁ hB₂ hindepB hh.1 hh.2 t, mul_zero, sub_zero] at hcov
    exact hcov.symm.trans (covariance_mvnFbm hB₁ hB₂ hindepB hh.1 hh.2 s t)
  have hmeas_cov : Measurable (fun h : ℝ ↦ fbmCov h s t) := by
    simp only [fbmCov_def]
    exact measurable_const.mul (((measurable_rpow_mul_H measurable_id _ 2).add
      (measurable_rpow_mul_H measurable_id _ 2)).sub (measurable_rpow_mul_H measurable_id _ 2))
  change ∫ h, (∫ ω, mvnFbm B₁ B₂ h s ω * mvnFbm B₁ B₂ h t ω ∂P) ∂(P.map H) = _
  rw [integral_congr_ae hcongr, integral_map hH_meas.aemeasurable hmeas_cov.aestronglyMeasurable]

/-- Autocovariance formula for `fbmRE B₁ B₂ H` at `t, t + τ` (general `0 ≤ t, τ` form):
`cov[fbmRE B₁ B₂ H t, fbmRE B₁ B₂ H (t + τ); P]` equals
`(1 / 2) * ∫ ω, ((t + τ) ^ (2 * H ω) + t ^ (2 * H ω) - τ ^ (2 * H ω)) ∂P`. -/
theorem covariance_fbmRE (t τ : ℝ≥0) :
    cov[fbmRE B₁ B₂ H t, fbmRE B₁ B₂ H (t + τ); P] =
      (1 / 2 : ℝ) * ∫ ω, (((t : ℝ) + (τ : ℝ)) ^ (2 * H ω) + (t : ℝ) ^ (2 * H ω) -
        (τ : ℝ) ^ (2 * H ω)) ∂P := by
  rw [covariance_fbmRE_eq hB₁ hB₂ hindepB hH_meas hH_mem hindepH t (t + τ), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all P fun _ ↦ by
    dsimp only; rw [fbmCov_apply, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg τ.coe_nonneg]
    ring)

/-- Proposition IV.3: for `0 < (t : ℝ)` and `0 < (τ : ℝ)`,
`cov[fbmRE B₁ B₂ H t, fbmRE B₁ B₂ H (t + τ); P]` equals
`(1 / 2) * (M_H(2 log(t + τ)) + M_H(2 log t) - M_H(2 log τ))`. -/
theorem covariance_fbmRE_mgf {t τ : ℝ≥0} (ht : 0 < (t : ℝ)) (hτ : 0 < (τ : ℝ)) :
    cov[fbmRE B₁ B₂ H t, fbmRE B₁ B₂ H (t + τ); P] =
      (1 / 2 : ℝ) * (momentGenFun P H (2 * Real.log ((t : ℝ) + (τ : ℝ))) +
        momentGenFun P H (2 * Real.log (t : ℝ)) - momentGenFun P H (2 * Real.log (τ : ℝ))) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hint (a : ℝ) (ha : 0 ≤ a) := integrable_rpow_mul_H P hH_meas hH_mem ha zero_lt_two
  have heq : ∫ ω, (((t : ℝ) + (τ : ℝ)) ^ (2 * H ω) + (t : ℝ) ^ (2 * H ω) -
      (τ : ℝ) ^ (2 * H ω)) ∂P =
      (∫ ω, ((t : ℝ) + (τ : ℝ)) ^ (2 * H ω) ∂P + ∫ ω, (t : ℝ) ^ (2 * H ω) ∂P) -
        ∫ ω, (τ : ℝ) ^ (2 * H ω) ∂P :=
    (integral_sub ((hint _ (by positivity)).add (hint _ t.coe_nonneg))
      (hint _ τ.coe_nonneg)).trans
      (congrArg (· - _) (integral_add (hint _ (by positivity)) (hint _ t.coe_nonneg)))
  rw [covariance_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t τ, heq]
  simp only [momentGenFun_apply]
  have hrew (a : ℝ) (ha : 0 < a) : ∀ ω, a ^ (2 * H ω) = Real.exp (2 * Real.log a * H ω) :=
    fun ω ↦ by rw [Real.rpow_def_of_pos ha]; congr 1; ring
  simp_rw [hrew _ (add_pos ht hτ), hrew _ ht, hrew _ hτ]

private lemma integrable_tamsd_prod_fbmREMk (T : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun q : ℝ × Ω ↦
        (fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal (q.1 + τ)) q.2 -
          fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal q.1) q.2) ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (T - τ))).prod P) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  let F : ℝ × Ω → ℝ := fun q ↦
    (fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal (q.1 + τ)) q.2 -
      fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal q.1) q.2) ^ 2
  have hF_meas : Measurable F :=
    (((measurable_uncurry_fbmREMk hB₁ hB₂ hH_meas).comp
      ((continuous_real_toNNReal.measurable.comp (measurable_fst.add measurable_const)).prodMk
        measurable_snd)).sub
      ((measurable_uncurry_fbmREMk hB₁ hB₂ hH_meas).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          measurable_snd))).pow_const 2
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q ↦ sq_nonneg _)]
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (T - τ))
  have hlin_eq : (∫⁻ z, ENNReal.ofReal (F z) ∂(ν.prod P)) =
      ∫⁻ u, (∫⁻ ω, ENNReal.ofReal (F (u, ω)) ∂P) ∂ν :=
    lintegral_prod (ENNReal.ofReal ∘ F)
      (ENNReal.continuous_ofReal.measurable.comp hF_meas).aemeasurable
  change (∫⁻ z, ENNReal.ofReal (F z) ∂(ν.prod P)) < ∞
  rw [hlin_eq]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (T - τ),
      (∫⁻ ω, ENNReal.ofReal (F (u, ω)) ∂P) ≤ ENNReal.ofReal (max 1 (τ ^ 2)) := fun u hu ↦ by
    let s₀ : ℝ≥0 := Real.toNNReal u; let t₀ : ℝ≥0 := Real.toNNReal (u + τ)
    have hae_u : (fun ω ↦ F (u, ω)) =ᵐ[P]
        fun ω ↦ (fbmRE B₁ B₂ H t₀ ω - fbmRE B₁ B₂ H s₀ ω) ^ 2 :=
      (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ by simp only [F, s₀, t₀, hω]
    have hint_u : Integrable (fun ω ↦ (fbmRE B₁ B₂ H t₀ ω - fbmRE B₁ B₂ H s₀ ω) ^ 2) P := by
      simpa only [Real.rpow_two, sq_abs] using
        integrable_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two s₀ t₀
    have heq_u : ∫ ω, (fbmRE B₁ B₂ H t₀ ω - fbmRE B₁ B₂ H s₀ ω) ^ 2 ∂P =
        ∫ ω, τ ^ (2 * H ω) ∂P := by
      have hsub : |(t₀ : ℝ) - (s₀ : ℝ)| = τ := by
        rw [Real.coe_toNNReal _ (by linarith [hu.1]), Real.coe_toNNReal _ hu.1.le,
          add_sub_cancel_left, abs_of_nonneg hτ]
      simpa only [absMomentConst_two, one_mul, Real.rpow_two, sq_abs, hsub] using
        integral_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two s₀ t₀
    rw [lintegral_congr_ae (hae_u.mono fun _ hω ↦ congrArg ENNReal.ofReal hω),
      ← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ sq_nonneg _), heq_u]
    refine ENNReal.ofReal_le_ofReal (le_trans (integral_mono
      (integrable_rpow_mul_H P hH_meas hH_mem hτ zero_lt_two) (integrable_const (max 1 (τ ^ 2)))
      fun ω ↦ rpow_mul_H_le_max hτ zero_lt_two (hH_mem ω)) (by simp))
  refine (setLIntegral_mono' measurableSet_Ioc hbound).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Integrability of the TAMSD functional `tamsd (fbmRE B₁ B₂ H) T τ` for `0 ≤ τ < T`
(Proposition IV.4). -/
theorem integrable_tamsd_fbmRE {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    Integrable (tamsd (fbmRE B₁ B₂ H) T τ) P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hae : tamsd (fbmRE B₁ B₂ H) T τ =ᵐ[P]
      fun ω ↦ (1 / (T - τ)) * ∫ u in Set.Ioc (0 : ℝ) (T - τ),
        (fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal (u + τ)) ω -
          fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal u) ω) ^ 2 :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ by
      rw [tamsd_apply, intervalIntegral.integral_of_le (sub_pos.mpr hτT).le]
      congr 2; ext u; rw [hω, hω]
  exact ((integrable_tamsd_prod_fbmREMk hB₁ hB₂ hindepB hH_meas hH_mem hindepH T hτ
    ).integral_prod_right.const_mul (1 / (T - τ))).congr hae.symm

/-- Expectation of the TAMSD of `fbmRE B₁ B₂ H` for `0 ≤ τ < T` (general `rpow` form). -/
theorem integral_tamsd_fbmRE_eq {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    ∫ ω, tamsd (fbmRE B₁ B₂ H) T τ ω ∂P = ∫ ω, τ ^ (2 * H ω) ∂P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hint_prod := integrable_tamsd_prod_fbmREMk hB₁ hB₂ hindepB hH_meas hH_mem hindepH T hτ
  let F : ℝ × Ω → ℝ := fun q ↦
    (fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal (q.1 + τ)) q.2 -
      fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal q.1) q.2) ^ 2
  have hae : tamsd (fbmRE B₁ B₂ H) T τ =ᵐ[P] fun ω ↦
      (1 / (T - τ)) * ∫ u, F (u, ω) ∂(volume.restrict (Set.Ioc (0 : ℝ) (T - τ))) :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ by
      rw [tamsd_apply, intervalIntegral.integral_of_le (sub_pos.mpr hτT).le]
      congr 2; ext u; simp only [F, hω]
  rw [integral_congr_ae hae, integral_const_mul, ← integral_prod_symm F hint_prod,
    integral_prod F hint_prod]
  have hinner : ∀ u ∈ Set.Ioc (0 : ℝ) (T - τ), ∫ ω, F (u, ω) ∂P = ∫ ω, τ ^ (2 * H ω) ∂P := by
    intro u hu
    let s₀ : ℝ≥0 := Real.toNNReal u; let t₀ : ℝ≥0 := Real.toNNReal (u + τ)
    have hae_u : (fun ω ↦ F (u, ω)) =ᵐ[P]
        fun ω ↦ (fbmRE B₁ B₂ H t₀ ω - fbmRE B₁ B₂ H s₀ ω) ^ 2 :=
      (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ by simp only [F, s₀, t₀, hω]
    have hsub : |(t₀ : ℝ) - (s₀ : ℝ)| = τ := by
      rw [Real.coe_toNNReal _ (by linarith [hu.1]), Real.coe_toNNReal _ hu.1.le,
        add_sub_cancel_left, abs_of_nonneg hτ]
    rw [integral_congr_ae hae_u]
    simpa only [absMomentConst_two, one_mul, Real.rpow_two, sq_abs, hsub] using
      integral_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two s₀ t₀
  have hswap : ∫ u, (∫ ω, F (u, ω) ∂P) ∂(volume.restrict (Set.Ioc (0 : ℝ) (T - τ))) =
      ∫ _ in Set.Ioc (0 : ℝ) (T - τ), ∫ ω, τ ^ (2 * H ω) ∂P :=
    setIntegral_congr_fun measurableSet_Ioc hinner
  have hTτ : T - τ ≠ 0 := (sub_pos.mpr hτT).ne'
  rw [hswap, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (sub_pos.mpr hτT).le, smul_eq_mul]
  field_simp [hTτ]

/-- Proposition IV.4: for `0 < τ < T`,
`∫ ω, tamsd (fbmRE B₁ B₂ H) T τ ω ∂P = momentGenFun P H (2 * Real.log τ)`. -/
theorem integral_tamsd_fbmRE {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    ∫ ω, tamsd (fbmRE B₁ B₂ H) T τ ω ∂P = momentGenFun P H (2 * Real.log τ) := by
  rw [integral_tamsd_fbmRE_eq hB₁ hB₂ hindepB hH_meas hH_mem hindepH hτ.le hτT,
    momentGenFun_apply]
  exact integral_congr_ae (ae_of_all P fun _ ↦ by
    dsimp only; rw [Real.rpow_def_of_pos hτ]; congr 1; ring)

/-- Integrability of `(processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2` for `t, τ : ℝ≥0`
(Proposition IV.5). -/
theorem integrable_increment_sq_fbmRE (t τ : ℝ≥0) :
    Integrable (fun ω ↦ (processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2) P := by
  simpa only [processIncrement_def, Real.rpow_two, sq_abs] using
    integrable_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two t (t + τ)

/-- Second moment of the increment process of `fbmRE B₁ B₂ H` (general `0 ≤ τ` form):
`∫ ω, (processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2 ∂P = ∫ ω, (τ : ℝ) ^ (2 * H ω) ∂P`. -/
theorem integral_increment_sq_fbmRE (t τ : ℝ≥0) :
    ∫ ω, (processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2 ∂P =
      ∫ ω, (τ : ℝ) ^ (2 * H ω) ∂P := by
  simpa only [processIncrement_def, absMomentConst_two, one_mul, Real.rpow_two, sq_abs,
    NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg τ.coe_nonneg] using
    integral_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem hindepH zero_lt_two t (t + τ)

/-- Proposition IV.5 (`0 < τ` MGF form): for `0 < (τ : ℝ)`,
`∫ ω, (processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2 ∂P = momentGenFun P H (2 * Real.log τ)`. -/
theorem integral_increment_sq_fbmRE_mgf (t : ℝ≥0) {τ : ℝ≥0} (hτ : 0 < (τ : ℝ)) :
    ∫ ω, (processIncrement (fbmRE B₁ B₂ H) τ t ω) ^ 2 ∂P =
      momentGenFun P H (2 * Real.log (τ : ℝ)) := by
  rw [integral_increment_sq_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH t τ, momentGenFun_apply]
  exact integral_congr_ae (ae_of_all P fun _ ↦ by
    dsimp only; rw [Real.rpow_def_of_pos hτ]; congr 1; ring)

/-! ### 5. Theorem IV.1: Non-Ergodicity of FBMRE Increments -/

private noncomputable def incrCharObs {K : ℕ} (L : Fin K → ℕ) (z : Fin K → ℝ)
    (q : DyadicPair × ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin K, (z j : ℂ) *
    ((mvnFbmFromPath q.2 ((L j : ℝ≥0) + 1) q.1.1 q.1.2 -
      mvnFbmFromPath q.2 (L j : ℝ≥0) q.1.1 q.1.2 : ℝ) : ℂ))

omit [MeasurableSpace Ω] hB₁ hB₂ hindepB hH_meas hH_mem hindepH in
private lemma measurable_incrCharObs {K : ℕ} (L : Fin K → ℕ) (z : Fin K → ℝ) :
    Measurable (incrCharObs L z) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_mvnFbmFromPath_curried _).sub (measurable_mvnFbmFromPath_curried _)))))

omit [MeasurableSpace Ω] hB₁ hB₂ hindepB hH_meas hH_mem hindepH in
private lemma norm_incrCharObs {K : ℕ} (L : Fin K → ℕ) (z : Fin K → ℝ) (q : DyadicPair × ℝ) :
    ‖incrCharObs L z q‖ = 1 := by
  dsimp only [incrCharObs]
  have harg : Complex.I * ∑ j : Fin K, (z j : ℂ) *
      ((mvnFbmFromPath q.2 ((L j : ℝ≥0) + 1) q.1.1 q.1.2 -
        mvnFbmFromPath q.2 (L j : ℝ≥0) q.1.1 q.1.2 : ℝ) : ℂ) =
      (((∑ j : Fin K, z j * (mvnFbmFromPath q.2 ((L j : ℝ≥0) + 1) q.1.1 q.1.2 -
        mvnFbmFromPath q.2 (L j : ℝ≥0) q.1.1 q.1.2) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

omit hindepB hH_mem in
private lemma integral_incrCharObs_fbmRE {K : ℕ} (L : Fin K → ℕ) (z : Fin K → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * (unitIncrementSeq (fbmRE B₁ B₂ H) (L j) ω : ℂ)) ∂P =
      ∫ c, (∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * (unitIncrementSeq (mvnFbm B₁ B₂ c) (L j) ω : ℂ)) ∂P) ∂(P.map H) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hae : (fun ω ↦ Complex.exp (Complex.I * ∑ j : Fin K,
      (z j : ℂ) * (unitIncrementSeq (fbmRE B₁ B₂ H) (L j) ω : ℂ))) =ᵐ[P]
      fun ω ↦ incrCharObs L z (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ by
      dsimp only [incrCharObs, dyadicPairMk]; simp only [unitIncrementSeq_apply]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hω ((L j : ℝ≥0) + 1), hω (L j : ℝ≥0)]; rfl
  have hint : Integrable (fun ω ↦ incrCharObs L z (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω)) P :=
    Integrable.of_bound ((measurable_incrCharObs L z).comp
      ((measurable_dyadicPairMk B₁ B₂ hB₁ hB₂).prodMk hH_meas)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ (norm_incrCharObs L z _).le)
  rw [integral_congr_ae hae, integral_comp_dyadicPairMk hB₁ hB₂ hH_meas hindepH
    (measurable_incrCharObs L z) hint]
  refine integral_congr_ae (ae_of_all _ fun c ↦ integral_congr_ae ?_)
  exact (mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ c).mono fun _ hω ↦ by
    dsimp only [incrCharObs, dyadicPairMk]; simp only [unitIncrementSeq_apply]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω ((L j : ℝ≥0) + 1), hω (L j : ℝ≥0)]; rfl

private lemma parzen_cesaro_fbmRE_tendsto
    (K : ℕ) (t : Fin K → ℕ) (z : Fin K → ℝ) (h₀ : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ∑ τ ∈ Finset.range (n + 1),
        ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
          (z j : ℂ) * ((unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀) ω : ℂ) -
            (unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀ + τ) ω : ℂ))) ∂P)
      atTop
      (𝓝 (∫ c, ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * (unitIncrementSeq (mvnFbm B₁ B₂ c) (t j + h₀) ω : ℂ)) ∂P‖ ^ 2 : ℝ) : ℂ)
        ∂(P.map H))) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  let δ (L : ℕ) (q : DyadicPair × ℝ) : ℝ :=
    mvnFbmFromPath q.2 ((L : ℝ≥0) + 1) q.1.1 q.1.2 - mvnFbmFromPath q.2 (L : ℝ≥0) q.1.1 q.1.2
  have hδ (L : ℕ) : Measurable (δ L) :=
    (measurable_mvnFbmFromPath_curried _).sub (measurable_mvnFbmFromPath_curried _)
  let Φ (τ : ℕ) : DyadicPair × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * ∑ j : Fin K,
    (z j : ℂ) * ((δ (t j + h₀) q : ℂ) - (δ (t j + h₀ + τ) q : ℂ)))
  have hΦ_meas (τ : ℕ) : Measurable (Φ τ) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _
      fun _ _ ↦ measurable_const.mul ((Complex.continuous_ofReal.measurable.comp (hδ _)).sub
        (Complex.continuous_ofReal.measurable.comp (hδ _)))))
  have hΦ_norm (τ : ℕ) (q : DyadicPair × ℝ) : ‖Φ τ q‖ = 1 := by
    dsimp only [Φ]
    rw [show Complex.I * ∑ j : Fin K, (z j : ℂ) * ((δ (t j + h₀) q : ℂ) - (δ (t j + h₀ + τ) q : ℂ))
        = ((∑ j : Fin K, z j * (δ (t j + h₀) q - δ (t j + h₀ + τ) q) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let gτ (τ : ℕ) (c : ℝ) : ℂ := ∫ ω, Φ τ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, c) ∂P
  have hgτ_int (τ : ℕ) : Integrable (gτ τ) (P.map H) := by
    have hW_meas := measurable_dyadicPairMk B₁ B₂ hB₁ hB₂
    have : IsProbabilityMeasure (P.map (dyadicPairMk B₁ B₂ hB₁ hB₂)) :=
      (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
    have heq : (fun c ↦ ∫ w, Φ τ (w, c) ∂(P.map (dyadicPairMk B₁ B₂ hB₁ hB₂))) = gτ τ := by
      ext c; exact integral_map hW_meas.aemeasurable
        ((hΦ_meas τ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact heq ▸ (Integrable.of_bound (hΦ_meas τ).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ (hΦ_norm τ q).le)).integral_prod_right
  let ψ (n : ℕ) (c : ℝ) : ℂ :=
    ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ∑ τ ∈ Finset.range (n + 1), gτ τ c
  have hψ_norm (n : ℕ) (c : ℝ) : ‖ψ n c‖ ≤ 1 := by
    have h1n : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    calc ‖ψ n c‖ = (1 / ((n : ℝ) + 1)) * ‖∑ τ ∈ Finset.range (n + 1), gτ τ c‖ := by
          rw [norm_mul, Complex.norm_of_nonneg h1n]
      _ ≤ (1 / ((n : ℝ) + 1)) * ∑ τ ∈ Finset.range (n + 1), (1 : ℝ) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦
            (norm_integral_le_integral_norm _).trans_eq (by simp [hΦ_norm]))) h1n
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast; field_simp
  have hrew_lhs (n : ℕ) : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * ∑ τ ∈ Finset.range (n + 1),
      ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * ((unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀) ω : ℂ) -
          (unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀ + τ) ω : ℂ))) ∂P =
      ∫ c, ψ n c ∂(P.map H) := by
    have heq_τ (τ : ℕ) : ∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * ((unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀) ω : ℂ) -
          (unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀ + τ) ω : ℂ))) ∂P =
        ∫ c, gτ τ c ∂(P.map H) := by
      have hae : (fun ω ↦ Complex.exp (Complex.I * ∑ j : Fin K,
          (z j : ℂ) * ((unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀) ω : ℂ) -
            (unitIncrementSeq (fbmRE B₁ B₂ H) (t j + h₀ + τ) ω : ℂ)))) =ᵐ[P]
          fun ω ↦ Φ τ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω) :=
        (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ by
          dsimp only [Φ, δ, dyadicPairMk]; simp only [unitIncrementSeq_apply]
          congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hω _, hω _, hω _, hω _]; rfl
      have hint_τ : Integrable (fun ω ↦ Φ τ (dyadicPairMk B₁ B₂ hB₁ hB₂ ω, H ω)) P :=
        Integrable.of_bound ((hΦ_meas τ).comp
          ((measurable_dyadicPairMk B₁ B₂ hB₁ hB₂).prodMk hH_meas)).aestronglyMeasurable
          1 (ae_of_all _ fun _ ↦ (hΦ_norm τ _).le)
      rw [integral_congr_ae hae,
        integral_comp_dyadicPairMk hB₁ hB₂ hH_meas hindepH (hΦ_meas τ) hint_τ]
    simp_rw [heq_τ]
    rw [← integral_finsetSum (Finset.range (n + 1)) fun τ _ ↦ hgτ_int τ, ← integral_const_mul]
  simp_rw [hrew_lhs]
  have hlim_ae : ∀ᵐ c ∂(P.map H), Tendsto (fun n ↦ ψ n c) atTop
      (𝓝 ((‖∫ ω, Complex.exp (Complex.I * ∑ j : Fin K,
        (z j : ℂ) * (unitIncrementSeq (mvnFbm B₁ B₂ c) (t j + h₀) ω : ℂ)) ∂P‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [ae_mem_Ioo_map_H P hH_meas hH_mem] with c hc
    have herg_c := isErgodicProcess_unitIncrementSeq_mvnFbm hB₁ hB₂ hindepB hc.1 hc.2
    refine ((parzen_ergodic_iff herg_c.isStationaryProcess).mp herg_c K t z h₀).congr fun n ↦ ?_
    dsimp only [ψ]; congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ integral_congr_ae
      ((mvnFbm_ae_eq_fbmREMk_forall hB₁ hB₂ c).mono fun _ hω ↦ by
        dsimp only [Φ, δ, dyadicPairMk]; simp only [unitIncrementSeq_apply]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hω _, hω _, hω _, hω _]; rfl)
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((integrable_finsetSum (Finset.range (n + 1)) fun τ _ ↦
      hgτ_int τ).const_mul _).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ fun c ↦ hψ_norm n c) hlim_ae

/-- Theorem IV.1 (`main.tex:427-447`): the unit-increment sequence
`unitIncrementSeq (fbmRE B₁ B₂ H)` is ergodic if and only if `H` is `P`-almost surely constant
(in which case FBMRE reduces to FBM). -/
theorem isErgodicProcess_unitIncrementSeq_fbmRE_iff :
    IsErgodicProcess (unitIncrementSeq (fbmRE B₁ B₂ H)) P ↔ ∃ c : ℝ, H =ᵐ[P] fun _ ↦ c := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  constructor
  · intro herg
    have hstat := isStationaryProcess_unitIncrementSeq_fbmRE hB₁ hB₂ hindepB hH_meas hH_mem hindepH
    let t : Fin 2 → ℕ := ![0, 1]; let z : Fin 2 → ℝ := ![1, 1]
    have heq_lim := tendsto_nhds_unique
      (parzen_cesaro_fbmRE_tendsto hB₁ hB₂ hindepB hH_meas hH_mem hindepH 2 t z 0)
      ((parzen_ergodic_iff hstat).mp herg 2 t z 0)
    let f : ℝ → ℝ := fun c ↦ Real.exp (-((2 : ℝ) ^ (2 * c)) / 2)
    let g : ℝ → ℂ := fun c ↦ ∫ ω, Complex.exp (Complex.I * ∑ j : Fin 2,
      (z j : ℂ) * (unitIncrementSeq (mvnFbm B₁ B₂ c) (t j + 0) ω : ℂ)) ∂P
    have hg_ae : g =ᵐ[P.map H] fun c ↦ ((f c : ℝ) : ℂ) := by
      filter_upwards [ae_mem_Ioo_map_H P hH_meas hH_mem] with c hc
      have hsum (ω) : (∑ j : Fin 2, (z j : ℂ) *
          (unitIncrementSeq (mvnFbm B₁ B₂ c) (t j + 0) ω : ℂ)) = (mvnFbm B₁ B₂ c 2 ω : ℂ) := by
        simp only [Fin.sum_univ_two, t, z, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
          unitIncrementSeq_apply, Nat.cast_zero, zero_add, Nat.cast_one, one_mul,
          Complex.ofReal_one]
        rw [show ((1 : ℝ≥0) + 1) = (2 : ℝ≥0) by norm_num, mvnFbm_zero, sub_zero,
          ← Complex.ofReal_add, add_sub_cancel]
      dsimp only [g]; simp_rw [hsum]
      have hlaw := hasLaw_mvnFbm hB₁ hB₂ hindepB hc.1 hc.2 2
      have hchar : ∫ ω, Complex.exp (Complex.I * (mvnFbm B₁ B₂ c 2 ω : ℂ)) ∂P =
          charFun (P.map (mvnFbm B₁ B₂ c 2)) (1 : ℝ) := by
        have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I)) := by
          fun_prop
        rw [charFun_apply_real, integral_map hlaw.aemeasurable hcont.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by
          dsimp only; rw [Complex.ofReal_one, one_mul, mul_comm])
      rw [hchar, hlaw.map_eq, charFun_gaussianReal]
      simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (Real.rpow_nonneg zero_le_two _)]
      rw [show (((0 : ℝ) : ℂ) * Complex.I - (((2 : ℝ) ^ (2 * c) : ℝ) : ℂ) / 2) =
        ((-((2 : ℝ) ^ (2 * c)) / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    have hdis := integral_incrCharObs_fbmRE hB₁ hB₂ hH_meas hindepH (fun j ↦ t j + 0) z
    have heq_lhs : ∫ c, ((‖g c‖ ^ 2 : ℝ) : ℂ) ∂(P.map H) =
        ((∫ c, (f c) ^ 2 ∂(P.map H) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]; congr 1
      exact integral_congr_ae (hg_ae.mono fun c hc ↦ by
        dsimp only; rw [hc, Complex.norm_of_nonneg (Real.exp_pos _).le])
    have heq_rhs : ((‖∫ c, g c ∂(P.map H)‖ ^ 2 : ℝ) : ℂ) =
        (((∫ c, f c ∂(P.map H)) ^ 2 : ℝ) : ℂ) := by
      rw [integral_congr_ae hg_ae, integral_complex_ofReal,
        Complex.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    rw [hdis, heq_lhs, heq_rhs] at heq_lim
    have heq_real : ∫ c, (f c) ^ 2 ∂(P.map H) = (∫ c, f c ∂(P.map H)) ^ 2 :=
      Complex.ofReal_inj.mp heq_lim
    have hf_meas : Measurable f := Real.continuous_exp.measurable.comp
      (((measurable_const.pow (measurable_const.mul measurable_id)).neg).div_const 2)
    have hf_memLp : MemLp f 2 (P.map H) := MemLp.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun c ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.rpow_nonneg zero_le_two _)) zero_le_two))
    obtain ⟨α, hα⟩ := not_not.mp
      ((sq_integral_lt_integral_sq_iff hf_memLp).not.mp (by linarith : ¬ _ < _))
    have hα_P : ∀ᵐ ω ∂P, f (H ω) = α := by
      have h0 : (P.map H) {c : ℝ | f c = α}ᶜ = 0 := ae_iff.mp hα
      rw [Measure.map_apply hH_meas (measurableSet_eq_fun hf_meas measurable_const).compl] at h0
      exact ae_iff.mpr h0
    obtain ⟨ω₀, hω₀⟩ := hα_P.exists
    have hf_inj : Function.Injective f := StrictAnti.injective fun _ _ hxy ↦
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg
        (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))) zero_lt_two)
    exact ⟨H ω₀, hα_P.mono fun _ hω ↦ hf_inj (hω.trans hω₀.symm)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨ω₀, hω₀⟩ := hc.exists
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := (show c = H ω₀ from hω₀.symm) ▸ hH_mem ω₀
    exact (isErgodicProcess_unitIncrementSeq_mvnFbm hB₁ hB₂ hindepB hc_mem.1 hc_mem.2).congr_ae
      fun _ ↦ hc.mono fun _ hω ↦ by simp only [unitIncrementSeq_apply, fbmRE_apply, hω]

/-- Theorem IV.1 (`main.tex:427-447`): when `H` admits a Lebesgue density `fH`, the unit-increment
sequence `unitIncrementSeq (fbmRE B₁ B₂ H)` is not ergodic. -/
theorem not_isErgodicProcess_unitIncrementSeq_fbmRE_of_pdf {fH : ℝ → ℝ}
    (hmapH : P.map H = volume.withDensity fun h ↦ ENNReal.ofReal (fH h)) :
    ¬ IsErgodicProcess (unitIncrementSeq (fbmRE B₁ B₂ H)) P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  intro herg
  obtain ⟨c, hc⟩ := (isErgodicProcess_unitIncrementSeq_fbmRE_iff hB₁ hB₂ hindepB hH_meas hH_mem
    hindepH).mp herg
  have h1 : (P.map H) {c} = 1 := by
    rw [Measure.map_apply hH_meas (measurableSet_singleton c)]
    exact (prob_compl_eq_zero_iff (hH_meas (measurableSet_singleton c))).mp (ae_iff.mp hc)
  have h0 : (P.map H) {c} = 0 := by
    rw [hmapH, withDensity_apply _ (measurableSet_singleton c)]
    exact setLIntegral_measure_zero {c} _ Real.volume_singleton
  exact one_ne_zero (h1.symm.trans h0)

end FbmRE

/-! ### 6. Theorem IV.2: Simultaneous Trajectory Hölder Continuity -/

/-- Theorem IV.2 (`\label{fbmrecontinuity}`, `main.tex:449-462`): if `H` takes values in
`(H₁, 1)` for some `0 < H₁ < 1`, then `fbmRE B₁ B₂ H` on `[0, 1]` admits a coordinatewise
measurable, everywhere continuous modification whose trajectories are `P`-almost surely
`κ`-Hölder continuous simultaneously for all `κ ∈ (0, H₁)`. -/
theorem exists_holder_modification_fbmRE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindepB : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    {H : Ω → ℝ} (hH_meas : Measurable H) (hindepH : IndepFun (fun ω t ↦ (B₁ t ω, B₂ t ω)) H P)
    {H₁ : ℝ} (hH₁0 : 0 < H₁) (_hH₁1 : H₁ < 1) (hH_mem : ∀ ω, H ω ∈ Set.Ioo H₁ 1) :
    ∃ Y : Set.Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t, Measurable (Y t)) ∧
      IsModification P (fun t : Set.Icc (0 : ℝ) 1 ↦ fbmRE B₁ B₂ H (Real.toNNReal t)) Y ∧
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ᵐ ω ∂P, ∀ κ : ℝ≥0, (κ : ℝ) ∈ Set.Ioo 0 H₁ →
        ∃ K : ℝ≥0, HolderWith K κ (fun t ↦ Y t ω)) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hH_mem01 : ∀ ω, H ω ∈ Set.Ioo (0 : ℝ) 1 := fun ω ↦
    ⟨lt_trans hH₁0 (hH_mem ω).1, (hH_mem ω).2⟩
  let Xmk : Set.Icc (0 : ℝ) 1 → Ω → ℝ := fun t ω ↦ fbmREMk B₁ B₂ hB₁ hB₂ H (Real.toNNReal t) ω
  have hXmk_ae (t : Set.Icc (0 : ℝ) 1) :
      (fun ω ↦ fbmRE B₁ B₂ H (Real.toNNReal t) ω) =ᵐ[P] Xmk t :=
    (fbmRE_ae_eq_fbmREMk_forall hB₁ hB₂ H).mono fun _ hω ↦ hω (Real.toNNReal t)
  have hmom : ∀ q : ℝ, 1 / H₁ < q → ∃ C : ℝ, 0 < C ∧ ∀ s t : Set.Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ |Xmk t ω - Xmk s ω| ^ q) P ∧
      ∫ ω, |Xmk t ω - Xmk s ω| ^ q ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ (q * H₁) := by
    intro q hq_gt
    have hq : 0 < q := lt_trans (one_div_pos.mpr hH₁0) hq_gt
    refine ⟨absMomentConst q, absMomentConst_pos (by linarith), fun s t ↦ ?_⟩
    have hae_diff : (fun ω ↦ |Xmk t ω - Xmk s ω| ^ q) =ᵐ[P]
        fun ω ↦ |fbmRE B₁ B₂ H (Real.toNNReal t) ω - fbmRE B₁ B₂ H (Real.toNNReal s) ω| ^ q := by
      filter_upwards [hXmk_ae t, hXmk_ae s] with _ ht hs; rw [ht, hs]
    have hint := (integrable_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem01 hindepH hq
      (Real.toNNReal s) (Real.toNNReal t)).congr hae_diff.symm
    rw [integral_congr_ae hae_diff, integral_abs_rpow_fbmRE_sub hB₁ hB₂ hindepB hH_meas hH_mem01
      hindepH hq (Real.toNNReal s) (Real.toNNReal t),
      Real.coe_toNNReal _ t.2.1, Real.coe_toNNReal _ s.2.1]
    refine ⟨hint, mul_le_mul_of_nonneg_left ?_ (absMomentConst_pos (by linarith)).le⟩
    rw [← show ∫ _, |(t : ℝ) - (s : ℝ)| ^ (q * H₁) ∂P = |(t : ℝ) - (s : ℝ)| ^ (q * H₁) by simp]
    refine integral_mono (integrable_rpow_mul_H P hH_meas hH_mem01 (abs_nonneg _) hq)
      (integrable_const _) fun ω ↦ ?_
    rcases eq_or_lt_of_le (abs_nonneg ((t : ℝ) - (s : ℝ))) with h0 | hpos
    · rw [← h0, Real.zero_rpow (mul_pos hq (hH_mem01 ω).1).ne',
        Real.zero_rpow (mul_pos hq hH₁0).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos
        (abs_le.mpr ⟨by linarith [t.2.1, s.2.2], by linarith [t.2.2, s.2.1]⟩)
        (mul_le_mul_of_nonneg_left (hH_mem ω).1.le hq.le)
  obtain ⟨Y, hY_meas, hY_mod, hY_cont, hY_hold⟩ := exists_modification_holder_lt
    (fun t ↦ measurable_fbmREMk hB₁ hB₂ hH_meas (Real.toNNReal t)) hH₁0 hmom
  exact ⟨Y, hY_meas, (isModification_iff.mpr hXmk_ae).trans hY_mod, hY_cont, hY_hold⟩

end Papers.arxiv_2410_11546
