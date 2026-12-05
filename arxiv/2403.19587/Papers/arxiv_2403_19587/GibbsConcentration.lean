module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.BakryEmery
public import Papers.arxiv_2403_19587.Assumptions
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Canonical Gibbs Measures, Marginalization, and Concentration Bounds for tIPLA

Canonical unrescaled and rescaled `N`-particle Gibbs measures (`π_*^N`, `π_{z,*}^N`) and parameter
marginal (`π_Θ^N`), rescaling pushforward equivalences, product Fubini marginalization to the
marginal likelihood `k(θ)^N`, general second-moment and `W₂` concentration around the unique
minimizer for strongly log-concave Gibbs measures (proved via coordinate integration by parts and
smooth `ContDiffBump` convolution mollification), and specializations to `π_Θ^N` and `π_{z,*}^N`
for Tim Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin
Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.tIplaUnrescaledPotential`,
  `Papers.arxiv_2403_19587.tIplaInvariantMeasure`,
  `Papers.arxiv_2403_19587.tIplaRescaledInvariantMeasure`,
  `Papers.arxiv_2403_19587.tIplaThetaMarginal`.
* `Papers.arxiv_2403_19587.strongConvexOn_tIplaUnrescaledPotential`,
  `Papers.arxiv_2403_19587.isProbabilityMeasure_tIplaInvariantMeasure`,
  `Papers.arxiv_2403_19587.isProbabilityMeasure_tIplaRescaledInvariantMeasure`,
  `Papers.arxiv_2403_19587.isProbabilityMeasure_tIplaThetaMarginal`.
* `Papers.arxiv_2403_19587.map_tIplaRescale_tIplaInvariantMeasure`,
  `Papers.arxiv_2403_19587.map_tIplaUnrescale_tIplaRescaledInvariantMeasure`,
  `Papers.arxiv_2403_19587.map_tIplaStateTheta_tIplaRescaledInvariantMeasure`,
  `Papers.arxiv_2403_19587.tIplaThetaMarginal_eq_tilted`.
* `Papers.arxiv_2403_19587.memLp_two_id_tilted_of_strongConvexOn`,
  `Papers.arxiv_2403_19587.integrable_norm_sub_sq_tilted_of_strongConvexOn`,
  `Papers.arxiv_2403_19587.integral_norm_sub_sq_tilted_le_of_strongConvexOn`,
  `Papers.arxiv_2403_19587.wassersteinEDist_tilted_dirac_le_of_strongConvexOn`,
  `Papers.arxiv_2403_19587.wassersteinEDist_dirac_tilted_le_of_strongConvexOn`,
  `Papers.arxiv_2403_19587.integral_norm_sub_sq_tilted_le_of_linearIsometryEquiv`.
* `Papers.arxiv_2403_19587.prop2_thetaMarginal_wasserstein_of_strongConvexOn`,
  `Papers.arxiv_2403_19587.prop2_thetaMarginal_second_moment`,
  `Papers.arxiv_2403_19587.prop2_thetaMarginal_wasserstein`,
  `Papers.arxiv_2403_19587.prop2_dirac_thetaMarginal_wasserstein`,
  `Papers.arxiv_2403_19587.memLp_two_id_tIplaRescaledInvariantMeasure`,
  `Papers.arxiv_2403_19587.
    integral_norm_sub_rescaledJointMinimizer_sq_tIplaRescaledInvariantMeasure_le`,
  `Papers.arxiv_2403_19587.wassersteinEDist_tIplaRescaledInvariantMeasure_dirac_le`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 3.2, Proposition 1 (`\hypertarget{Prop1}{}`, line 243) & Appendix A
    (`\label{Proof3}`, line 1122): `tIplaUnrescaledPotential`, `tIplaInvariantMeasure`,
    `tIplaRescaledInvariantMeasure`, `tIplaThetaMarginal`,
    `map_tIplaRescale_tIplaInvariantMeasure`, `tIplaThetaMarginal_eq_tilted`.
  * Section 3.2, Proposition 2 (`\hypertarget{Prop2}{}`, lines 248–252):
    `integral_norm_sub_sq_tilted_le_of_strongConvexOn`,
    `prop2_thetaMarginal_wasserstein_of_strongConvexOn`, `prop2_thetaMarginal_wasserstein`,
    `prop2_dirac_thetaMarginal_wasserstein`.
  * Appendix A (`\label{Proof3}`, lines 1146–1157, stationary `z*` second-moment and `W₂` bound):
    `memLp_two_id_tIplaRescaledInvariantMeasure`,
    `integral_norm_sub_rescaledJointMinimizer_sq_tIplaRescaledInvariantMeasure_le`,
    `wassersteinEDist_tIplaRescaledInvariantMeasure_dirac_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Optimization.FirstOrder ProbabilityTheory Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Canonical Gibbs measures, rescaling equivalences, and `θ`-marginalization -/

section GibbsMeasuresAndMarginalization

variable {dθ dx N : ℕ}

/-- Unrescaled `N`-particle collective potential `∑ i : Fin N, U (θ, x^i)` on
`EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))`. -/
def tIplaUnrescaledPotential (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) : ℝ :=
  ∑ i : Fin N, U (tIplaStatePair s i)

/-- Definitional formula for `tIplaUnrescaledPotential`. -/
theorem tIplaUnrescaledPotential_def (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (s : tState(dθ, dx, N)) :
    tIplaUnrescaledPotential N U s = ∑ i : Fin N, U (tIplaStatePair s i) := by rfl

/-- Evaluating `tIplaUnrescaledPotential N U` on `tIplaUnrescale N z` recovers `tIplaPhi N U z`. -/
@[simp, grind =] theorem tIplaUnrescaledPotential_tIplaUnrescale (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    tIplaUnrescaledPotential N U (tIplaUnrescale N z) = tIplaPhi N U z := by
  rw [tIplaUnrescaledPotential_def, tIplaPhi_def]

/-- Bridge expressing `tIplaPhi N U z` as `tIplaUnrescaledPotential N U (tIplaUnrescale N z)`. -/
theorem tIplaPhi_eq_tIplaUnrescaledPotential_unrescale (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (z : tState(dθ, dx, N)) :
    tIplaPhi N U z = tIplaUnrescaledPotential N U (tIplaUnrescale N z) :=
  (tIplaUnrescaledPotential_tIplaUnrescale N U z).symm

/-- Evaluating `tIplaPhi N U` on `tIplaRescale N s` yields `tIplaUnrescaledPotential N U s` when
`0 < N`. -/
@[simp, grind =] theorem tIplaPhi_tIplaRescale (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (s : tState(dθ, dx, N)) :
    tIplaPhi N U (tIplaRescale N s) = tIplaUnrescaledPotential N U s := by
  rw [tIplaPhi_eq_tIplaUnrescaledPotential_unrescale, tIplaUnrescale_tIplaRescale hN]

/-- Evaluation of `tIplaUnrescaledPotential N U` on an explicit `tIplaState θ X` constructor. -/
@[simp, grind =] theorem tIplaUnrescaledPotential_tIplaState (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (X : Fin N → EuclideanSpace ℝ (Fin dx)) :
    tIplaUnrescaledPotential N U (tIplaState θ X) = ∑ i : Fin N, U (tIplaPair θ (X i)) := by
  simp [tIplaUnrescaledPotential_def]

/-- Canonical unrescaled `N`-particle Gibbs measure `π_*^N` on `tState(dθ, dx, N)` with density
proportional to `exp (-∑_{i=1}^N U(θ, x^i))` against Lebesgue volume. -/
def tIplaInvariantMeasure (N : ℕ) (U : tPair(dθ, dx) → ℝ) : Measure (tState(dθ, dx, N)) :=
  (volume : Measure (tState(dθ, dx, N))).tilted (fun s ↦ -tIplaUnrescaledPotential N U s)

/-- Definitional formula for `tIplaInvariantMeasure`. -/
theorem tIplaInvariantMeasure_def (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    tIplaInvariantMeasure N U =
      (volume : Measure (tState(dθ, dx, N))).tilted (fun s ↦ -tIplaUnrescaledPotential N U s) := by
  rfl

/-- Canonical rescaled `N`-particle Gibbs measure `π_{z,*}^N` on `tState(dθ, dx, N)` with density
proportional to `exp (-tIplaPhi N U z)` against Lebesgue volume. -/
def tIplaRescaledInvariantMeasure (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    Measure (tState(dθ, dx, N)) :=
  (volume : Measure (tState(dθ, dx, N))).tilted (fun z ↦ -tIplaPhi N U z)

/-- Definitional formula for `tIplaRescaledInvariantMeasure`. -/
theorem tIplaRescaledInvariantMeasure_def (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    tIplaRescaledInvariantMeasure N U =
      (volume : Measure (tState(dθ, dx, N))).tilted (fun z ↦ -tIplaPhi N U z) := by rfl

/-- Parameter `θ`-marginal `π_Θ^N` of the `N`-particle Gibbs measure `tIplaInvariantMeasure N U`. -/
def tIplaThetaMarginal (N : ℕ) (U : tPair(dθ, dx) → ℝ) : Measure (EuclideanSpace ℝ (Fin dθ)) :=
  (tIplaInvariantMeasure N U).map tIplaStateTheta

/-- Definitional formula for `tIplaThetaMarginal`. -/
theorem tIplaThetaMarginal_def (N : ℕ) (U : tPair(dθ, dx) → ℝ) :
    tIplaThetaMarginal N U = (tIplaInvariantMeasure N U).map tIplaStateTheta := by rfl

private lemma norm_sq_le_sum_tIplaStatePair (hN : 0 < N) (w : tState(dθ, dx, N)) :
    ‖w‖ ^ 2 ≤ ∑ i : Fin N, ‖tIplaStatePair w i‖ ^ 2 := by
  have hpt (i : Fin N) :
      ‖tIplaStatePair w i‖ ^ 2 = ‖tIplaStateTheta w‖ ^ 2 + ‖tIplaStateParticle w i‖ ^ 2 := by
    rw [tIplaStatePair_def, norm_sq_tIplaPair]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [norm_sq_tIplaState_eq]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  nlinarith [sq_nonneg ‖tIplaStateTheta w‖]

/-- When `0 < N`, `0 ≤ μ`, and `U` is `μ`-strongly convex on `Set.univ`, the unrescaled collective
potential `tIplaUnrescaledPotential N U` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_tIplaUnrescaledPotential {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 ≤ μ) :
    StrongConvexOn Set.univ μ (tIplaUnrescaledPotential N U) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  let L (i : Fin N) := tIplaStatePairCLM dθ dx N i
  have hterm (i : Fin N) : U (L i (a • s₁ + b • s₂)) ≤
      a * U (L i s₁) + b * U (L i s₂) - a * b * (μ / 2) * ‖L i (s₁ - s₂)‖ ^ 2 := by
    have h0 := hU.2 (mem_univ (L i s₁)) (mem_univ (L i s₂)) ha hb hab
    simp only [smul_eq_mul, mul_assoc] at h0 ⊢
    simpa only [map_add, map_smul, map_sub] using h0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    L, tIplaStatePairCLM_apply] at hsum
  have hle : a * b * (μ / 2 * ‖s₁ - s₂‖ ^ 2) ≤
      a * b * (μ / 2) * ∑ i : Fin N, ‖tIplaStatePair (s₁ - s₂) i‖ ^ 2 := by
    rw [show a * b * (μ / 2 * ‖s₁ - s₂‖ ^ 2) = a * b * (μ / 2) * ‖s₁ - s₂‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_sum_tIplaStatePair hN (s₁ - s₂)) (by positivity)
  simp only [tIplaUnrescaledPotential_def, smul_eq_mul]; linarith

/-- Under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`, `tIplaInvariantMeasure N U` is a
probability measure. -/
theorem isProbabilityMeasure_tIplaInvariantMeasure {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    IsProbabilityMeasure (tIplaInvariantMeasure N U) := by
  rw [tIplaInvariantMeasure_def]
  exact Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn
    (strongConvexOn_tIplaUnrescaledPotential hN hU hμ.le) hμ

/-- Under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`, `tIplaRescaledInvariantMeasure N U`
is a probability measure. -/
theorem isProbabilityMeasure_tIplaRescaledInvariantMeasure {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    IsProbabilityMeasure (tIplaRescaledInvariantMeasure N U) := by
  rw [tIplaRescaledInvariantMeasure_def]
  exact Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn (strongConvexOn_tIplaPhi hU)
    (mul_pos (Nat.cast_pos.mpr hN) hμ)

/-- Under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`, `tIplaThetaMarginal N U` is a
probability measure. -/
theorem isProbabilityMeasure_tIplaThetaMarginal {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    IsProbabilityMeasure (tIplaThetaMarginal N U) := by
  have := isProbabilityMeasure_tIplaInvariantMeasure hN hU hμ
  rw [tIplaThetaMarginal_def]
  exact ⟨by rw [Measure.map_apply measurable_tIplaStateTheta MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

private lemma smul_tilted_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    (c • μ).tilted f = μ.tilted f := by
  let r : ℝ := c.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hc0 hct
  have hcr : ENNReal.ofReal r = c := ENNReal.ofReal_toReal hct
  ext s hs
  rw [Measure.tilted, Measure.tilted, withDensity_apply _ hs, withDensity_apply _ hs,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ hct]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul]
  change c * ENNReal.ofReal (Real.exp (f x) / (r * ∫ y, Real.exp (f y) ∂μ)) = _
  rw [← hcr, ← ENNReal.ofReal_mul hr_pos.le, ← mul_div_assoc, mul_div_mul_left _ _ hr_pos.ne']

private lemma map_tilted_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : β → ℝ) :
    (μ.tilted (f ∘ e)).map e = (μ.map e).tilted f := by
  have hint : ∫ y, Real.exp (f y) ∂(μ.map e) = ∫ x, Real.exp (f (e x)) ∂μ :=
    integral_map_equiv e (fun y ↦ Real.exp (f y))
  ext s hs
  rw [e.map_apply, Measure.tilted, Measure.tilted, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs, lintegral_map_equiv _ e]
  simp_rw [Function.comp_apply, hint]

private lemma map_tilted_continuousLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : E ≃L[ℝ] E) (f : E → ℝ) :
    ((volume : Measure E).tilted (f ∘ L)).map L = (volume : Measure E).tilted f := by
  let e : E ≃ᵐ E := L.toHomeomorph.toMeasurableEquiv
  have hmap : (volume : Measure E).map e =
      ENNReal.ofReal |LinearMap.det (L.symm : E →ₗ[ℝ] E)| • (volume : Measure E) := by
    ext s hs
    rw [e.map_apply, smul_apply, smul_eq_mul]
    exact Measure.addHaar_preimage_continuousLinearEquiv volume L s
  have hdet : LinearMap.det (L.symm : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.symm.toLinearEquiv).ne_zero
  have hc0 : ENNReal.ofReal |LinearMap.det (L.symm : E →ₗ[ℝ] E)| ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr hdet)
  change ((volume : Measure E).tilted (f ∘ e)).map e = (volume : Measure E).tilted f
  rw [map_tilted_measurableEquiv e volume f, hmap,
    smul_tilted_eq volume f hc0 ENNReal.ofReal_ne_top]

private def tIplaRescaleCLE (hN : 0 < N) :
    tState(dθ, dx, N) ≃L[ℝ] tState(dθ, dx, N) :=
  ContinuousLinearEquiv.equivOfInverse (tIplaRescale N) (tIplaUnrescale N)
    (tIplaUnrescale_tIplaRescale hN) (tIplaRescale_tIplaUnrescale hN)

/-- Pushing `tIplaInvariantMeasure N U` forward along `tIplaRescale N` yields
`tIplaRescaledInvariantMeasure N U` when `0 < N`. -/
@[simp] theorem map_tIplaRescale_tIplaInvariantMeasure (hN : 0 < N) (U : tPair(dθ, dx) → ℝ) :
    (tIplaInvariantMeasure N U).map (tIplaRescale N) = tIplaRescaledInvariantMeasure N U := by
  rw [tIplaInvariantMeasure_def, tIplaRescaledInvariantMeasure_def]
  have hcomp : (fun s : tState(dθ, dx, N) ↦ -tIplaUnrescaledPotential N U s) =
      (fun z ↦ -tIplaPhi N U z) ∘ (tIplaRescaleCLE (dθ := dθ) (dx := dx) hN) := by
    ext s; simp [tIplaRescaleCLE, tIplaPhi_tIplaRescale hN]
  rw [hcomp]
  exact map_tilted_continuousLinearEquiv (tIplaRescaleCLE hN) (fun z ↦ -tIplaPhi N U z)

/-- Pushing `tIplaRescaledInvariantMeasure N U` forward along `tIplaUnrescale N` yields
`tIplaInvariantMeasure N U` when `0 < N`. -/
@[simp] theorem map_tIplaUnrescale_tIplaRescaledInvariantMeasure (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) :
    (tIplaRescaledInvariantMeasure N U).map (tIplaUnrescale N) = tIplaInvariantMeasure N U := by
  rw [tIplaRescaledInvariantMeasure_def, tIplaInvariantMeasure_def]
  have hcomp : (fun z : tState(dθ, dx, N) ↦ -tIplaPhi N U z) =
      (fun s ↦ -tIplaUnrescaledPotential N U s) ∘
        (tIplaRescaleCLE (dθ := dθ) (dx := dx) hN).symm := by ext z; simp [tIplaRescaleCLE]
  rw [hcomp]
  exact map_tilted_continuousLinearEquiv (tIplaRescaleCLE hN).symm
    (fun s ↦ -tIplaUnrescaledPotential N U s)

/-- The parameter projection of `tIplaRescaledInvariantMeasure N U` equals `tIplaThetaMarginal N U`
when `0 < N`. -/
@[simp] theorem map_tIplaStateTheta_tIplaRescaledInvariantMeasure (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) :
    (tIplaRescaledInvariantMeasure N U).map tIplaStateTheta = tIplaThetaMarginal N U := by
  rw [tIplaThetaMarginal_def, ← map_tIplaUnrescale_tIplaRescaledInvariantMeasure hN U,
    Measure.map_map measurable_tIplaStateTheta (tIplaUnrescale N).continuous.measurable]
  congr 1

private def tIplaStateProdMeasEquiv (dθ dx N : ℕ) :
    tState(dθ, dx, N) ≃ᵐ EuclideanSpace ℝ (Fin dθ) × (Fin N → EuclideanSpace ℝ (Fin dx)) :=
  (MeasurableEquiv.toLp 2 (Fin dθ ⊕ (Fin N × Fin dx) → ℝ)).symm.trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin dθ → ℝ))
        ((MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin N) × Fin dx ↦ ℝ)
          (Equiv.sigmaEquivProd (Fin N) (Fin dx)).symm).trans <|
          (MeasurableEquiv.piCurry (fun (_ : Fin N) (_ : Fin dx) ↦ ℝ)).trans <|
            MeasurableEquiv.piCongrRight (fun _ : Fin N ↦ MeasurableEquiv.toLp 2 (Fin dx → ℝ)))

private lemma tIplaStateProdMeasEquiv_symm
    (p : EuclideanSpace ℝ (Fin dθ) × (Fin N → EuclideanSpace ℝ (Fin dx))) :
    (tIplaStateProdMeasEquiv dθ dx N).symm p = tIplaState p.1 p.2 := by
  ext idx; rcases idx with k | ⟨i, j⟩ <;> rfl

private lemma measurePreserving_tIplaStateProdMeasEquiv (dθ dx N : ℕ) :
    MeasurePreserving (tIplaStateProdMeasEquiv dθ dx N) volume
      ((volume : Measure (EuclideanSpace ℝ (Fin dθ))).prod
        (Measure.pi fun _ : Fin N ↦ (volume : Measure (EuclideanSpace ℝ (Fin dx))))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans <|
    (volume_measurePreserving_sumPiEquivProdPi _).trans <|
      MeasurePreserving.prod
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin dθ)).symm <|
        (volume_measurePreserving_piCongrLeft _ _).trans <|
          (TauCeti.measurePreserving_piCurry
            (fun (_ : Fin N) (_ : Fin dx) ↦ (volume : Measure ℝ))).trans <|
            measurePreserving_pi _ _
              (fun _ ↦ (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin dx)).symm)

private lemma continuous_of_strongConvexOn_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {α : ℝ}
    (hV : StrongConvexOn Set.univ α V) : Continuous V := by
  have hconv := strongConvexOn_iff_convex.mp hV
  have heq : V = fun x : E ↦ (V x - α / 2 * ‖x‖ ^ 2) + α / 2 * ‖x‖ ^ 2 := by ext x; ring
  rw [heq]
  exact (continuousOn_univ.mp (hconv.continuousOn isOpen_univ)).add
    (continuous_const.mul (continuous_norm.pow 2))

private lemma strongConvexOn_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : E → ℝ} {α c : ℝ} (hc : 0 ≤ c)
    (hV : StrongConvexOn Set.univ α V) :
    StrongConvexOn Set.univ (c * α) (fun x ↦ c * V x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hV.2 (mem_univ x) (mem_univ y) ha hb hab) hc
  simp only [smul_eq_mul] at h ⊢; linarith

/-- Exact marginalization identity expressing `tIplaThetaMarginal N U` as the tilted Lebesgue
measure with log-density `-(N : ℝ) * (-Real.log (marginalLikelihood U θ))` under
`StrongConvexOn Set.univ μ U` and `0 < μ`. -/
theorem tIplaThetaMarginal_eq_tilted {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    tIplaThetaMarginal N U = (volume : Measure (EuclideanSpace ℝ (Fin dθ))).tilted
      (fun θ ↦ -(N : ℝ) * (-Real.log (marginalLikelihood U θ))) := by
  let Eθ := EuclideanSpace ℝ (Fin dθ)
  let Ex := EuclideanSpace ℝ (Fin dx)
  let W : Eθ → ℝ := fun θ ↦ -(N : ℝ) * (-Real.log (marginalLikelihood U θ))
  let e := tIplaStateProdMeasEquiv dθ dx N
  have hmp := measurePreserving_tIplaStateProdMeasEquiv dθ dx N
  have hU_cont : Continuous U := continuous_of_strongConvexOn_univ hU
  have hF_meas : Measurable (fun p : Eθ × (Fin N → Ex) ↦
      ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U (e.symm p)))) := by
    have hcont : Continuous (fun p : Eθ × (Fin N → Ex) ↦
        Real.exp (-tIplaUnrescaledPotential N U (tIplaState p.1 p.2))) := by
      simp only [tIplaUnrescaledPotential_tIplaState]
      exact Real.continuous_exp.comp (Continuous.neg (continuous_finsetSum Finset.univ fun i _ ↦
        hU_cont.comp (continuous_tIplaPair_prod.comp
          (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))))
    have heq : (fun p : Eθ × (Fin N → Ex) ↦
        ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U (e.symm p)))) =
        fun p ↦ ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U (tIplaState p.1 p.2))) :=
      funext fun p ↦ by dsimp [e]; rw [tIplaStateProdMeasEquiv_symm]
    rw [heq]
    exact hcont.measurable.ennreal_ofReal
  have hslice (θ : Eθ) : ∫⁻ X : Fin N → Ex,
      ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U (e.symm (θ, X))))
        ∂(Measure.pi fun _ : Fin N ↦ (volume : Measure Ex)) =
      ENNReal.ofReal (Real.exp (W θ)) := by
    have hprod (X : Fin N → Ex) :
        ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U (e.symm (θ, X)))) =
          ∏ i : Fin N, ENNReal.ofReal (Real.exp (-U (tIplaPair θ (X i)))) := by
      rw [tIplaStateProdMeasEquiv_symm, tIplaUnrescaledPotential_tIplaState,
        ← Finset.sum_neg_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    simp_rw [hprod]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin N ↦ (volume : Measure Ex))
      (f := fun (_ : Fin N) (y : Ex) ↦ ENNReal.ofReal (Real.exp (-U (tIplaPair θ y))))
      (fun _ ↦ (Real.continuous_exp.comp
        (hU_cont.comp (continuous_tIplaPair_right θ)).neg).measurable.ennreal_ofReal)]
    have h1 : ∫⁻ y : Ex, ENNReal.ofReal (Real.exp (-U (tIplaPair θ y))) ∂volume =
        ENNReal.ofReal (marginalLikelihood U θ) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_tIplaPair hU hμ θ)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    have hpos : 0 < marginalLikelihood U θ := marginalLikelihood_pos hU hμ θ
    rw [Finset.prod_const, Finset.card_fin, h1, ← ENNReal.ofReal_pow hpos.le,
      show W θ = Real.log (marginalLikelihood U θ) * (N : ℝ) by dsimp [W]; ring,
      ← Real.rpow_def_of_pos hpos, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hpot0 : (fun s : tState(dθ, dx, 0) ↦ -tIplaUnrescaledPotential 0 U s) = 0 := by
      ext s; simp [tIplaUnrescaledPotential_def]
    have hW0 : (fun θ : Eθ ↦ -(0 : ℕ) * (-Real.log (marginalLikelihood U θ))) = 0 := by
      ext θ; simp
    let e0 : tState(dθ, dx, 0) ≃ₗᵢ[ℝ] Eθ :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sumEmpty (Fin dθ) (Fin 0 × Fin dx))
    have htheta : (tIplaStateTheta : tState(dθ, dx, 0) → Eθ) = e0 := by ext s k; rfl
    have hmp0 : MeasurePreserving e0 volume volume := e0.measurePreserving
    ext A hA
    rw [tIplaThetaMarginal_def, tIplaInvariantMeasure_def, hpot0, hW0, tilted_zero', tilted_zero',
      Measure.map_apply measurable_tIplaStateTheta hA, smul_apply, smul_apply, htheta]
    have hpreA : (volume : Measure (tState(dθ, dx, 0))) (e0 ⁻¹' A) = (volume : Measure Eθ) A := by
      rw [← hmp0.map_eq, Measure.map_apply e0.continuous.measurable hA]
    have hpreU : (volume : Measure (tState(dθ, dx, 0))) Set.univ =
        (volume : Measure Eθ) Set.univ := by
      rw [← hmp0.map_eq, Measure.map_apply e0.continuous.measurable MeasurableSet.univ,
        preimage_univ]
    rw [hpreA, hpreU]
  · have hexp_joint : Integrable (fun s : tState(dθ, dx, N) ↦
        Real.exp (-tIplaUnrescaledPotential N U s)) volume :=
      Measure.integrable_exp_neg_of_strongConvexOn
        (strongConvexOn_tIplaUnrescaledPotential hN hU hμ.le) hμ
    have hW_sc : StrongConvexOn Set.univ ((N : ℝ) * μ) (fun θ ↦ -W θ) := by
      have hsc := strongConvexOn_const_mul (Nat.cast_nonneg N)
        (strongConvexOn_neg_log_marginalLikelihood hU hμ)
      have hfn : (fun θ : Eθ ↦ -W θ) = fun θ ↦ (N : ℝ) * (-Real.log (marginalLikelihood U θ)) :=
        funext fun θ ↦ by dsimp [W]; ring
      rwa [hfn]
    have hexp_W : Integrable (fun θ : Eθ ↦ Real.exp (W θ)) volume := by
      simpa only [neg_neg] using
        Measure.integrable_exp_neg_of_strongConvexOn hW_sc (mul_pos (Nat.cast_pos.mpr hN) hμ)
    let Z_joint : ℝ := ∫ s, Real.exp (-tIplaUnrescaledPotential N U s) ∂volume
    let Z_θ : ℝ := ∫ θ, Real.exp (W θ) ∂volume
    have hZj_pos : 0 < Z_joint := by
      have : NeZero (volume : Measure (tState(dθ, dx, N))) := by infer_instance
      exact integral_exp_pos hexp_joint
    have hZ_eq : Z_joint = Z_θ := by
      have hl : ENNReal.ofReal Z_joint = ENNReal.ofReal Z_θ := by
        rw [ofReal_integral_eq_lintegral_ofReal hexp_joint
          (.of_forall fun _ ↦ (Real.exp_pos _).le),
          ofReal_integral_eq_lintegral_ofReal hexp_W (.of_forall fun _ ↦ (Real.exp_pos _).le),
          ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
          lintegral_prod _ hF_meas.aemeasurable]
        exact lintegral_congr hslice
      exact (ENNReal.ofReal_eq_ofReal_iff hZj_pos.le (by positivity)).mp hl
    ext A hA
    rw [tIplaThetaMarginal_def, Measure.map_apply measurable_tIplaStateTheta hA,
      tIplaInvariantMeasure_def, tilted_apply' _ _ (measurable_tIplaStateTheta hA),
      tilted_apply' _ _ hA]
    change ∫⁻ s in tIplaStateTheta ⁻¹' A,
        ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U s) / Z_joint) ∂volume =
      ∫⁻ θ in A, ENNReal.ofReal (Real.exp (W θ) / Z_θ) ∂volume
    rw [← lintegral_indicator (measurable_tIplaStateTheta hA),
      ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hind_eq (p : Eθ × (Fin N → Ex)) :
        (tIplaStateTheta ⁻¹' A).indicator
            (fun s ↦ ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U s) / Z_joint))
            (e.symm p) =
          (A ×ˢ (Set.univ : Set (Fin N → Ex))).indicator (fun q ↦ ENNReal.ofReal
            (Real.exp (-tIplaUnrescaledPotential N U (e.symm q))) *
            (ENNReal.ofReal Z_joint)⁻¹) p := by
      have hmem : e.symm p ∈ tIplaStateTheta ⁻¹' A ↔ p ∈ A ×ˢ Set.univ := by
        rw [mem_preimage, tIplaStateProdMeasEquiv_symm, tIplaStateTheta_tIplaState, mem_prod]
        simp
      by_cases hp : p ∈ A ×ˢ Set.univ
      · rw [indicator_of_mem (hmem.mpr hp), indicator_of_mem hp,
          ENNReal.ofReal_div_of_pos hZj_pos, div_eq_mul_inv]
      · rw [indicator_of_notMem (mt hmem.mp hp), indicator_of_notMem hp]
    rw [lintegral_congr hind_eq, lintegral_prod _
      ((hF_meas.mul_const _).indicator (hA.prod MeasurableSet.univ)).aemeasurable,
      ← lintegral_indicator hA]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ A
    · have hmeas_θ : Measurable (fun a : Fin N → Ex ↦
          ENNReal.ofReal (Real.exp (-tIplaUnrescaledPotential N U (e.symm (θ, a))))) :=
        hF_meas.comp measurable_prodMk_left
      rw [indicator_of_mem hθ, lintegral_congr fun X ↦
          indicator_of_mem (show (θ, X) ∈ A ×ˢ Set.univ from ⟨hθ, trivial⟩) _,
        lintegral_mul_const _ hmeas_θ, hslice θ, ← hZ_eq,
        ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hZj_pos]
    · rw [indicator_of_notMem hθ, lintegral_congr fun X ↦
          indicator_of_notMem (show (θ, X) ∉ A ×ˢ Set.univ from fun h ↦ hθ h.1) _,
        lintegral_zero]

end GibbsMeasuresAndMarginalization

/-! ### Part 2: General strongly log-concave Gibbs second-moment and `W₂` concentration -/

section StronglyLogConcaveConcentration

private lemma sq_le_two_mul_exp {r : ℝ} (hr : 0 ≤ r) : r ^ 2 ≤ 2 * Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  linarith

/-- For any finite-dimensional real inner product space `E` and `α`-strongly convex `V : E → ℝ`
(`0 < α`), the Gibbs measure `volume.tilted (fun x ↦ -V x)` has finite second moment
`MemLp id 2`. -/
theorem memLp_two_id_tilted_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {α : ℝ} (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) :
    MemLp id 2 ((volume : Measure E).tilted (fun x ↦ -V x)) := by
  obtain ⟨A, B, hquad⟩ := Measure.exists_quadratic_le_of_strongConvexOn hV
  let C : ℝ := (A + 2) ^ 2 / (2 * α) + B
  have hlin (x : E) : 2 * ‖x‖ - C ≤ V x := by
    have hsq : 0 ≤ (α / 2) * (‖x‖ - (A + 2) / α) ^ 2 := by positivity
    have heq : (α / 2) * (‖x‖ - (A + 2) / α) ^ 2 =
        (α / 2) * ‖x‖ ^ 2 - (A + 2) * ‖x‖ + (A + 2) ^ 2 / (2 * α) := by
      field_simp [hα.ne']; ring
    linarith [hquad x]
  have hexp := Measure.integrable_exp_neg_of_strongConvexOn hV hα
  rw [memLp_two_iff_integrable_sq_norm aemeasurable_id.aestronglyMeasurable,
    integrable_tilted_iff hexp]
  have hV_cont := continuous_of_strongConvexOn_univ hV
  refine ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) one_pos).const_mul
    (2 * Real.exp C)).mono'
    ((Real.continuous_exp.comp hV_cont.neg).smul (continuous_norm.pow 2)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [id_eq, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (sq_nonneg _))]
  calc Real.exp (-V x) * ‖x‖ ^ 2
      ≤ Real.exp (C - 2 * ‖x‖) * (2 * Real.exp ‖x‖) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith [hlin x]))
          (sq_le_two_mul_exp (norm_nonneg x)) (sq_nonneg _) (Real.exp_pos _).le
    _ = 2 * (Real.exp C * Real.exp (-(1 * ‖x‖))) := by
        rw [mul_left_comm _ 2, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = 2 * Real.exp C * Real.exp (-(1 * ‖x‖)) := by ring

/-- Integrability of `fun x ↦ ‖x - x_star‖ ^ 2` against `volume.tilted (fun x ↦ -V x)` for any
`α`-strongly convex `V : E → ℝ` (`0 < α`) and reference point `x_star : E`. -/
theorem integrable_norm_sub_sq_tilted_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {α : ℝ} (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) (x_star : E) :
    Integrable (fun x ↦ ‖x - x_star‖ ^ 2) ((volume : Measure E).tilted (fun x ↦ -V x)) := by
  have := Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hV hα
  have hsub : MemLp (fun x ↦ x - x_star) 2 ((volume : Measure E).tilted (fun x ↦ -V x)) :=
    (memLp_two_id_tilted_of_strongConvexOn hV hα).sub (memLp_const x_star)
  exact (memLp_two_iff_integrable_sq_norm
    (aemeasurable_id.aestronglyMeasurable.sub aemeasurable_const.aestronglyMeasurable)).mp hsub

private lemma wassersteinEDist_two_dirac_right_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (x_star : E)
    (hint : Integrable (fun x ↦ ‖x - x_star‖ ^ 2) μ) :
    TauCeti.wassersteinEDist 2 μ (Measure.dirac x_star) =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖x - x_star‖ ^ 2 ∂μ)) := by
  have hd : Measurable fun z : E × E ↦ edist z.1 z.2 := continuous_edist.measurable
  rw [TauCeti.wassersteinEDist_dirac_right hd 2 μ x_star,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  · simp only [ENNReal.toReal_ofNat]
    have hcongr (x : E) : ‖edist x x_star‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x - x_star‖ ^ 2) := by
      change edist x x_star ^ (2 : ℝ) = ENNReal.ofReal (‖x - x_star‖ ^ 2)
      rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hcongr]
    have hnn : 0 ≤ ∫ x, ‖x - x_star‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  · exact (hd.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

private lemma setIntegral_cube_coord_mul_gradient_le {n : ℕ}
    {V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x_star : EuclideanSpace ℝ (Fin (n + 1))}
    (hVc1 : ContDiff ℝ 1 V) {R : ℝ} (hR : ‖x_star‖ ≤ R) (i : Fin (n + 1)) :
    ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, x j ∈ Icc (-R) R},
        (x i - x_star i) * gradient V x i * Real.exp (-V x) ∂volume ≤
      ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, x j ∈ Icc (-R) R},
        Real.exp (-V x) ∂volume := by
  have hdiff : Differentiable ℝ V := hVc1.differentiable one_ne_zero
  have hgrad_cont : Continuous (gradient V) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
      (hVc1.continuous_fderiv one_ne_zero)
  have hR0 : 0 ≤ R := (norm_nonneg x_star).trans hR
  let Q : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | ∀ j, x j ∈ Icc (-R) R}
  have hQ_meas : MeasurableSet Q := by
    have heq : Q = ⋂ j : Fin (n + 1),
        (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Icc (-R) R := by ext x; simp [Q]
    rw [heq]
    exact (isClosed_iInter fun j ↦
      isClosed_Icc.preimage (EuclideanSpace.proj j).continuous).measurableSet
  let e_i : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have hmp_i : MeasurePreserving e_i volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  let ins (s : ℝ) (w : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (i.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) s w)
  have hins_symm (p : ℝ × (Fin n → ℝ)) : e_i.symm p = ins p.1 p.2 := rfl
  have hins_eq (s : ℝ) (w : Fin n → ℝ) :
      ins s w = ins 0 w + s • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [ins]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [ins, Fin.succAbove_ne i j]
  have hins_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ ins p.1 p.2) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (n + 1) ↦ ℝ)).symm.continuous.comp (continuous_pi fun k ↦ ?_)
    by_cases hk : k = i
    · subst hk
      simp_rw [Fin.insertNth_apply_same]
      exact continuous_fst
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp_rw [Fin.insertNth_apply_succAbove]
      exact (continuous_apply j).comp continuous_snd
  let Q' : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (-R) R
  have hQ_pre : Q = e_i ⁻¹' (Icc (-R) R ×ˢ Q') := by
    ext x
    simp only [Q, Q', mem_ofPred_eq, mem_preimage, mem_prod, mem_univ_pi]
    exact i.forall_iff_succAbove
  have h1d (w : Fin n → ℝ) :
      ∫ s in Icc (-R) R,
          (s - x_star i) * gradient V (ins s w) i * Real.exp (-V (ins s w)) ∂volume ≤
        ∫ s in Icc (-R) R, Real.exp (-V (ins s w)) ∂volume := by
    have hderiv (s : ℝ) : HasDerivAt (fun r ↦ (r - x_star i) * Real.exp (-V (ins r w)))
        (Real.exp (-V (ins s w)) -
          (s - x_star i) * gradient V (ins s w) i * Real.exp (-V (ins s w))) s := by
      have hins_d : HasDerivAt (fun r ↦ ins r w) (EuclideanSpace.single i (1 : ℝ)) s := by
        rw [funext fun r ↦ hins_eq r w]
        exact (((hasDerivAt_id s).smul_const (EuclideanSpace.single i 1)).const_add
          (ins 0 w)).congr_deriv (by simp)
      have hV_d : HasDerivAt (fun r ↦ V (ins r w)) (gradient V (ins s w) i) s := by
        refine ((hasGradientAt_iff_hasFDerivAt_innerSL.mp
          (hdiff (ins s w)).hasGradientAt).comp_hasDerivAt s hins_d).congr_deriv ?_
        rw [innerSL_apply_apply, PiLp.inner_apply]
        simp [PiLp.single_apply]
      refine (((hasDerivAt_id s).sub_const (x_star i)).mul hV_d.neg.exp).congr_deriv ?_
      dsimp; ring
    have hcont_ins : Continuous (fun r : ℝ ↦ ins r w) :=
      hins_cont.comp (continuous_id.prodMk continuous_const)
    have hf1_cont : Continuous (fun r : ℝ ↦ Real.exp (-V (ins r w))) :=
      Real.continuous_exp.comp (hVc1.continuous.comp hcont_ins).neg
    have hf2_cont : Continuous (fun r : ℝ ↦
        (r - x_star i) * gradient V (ins r w) i * Real.exp (-V (ins r w))) :=
      ((continuous_id.sub continuous_const).mul
        ((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp hcont_ins))).mul hf1_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) ((hf1_cont.sub hf2_cont).intervalIntegrable (-R) R)
    have hx_le : |x_star i| ≤ R := (PiLp.norm_apply_le x_star i).trans hR
    have hbnd : 0 ≤ (R - x_star i) * Real.exp (-V (ins R w)) -
        (-R - x_star i) * Real.exp (-V (ins (-R) w)) := by
      have h1 : 0 ≤ R - x_star i := by linarith [(abs_le.mp hx_le).2]
      have h2 : 0 ≤ R + x_star i := by linarith [(abs_le.mp hx_le).1]
      rw [show (R - x_star i) * Real.exp (-V (ins R w)) -
          (-R - x_star i) * Real.exp (-V (ins (-R) w)) =
          (R - x_star i) * Real.exp (-V (ins R w)) +
          (R + x_star i) * Real.exp (-V (ins (-R) w)) by ring]
      positivity
    rw [← hftc, intervalIntegral.integral_sub (hf1_cont.intervalIntegrable (-R) R)
      (hf2_cont.intervalIntegrable (-R) R), intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc] at hbnd
    linarith
  have hQ'_meas : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hprod_meas : MeasurableSet (Icc (-R) R ×ˢ Q') := measurableSet_Icc.prod hQ'_meas
  let G₁ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
    (p.1 - x_star i) * gradient V (ins p.1 p.2) i * Real.exp (-V (ins p.1 p.2))
  let G₂ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ Real.exp (-V (ins p.1 p.2))
  have hG₂_cont : Continuous G₂ := Real.continuous_exp.comp (hVc1.continuous.comp hins_cont).neg
  have hG₁_cont : Continuous G₁ :=
    ((continuous_fst.sub continuous_const).mul
      ((EuclideanSpace.proj i).continuous.comp (hgrad_cont.comp hins_cont))).mul hG₂_cont
  have hrew (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (G : ℝ × (Fin n → ℝ) → ℝ)
      (hFG : ∀ p, F (ins p.1 p.2) = G p) :
      ∫ x in Q, F x ∂volume = ∫ z in Q' ×ˢ Icc (-R) R, G z.swap ∂(volume.prod volume) := by
    rw [setIntegral_prod_swap, ← integral_indicator hQ_meas, ← integral_indicator hprod_meas,
      ← hmp_i.symm.integral_comp e_i.symm.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hmem : e_i.symm p ∈ Q ↔ p ∈ Icc (-R) R ×ˢ Q' := by
      rw [hQ_pre, mem_preimage, e_i.apply_symm_apply]
    dsimp only
    by_cases hp : p ∈ Icc (-R) R ×ˢ Q'
    · rw [indicator_of_mem (hmem.mpr hp), indicator_of_mem hp, hins_symm, hFG p]
    · rw [indicator_of_notMem (mt hmem.mp hp), indicator_of_notMem hp]
  have hswap_cpt : IsCompact (Q' ×ˢ Icc (-R) R) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hG₁s_int : IntegrableOn (fun z ↦ G₁ z.swap) (Q' ×ˢ Icc (-R) R) (volume.prod volume) :=
    (hG₁_cont.comp continuous_swap).continuousOn.integrableOn_compact hswap_cpt
  have hG₂s_int : IntegrableOn (fun z ↦ G₂ z.swap) (Q' ×ˢ Icc (-R) R) (volume.prod volume) :=
    (hG₂_cont.comp continuous_swap).continuousOn.integrableOn_compact hswap_cpt
  rw [hrew _ G₁ (fun p ↦ by simp [G₁, ins]), hrew _ G₂ (fun p ↦ rfl),
    setIntegral_prod _ hG₁s_int, setIntegral_prod _ hG₂s_int]
  have hint1 : IntegrableOn (fun w ↦ ∫ s in Icc (-R) R, G₁ (s, w) ∂volume) Q' volume := by
    rw [IntegrableOn]
    have hp : Integrable (fun z : (Fin n → ℝ) × ℝ ↦ G₁ z.swap)
        ((volume.restrict Q').prod (volume.restrict (Icc (-R) R))) := by
      rwa [Measure.prod_restrict]
    exact hp.integral_prod_left
  have hint2 : IntegrableOn (fun w ↦ ∫ s in Icc (-R) R, G₂ (s, w) ∂volume) Q' volume := by
    rw [IntegrableOn]
    have hp : Integrable (fun z : (Fin n → ℝ) × ℝ ↦ G₂ z.swap)
        ((volume.restrict Q').prod (volume.restrict (Icc (-R) R))) := by
      rwa [Measure.prod_restrict]
    exact hp.integral_prod_left
  exact setIntegral_mono_on hint1 hint2 hQ'_meas fun w _ ↦ h1d w

private lemma integral_norm_sub_sq_exp_le_of_contDiff {D : ℕ}
    {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} {x_star : EuclideanSpace ℝ (Fin D)}
    (hVc1 : ContDiff ℝ 1 V) (hV : StrongConvexOn Set.univ α V) (hα : 0 < α)
    (hmin : IsMinOn V Set.univ x_star) :
    ∫ x, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume ≤
      ((D : ℝ) / α) * ∫ x, Real.exp (-V x) ∂volume := by
  rcases D with _ | n
  · have hsub (x : EuclideanSpace ℝ (Fin 0)) : x - x_star = 0 := Subsingleton.elim _ _
    simp [hsub]
  · have hdiff : Differentiable ℝ V := hVc1.differentiable one_ne_zero
    have hloc : IsLocalMin V x_star := Filter.Eventually.of_forall fun x ↦ hmin (mem_univ x)
    have hgrad0 : gradient V x_star = 0 := by
      rw [gradient, hloc.hasFDerivAt_eq_zero (hdiff x_star).hasFDerivAt, map_zero]
    have hmono (x : EuclideanSpace ℝ (Fin (n + 1))) :
        α * ‖x - x_star‖ ^ 2 ≤ ∑ i : Fin (n + 1), (x i - x_star i) * gradient V x i := by
      have h1 := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
        (fun z _ ↦ (hdiff z).hasGradientAt)).mp hV x_star (mem_univ x_star) x (mem_univ x)
      rw [hgrad0, sub_zero, PiLp.inner_apply] at h1
      exact h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.sub_apply, Real.inner_apply, mul_comm])
    have hgrad_cont : Continuous (gradient V) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
        (hVc1.continuous_fderiv one_ne_zero)
    have hexp_int : Integrable (fun x ↦ Real.exp (-V x)) volume :=
      Measure.integrable_exp_neg_of_strongConvexOn hV hα
    let Q (R : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | ∀ j, x j ∈ Icc (-R) R}
    have hQ_closed (R : ℝ) : IsClosed (Q R) := by
      have heq : Q R = ⋂ j : Fin (n + 1),
          (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Icc (-R) R := by ext x; simp [Q]
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous
    have hcube_bound {R : ℝ} (hR : ‖x_star‖ ≤ R) :
        α * ∫ x in Q R, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume ≤
          ((n + 1 : ℕ) : ℝ) * ∫ x, Real.exp (-V x) ∂volume := by
      have hR0 : 0 ≤ R := (norm_nonneg x_star).trans hR
      have hQ_bdd : Bornology.IsBounded (Q R) := by
        rw [isBounded_iff_forall_norm_le]
        refine ⟨Real.sqrt ((n + 1 : ℕ) : ℝ) * R, fun x hx ↦ ?_⟩
        refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ∑ j : Fin (n + 1), x j ^ 2 ≤ ∑ _j : Fin (n + 1), R ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr (by
                rw [abs_of_nonneg hR0]; exact abs_le.mpr (hx j))
          _ = ((n + 1 : ℕ) : ℝ) * R ^ 2 := by simp
      have hQ_cpt : IsCompact (Q R) :=
        Metric.isCompact_of_isClosed_isBounded (hQ_closed R) hQ_bdd
      have h_lhs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          α * (‖x - x_star‖ ^ 2 * Real.exp (-V x))) :=
        continuous_const.mul (((continuous_id.sub continuous_const).norm.pow 2).mul
          (Real.continuous_exp.comp hVc1.continuous.neg))
      have h_term_cont (i : Fin (n + 1)) : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (x i - x_star i) * gradient V x i * Real.exp (-V x)) :=
        (((EuclideanSpace.proj i).continuous.sub continuous_const).mul
          ((EuclideanSpace.proj i).continuous.comp hgrad_cont)).mul
          (Real.continuous_exp.comp hVc1.continuous.neg)
      have h_rhs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ∑ i : Fin (n + 1), (x i - x_star i) * gradient V x i * Real.exp (-V x)) :=
        continuous_finsetSum Finset.univ fun i _ ↦ h_term_cont i
      calc α * ∫ x in Q R, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume
          = ∫ x in Q R, α * (‖x - x_star‖ ^ 2 * Real.exp (-V x)) ∂volume :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ x in Q R,
              (∑ i : Fin (n + 1), (x i - x_star i) * gradient V x i * Real.exp (-V x)) ∂volume := by
            refine setIntegral_mono_on (h_lhs_cont.continuousOn.integrableOn_compact hQ_cpt)
              (h_rhs_cont.continuousOn.integrableOn_compact hQ_cpt) (hQ_closed R).measurableSet
              fun x _ ↦ ?_
            rw [← mul_assoc, ← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hmono x) (Real.exp_pos _).le
        _ = ∑ i : Fin (n + 1),
              ∫ x in Q R, (x i - x_star i) * gradient V x i * Real.exp (-V x) ∂volume :=
            integral_finsetSum Finset.univ fun i _ ↦
              (h_term_cont i).continuousOn.integrableOn_compact hQ_cpt
        _ ≤ ∑ _i : Fin (n + 1), ∫ x in Q R, Real.exp (-V x) ∂volume :=
            Finset.sum_le_sum fun i _ ↦ setIntegral_cube_coord_mul_gradient_le hVc1 hR i
        _ = ((n + 1 : ℕ) : ℝ) * ∫ x in Q R, Real.exp (-V x) ∂volume := by simp
        _ ≤ ((n + 1 : ℕ) : ℝ) * ∫ x, Real.exp (-V x) ∂volume :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hexp_int (.of_forall fun _ ↦ (Real.exp_pos _).le))
              (Nat.cast_nonneg _)
    have hsq_exp_int : Integrable (fun x ↦ ‖x - x_star‖ ^ 2 * Real.exp (-V x)) volume := by
      have htilted := integrable_norm_sub_sq_tilted_of_strongConvexOn hV hα x_star
      rw [integrable_tilted_iff hexp_int] at htilted
      simpa only [smul_eq_mul, mul_comm (Real.exp _)] using htilted
    let Rk (k : ℕ) : ℝ := (k : ℝ) + ‖x_star‖
    have hconv : Tendsto (fun k : ℕ ↦
        ∫ x, (Q (Rk k)).indicator (fun y ↦ ‖y - x_star‖ ^ 2 * Real.exp (-V y)) x ∂volume)
        atTop (nhds (∫ x, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖x - x_star‖ ^ 2 * Real.exp (-V x))
        (fun k ↦ hsq_exp_int.aestronglyMeasurable.indicator (hQ_closed (Rk k)).measurableSet)
        hsq_exp_int (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · by_cases hx : x ∈ Q (Rk k)
        · rw [indicator_of_mem hx, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        · simp only [indicator_of_notMem hx, norm_zero]
          positivity
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
        have hxQ : x ∈ Q (Rk k) := fun j ↦ abs_le.mp <|
          (PiLp.norm_apply_le x j).trans ((Nat.le_ceil ‖x‖).trans <|
            (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right (norm_nonneg x_star)))
        rw [indicator_of_mem hxQ]
    have hlim_mul : Tendsto (fun k : ℕ ↦
        α * ∫ x in Q (Rk k), ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume)
        atTop (nhds (α * ∫ x, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume)) := by
      simpa only [integral_indicator (hQ_closed _).measurableSet] using hconv.const_mul α
    have hmul_le : α * ∫ x, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume ≤
        ((n + 1 : ℕ) : ℝ) * ∫ x, Real.exp (-V x) ∂volume :=
      le_of_tendsto_of_tendsto' hlim_mul tendsto_const_nhds fun k ↦
        hcube_bound (le_add_of_nonneg_left (Nat.cast_nonneg k))
    exact ((le_div_iff₀' hα).mpr hmul_le).trans_eq (mul_div_right_comm _ _ _)

private lemma exists_contDiff_strongConvexOn_mollifier {D : ℕ}
    {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} (hV : StrongConvexOn Set.univ α V) (hα : 0 < α)
    (x_star : EuclideanSpace ℝ (Fin D)) :
    ∃ (Vk : ℕ → EuclideanSpace ℝ (Fin D) → ℝ) (A₁ B₁ M : ℝ),
      (∀ k, ContDiff ℝ 1 (Vk k)) ∧
      (∀ k, StrongConvexOn Set.univ α (Vk k)) ∧
      (∀ k x, (α / 2) * ‖x‖ ^ 2 - A₁ * ‖x‖ - B₁ ≤ Vk k x) ∧
      (∀ k, Vk k x_star ≤ M) ∧
      (∀ {R ε : ℝ}, 0 ≤ R → 0 < ε →
        ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin D)) R,
          |Vk k x - V x| ≤ ε) := by
  have hV_cont : Continuous V := continuous_of_strongConvexOn_univ hV
  have hV_loc : LocallyIntegrable V volume := hV_cont.locallyIntegrable
  obtain ⟨A₀, B₀, hquad₀⟩ := Measure.exists_quadratic_le_of_strongConvexOn hV
  let A : ℝ := max A₀ 0
  have hquad (y : EuclideanSpace ℝ (Fin D)) : (α / 2) * ‖y‖ ^ 2 - A * ‖y‖ - B₀ ≤ V y := by
    linarith [hquad₀ y, mul_le_mul_of_nonneg_right (le_max_left A₀ 0) (norm_nonneg y)]
  let A₁ : ℝ := α + A
  let B₁ : ℝ := A + B₀
  have hshift_lb {x t : EuclideanSpace ℝ (Fin D)} (ht : ‖t‖ ≤ 1) :
      (α / 2) * ‖x‖ ^ 2 - A₁ * ‖x‖ - B₁ ≤ V (x - t) := by
    have hsq1 : (‖x‖ - ‖t‖) ^ 2 ≤ ‖x - t‖ ^ 2 := by
      simpa only [sq_abs] using sq_le_sq.mpr
        ((abs_norm_sub_norm_le x t).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
    have hsq2 : ‖x‖ ^ 2 - 2 * ‖x‖ ≤ (‖x‖ - ‖t‖) ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg t]
    have hA_le : A * ‖x - t‖ ≤ A * (‖x‖ + 1) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le x t).trans (by linarith)) (le_max_right A₀ 0)
    have hα_le : (α / 2) * (‖x‖ ^ 2 - 2 * ‖x‖) ≤ (α / 2) * ‖x - t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hsq2.trans hsq1) (by positivity)
    dsimp only [A₁, B₁]; linarith [hquad (x - t)]
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ_le1 (k : ℕ) : δ k ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let bump (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin D)) :=
    ⟨δ k / 2, δ k, half_pos (hδ_pos k), half_lt_self (hδ_pos k)⟩
  let ρ (k : ℕ) : EuclideanSpace ℝ (Fin D) → ℝ := (bump k).normed volume
  let Vk (k : ℕ) : EuclideanSpace ℝ (Fin D) → ℝ := ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V
  have hVk_int (k : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
      Integrable (fun t ↦ ρ k t * V (z - t)) volume :=
    ((bump k).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((bump k).contDiff_normed (n := (⊤ : ℕ∞))).continuous hV_loc z).integrable
  have hVk_eq (k : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
      Vk k z = ∫ t, ρ k t * V (z - t) ∂volume := by
    simp [Vk, convolution_def]
  obtain ⟨M, hM⟩ := (isCompact_closedBall x_star 1).exists_bound_of_continuousOn
    hV_cont.continuousOn
  refine ⟨Vk, A₁, B₁, M, fun k ↦ ?_, fun k ↦ ?_, fun k x ↦ ?_, fun k ↦ ?_,
    fun {R ε} hR hε ↦ ?_⟩
  · exact ((bump k).hasCompactSupport_normed.contDiff_convolution_left _
      ((bump k).contDiff_normed (n := (⊤ : ℕ∞))) hV_loc).of_le (by simp)
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, hVk_eq]
    let c : ℝ := a * b * (α / 2 * ‖x - y‖ ^ 2)
    have h1 : Integrable (fun t ↦ a * (ρ k t * V (x - t))) volume := (hVk_int k x).const_mul a
    have h2 : Integrable (fun t ↦ b * (ρ k t * V (y - t))) volume := (hVk_int k y).const_mul b
    have h3 : Integrable (fun t ↦ ρ k t * c) volume :=
      ((bump k).integrable_normed (μ := volume)).mul_const c
    have hrhs_int : Integrable (fun t ↦ ρ k t * (a * V (x - t) + b * V (y - t) - c)) volume :=
      ((h1.add h2).sub h3).congr (.of_forall fun t ↦ by
        simp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hrhs_eq : a * ∫ t, ρ k t * V (x - t) ∂volume +
        b * ∫ t, ρ k t * V (y - t) ∂volume - c =
        ∫ t, ρ k t * (a * V (x - t) + b * V (y - t) - c) ∂volume := by
      have hc_int : ∫ t, ρ k t * c ∂volume = c := by
        dsimp [ρ]; rw [integral_mul_const, (bump k).integral_normed, one_mul]
      calc a * ∫ t, ρ k t * V (x - t) ∂volume + b * ∫ t, ρ k t * V (y - t) ∂volume - c
          = (∫ t, a * (ρ k t * V (x - t)) ∂volume + ∫ t, b * (ρ k t * V (y - t)) ∂volume) -
              ∫ t, ρ k t * c ∂volume := by
            rw [integral_const_mul, integral_const_mul, hc_int]
        _ = ∫ t, (a * (ρ k t * V (x - t)) + b * (ρ k t * V (y - t)) - ρ k t * c) ∂volume :=
            ((integral_sub (h1.add h2) h3).trans
              (congrArg (· - ∫ t, ρ k t * c ∂volume) (integral_add h1 h2))).symm
        _ = ∫ t, ρ k t * (a * V (x - t) + b * V (y - t) - c) ∂volume :=
            integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hrhs_eq]
    refine integral_mono (hVk_int k (a • x + b • y)) hrhs_int fun t ↦
      mul_le_mul_of_nonneg_left ?_ ((bump k).nonneg_normed t)
    have hcomb : (a • x + b • y) - t = a • (x - t) + b • (y - t) := by
      calc (a • x + b • y) - t = (a • x + b • y) - (a + b) • t := by rw [hab, one_smul]
        _ = a • (x - t) + b • (y - t) := by module
    rw [hcomb]
    dsimp only [c]
    rw [← sub_sub_sub_cancel_right x y t]
    simpa only [smul_eq_mul] using hV.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
  · rw [show (α / 2) * ‖x‖ ^ 2 - A₁ * ‖x‖ - B₁ =
        ∫ t, ρ k t * ((α / 2) * ‖x‖ ^ 2 - A₁ * ‖x‖ - B₁) ∂volume by
        dsimp [ρ]; rw [integral_mul_const, (bump k).integral_normed, one_mul], hVk_eq]
    refine integral_mono (((bump k).integrable_normed (μ := volume)).mul_const _) (hVk_int k x)
      fun t ↦ ?_
    by_cases ht : t ∈ Function.support (ρ k)
    · have ht_ball : t ∈ ball (0 : EuclideanSpace ℝ (Fin D)) (δ k) := by
        dsimp [ρ] at ht; rwa [(bump k).support_normed_eq] at ht
      exact mul_le_mul_of_nonneg_left
        (hshift_lb ((mem_ball_zero_iff.mp ht_ball).le.trans (hδ_le1 k)))
        ((bump k).nonneg_normed t)
    · rw [Function.notMem_support.mp ht, zero_mul, zero_mul]
  · rw [hVk_eq, show M = ∫ t, ρ k t * M ∂volume by
        dsimp [ρ]; rw [integral_mul_const, (bump k).integral_normed, one_mul]]
    refine integral_mono (hVk_int k x_star)
      (((bump k).integrable_normed (μ := volume)).mul_const M) fun t ↦ ?_
    by_cases ht : t ∈ Function.support (ρ k)
    · have ht_ball : t ∈ ball (0 : EuclideanSpace ℝ (Fin D)) (δ k) := by
        dsimp [ρ] at ht; rwa [(bump k).support_normed_eq] at ht
      have ht_norm : ‖t‖ ≤ 1 := (mem_ball_zero_iff.mp ht_ball).le.trans (hδ_le1 k)
      have hmem : x_star - t ∈ closedBall x_star 1 := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact ht_norm
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM (x_star - t) hmem))
        ((bump k).nonneg_normed t)
    · rw [Function.notMem_support.mp ht, zero_mul, zero_mul]
  · obtain ⟨η, hη, huc_η⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D))
        (R + 1)).uniformContinuousOn_of_continuous hV_cont.continuousOn) ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)]
      with k hk x hx
    have hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin D)) (R + 1) :=
      closedBall_subset_closedBall (by linarith) hx
    have hd := (bump k).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε)
      hV_loc.aestronglyMeasurable fun y hy ↦ by
        have hy_dist : dist y x < δ k := mem_ball.mp hy
        have hy1 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin D)) (R + 1) := by
          rw [mem_closedBall_zero_iff] at hx ⊢
          calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
            _ ≤ R + δ k := add_le_add hx (by simpa [dist_eq_norm] using hy_dist.le)
            _ ≤ R + 1 := by linarith [hδ_le1 k]
        exact (huc_η y hy1 x hx1 (hy_dist.trans hk)).le
    simpa only [Vk, Real.dist_eq] using hd

private lemma integral_norm_sub_sq_exp_le_of_strongConvexOn {D : ℕ}
    {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} {x_star : EuclideanSpace ℝ (Fin D)}
    (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) (hmin : IsMinOn V Set.univ x_star) :
    ∫ x, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume ≤
      ((D : ℝ) / α) * ∫ x, Real.exp (-V x) ∂volume := by
  obtain ⟨Vk, A₁, B₁, M, hVk_c1, hVk_sc, hVk_quad, hVk_xstar_le, hVk_unif⟩ :=
    exists_contDiff_strongConvexOn_mollifier hV hα x_star
  have hVk_pt (x : EuclideanSpace ℝ (Fin D)) : Tendsto (fun k ↦ Vk k x) atTop (nhds (V x)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hVk_unif (norm_nonneg x) (half_pos hε))
    exact ⟨N₀, fun k hk ↦ by rw [Real.dist_eq]; linarith [hN₀ k hk x (by simp)]⟩
  let xk (k : ℕ) : EuclideanSpace ℝ (Fin D) :=
    (existsUnique_isMinOn_of_strongConvexOn hα (hVk_sc k)).choose
  have hxk_min (k : ℕ) : IsMinOn (Vk k) Set.univ (xk k) :=
    (existsUnique_isMinOn_of_strongConvexOn hα (hVk_sc k)).choose_spec.1
  have hmin_xs (k : ℕ) : Vk k (xk k) ≤ Vk k x_star := hxk_min k (mem_univ x_star)
  let R₀ : ℝ := max ((|A₁| + 1) ^ 2 / (2 * α) + B₁ + M) ‖x_star‖
  have hR₀_nn : 0 ≤ R₀ := (norm_nonneg x_star).trans (le_max_right _ _)
  have hxk_norm (k : ℕ) : ‖xk k‖ ≤ R₀ := by
    have hsq : 0 ≤ (α / 2) * (‖xk k‖ - (|A₁| + 1) / α) ^ 2 := by positivity
    have heq : (α / 2) * (‖xk k‖ - (|A₁| + 1) / α) ^ 2 =
        (α / 2) * ‖xk k‖ ^ 2 - (|A₁| + 1) * ‖xk k‖ + (|A₁| + 1) ^ 2 / (2 * α) := by
      field_simp [hα.ne']; ring
    have hbnd : ‖xk k‖ ≤ (|A₁| + 1) ^ 2 / (2 * α) + B₁ + M := by
      linarith [hVk_quad k (xk k), hmin_xs k, hVk_xstar_le k,
        mul_le_mul_of_nonneg_right (le_abs_self A₁) (norm_nonneg (xk k))]
    exact hbnd.trans (le_max_left _ _)
  have hxk_tendsto : Tendsto xk atTop (nhds x_star) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let η : ℝ := (α / 8) * (ε / 2) ^ 2
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hVk_unif hR₀_nn (by positivity : 0 < η))
    refine ⟨N₀, fun k hk ↦ ?_⟩
    have hd1 := hN₀ k hk (xk k) (mem_closedBall_zero_iff.mpr (hxk_norm k))
    have hd2 := hN₀ k hk x_star (mem_closedBall_zero_iff.mpr (le_max_right _ _))
    have hmid := hV.2 (mem_univ (xk k)) (mem_univ x_star) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmin_mid : V x_star ≤ V ((1 / 2 : ℝ) • xk k + (1 / 2 : ℝ) • x_star) :=
      hmin (mem_univ _)
    simp only [smul_eq_mul] at hmid
    have hcoerc : (α / 4) * ‖xk k - x_star‖ ^ 2 ≤ V (xk k) - V x_star := by linarith
    have hdiff_le : V (xk k) - V x_star ≤ 2 * η := by
      linarith [(abs_le.mp hd1).1, (abs_le.mp hd2).2, hmin_xs k]
    have hsq_le : ‖xk k - x_star‖ ^ 2 ≤ (ε / 2) ^ 2 :=
      le_of_mul_le_mul_left ((hcoerc.trans hdiff_le).trans_eq (by dsimp [η]; ring)) (by positivity)
    rw [dist_eq_norm]
    linarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le]
  let C₂ : ℝ := (|A₁| + 2) ^ 2 / (2 * α) + B₁
  have hVk_lin (k : ℕ) (x : EuclideanSpace ℝ (Fin D)) : 2 * ‖x‖ - C₂ ≤ Vk k x := by
    have hsq : 0 ≤ (α / 2) * (‖x‖ - (|A₁| + 2) / α) ^ 2 := by positivity
    have heq : (α / 2) * (‖x‖ - (|A₁| + 2) / α) ^ 2 =
        (α / 2) * ‖x‖ ^ 2 - (|A₁| + 2) * ‖x‖ + (|A₁| + 2) ^ 2 / (2 * α) := by
      field_simp [hα.ne']; ring
    linarith [hVk_quad k x, mul_le_mul_of_nonneg_right (le_abs_self A₁) (norm_nonneg x)]
  have hdom_int : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ Real.exp (-(1 * ‖x‖))) volume :=
    TauCeti.integrable_exp_neg_mul_norm (volume : Measure (EuclideanSpace ℝ (Fin D))) one_pos
  have hrhs_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, Real.exp (-Vk k x) ∂volume) atTop
      (nhds (∫ x, Real.exp (-V x) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Real.exp C₂ * Real.exp (-(1 * ‖x‖)))
      (fun k ↦ (Real.continuous_exp.comp (hVk_c1 k).continuous.neg).aestronglyMeasurable)
      (hdom_int.const_mul (Real.exp C₂)) (fun k ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ (Real.continuous_exp.tendsto _).comp (hVk_pt x).neg)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hVk_lin k x, norm_nonneg x])
  have hlhs_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, ‖x - xk k‖ ^ 2 * Real.exp (-Vk k x) ∂volume)
      atTop (nhds (∫ x, ‖x - x_star‖ ^ 2 * Real.exp (-V x) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ((4 + 2 * R₀ ^ 2) * Real.exp C₂) * Real.exp (-(1 * ‖x‖)))
      (fun k ↦ (((continuous_id.sub continuous_const).norm.pow 2).mul
        (Real.continuous_exp.comp (hVk_c1 k).continuous.neg)).aestronglyMeasurable)
      (hdom_int.const_mul ((4 + 2 * R₀ ^ 2) * Real.exp C₂))
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hsub_sq : ‖x - xk k‖ ^ 2 ≤ (4 + 2 * R₀ ^ 2) * Real.exp ‖x‖ := by
        have htri : ‖x - xk k‖ ≤ ‖x‖ + R₀ := by linarith [norm_sub_le x (xk k), hxk_norm k]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖x‖ - R₀),
          sq_le_two_mul_exp (norm_nonneg x), Real.one_le_exp (norm_nonneg x), sq_nonneg R₀]
      have hexp_le : Real.exp (-Vk k x) ≤ Real.exp (C₂ - 2 * ‖x‖) :=
        Real.exp_le_exp.mpr (by linarith [hVk_lin k x])
      calc ‖x - xk k‖ ^ 2 * Real.exp (-Vk k x)
          ≤ ((4 + 2 * R₀ ^ 2) * Real.exp ‖x‖) * Real.exp (C₂ - 2 * ‖x‖) :=
            mul_le_mul hsub_sq hexp_le (Real.exp_pos _).le (by positivity)
        _ = (4 + 2 * R₀ ^ 2) * (Real.exp ‖x‖ * Real.exp (C₂ - 2 * ‖x‖)) := by ring
        _ = (4 + 2 * R₀ ^ 2) * (Real.exp C₂ * Real.exp (-(1 * ‖x‖))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = ((4 + 2 * R₀ ^ 2) * Real.exp C₂) * Real.exp (-(1 * ‖x‖)) := by ring
    · exact ((tendsto_const_nhds.sub hxk_tendsto).norm.pow 2).mul
        ((Real.continuous_exp.tendsto _).comp (hVk_pt x).neg)
  exact le_of_tendsto_of_tendsto hlhs_tendsto (hrhs_tendsto.const_mul ((D : ℝ) / α))
    (Filter.Eventually.of_forall fun k ↦
      integral_norm_sub_sq_exp_le_of_contDiff (hVk_c1 k) (hVk_sc k) hα (hxk_min k))

/-- Second-moment concentration bound around a global minimizer `x_star` for a strongly log-concave
Gibbs measure `volume.tilted (fun x ↦ -V x)` on `EuclideanSpace ℝ (Fin D)`. -/
theorem integral_norm_sub_sq_tilted_le_of_strongConvexOn {D : ℕ}
    {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} {x_star : EuclideanSpace ℝ (Fin D)}
    (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) (hmin : IsMinOn V Set.univ x_star) :
    ∫ x, ‖x - x_star‖ ^ 2 ∂((volume : Measure (EuclideanSpace ℝ (Fin D))).tilted
      (fun x ↦ -V x)) ≤ (D : ℝ) / α := by
  have hexp := Measure.integrable_exp_neg_of_strongConvexOn hV hα
  have hZ_pos : 0 < ∫ x, Real.exp (-V x) ∂volume := by
    have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin D))) := by infer_instance
    exact integral_exp_pos hexp
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _)]
  rw [integral_div, div_le_iff₀ hZ_pos]
  exact integral_norm_sub_sq_exp_le_of_strongConvexOn hV hα hmin

/-- `W₂` concentration bound between `volume.tilted (fun x ↦ -V x)` and `Measure.dirac x_star` on
`EuclideanSpace ℝ (Fin D)` under `StrongConvexOn Set.univ α V` (`0 < α`). -/
theorem wassersteinEDist_tilted_dirac_le_of_strongConvexOn {D : ℕ}
    {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} {x_star : EuclideanSpace ℝ (Fin D)}
    (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) (hmin : IsMinOn V Set.univ x_star) :
    TauCeti.wassersteinEDist 2
      ((volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x))
      (Measure.dirac x_star) ≤ ENNReal.ofReal (Real.sqrt ((D : ℝ) / α)) := by
  have := Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hV hα
  rw [wassersteinEDist_two_dirac_right_eq _ x_star
    (integrable_norm_sub_sq_tilted_of_strongConvexOn hV hα x_star)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    (integral_norm_sub_sq_tilted_le_of_strongConvexOn hV hα hmin))

/-- Symmetric `W₂` concentration bound between `Measure.dirac x_star` and
`volume.tilted (fun x ↦ -V x)` on `EuclideanSpace ℝ (Fin D)`. -/
theorem wassersteinEDist_dirac_tilted_le_of_strongConvexOn {D : ℕ}
    {V : EuclideanSpace ℝ (Fin D) → ℝ} {α : ℝ} {x_star : EuclideanSpace ℝ (Fin D)}
    (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) (hmin : IsMinOn V Set.univ x_star) :
    TauCeti.wassersteinEDist 2 (Measure.dirac x_star)
      ((volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun x ↦ -V x)) ≤
      ENNReal.ofReal (Real.sqrt ((D : ℝ) / α)) := by
  rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable]
  exact wassersteinEDist_tilted_dirac_le_of_strongConvexOn hV hα hmin

/-- Transport of the strongly log-concave Gibbs second-moment bound along any linear isometry
equivalence `e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)`. -/
theorem integral_norm_sub_sq_tilted_le_of_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {D : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) {W : E → ℝ} {α : ℝ} {z_star : E}
    (hW : StrongConvexOn Set.univ α W) (hα : 0 < α) (hmin : IsMinOn W Set.univ z_star) :
    ∫ z, ‖z - z_star‖ ^ 2 ∂((volume : Measure E).tilted (fun z ↦ -W z)) ≤ (D : ℝ) / α := by
  let V : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ W (e.symm y)
  have hV_sc : StrongConvexOn Set.univ α V := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h0 := hW.2 (mem_univ (e.symm x)) (mem_univ (e.symm y)) ha hb hab
    simpa only [V, map_add, map_smul, ← map_sub, e.symm.norm_map] using h0
  have hV_min : IsMinOn V Set.univ (e z_star) := fun y _ ↦ by
    change W (e.symm (e z_star)) ≤ W (e.symm y)
    rw [e.symm_apply_apply]; exact hmin (mem_univ _)
  let em : E ≃ᵐ EuclideanSpace ℝ (Fin D) := e.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving em volume volume := e.measurePreserving
  have htilted_map : ((volume : Measure E).tilted (fun z ↦ -W z)).map em =
      (volume : Measure (EuclideanSpace ℝ (Fin D))).tilted (fun y ↦ -V y) := by
    have hcomp : (fun z : E ↦ -W z) = (fun y ↦ -V y) ∘ em := by ext z; simp [V, em]
    rw [hcomp, map_tilted_measurableEquiv em volume (fun y ↦ -V y), hmp.map_eq]
  have heq : ∫ z, ‖z - z_star‖ ^ 2 ∂((volume : Measure E).tilted (fun z ↦ -W z)) =
      ∫ y, ‖y - e z_star‖ ^ 2 ∂((volume : Measure (EuclideanSpace ℝ (Fin D))).tilted
        (fun y ↦ -V y)) := by
    rw [← htilted_map, integral_map_equiv em]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    change ‖z - z_star‖ ^ 2 = ‖e z - e z_star‖ ^ 2
    rw [← map_sub, e.norm_map]
  rw [heq]
  exact integral_norm_sub_sq_tilted_le_of_strongConvexOn hV_sc hα hV_min

end StronglyLogConcaveConcentration

/-! ### Part 3: Marginal concentration (`π_Θ^N`) and rescaled stationary moments (`π_{z,*}^N`) -/

section MarginalAndStationaryBounds

variable {dθ dx N : ℕ}

/-- Finite second moment `MemLp id 2` of the parameter marginal `tIplaThetaMarginal N U` under
`0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem memLp_two_id_tIplaThetaMarginal {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    MemLp id 2 (tIplaThetaMarginal N U) := by
  rw [tIplaThetaMarginal_eq_tilted hU hμ]
  have hsc := strongConvexOn_const_mul (Nat.cast_nonneg N)
    (strongConvexOn_neg_log_marginalLikelihood hU hμ)
  have hfn : (fun θ : EuclideanSpace ℝ (Fin dθ) ↦
      -(N : ℝ) * (-Real.log (marginalLikelihood U θ))) =
      fun θ ↦ -((N : ℝ) * (-Real.log (marginalLikelihood U θ))) := funext fun θ ↦ by ring
  rw [hfn]
  exact memLp_two_id_tilted_of_strongConvexOn hsc (mul_pos (Nat.cast_pos.mpr hN) hμ)

/-- Integrability of `‖θ - marginalMaximizer U‖ ^ 2` against `tIplaThetaMarginal N U` under
`0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem integrable_norm_sub_marginalMaximizer_sq_tIplaThetaMarginal {U : tPair(dθ, dx) → ℝ}
    {μ : ℝ} (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    Integrable (fun θ ↦ ‖θ - marginalMaximizer U‖ ^ 2) (tIplaThetaMarginal N U) := by
  rw [tIplaThetaMarginal_eq_tilted hU hμ]
  have hsc := strongConvexOn_const_mul (Nat.cast_nonneg N)
    (strongConvexOn_neg_log_marginalLikelihood hU hμ)
  have hfn : (fun θ : EuclideanSpace ℝ (Fin dθ) ↦
      -(N : ℝ) * (-Real.log (marginalLikelihood U θ))) =
      fun θ ↦ -((N : ℝ) * (-Real.log (marginalLikelihood U θ))) := funext fun θ ↦ by ring
  rw [hfn]
  exact integrable_norm_sub_sq_tilted_of_strongConvexOn hsc (mul_pos (Nat.cast_pos.mpr hN) hμ)
    (marginalMaximizer U)

/-- Second-moment concentration bound `∫ θ, ‖θ - marginalMaximizer U‖ ^ 2 ∂π_Θ^N ≤ d^θ / (μ * N)`
under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem integral_norm_sub_marginalMaximizer_sq_tIplaThetaMarginal_le {U : tPair(dθ, dx) → ℝ}
    {μ : ℝ} (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    ∫ θ, ‖θ - marginalMaximizer U‖ ^ 2 ∂(tIplaThetaMarginal N U) ≤ (dθ : ℝ) / (μ * (N : ℝ)) := by
  rw [tIplaThetaMarginal_eq_tilted hU hμ]
  let V_Θ : EuclideanSpace ℝ (Fin dθ) → ℝ :=
    fun θ ↦ (N : ℝ) * (-Real.log (marginalLikelihood U θ))
  have hsc : StrongConvexOn Set.univ ((N : ℝ) * μ) V_Θ :=
    strongConvexOn_const_mul (Nat.cast_nonneg N) (strongConvexOn_neg_log_marginalLikelihood hU hμ)
  have hmin : IsMinOn V_Θ Set.univ (marginalMaximizer U) := fun θ hθ ↦
    mul_le_mul_of_nonneg_left (isMinOn_neg_log_marginalLikelihood_marginalMaximizer hU hμ hθ)
      (Nat.cast_nonneg N)
  have htilted_eq : (volume : Measure (EuclideanSpace ℝ (Fin dθ))).tilted
      (fun θ ↦ -(N : ℝ) * (-Real.log (marginalLikelihood U θ))) =
      (volume : Measure (EuclideanSpace ℝ (Fin dθ))).tilted (fun θ ↦ -V_Θ θ) := by
    congr 1; ext θ; dsimp [V_Θ]; ring
  rw [htilted_eq, mul_comm μ (N : ℝ)]
  exact integral_norm_sub_sq_tilted_le_of_strongConvexOn hsc
    (mul_pos (Nat.cast_pos.mpr hN) hμ) hmin

/-- `W₂` concentration bound between `tIplaThetaMarginal N U` and
`Measure.dirac (marginalMaximizer U)` under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem prop2_thetaMarginal_wasserstein_of_strongConvexOn {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    TauCeti.wassersteinEDist 2 (tIplaThetaMarginal N U) (Measure.dirac (marginalMaximizer U)) ≤
      ENNReal.ofReal (Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ)))) := by
  have := isProbabilityMeasure_tIplaThetaMarginal hN hU hμ
  rw [wassersteinEDist_two_dirac_right_eq _ (marginalMaximizer U)
    (integrable_norm_sub_marginalMaximizer_sq_tIplaThetaMarginal hN hU hμ)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    (integral_norm_sub_marginalMaximizer_sq_tIplaThetaMarginal_le hN hU hμ))

/-- Symmetric `W₂` concentration bound between `Measure.dirac (marginalMaximizer U)` and
`tIplaThetaMarginal N U` under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem prop2_dirac_thetaMarginal_wasserstein_of_strongConvexOn {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U)) (tIplaThetaMarginal N U) ≤
      ENNReal.ofReal (Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ)))) := by
  rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable]
  exact prop2_thetaMarginal_wasserstein_of_strongConvexOn hN hU hμ

/-- Second-moment concentration bound `∫ θ, ‖θ - marginalMaximizer U‖ ^ 2 ∂π_Θ^N ≤ d^θ / (μ * N)`
under `0 < N` and `HasStrongConvexGrad μ U`. -/
theorem prop2_thetaMarginal_second_moment {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : HasStrongConvexGrad μ U) :
    ∫ θ, ‖θ - marginalMaximizer U‖ ^ 2 ∂(tIplaThetaMarginal N U) ≤ (dθ : ℝ) / (μ * (N : ℝ)) :=
  integral_norm_sub_marginalMaximizer_sq_tIplaThetaMarginal_le hN hU.strongConvexOn
    ((hasStrongConvexGrad_iff μ U).mp hU).2.1

/-- `W₂` concentration bound `W₂(π_Θ^N, δ_{θ*}) ≤ √(d^θ / (μ * N))` for the parameter marginal
around the marginal likelihood maximizer under `0 < N` and `HasStrongConvexGrad μ U`. -/
theorem prop2_thetaMarginal_wasserstein {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : HasStrongConvexGrad μ U) :
    TauCeti.wassersteinEDist 2 (tIplaThetaMarginal N U) (Measure.dirac (marginalMaximizer U)) ≤
      ENNReal.ofReal (Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ)))) :=
  prop2_thetaMarginal_wasserstein_of_strongConvexOn hN hU.strongConvexOn
    ((hasStrongConvexGrad_iff μ U).mp hU).2.1

/-- Symmetric `W₂` concentration bound `W₂(δ_{θ*}, π_Θ^N) ≤ √(d^θ / (μ * N))` under `0 < N` and
`HasStrongConvexGrad μ U`. -/
theorem prop2_dirac_thetaMarginal_wasserstein {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : HasStrongConvexGrad μ U) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U)) (tIplaThetaMarginal N U) ≤
      ENNReal.ofReal (Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ)))) :=
  prop2_dirac_thetaMarginal_wasserstein_of_strongConvexOn hN hU.strongConvexOn
    ((hasStrongConvexGrad_iff μ U).mp hU).2.1

/-- Finite second moment `MemLp id 2` of the rescaled Gibbs measure
`tIplaRescaledInvariantMeasure N U` under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem memLp_two_id_tIplaRescaledInvariantMeasure {U : tPair(dθ, dx) → ℝ} {μ : ℝ}
    (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U) (hμ : 0 < μ) :
    MemLp id 2 (tIplaRescaledInvariantMeasure N U) := by
  rw [tIplaRescaledInvariantMeasure_def]
  exact memLp_two_id_tilted_of_strongConvexOn (strongConvexOn_tIplaPhi hU)
    (mul_pos (Nat.cast_pos.mpr hN) hμ)

/-- Integrability of `‖z - rescaledJointMinimizer N U‖ ^ 2` against
`tIplaRescaledInvariantMeasure N U` under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem integrable_norm_sub_rescaledJointMinimizer_sq_tIplaRescaledInvariantMeasure
    {U : tPair(dθ, dx) → ℝ} {μ : ℝ} (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U)
    (hμ : 0 < μ) :
    Integrable (fun z ↦ ‖z - rescaledJointMinimizer N U‖ ^ 2)
      (tIplaRescaledInvariantMeasure N U) := by
  rw [tIplaRescaledInvariantMeasure_def]
  exact integrable_norm_sub_sq_tilted_of_strongConvexOn (strongConvexOn_tIplaPhi hU)
    (mul_pos (Nat.cast_pos.mpr hN) hμ) (rescaledJointMinimizer N U)

/-- Stationary second-moment bound around `rescaledJointMinimizer N U` for
`tIplaRescaledInvariantMeasure N U` under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem integral_norm_sub_rescaledJointMinimizer_sq_tIplaRescaledInvariantMeasure_le
    {U : tPair(dθ, dx) → ℝ} {μ : ℝ} (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U)
    (hμ : 0 < μ) :
    ∫ z, ‖z - rescaledJointMinimizer N U‖ ^ 2 ∂(tIplaRescaledInvariantMeasure N U) ≤
      ((dθ : ℝ) + (N : ℝ) * dx) / (μ * (N : ℝ)) := by
  rw [tIplaRescaledInvariantMeasure_def]
  have hle := integral_norm_sub_sq_tilted_le_of_linearIsometryEquiv (tIplaStateEquivFin dθ dx N)
    (strongConvexOn_tIplaPhi hU) (mul_pos (Nat.cast_pos.mpr hN) hμ)
    (isMinOn_tIplaPhi_rescaledJointMinimizer hN hU hμ)
  refine hle.trans_eq ?_
  push_cast; ring

/-- `W₂` concentration bound between `tIplaRescaledInvariantMeasure N U` and
`Measure.dirac (rescaledJointMinimizer N U)` under `0 < N`, `StrongConvexOn Set.univ μ U`, and
`0 < μ`. -/
theorem wassersteinEDist_tIplaRescaledInvariantMeasure_dirac_le
    {U : tPair(dθ, dx) → ℝ} {μ : ℝ} (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U)
    (hμ : 0 < μ) :
    TauCeti.wassersteinEDist 2 (tIplaRescaledInvariantMeasure N U)
      (Measure.dirac (rescaledJointMinimizer N U)) ≤
      ENNReal.ofReal (Real.sqrt (((dθ : ℝ) + (N : ℝ) * dx) / (μ * (N : ℝ)))) := by
  have := isProbabilityMeasure_tIplaRescaledInvariantMeasure hN hU hμ
  rw [wassersteinEDist_two_dirac_right_eq _ (rescaledJointMinimizer N U)
    (integrable_norm_sub_rescaledJointMinimizer_sq_tIplaRescaledInvariantMeasure hN hU hμ)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
    (integral_norm_sub_rescaledJointMinimizer_sq_tIplaRescaledInvariantMeasure_le hN hU hμ))

/-- Symmetric `W₂` concentration bound between `Measure.dirac (rescaledJointMinimizer N U)` and
`tIplaRescaledInvariantMeasure N U` under `0 < N`, `StrongConvexOn Set.univ μ U`, and `0 < μ`. -/
theorem wassersteinEDist_dirac_tIplaRescaledInvariantMeasure_le
    {U : tPair(dθ, dx) → ℝ} {μ : ℝ} (hN : 0 < N) (hU : StrongConvexOn Set.univ μ U)
    (hμ : 0 < μ) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (rescaledJointMinimizer N U))
      (tIplaRescaledInvariantMeasure N U) ≤
      ENNReal.ofReal (Real.sqrt (((dθ : ℝ) + (N : ℝ) * dx) / (μ * (N : ℝ)))) := by
  rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable]
  exact wassersteinEDist_tIplaRescaledInvariantMeasure_dirac_le hN hU hμ

end MarginalAndStationaryBounds

end Papers.arxiv_2403_19587

end
end
