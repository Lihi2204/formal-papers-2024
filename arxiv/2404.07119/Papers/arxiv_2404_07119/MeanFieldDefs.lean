module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2404_07119.CDME
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Mean-Field Concentration Definitions and Box Diffusion Reduction

Formalizes the concentration definitions and box-diffusion reduction from Sections 4.1–4.2 and
Appendix A (`sec:CDMEtoconc`) of del Razo and Kostré (`arXiv:2404.07119v1`) under standard Lean
axioms:
1. `meanConcentration` (`eq:conc_alt`, `eq:conc`), `expectedParticleCountIn`, set-integral and
   ball-average concentration limits (`expectedParticleCountIn_eq_setIntegral_meanConcentration`,
   `tendsto_setAverage_closedBall_meanConcentration`), `pairCorrelation` (`eq:conccov`),
   `doiRate` (`eq:doireactratefunc`), `doiMacroRate_three_dim`, and `coordLaplacian` bridged to
   `Laplacian.laplacian` (`laplacian_comp_ofLp_eq_coordLaplacian`).
2. Box Gauss-divergence zero-flux cancellation (`integral_laplacian_eq_zero_of_neumann_box`),
   tail diffusion vanishing (`integral_diffusion_tail_eq_zero`), and diffusion reduction
   (`diffusion_coord_reduction`, `summable_diffusionMeanConcentration`,
   `diffusionMeanConcentration_eq`).

## Source correspondence

`CDME_opensystems.tex`: `sec:PDEdegreat` (`eq:conc_alt`), `subsec:mutannih` (`eq:doireactratefunc`),
and Appendix `sec:CDMEtoconc` (`eq:conc`, `eq:conccov`, box diffusion reduction).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_07119

open Filter MeasureTheory Set
open scoped Topology

section MeanFieldDefs

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Mean particle concentration `c(y)` recovered from a Fock density hierarchy (`eq:conc`). -/
noncomputable def meanConcentration (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (y : X) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ) *
    ∫ x : Fin n → X, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ : Fin n ↦ μ)
theorem meanConcentration_def (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) : meanConcentration μ ρ =
    fun y ↦ ∑' n : ℕ, (n + 1 : ℝ) *
      ∫ x : Fin n → X, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ : Fin n ↦ μ) := by rfl
@[simp, grind =] theorem meanConcentration_apply (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (y : X) :
    meanConcentration μ ρ y = ∑' n : ℕ, (n + 1 : ℝ) *
      ∫ x : Fin n → X, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ : Fin n ↦ μ) := by rfl

/-- Nonnegativity of `meanConcentration` for nonnegative density hierarchies. -/
theorem meanConcentration_nonneg {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hρ : ∀ n x, 0 ≤ ρ n x)
    (y : X) : 0 ≤ meanConcentration μ ρ y :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ hρ _ _)

/-- Exact mean concentration `f y` for a spatial Poisson Fock density hierarchy. -/
theorem meanConcentration_poissonFockDensity [SigmaFinite μ] {m : ℝ} {f : X → ℝ}
    (hf_mass : ∫ x, f x ∂μ = m) (y : X) :
    meanConcentration μ (poissonFockDensity m f) y = f y := by
  have hterm (n : ℕ) : (n + 1 : ℝ) * ∫ x : Fin n → X, poissonFockDensity m f (n + 1)
      (Fin.insertNth 0 y x) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      f y * Real.exp (-m) * (m ^ n / (Nat.factorial n : ℝ)) := by
    have hprod (x : Fin n → X) :
        (∏ i : Fin (n + 1), f (Fin.insertNth (α := fun _ ↦ X) 0 y x i)) =
          f y * ∏ i : Fin n, f (x i) := by simp [Fin.prod_univ_succ]
    simp_rw [poissonFockDensity_apply, hprod, ← mul_assoc, integral_const_mul,
      integral_fintype_prod_eq_pow, Fintype.card_fin, hf_mass, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  simp_rw [meanConcentration_apply, hterm, tsum_mul_left]
  have hexp : HasSum (fun n : ℕ ↦ m ^ n / (Nat.factorial n : ℝ)) (Real.exp m) :=
    congrFun Real.exp_eq_exp_ℝ m ▸ NormedSpace.expSeries_div_hasSum_exp m
  rw [hexp.tsum_eq, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Expected number of particles in `B : Set X` for a Fock density hierarchy (`eq:conc`). -/
noncomputable def expectedParticleCountIn (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (B : Set X) : ℝ :=
  ∑' n : ℕ, ∫ x : Fin n → X, (∑ i : Fin n, B.indicator (fun _ ↦ (1 : ℝ)) (x i)) * ρ n x
    ∂(Measure.pi fun _ : Fin n ↦ μ)
theorem expectedParticleCountIn_def (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) :
    expectedParticleCountIn μ ρ = fun B ↦ ∑' n : ℕ, ∫ x : Fin n → X,
      (∑ i : Fin n, B.indicator (fun _ ↦ (1 : ℝ)) (x i)) * ρ n x ∂(Measure.pi fun _ ↦ μ) := by rfl
@[simp, grind =] theorem expectedParticleCountIn_apply (ρ : ∀ n : ℕ, (Fin n → X) → ℝ)
    (B : Set X) : expectedParticleCountIn μ ρ B = ∑' n : ℕ, ∫ x : Fin n → X,
      (∑ i : Fin n, B.indicator (fun _ ↦ (1 : ℝ)) (x i)) * ρ n x ∂(Measure.pi fun _ ↦ μ) := by rfl

/-- Expected particle count in a measurable set `B` equals the set integral of
`meanConcentration` over `B` (`eq:conc`). -/
theorem expectedParticleCountIn_eq_setIntegral_meanConcentration [SigmaFinite μ]
    {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hsym : ∀ n : ℕ, IsSymmetricDensity (ρ n))
    (hρ_int : ∀ n : ℕ, Integrable (ρ n) (Measure.pi fun _ : Fin n ↦ μ))
    {B : Set X} (hB : MeasurableSet B)
    (hsum : Summable fun n : ℕ ↦ ∫ z in B, ‖(n + 1 : ℝ) *
      ∫ x' : Fin n → X, ρ (n + 1) (Fin.insertNth 0 z x') ∂(Measure.pi fun _ : Fin n ↦ μ)‖ ∂μ) :
    expectedParticleCountIn μ ρ B = ∫ z in B, meanConcentration μ ρ z ∂μ := by classical
  let F : ℕ → X → ℝ := fun n z ↦ (n + 1 : ℝ) *
    ∫ x' : Fin n → X, ρ (n + 1) (Fin.insertNth 0 z x') ∂(Measure.pi fun _ : Fin n ↦ μ)
  have hterm_succ (n : ℕ) : (∫ x : Fin (n + 1) → X, (∑ i : Fin (n + 1),
      B.indicator (fun _ ↦ (1 : ℝ)) (x i)) * ρ (n + 1) x ∂(Measure.pi fun _ ↦ μ)) =
      ∫ z in B, F n z ∂μ := by
    have hi (i : Fin (n + 1)) : Integrable (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x i) *
        ρ (n + 1) x) (Measure.pi fun _ : Fin (n + 1) ↦ μ) := (hρ_int (n + 1)).bdd_mul (c := 1)
      ((measurable_const.indicator hB).comp (measurable_pi_apply i)).aestronglyMeasurable
      (.of_forall fun x ↦ by simp only [Set.indicator_apply]; split_ifs <;> norm_num)
    simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ fun i _ ↦ hi i]
    simp_rw [integral_pi_mul_eq_zero μ (hsym (n + 1)) _, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, integral_pi_finSuccAbove μ 0 (hi 0),
      Fin.insertNth_apply_same, integral_const_mul]
    rw [← integral_const_mul, ← integral_indicator hB]
    exact integral_congr_ae (.of_forall fun z ↦ by by_cases hz : z ∈ B <;> simp [hz, F])
  have hsum_all : Summable fun n : ℕ ↦ ∫ x : Fin n → X, (∑ i : Fin n,
      B.indicator (fun _ ↦ (1 : ℝ)) (x i)) * ρ n x ∂(Measure.pi fun _ ↦ μ) :=
    (summable_nat_add_iff 1).mp <| by
      simpa only [hterm_succ] using hsum.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _
  rw [expectedParticleCountIn_apply, hsum_all.tsum_eq_zero_add]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, integral_zero, zero_add,
    hterm_succ]
  exact integral_tsum_of_summable_integral_norm (fun n ↦
    ((integrable_pi_finSuccAbove μ 0 (hρ_int (n + 1))).integral_prod_left.const_mul
      _).integrableOn) hsum

/-- Pair correlation field `E[C(y)C(z)]` recovered from a Fock hierarchy (`eq:conccov`). -/
noncomputable def pairCorrelation (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (y z : X) : ℝ :=
  ∑' n : ℕ, ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin n → X,
    ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 z x)) ∂(Measure.pi fun _ : Fin n ↦ μ)
theorem pairCorrelation_def (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) : pairCorrelation μ ρ = fun y z ↦
    ∑' n : ℕ, ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin n → X,
      ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 z x)) ∂(Measure.pi fun _ ↦ μ) := by rfl
@[simp, grind =] theorem pairCorrelation_apply (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (y z : X) :
    pairCorrelation μ ρ y z = ∑' n : ℕ, ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin n → X,
      ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 z x)) ∂(Measure.pi fun _ ↦ μ) := by rfl

/-- Nonnegativity of `pairCorrelation` for nonnegative density hierarchies. -/
theorem pairCorrelation_nonneg {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hρ : ∀ n x, 0 ≤ ρ n x)
    (y z : X) : 0 ≤ pairCorrelation μ ρ y z :=
  tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ hρ _ _)
end

private lemma integrable_tsum_of_summable_integral_norm {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F : ℕ → X → ℝ} (hF_int : ∀ n : ℕ, Integrable (F n) ν)
    (hF_sum : Summable fun n : ℕ ↦ ∫ z, ‖F n z‖ ∂ν) :
    Integrable (fun z ↦ ∑' n : ℕ, F n z) ν := by
  have hlin : ∫⁻ z, ∑' n : ℕ, ‖F n z‖ₑ ∂ν ≠ ⊤ := by
    rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int _),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hsum {z : X} (hz : (∑' n : ℕ, ‖F n z‖ₑ) ≠ ⊤) : Summable fun n : ℕ ↦ ‖F n z‖ :=
    NNReal.summable_coe.2 <|
      ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using hz)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ (hF_int n).1)
    ((ae_lt_top' (AEMeasurable.tsum fun n ↦ (hF_int n).1.eNorm) hlin).mono fun z hz ↦
      (Summable.of_norm (hsum hz.ne)).hasSum.tendsto_sum_nat),
    (lintegral_mono fun z ↦ ?_).trans_lt hlin.lt_top⟩
  by_cases hz : (∑' n : ℕ, ‖F n z‖ₑ) = ⊤
  · exact hz ▸ le_top
  · have he := (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hsum hz)).symm
    simp only [ofReal_norm] at he
    rw [← ofReal_norm, he]; exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hsum hz))

/-- Ball-average concentration limit (`eq:conc`): dividing `expectedParticleCountIn` on shrinking
closed balls `closedBall y ε` by their Lebesgue volume converges to `meanConcentration` at every
continuity point `y ∈ U ⊆ Ω`. -/
theorem tendsto_setAverage_closedBall_meanConcentration {m : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ U)
    {ρ : ∀ n : ℕ, (Fin n → EuclideanSpace ℝ (Fin (m + 1))) → ℝ}
    (hsym : ∀ n : ℕ, IsSymmetricDensity (ρ n))
    (hρ_int : ∀ n : ℕ, Integrable (ρ n) (Measure.pi fun _ : Fin n ↦
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict Ω))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsum : Summable fun n : ℕ ↦ ∫ z in Metric.closedBall y r₀, ‖(n + 1 : ℝ) *
      ∫ x' : Fin n → EuclideanSpace ℝ (Fin (m + 1)), ρ (n + 1) (Fin.insertNth 0 z x')
        ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure _).restrict Ω)‖
      ∂((volume : Measure _).restrict Ω))
    (hcont : ContinuousAt
      (meanConcentration ((volume : Measure _).restrict Ω) ρ) y) :
    Tendsto (fun ε ↦ expectedParticleCountIn ((volume : Measure _).restrict Ω) ρ
      (Metric.closedBall y ε) / (volume (Metric.closedBall y ε)).toReal)
      (𝓝[>] 0) (𝓝 (meanConcentration ((volume : Measure _).restrict Ω) ρ y)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let μ : Measure E := (volume : Measure E).restrict Ω
  let F (n : ℕ) (z : E) : ℝ := (n + 1 : ℝ) *
    ∫ x' : Fin n → E, ρ (n + 1) (Fin.insertNth 0 z x') ∂(Measure.pi fun _ : Fin n ↦ μ)
  have hFn_int (n : ℕ) : Integrable (F n) μ :=
    (integrable_pi_finSuccAbove μ 0 (hρ_int (n + 1))).integral_prod_left.const_mul _
  obtain ⟨δ, hδ, hball_U⟩ := Metric.isOpen_iff.mp hU y hy
  let r₁ := min r₀ (δ / 2); have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos hδ)
  have hsub_Ω : Metric.closedBall y r₁ ⊆ Ω := fun z hz ↦ hUΩ <| hball_U <|
    (Metric.mem_closedBall.mp hz).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have hrestrict {B : Set E} (hBm : MeasurableSet B) (hBΩ : B ⊆ Ω) :
      μ.restrict B = (volume : Measure E).restrict B :=
    (Measure.restrict_restrict hBm).trans (by rw [Set.inter_eq_left.mpr hBΩ])
  have hsum_ball {r : ℝ} (hr : r ≤ r₀) : Summable fun n ↦ ∫ z in Metric.closedBall y r,
      ‖F n z‖ ∂μ := Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun n ↦ setIntegral_mono_set (hFn_int n).norm.integrableOn (.of_forall fun _ ↦
      norm_nonneg _) (.of_forall fun _ hz ↦ Metric.closedBall_subset_closedBall hr hz)) hsum
  have hμball := hrestrict measurableSet_closedBall hsub_Ω
  have hInt : IntegrableAtFilter (meanConcentration μ ρ) (𝓝 y) volume :=
    ⟨Metric.closedBall y r₁, Metric.closedBall_mem_nhds y hr₁,
      integrable_tsum_of_summable_integral_norm
        (fun n ↦ by rw [← hμball]; exact (hFn_int n).integrableOn)
        (by rw [← hμball]; exact hsum_ball (min_le_left r₀ (δ / 2)))⟩
  have hosc : ∀ ε > 0, ∃ r > 0, ∃ c : ℝ, ∀ᵐ z ∂((volume : Measure E).restrict (Metric.ball y r)),
      meanConcentration μ ρ z ∈ Metric.closedBall c ε := fun ε hε ↦
    let ⟨r, hr, hcr⟩ := Metric.continuousAt_iff.mp hcont ε hε
    ⟨r, hr, meanConcentration μ ρ y, ae_restrict_of_forall_mem measurableSet_ball
      fun _ hz ↦ (hcr (Metric.mem_ball.mp hz)).le⟩
  have havg := TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative hInt hosc
  rw [TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt Filter.univ_mem hInt
    Filter.EventuallyEq.rfl hcont] at havg
  refine havg.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hr₁] with ε hε
  rw [setAverage_eq, Measure.real_def, smul_eq_mul, inv_mul_eq_div,
    expectedParticleCountIn_eq_setIntegral_meanConcentration μ hsym hρ_int
      measurableSet_closedBall (hsum_ball (hε.2.le.trans (min_le_left r₀ (δ / 2)))),
    hrestrict measurableSet_closedBall
      ((Metric.closedBall_subset_closedBall hε.2.le).trans hsub_Ω)]

/-- Doi volume-reactivity rate function `λ₀ 1_{|y - z| ≤ σ}` (`eq:doireactratefunc`). -/
noncomputable def doiRate {d : ℕ} (lam0 σ : ℝ) (y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if dist y z ≤ σ then lam0 else 0
theorem doiRate_def {d : ℕ} (lam0 σ : ℝ) :
    doiRate (d := d) lam0 σ = fun y z ↦ if dist y z ≤ σ then lam0 else 0 := by rfl
@[simp, grind =] theorem doiRate_apply {d : ℕ} (lam0 σ : ℝ) (y z : EuclideanSpace ℝ (Fin d)) :
    doiRate lam0 σ y z = if dist y z ≤ σ then lam0 else 0 := by rfl
/-- Symmetry of the Doi reaction rate in its two spatial arguments. -/
theorem doiRate_symm {d : ℕ} (lam0 σ : ℝ) (y z : EuclideanSpace ℝ (Fin d)) :
    doiRate lam0 σ y z = doiRate lam0 σ z y := by simp [dist_comm]
/-- Nonnegativity of `doiRate` when `0 ≤ lam0`. -/
theorem doiRate_nonneg {d : ℕ} {lam0 : ℝ} (hlam : 0 ≤ lam0) (σ : ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) : 0 ≤ doiRate lam0 σ y z := by
  simp only [doiRate_apply]; split_ifs <;> [exact hlam; exact le_rfl]

/-- Macroscopic Doi rate `k = λ₀ V_σ` in `d` spatial dimensions. -/
noncomputable def doiMacroRate (d : ℕ) (lam0 σ : ℝ) : ℝ :=
  lam0 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) σ)).toReal
theorem doiMacroRate_def (d : ℕ) (lam0 σ : ℝ) : doiMacroRate d lam0 σ =
    lam0 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) σ)).toReal := by rfl
@[simp, grind =] theorem doiMacroRate_apply (d : ℕ) (lam0 σ : ℝ) : doiMacroRate d lam0 σ =
    lam0 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) σ)).toReal := by rfl
/-- In three dimensions, `doiMacroRate 3 lam0 σ = (4 / 3) * π * σ^3 * λ₀` for `σ ≥ 0`. -/
theorem doiMacroRate_three_dim (lam0 : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    doiMacroRate 3 lam0 σ = (4 / 3) * Real.pi * σ ^ 3 * lam0 := by
  simp only [doiMacroRate_apply, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hσ,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]; ring

/-- First partial derivative of `f : (Fin d → ℝ) → ℝ` along coordinate `k`. -/
noncomputable def coordPartial {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d)
    (x : Fin d → ℝ) : ℝ := deriv (fun u : ℝ ↦ f (Function.update x k u)) (x k)
theorem coordPartial_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d) : coordPartial f k =
    fun x ↦ deriv (fun u : ℝ ↦ f (Function.update x k u)) (x k) := by rfl
@[simp, grind =] theorem coordPartial_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (k : Fin d) (x) :
    coordPartial f k x = deriv (fun u : ℝ ↦ f (Function.update x k u)) (x k) := by rfl

/-- Coordinate Laplacian `∑ k, ∂_k^2 f(x)` on `Fin d → ℝ`. -/
noncomputable def coordLaplacian {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, deriv (fun s : ℝ ↦ coordPartial f k (Function.update x k s)) (x k)
theorem coordLaplacian_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) : coordLaplacian f = fun x ↦
    ∑ k : Fin d, deriv (fun s : ℝ ↦ coordPartial f k (Function.update x k s)) (x k) := by rfl
@[simp, grind =] theorem coordLaplacian_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordLaplacian f x =
      ∑ k : Fin d, deriv (fun s : ℝ ↦ coordPartial f k (Function.update x k s)) (x k) := by rfl
/-- `coordLaplacian` written directly in terms of nested 1D coordinate derivatives. -/
theorem coordLaplacian_eq_sum_deriv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordLaplacian f x = ∑ k : Fin d,
      deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ f (Function.update x k u)) s) (x k) := by
  simp only [coordLaplacian_apply, coordPartial_apply, Function.update_idem, Function.update_self]

/-- Coordinate Laplacian acting on particle slot `i` of an `n`-particle function. -/
noncomputable def coordLaplacianAt {d n : ℕ} (f : (Fin n → (Fin d → ℝ)) → ℝ)
    (i : Fin n) (x : Fin n → (Fin d → ℝ)) : ℝ :=
  coordLaplacian (fun z : Fin d → ℝ ↦ f (Function.update x i z)) (x i)
theorem coordLaplacianAt_def {d n : ℕ} (f : (Fin n → (Fin d → ℝ)) → ℝ) (i : Fin n) :
    coordLaplacianAt f i =
      fun x ↦ coordLaplacian (fun z : Fin d → ℝ ↦ f (Function.update x i z)) (x i) := by rfl
@[simp, grind =] theorem coordLaplacianAt_apply {d n : ℕ} (f : (Fin n → (Fin d → ℝ)) → ℝ)
    (i : Fin n) (x : Fin n → (Fin d → ℝ)) : coordLaplacianAt f i x =
      coordLaplacian (fun z : Fin d → ℝ ↦ f (Function.update x i z)) (x i) := by rfl

private lemma hasDerivAt_update {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Function.update x k u) (Pi.single k (1 : ℝ)) s := by
  rw [show (fun u ↦ Function.update x k u) = fun u ↦ Function.update x k 0 + u • Pi.single k 1
    from funext fun u ↦ funext fun j ↦ by by_cases hj : j = k <;> simp [hj]]
  simpa using ((hasDerivAt_id s).smul_const (Pi.single k 1)).const_add (Function.update x k 0)

private lemma iteratedFDeriv_two_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {L : E →L[ℝ] F} {x : E}
    (hf : ContDiffAt ℝ 2 f (L x)) (v : E) :
    iteratedFDeriv ℝ 2 (f ∘ L) x ![v, v] = fderiv ℝ (fderiv ℝ f) (L x) (L v) (L v) := by
  have hfd : HasFDerivAt (fun y ↦ fderiv ℝ (f ∘ L) y)
      ((ContinuousLinearMap.compL ℝ E F ℝ).flip L ∘L fderiv ℝ (fderiv ℝ f) (L x) ∘L L) x :=
    (((ContinuousLinearMap.compL ℝ E F ℝ).flip L).hasFDerivAt.comp x
      (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp
        x L.hasFDerivAt)).congr_of_eventuallyEq <| by
      filter_upwards [L.continuous.continuousAt.eventually
        ((hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp))] with y hy
      exact (hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  rw [iteratedFDeriv_two_apply, hfd.fderiv]; simp

private lemma deriv_coordPartial_eq_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x' : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x') (k : Fin d) :
    deriv (fun s : ℝ ↦ coordPartial f k (Function.update x' k s)) (x' k) =
      fderiv ℝ (fderiv ℝ f) x' (Pi.single k 1) (Pi.single k 1) := by
  have hf1 : ∀ᶠ z in 𝓝 x', DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have hupd : ContinuousAt (fun s : ℝ ↦ Function.update x' k s) (x' k) := by
    simpa [Function.update_self] using (hasDerivAt_update x' k (x' k)).continuousAt
  have hnear : (fun s : ℝ ↦ coordPartial f k (Function.update x' k s)) =ᶠ[𝓝 (x' k)]
      fun s ↦ fderiv ℝ f (Function.update x' k s) (Pi.single k 1) := by
    filter_upwards [hupd.eventually (by simpa [Function.update_self] using hf1)] with s hs
    have hds := hs.hasFDerivAt.comp_hasDerivAt s
      (by simpa [Function.update_self] using hasDerivAt_update (Function.update x' k s) k s)
    simp only [coordPartial_apply, Function.update_idem, Function.update_self]; exact hds.deriv
  have hf2' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x')
      (Function.update x' k (x' k)) := by
    rw [Function.update_eq_self]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact (((hf2'.comp_hasDerivAt (x' k) (hasDerivAt_update x' k (x' k))).clm_apply
    (hasDerivAt_const (x' k) (Pi.single k (1 : ℝ)))).congr_deriv
      (by simp [Function.update_eq_self])).congr_of_eventuallyEq hnear |>.deriv

/-- Bridge between `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin d)` and `coordLaplacian` on
`Fin d → ℝ` via `PiLp.continuousLinearEquiv`. -/
theorem laplacian_comp_ofLp_eq_coordLaplacian {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ) x)) :
    Laplacian.laplacian (f ∘ PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)) x =
      coordLaplacian f (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ) x) := by
  let eL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have heL_b (k : Fin d) : eL (EuclideanSpace.basisFun (Fin d) ℝ k) = Pi.single k 1 := by
    ext j; by_cases hjk : j = k <;> simp [eL, EuclideanSpace.basisFun_apply, hjk]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f ∘ eL) (EuclideanSpace.basisFun (Fin d) ℝ), coordLaplacian_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show f ∘ eL = f ∘ (eL : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) from rfl,
    iteratedFDeriv_two_comp_clm (L := (eL : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) hf,
    deriv_coordPartial_eq_fderiv hf k]; simp only [ContinuousLinearEquiv.coe_coe, heL_b, eL]

end MeanFieldDefs

section DiffusionBoxReduction

/-- Zero-flux Neumann boundary condition on `[a, b]` for `f : (Fin d → ℝ) → ℝ`. -/
def HasBoxNeumannBC {d : ℕ} (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ g : Fin d → (Fin d → ℝ) → ℝ, (∀ k, ContinuousOn (g k) (Set.Icc a b)) ∧
    (∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ k, DifferentiableAt ℝ (g k) x) ∧
    (∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ k, g k x = coordPartial f k x) ∧
    IntegrableOn (coordLaplacian f) (Set.Icc a b) ∧
    (∀ k, ∀ x ∈ Set.Icc a b, x k = a k ∨ x k = b k → g k x = 0)
theorem hasBoxNeumannBC_iff {d : ℕ} (a b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    HasBoxNeumannBC a b f ↔ ∃ g : Fin d → (Fin d → ℝ) → ℝ,
      (∀ k, ContinuousOn (g k) (Set.Icc a b)) ∧
      (∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ k, DifferentiableAt ℝ (g k) x) ∧
      (∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ k, g k x = coordPartial f k x) ∧
      IntegrableOn (coordLaplacian f) (Set.Icc a b) ∧
      (∀ k, ∀ x ∈ Set.Icc a b, x k = a k ∨ x k = b k → g k x = 0) := by rfl

/-- Any spatially constant function satisfies `HasBoxNeumannBC` on every box `[a, b]`. -/
theorem hasBoxNeumannBC_const {d : ℕ} (a b : Fin d → ℝ) (c : ℝ) :
    HasBoxNeumannBC a b (fun _ ↦ c) := by
  have hlap : coordLaplacian (fun _ : Fin d → ℝ ↦ c) = 0 := by ext x; simp [coordLaplacian_apply]
  exact ⟨fun _ _ ↦ 0, fun _ ↦ continuousOn_const, fun _ _ _ ↦ differentiableAt_const 0,
    fun _ _ _ ↦ by simp, hlap ▸ integrableOn_zero, fun _ _ _ _ ↦ rfl⟩

/-- Gauss divergence theorem for the Laplacian on `[a, b]` with Neumann zero-flux BC
(`sec:CDMEtoconc`): `∫ x in Set.Icc a b, coordLaplacian f x = 0`. -/
theorem integral_laplacian_eq_zero_of_neumann_box {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hle : a ≤ b) {f : (Fin (m + 1) → ℝ) → ℝ} {g : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hc : ∀ k, ContinuousOn (g k) (Set.Icc a b))
    (hd : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ k, DifferentiableAt ℝ (g k) x)
    (hpart : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      ∀ k, g k x = coordPartial f k x)
    (hi : IntegrableOn (coordLaplacian f) (Set.Icc a b))
    (hneu : ∀ k, ∀ x ∈ Set.Icc a b, x k = a k ∨ x k = b k → g k x = 0) :
    ∫ x in Set.Icc a b, coordLaplacian f x = 0 := by
  let U : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
  have hdiv : ∀ x ∈ U, (∑ k : Fin (m + 1), fderiv ℝ (g k) x (Pi.single k 1)) =
      coordLaplacian f x := fun x hx ↦ by
    rw [coordLaplacian_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hupd : ∀ s ∈ Set.Ioo (a k) (b k), Function.update x k s ∈ U := fun s hs j _ ↦ by
      by_cases hj : j = k
      · subst hj; simpa using hs
      · rw [Function.update_of_ne hj]; exact hx j trivial
    have hfx : HasFDerivAt (g k) (fderiv ℝ (g k) x) (Function.update x k (x k)) := by
      rw [Function.update_eq_self]; exact (hd x hx k).hasFDerivAt
    exact ((hfx.comp_hasDerivAt (x k) (hasDerivAt_update x k (x k))).congr_of_eventuallyEq
      (EventuallyEq.symm (eventually_of_mem (isOpen_Ioo.mem_nhds (hx k trivial))
        fun s hs ↦ hpart _ (hupd s hs) k))).deriv.symm
  have hU_ae : U =ᵐ[volume] Set.Icc a b := by rw [volume_pi]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hae : (fun x ↦ ∑ k : Fin (m + 1), fderiv ℝ (g k) x (Pi.single k 1))
      =ᵐ[volume.restrict (Set.Icc a b)] coordLaplacian f := by
    rw [← Measure.restrict_congr_set hU_ae]
    exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).mono hdiv
  rw [← integral_congr_ae hae, integral_divergence_of_hasFDerivAt_off_countable' a b hle g
    (fun k x ↦ fderiv ℝ (g k) x) ∅ countable_empty hc (fun x hx k ↦ (hd x hx.1 k).hasFDerivAt)
    (hi.congr_fun_ae hae.symm)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hface (c : ℝ) (hc_eq : c = a k ∨ c = b k) (hle_c : a k ≤ c ∧ c ≤ b k) :
      ∀ y ∈ Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
        g k (k.insertNth c y) = 0 := fun y hy ↦ by
    refine hneu k (k.insertNth c y) ⟨fun j ↦ ?_, fun j ↦ ?_⟩ (by simp [hc_eq])
    · cases j using Fin.succAboveCases k with | x => simp [hle_c.1] | p l => simpa using hy.1 l
    · cases j using Fin.succAboveCases k with | x => simp [hle_c.2] | p l => simpa using hy.2 l
  rw [setIntegral_eq_zero_of_forall_eq_zero (hface (b k) (Or.inr rfl) ⟨hle k, le_rfl⟩),
    setIntegral_eq_zero_of_forall_eq_zero (hface (a k) (Or.inl rfl) ⟨le_rfl, hle k⟩), sub_self]

/-- Gauss divergence vanishing under `HasBoxNeumannBC`. -/
theorem integral_laplacian_eq_zero_of_hasBoxNeumannBC {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hle : a ≤ b) {f : (Fin (m + 1) → ℝ) → ℝ} (hbc : HasBoxNeumannBC a b f) :
    ∫ x in Set.Icc a b, coordLaplacian f x = 0 := by
  rcases hbc with ⟨_, hc, hd, hpart, hi, hneu⟩
  exact integral_laplacian_eq_zero_of_neumann_box hle hc hd hpart hi hneu

/-- Almost every finite configuration under the product box measure has all entries in `[a, b]`. -/
theorem ae_pi_mem_Icc {d : ℕ} (a b : Fin d → ℝ) (k : ℕ) :
    ∀ᵐ x : Fin k → (Fin d → ℝ) ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)),
      ∀ l : Fin k, x l ∈ Set.Icc a b :=
  ae_all_iff.mpr fun l ↦ (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin k ↦ (volume : Measure (Fin d → ℝ)).restrict (Set.Icc a b)) l).ae
    (ae_restrict_mem measurableSet_Icc)

/-- Diffusion tail cancellation on a box `[a, b]`: integrating `∑_{i ≥ 1} D Δ_i f(y, x)` vanishes
under Neumann zero-flux boundary conditions (`sec:CDMEtoconc`). -/
theorem integral_diffusion_tail_eq_zero {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b) {n : ℕ}
    (f : (Fin (n + 2) → (Fin (m + 1) → ℝ)) → ℝ) (D : ℝ) (y : Fin (m + 1) → ℝ)
    (hint : ∀ j : Fin (n + 1), Integrable (fun x : Fin (n + 1) → (Fin (m + 1) → ℝ) ↦
      coordLaplacianAt f (Fin.succ j) (Fin.insertNth 0 y x))
      (Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc a b)))
    (hbc : ∀ (j : Fin (n + 1)) (x' : Fin n → (Fin (m + 1) → ℝ)), (∀ l, x' l ∈ Set.Icc a b) →
      HasBoxNeumannBC a b (fun w ↦ f (Fin.insertNth 0 y (j.insertNth w x')))) :
    ∫ x : Fin (n + 1) → (Fin (m + 1) → ℝ), (∑ i : Fin (n + 2),
      if i = 0 then 0 else D * coordLaplacianAt f i (Fin.insertNth 0 y x))
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ volume.restrict (Set.Icc a b)) = 0 := by
  let μ := (volume : Measure (Fin (m + 1) → ℝ)).restrict (Set.Icc a b)
  rw [show (fun x ↦ ∑ i : Fin (n + 2), if i = 0 then 0 else D * coordLaplacianAt f i
      (Fin.insertNth 0 y x)) = fun x ↦ ∑ j : Fin (n + 1), D * coordLaplacianAt f (Fin.succ j)
      (Fin.insertNth 0 y x) from funext fun x ↦ by rw [Fin.sum_univ_succ]; simp,
    integral_finsetSum _ fun j _ ↦ (hint j).const_mul D]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, integral_pi_finSuccAbove_swap μ j (hint j)]
  have hzero : (fun x' : Fin n → (Fin (m + 1) → ℝ) ↦ ∫ w, coordLaplacianAt f (Fin.succ j)
      (Fin.insertNth 0 y (j.insertNth w x')) ∂μ) =ᵐ[Measure.pi fun _ : Fin n ↦ μ] 0 := by
    filter_upwards [ae_pi_mem_Icc a b n] with x' hx'
    have heq (w) : coordLaplacianAt f (Fin.succ j) (Fin.insertNth 0 y (j.insertNth w x')) =
        coordLaplacian (fun u ↦ f (Fin.insertNth 0 y (j.insertNth u x'))) w := by
      simp only [coordLaplacianAt_apply, Fin.insertNth_zero', Fin.cons_succ,
        Fin.insertNth_apply_same]
      refine congrArg (coordLaplacian · w) (funext fun u ↦ congrArg f (funext fun idx ↦ ?_))
      cases idx using Fin.cases with
      | zero => simp [Ne.symm (Fin.succ_ne_zero j)]
      | succ l => cases l using Fin.succAboveCases j <;> simp [Fin.succAbove_ne]
    simp_rw [heq]; exact integral_laplacian_eq_zero_of_hasBoxNeumannBC hle (hbc j x' hx')
  rw [integral_congr_ae hzero]; simp only [Pi.zero_apply, integral_zero, mul_zero]

private lemma aestronglyMeasurable_deriv_of_hasDerivAt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {tSet : Set ℝ} (ht : IsOpen tSet) {s : ℝ} (hs : s ∈ tSet)
    {F : ℝ → α → ℝ} {F' : α → ℝ} (hF : ∀ u ∈ tSet, AEStronglyMeasurable (F u) μ)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun u ↦ F u x) (F' x) s) : AEStronglyMeasurable F' μ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht s hs
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let δ : ℕ → ℝ := fun k ↦ ((k + N + 1 : ℕ) : ℝ)⁻¹
  have hmem (k : ℕ) : s + δ k ∈ tSet := hball <| by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (by positivity)]
    have hk : ((N + 1 : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ k
    exact lt_of_le_of_lt (by simpa [δ, one_div] using inv_anti₀ (by positivity) hk) hN
  have hδ : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (N : ℝ) + 1))).congr fun k
      ↦ by push_cast; ring), .of_forall fun k ↦ (by positivity : 0 < δ k).ne'⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (((hF _ (hmem k)).sub (hF s hs)).const_smul (δ k)⁻¹).congr (.of_forall fun _ ↦ rfl))
    (hd.mono fun x hx ↦ hx.tendsto_slope_zero.comp hδ)

private lemma summable_pi_norm_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {G b : (n : ℕ) → (Fin n → X) → ℝ} (hb_int : ∀ n : ℕ, Integrable (b n) (Measure.pi fun _ ↦ μ))
    (hb_sum : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X, b n x ∂(Measure.pi fun _ ↦ μ))
    (hG_int : ∀ n : ℕ, Integrable (G n) (Measure.pi fun _ ↦ μ))
    (hbound : ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ ↦ μ), ‖G n x‖ ≤ b n x) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X, G n x ∂(Measure.pi fun _ ↦ μ) :=
  Summable.of_norm_bounded hb_sum fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hG_int n).norm (hb_int n) (hbound n))) (by positivity)

/-- Dominated parameter differentiation across `∑' n, (n + 1) ∫ x, F u n x ∂πμ`. -/
theorem hasDerivAt_tsum_pi_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {tSet : Set ℝ} (ht_open : IsOpen tSet) (ht_pre : IsPreconnected tSet) {s₀ : ℝ}
    (hs₀ : s₀ ∈ tSet) {F F' : ℝ → (n : ℕ) → (Fin n → X) → ℝ} {b : (n : ℕ) → (Fin n → X) → ℝ}
    (hF_int : ∀ n : ℕ, ∀ s ∈ tSet, Integrable (F s n) (Measure.pi fun _ ↦ μ))
    (hb_int : ∀ n : ℕ, Integrable (b n) (Measure.pi fun _ ↦ μ))
    (hb_sum : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X, b n x ∂(Measure.pi fun _ ↦ μ))
    (hF0_sum : Summable fun n : ℕ ↦ (n + 1 : ℝ) *
      ∫ x : Fin n → X, F s₀ n x ∂(Measure.pi fun _ ↦ μ))
    (hdiff : ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ ↦ μ), ∀ s ∈ tSet,
      HasDerivAt (fun u ↦ F u n x) (F' s n x) s ∧ ‖F' s n x‖ ≤ b n x) :
    (∀ n : ℕ, ∀ s ∈ tSet, Integrable (F' s n) (Measure.pi fun _ ↦ μ)) ∧
    ∀ s ∈ tSet, HasDerivAt
      (fun u ↦ ∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X, F u n x ∂(Measure.pi fun _ ↦ μ))
      (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X, F' s n x ∂(Measure.pi fun _ ↦ μ)) s := by
  have hstep (n : ℕ) (s : ℝ) (hs : s ∈ tSet) : Integrable (F' s n) (Measure.pi fun _ ↦ μ) ∧
      HasDerivAt (fun u ↦ (n + 1 : ℝ) * ∫ x : Fin n → X, F u n x ∂(Measure.pi fun _ ↦ μ))
        ((n + 1 : ℝ) * ∫ x : Fin n → X, F' s n x ∂(Measure.pi fun _ ↦ μ)) s :=
    have ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ht_open.mem_nhds hs)
      (eventually_of_mem (ht_open.mem_nhds hs) fun u hu ↦ (hF_int n u hu).aestronglyMeasurable)
      (hF_int n s hs) (aestronglyMeasurable_deriv_of_hasDerivAt ht_open hs
        (fun u hu ↦ (hF_int n u hu).aestronglyMeasurable) ((hdiff n).mono fun x hx ↦ (hx s hs).1))
      ((hdiff n).mono fun x hx u hu ↦ (hx u hu).2) (hb_int n)
      ((hdiff n).mono fun x hx u hu ↦ (hx u hu).1)
    ⟨hi, hd.const_mul (n + 1 : ℝ)⟩
  refine ⟨fun n s hs ↦ (hstep n s hs).1, fun s hs ↦ hasDerivAt_tsum_of_isPreconnected hb_sum
    ht_open ht_pre (fun n u hu ↦ (hstep n u hu).2) (fun n u hu ↦ ?_) hs₀ hF0_sum hs⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hstep n u hu).1.norm (hb_int n) ((hdiff n).mono fun x hx ↦ (hx u hu).2))) (by positivity)

/-- Box diffusion regularity for `ρ` on `[a, b]`: integrability, mean-concentration summability,
tail zero-flux Neumann BCs (`HasBoxNeumannBC`), and dominated `C^2` coordinate bounds. -/
def HasBoxDiffusionRegularity {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (ρ : ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ) : Prop :=
  let μ : Measure (Fin (m + 1) → ℝ) := volume.restrict (Set.Icc a b)
  let U : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
  (∀ y ∈ U, ∀ n, Integrable (fun x ↦ ρ (n + 1) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
  (∀ y ∈ U, Summable fun n : ℕ ↦
    (n + 1 : ℝ) * ∫ x, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) ∧
  (∀ y ∈ U, ∀ (n : ℕ) (j : Fin n), Integrable (fun x ↦
    coordLaplacianAt (ρ (n + 1)) (Fin.succ j) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
  (∀ k : ℕ, ∀ y ∈ U, ∀ j : Fin (k + 1), ∀ x' : Fin k → (Fin (m + 1) → ℝ),
    (∀ l, x' l ∈ Set.Icc a b) →
    HasBoxNeumannBC a b (fun w ↦ ρ (k + 2) (Fin.insertNth 0 y (j.insertNth w x')))) ∧
  (∀ y ∈ U, ∀ k : Fin (m + 1), ∃ b1 b2 : (n : ℕ) → (Fin n → (Fin (m + 1) → ℝ)) → ℝ,
    (∀ n, Integrable (b1 n) (Measure.pi fun _ ↦ μ)) ∧
    (∀ n, Integrable (b2 n) (Measure.pi fun _ ↦ μ)) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x, b1 n x ∂(Measure.pi fun _ ↦ μ)) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x, b2 n x ∂(Measure.pi fun _ ↦ μ)) ∧
    (∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ ↦ μ), ∀ s ∈ Set.Ioo (a k) (b k),
      HasDerivAt (fun u ↦ ρ (n + 1) (Fin.insertNth 0 (Function.update y k u) x))
        (coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k (Function.update y k s)) s ∧
      ‖coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k (Function.update y k s)‖ ≤
        b1 n x ∧
      HasDerivAt (fun u ↦ coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k
        (Function.update y k u)) (deriv (fun u ↦ coordPartial (fun z ↦
          ρ (n + 1) (Fin.insertNth 0 z x)) k (Function.update y k u)) s) s ∧
      ‖deriv (fun u ↦ coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k
        (Function.update y k u)) s‖ ≤ b2 n x))

theorem hasBoxDiffusionRegularity_iff {m : ℕ} (a b : Fin (m + 1) → ℝ)
    (ρ : ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ) : HasBoxDiffusionRegularity a b ρ ↔
      let μ : Measure (Fin (m + 1) → ℝ) := volume.restrict (Set.Icc a b)
      let U : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
      (∀ y ∈ U, ∀ n, Integrable (fun x ↦ ρ (n + 1) (Fin.insertNth 0 y x))
        (Measure.pi fun _ ↦ μ)) ∧
      (∀ y ∈ U, Summable fun n : ℕ ↦
        (n + 1 : ℝ) * ∫ x, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) ∧
      (∀ y ∈ U, ∀ (n : ℕ) (j : Fin n), Integrable (fun x ↦ coordLaplacianAt (ρ (n + 1))
        (Fin.succ j) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
      (∀ k : ℕ, ∀ y ∈ U, ∀ j : Fin (k + 1), ∀ x' : Fin k → (Fin (m + 1) → ℝ),
        (∀ l, x' l ∈ Set.Icc a b) →
        HasBoxNeumannBC a b (fun w ↦ ρ (k + 2) (Fin.insertNth 0 y (j.insertNth w x')))) ∧
      (∀ y ∈ U, ∀ k : Fin (m + 1), ∃ b1 b2 : (n : ℕ) → (Fin n → (Fin (m + 1) → ℝ)) → ℝ,
        (∀ n, Integrable (b1 n) (Measure.pi fun _ ↦ μ)) ∧
        (∀ n, Integrable (b2 n) (Measure.pi fun _ ↦ μ)) ∧
        Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x, b1 n x ∂(Measure.pi fun _ ↦ μ)) ∧
        Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x, b2 n x ∂(Measure.pi fun _ ↦ μ)) ∧
        (∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ ↦ μ), ∀ s ∈ Set.Ioo (a k) (b k),
          HasDerivAt (fun u ↦ ρ (n + 1) (Fin.insertNth 0 (Function.update y k u) x))
            (coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k
              (Function.update y k s)) s ∧
          ‖coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k (Function.update y k s)‖ ≤
            b1 n x ∧
          HasDerivAt (fun u ↦ coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k
            (Function.update y k u)) (deriv (fun u ↦ coordPartial (fun z ↦
              ρ (n + 1) (Fin.insertNth 0 z x)) k (Function.update y k u)) s) s ∧
          ‖deriv (fun u ↦ coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k
            (Function.update y k u)) s‖ ≤ b2 n x)) := by rfl

private lemma coordLaplacianAt_zero_insertNth {m n : ℕ} (f : (Fin (n + 1) → (Fin (m + 1) → ℝ)) → ℝ)
    (y : Fin (m + 1) → ℝ) (x : Fin n → (Fin (m + 1) → ℝ)) :
    coordLaplacianAt f 0 (Fin.insertNth 0 y x) = ∑ k : Fin (m + 1), deriv (fun u ↦
      coordPartial (fun z ↦ f (Fin.insertNth 0 z x)) k (Function.update y k u)) (y k) := by
  have hfun : (fun z ↦ f (Function.update (Fin.insertNth 0 y x) 0 z)) =
      fun z ↦ f (Fin.insertNth 0 z x) := funext fun z ↦ congrArg f <| funext fun idx ↦ by
    cases idx using Fin.cases <;> simp
  simp only [coordLaplacianAt_apply, Fin.insertNth_apply_same, coordLaplacian_apply, hfun]

/-- Integrability, summability, and mean-concentration reduction for the particle-level diffusion
sum on a box `[a, b]` under `HasBoxDiffusionRegularity`. -/
theorem diffusion_coord_reduction {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    {ρ : ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ} (hreg : HasBoxDiffusionRegularity a b ρ)
    (D : ℝ) {y : Fin (m + 1) → ℝ} (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) :
    (∀ n : ℕ, Integrable (fun x : Fin n → (Fin (m + 1) → ℝ) ↦
      ∑ i : Fin (n + 1), D * coordLaplacianAt (ρ (n + 1)) i (Fin.insertNth 0 y x))
      (Measure.pi fun _ ↦ volume.restrict (Set.Icc a b))) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ (n + 1)) i (Fin.insertNth 0 y x))
      ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b))) ∧
    (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ (n + 1)) i (Fin.insertNth 0 y x))
      ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b))) =
      D * coordLaplacian (meanConcentration (volume.restrict (Set.Icc a b)) ρ) y := by
  let μ : Measure (Fin (m + 1) → ℝ) := volume.restrict (Set.Icc a b)
  let U : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)
  rcases hreg with ⟨h_int, h_sum, h_tail_int, h_bc, h_dom⟩
  have hupd_mem (k : Fin (m + 1)) {s : ℝ} (hs : s ∈ Set.Ioo (a k) (b k)) :
      Function.update y k s ∈ U := fun j _ ↦ by
    by_cases hj : j = k
    · subst hj; simpa using hs
    · rw [Function.update_of_ne hj]; exact hy j trivial
  let G (k : Fin (m + 1)) (n : ℕ) (x : Fin n → (Fin (m + 1) → ℝ)) : ℝ :=
    deriv (fun u ↦ coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k
      (Function.update y k u)) (y k)
  have hcoord (k : Fin (m + 1)) :
      (∀ n : ℕ, Integrable (G k n) (Measure.pi fun _ ↦ μ)) ∧
      Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x, G k n x ∂(Measure.pi fun _ ↦ μ)) ∧
      deriv (fun s ↦ coordPartial (meanConcentration μ ρ) k (Function.update y k s)) (y k) =
        ∑' n : ℕ, (n + 1 : ℝ) * ∫ x, G k n x ∂(Measure.pi fun _ ↦ μ) := by
    obtain ⟨b1, b2, hb1_int, hb2_int, hb1_sum, hb2_sum, hd⟩ := h_dom y hy k
    have hyk : y k ∈ Set.Ioo (a k) (b k) := hy k trivial
    let F0 s (n : ℕ) x := ρ (n + 1) (Fin.insertNth 0 (Function.update y k s) x)
    let F1 s (n : ℕ) x :=
      coordPartial (fun z ↦ ρ (n + 1) (Fin.insertNth 0 z x)) k (Function.update y k s)
    let F2 s (n : ℕ) x := deriv (fun u ↦ F1 u n x) s
    obtain ⟨hF1_int, hF1_deriv⟩ := hasDerivAt_tsum_pi_integral μ isOpen_Ioo isPreconnected_Ioo hyk
      (F := F0) (F' := F1) (b := b1) (fun n s hs ↦ h_int (Function.update y k s) (hupd_mem k hs) n)
      hb1_int hb1_sum (by simpa [F0, Function.update_self] using h_sum y hy)
      (fun n ↦ (hd n).mono fun x hx s hs ↦ ⟨(hx s hs).1, (hx s hs).2.1⟩)
    have hF1_sum0 := summable_pi_norm_bound μ hb1_int hb1_sum (fun n ↦ hF1_int n (y k) hyk)
      (fun n ↦ (hd n).mono fun x hx ↦ (hx (y k) hyk).2.1)
    obtain ⟨hF2_int, hF2_deriv⟩ := hasDerivAt_tsum_pi_integral μ isOpen_Ioo isPreconnected_Ioo hyk
      (F := F1) (F' := F2) (b := b2) hF1_int hb2_int hb2_sum hF1_sum0
      (fun n ↦ (hd n).mono fun x hx s hs ↦ ⟨(hx s hs).2.2.1, (hx s hs).2.2.2⟩)
    have hnear :
        (fun s ↦ coordPartial (meanConcentration μ ρ) k (Function.update y k s)) =ᶠ[𝓝 (y k)]
          fun s ↦ ∑' n : ℕ, (n + 1 : ℝ) * ∫ x, F1 s n x ∂(Measure.pi fun _ ↦ μ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hyk] with s hs
      simpa only [coordPartial_apply, meanConcentration_apply, Function.update_idem,
        Function.update_self] using (hF1_deriv s hs).deriv
    exact ⟨fun n ↦ hF2_int n (y k) hyk, summable_pi_norm_bound μ hb2_int hb2_sum
      (fun n ↦ hF2_int n (y k) hyk) (fun n ↦ (hd n).mono fun x hx ↦ (hx (y k) hyk).2.2.2),
      ((hF2_deriv (y k) hyk).congr_of_eventuallyEq hnear).deriv⟩
  have h0_int (n : ℕ) : Integrable (fun x ↦
      coordLaplacianAt (ρ (n + 1)) 0 (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ) := by
    simp_rw [coordLaplacianAt_zero_insertNth]
    exact integrable_finsetSum _ fun k _ ↦ (hcoord k).1 n
  have hsplit (n : ℕ) : (fun x : Fin n → (Fin (m + 1) → ℝ) ↦ ∑ i : Fin (n + 1),
      D * coordLaplacianAt (ρ (n + 1)) i (Fin.insertNth 0 y x)) = fun x ↦ D * coordLaplacianAt
      (ρ (n + 1)) 0 (Fin.insertNth 0 y x) + ∑ j : Fin n, D * coordLaplacianAt (ρ (n + 1)) j.succ
        (Fin.insertNth 0 y x) := funext fun x ↦ Fin.sum_univ_succ _
  have hterm_eq (n : ℕ) : (n + 1 : ℝ) * ∫ x, (∑ i : Fin (n + 1), D * coordLaplacianAt
      (ρ (n + 1)) i (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) = D * ((n + 1 : ℝ) *
      ∫ x, coordLaplacianAt (ρ (n + 1)) 0 (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) := by
    cases n with
    | zero => simp [integral_const_mul]
    | succ k =>
      have htail_eq : (fun x : Fin (k + 1) → (Fin (m + 1) → ℝ) ↦ ∑ i : Fin (k + 2), if i = 0
          then 0 else D * coordLaplacianAt (ρ (k + 2)) i (Fin.insertNth 0 y x)) = fun x ↦
          ∑ j : Fin (k + 1), D * coordLaplacianAt (ρ (k + 2)) j.succ (Fin.insertNth 0 y x) :=
        funext fun x ↦ by rw [Fin.sum_univ_succ]; simp
      rw [hsplit, integral_add ((h0_int (k + 1)).const_mul D)
        (integrable_finsetSum _ fun j _ ↦ (h_tail_int y hy (k + 1) j).const_mul D), ← htail_eq,
        integral_diffusion_tail_eq_zero hle (ρ (k + 2)) D y (h_tail_int y hy (k + 1))
          (h_bc k y hy), add_zero, integral_const_mul]; ring
  have h0_eq (n : ℕ) : (n + 1 : ℝ) * ∫ x, coordLaplacianAt (ρ (n + 1)) 0
      (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) =
      ∑ k : Fin (m + 1), (n + 1 : ℝ) * ∫ x, G k n x ∂(Measure.pi fun _ ↦ μ) := by
    simp_rw [coordLaplacianAt_zero_insertNth]
    rw [integral_finsetSum _ fun k _ ↦ (hcoord k).1 n, Finset.mul_sum]
  dsimp only [μ] at hterm_eq h0_eq hcoord
  refine ⟨fun n ↦ hsplit n ▸ ((h0_int n).const_mul D).add
    (integrable_finsetSum _ fun j _ ↦ (h_tail_int y hy n j).const_mul D), ?_, ?_⟩
  · simp_rw [hterm_eq, h0_eq]; exact (summable_sum fun k _ ↦ (hcoord k).2.1).mul_left D
  simp_rw [hterm_eq, tsum_mul_left, h0_eq]
  rw [Summable.tsum_finsetSum fun k _ ↦ (hcoord k).2.1, coordLaplacian_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hcoord k).2.2.symm

/-- Summability of the box diffusion contribution in the mean-concentration hierarchy. -/
theorem summable_diffusionMeanConcentration {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    {ρ : ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ} (hreg : HasBoxDiffusionRegularity a b ρ)
    (D : ℝ) {y : Fin (m + 1) → ℝ} (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ (n + 1)) i (Fin.insertNth 0 y x))
      ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)) :=
  (diffusion_coord_reduction hle hreg D hy).2.1

/-- Mean-concentration diffusion reduction (`sec:CDMEtoconc`): under zero-flux Neumann BCs and box
diffusion regularity, the particle-level diffusion sum reduces to `D * coordLaplacian c(y)`. -/
theorem diffusionMeanConcentration_eq {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    {ρ : ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ} (hreg : HasBoxDiffusionRegularity a b ρ)
    (D : ℝ) {y : Fin (m + 1) → ℝ} (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) :
    (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ (n + 1)) i (Fin.insertNth 0 y x))
      ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b))) =
      D * coordLaplacian (meanConcentration (volume.restrict (Set.Icc a b)) ρ) y :=
  (diffusion_coord_reduction hle hreg D hy).2.2

end DiffusionBoxReduction

end Papers.arxiv_2404_07119
