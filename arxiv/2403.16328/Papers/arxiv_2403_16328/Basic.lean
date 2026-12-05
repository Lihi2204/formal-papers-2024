module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Foundations for Uniform-over-Dimension Convergence

This module establishes the foundational definitions for uniform-over-dimension convergence in
distribution and in probability, the uniform-over-dimension continuous mapping theorem, Markov `L²`
criteria for uniform convergence in probability, and the completed-square Gaussian integral
identity.

## Main declarations

* `Papers.arxiv_2403_16328.TendstoUniformlyInDistribution`: uniform convergence in distribution of
  families of measures indexed by an arbitrary type `ι` against bounded continuous functions.
* `Papers.arxiv_2403_16328.TendstoUniformlyInDistributionRV`: random-vector formulation via
  pushforward distributions.
* `Papers.arxiv_2403_16328.TendstoUniformlyInProb`: uniform convergence in probability of families
  of random vectors.
* `Papers.arxiv_2403_16328.TendstoUniformlyInDistribution.continuous_comp` and
  `Papers.arxiv_2403_16328.TendstoUniformlyInDistributionRV.continuous_comp`:
  uniform-over-dimension continuous mapping theorem.
* `Papers.arxiv_2403_16328.integral_exp_neg_mul_sq_add_mul`: completed-square Gaussian integral
  identity.

## Source correspondence

Formalizes Definitions, the uniform-over-dimension
continuous mapping theorem, and the Gaussian integral lemma
from `arXiv:2403.16328`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set BoundedContinuousFunction Metric
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### Helper lemmas for real suprema -/

private lemma iSup_nonneg_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  by_cases hι : Nonempty ι
  · by_cases hb : BddAbove (range f)
    · exact (hf hι.some).trans (le_ciSup hb hι.some)
    · rw [Real.iSup_of_not_bddAbove hb]
  · rw [not_nonempty_iff] at hι
    simp

private lemma iSup_lt_of_forall_le {ι : Type*} {f : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ c < ε, ∀ i, f i ≤ c) : ⨆ i, f i < ε := by
  obtain ⟨c, hc, hle⟩ := h
  by_cases hι : Nonempty ι
  · exact (ciSup_le hle).trans_lt hc
  · rw [not_nonempty_iff] at hι
    simpa using hε

private lemma tendsto_iSup_zero_iff {ι : Type*} {f : ℕ → ι → ℝ}
    (hf_nonneg : ∀ n p, 0 ≤ f n p) (hf_bdd : ∀ n, BddAbove (range (f n))) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p, f n p < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn p ↦ ?_⟩
    have h0 : 0 ≤ ⨆ q, f n q := iSup_nonneg_of_nonneg (hf_nonneg n)
    have hlt : ⨆ q, f n q < ε := by
      simpa [Real.dist_eq, abs_of_nonneg h0] using hN n hn
    exact (le_ciSup (hf_bdd n) p).trans_lt hlt
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h0 : 0 ≤ ⨆ q, f n q := iSup_nonneg_of_nonneg (hf_nonneg n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact iSup_lt_of_forall_le hε ⟨ε / 2, half_lt_self hε, fun p ↦ (hN n hn p).le⟩

/-! ### Uniform-over-dimension convergence in distribution -/

section ConvergenceInDistribution

variable {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- A sequence of indexed families of measures `μ n p` converges in distribution to `ν p`
uniformly over `p : ι` if for every bounded continuous function `f : E →ᵇ ℝ`, the supremum
`⨆ p, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|` tends to `0` as `n → ∞`. -/
def TendstoUniformlyInDistribution (μ : ℕ → ι → Measure E) (ν : ι → Measure E) : Prop :=
  ∀ f : E →ᵇ ℝ,
    Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoUniformlyInDistribution`. -/
theorem tendstoUniformlyInDistribution_def (μ : ℕ → ι → Measure E) (ν : ι → Measure E) :
    TendstoUniformlyInDistribution μ ν ↔
      ∀ f : E →ᵇ ℝ,
        Tendsto (fun n ↦ ⨆ p : ι, |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)|) atTop (𝓝 0) :=
  Iff.rfl

private lemma abs_integral_sub_le_two_mul_norm [OpensMeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : E →ᵇ ℝ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * ‖f‖ := by
  have hbound : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ], |∫ x, f x ∂ρ| ≤ ‖f‖ := by
    intro ρ _
    calc |∫ x, f x ∂ρ|
      _ = ‖∫ x, f x ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, ‖f‖ ∂ρ :=
        integral_mono (f.integrable ρ).norm (integrable_const _) fun x ↦ f.norm_coe_le_norm x
      _ = ‖f‖ := by simp
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
    _ ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂ν| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (hbound μ) (hbound ν)
    _ = 2 * ‖f‖ := (two_mul _).symm

/-- For probability measures, uniform-over-dimension convergence in distribution is equivalent to
uniform `ε`-`N` convergence of expectations of every bounded continuous function. -/
theorem tendstoUniformlyInDistribution_iff_forall_eps [OpensMeasurableSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)] :
    TendstoUniformlyInDistribution μ ν ↔
      ∀ f : E →ᵇ ℝ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p,
        |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)| < ε := by
  refine forall_congr' fun f ↦ tendsto_iSup_zero_iff (fun _ _ ↦ abs_nonneg _) fun n ↦ ?_
  refine ⟨2 * ‖f‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact abs_integral_sub_le_two_mul_norm (μ n p) (ν p) f

/-- Non-strict `≤ ε` characterization of uniform-over-dimension convergence in distribution for
probability measures. -/
theorem tendstoUniformlyInDistribution_iff_forall_eps_le [OpensMeasurableSpace E]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)] :
    TendstoUniformlyInDistribution μ ν ↔
      ∀ f : E →ᵇ ℝ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p,
        |∫ x, f x ∂(μ n p) - ∫ x, f x ∂(ν p)| ≤ ε := by
  rw [tendstoUniformlyInDistribution_iff_forall_eps]
  refine forall_congr' fun f ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn p ↦ (hN n hn p).le⟩
  · obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn p ↦ (hN n hn p).trans_lt (half_lt_self hε)⟩

/-- Uniform-over-dimension convergence in distribution for families of random vectors `X n p` and
`Y p` on probability spaces `(Ω n p, P n p)` and `(Ω' p, Q p)`, defined via their pushforward
distributions. -/
def TendstoUniformlyInDistributionRV
    {Ω : ℕ → ι → Type*} {Ω' : ι → Type*}
    [∀ n p, MeasurableSpace (Ω n p)] [∀ p, MeasurableSpace (Ω' p)]
    (P : (n : ℕ) → (p : ι) → Measure (Ω n p)) (Q : (p : ι) → Measure (Ω' p))
    (X : (n : ℕ) → (p : ι) → Ω n p → E) (Y : (p : ι) → Ω' p → E) : Prop :=
  TendstoUniformlyInDistribution (fun n p ↦ (P n p).map (X n p)) (fun p ↦ (Q p).map (Y p))

/-- Definitional unfolding of `TendstoUniformlyInDistributionRV`. -/
theorem tendstoUniformlyInDistributionRV_def
    {Ω : ℕ → ι → Type*} {Ω' : ι → Type*}
    [∀ n p, MeasurableSpace (Ω n p)] [∀ p, MeasurableSpace (Ω' p)]
    (P : (n : ℕ) → (p : ι) → Measure (Ω n p)) (Q : (p : ι) → Measure (Ω' p))
    (X : (n : ℕ) → (p : ι) → Ω n p → E) (Y : (p : ι) → Ω' p → E) :
    TendstoUniformlyInDistributionRV P Q X Y ↔
      TendstoUniformlyInDistribution (fun n p ↦ (P n p).map (X n p)) (fun p ↦ (Q p).map (Y p)) :=
  Iff.rfl

/-- Expectation form of uniform-over-dimension convergence in distribution for `AEMeasurable`
random vectors. -/
theorem tendstoUniformlyInDistributionRV_iff_integral [OpensMeasurableSpace E]
    {Ω : ℕ → ι → Type*} {Ω' : ι → Type*}
    [∀ n p, MeasurableSpace (Ω n p)] [∀ p, MeasurableSpace (Ω' p)]
    {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} {Q : (p : ι) → Measure (Ω' p)}
    {X : (n : ℕ) → (p : ι) → Ω n p → E} {Y : (p : ι) → Ω' p → E}
    (hX : ∀ n p, AEMeasurable (X n p) (P n p)) (hY : ∀ p, AEMeasurable (Y p) (Q p)) :
    TendstoUniformlyInDistributionRV P Q X Y ↔
      ∀ f : E →ᵇ ℝ,
        Tendsto (fun n ↦ ⨆ p : ι, |∫ ω, f (X n p ω) ∂(P n p) - ∫ ω', f (Y p ω') ∂(Q p)|)
          atTop (𝓝 0) := by
  refine forall_congr' fun f ↦ ?_
  have hmapX : ∀ n p, ∫ x, f x ∂((P n p).map (X n p)) = ∫ ω, f (X n p ω) ∂(P n p) := fun n p ↦
    integral_map (hX n p) f.continuous.aestronglyMeasurable
  have hmapY : ∀ p, ∫ x, f x ∂((Q p).map (Y p)) = ∫ ω', f (Y p ω') ∂(Q p) := fun p ↦
    integral_map (hY p) f.continuous.aestronglyMeasurable
  simp_rw [hmapX, hmapY]

/-! ### Uniform-over-dimension continuous mapping theorem -/

/-- **Uniform-over-dimension continuous mapping theorem** (measure formulation): if `μ n p`
converges in distribution to `ν p` uniformly over `p : ι` and `g : E → F` is continuous, then the
pushforward measures `(μ n p).map g` converge in distribution to `(ν p).map g` uniformly over
`p : ι`. -/
theorem TendstoUniformlyInDistribution.continuous_comp {F : Type*}
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace E] [BorelSpace F]
    {μ : ℕ → ι → Measure E} {ν : ι → Measure E}
    (hμ : TendstoUniformlyInDistribution μ ν) {g : E → F} (hg : Continuous g) :
    TendstoUniformlyInDistribution (fun n p ↦ (μ n p).map g) (fun p ↦ (ν p).map g) := by
  intro f
  have hcomp := hμ (f.compContinuous ⟨g, hg⟩)
  have hEq : ∀ n p, ∫ y, f y ∂((μ n p).map g) - ∫ y, f y ∂((ν p).map g) =
      ∫ x, f.compContinuous ⟨g, hg⟩ x ∂(μ n p) - ∫ x, f.compContinuous ⟨g, hg⟩ x ∂(ν p) := by
    intro n p
    rw [integral_map hg.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  simpa only [hEq] using hcomp

/-- **Uniform-over-dimension continuous mapping theorem** (random-vector formulation): if `X n p`
converges in distribution to `Y p` uniformly over `p : ι` and `g : E → F` is continuous, then
`g ∘ X n p` converges in distribution to `g ∘ Y p` uniformly over `p : ι`. -/
theorem TendstoUniformlyInDistributionRV.continuous_comp {F : Type*}
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace E] [BorelSpace F]
    {Ω : ℕ → ι → Type*} {Ω' : ι → Type*}
    [∀ n p, MeasurableSpace (Ω n p)] [∀ p, MeasurableSpace (Ω' p)]
    {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} {Q : (p : ι) → Measure (Ω' p)}
    {X : (n : ℕ) → (p : ι) → Ω n p → E} {Y : (p : ι) → Ω' p → E}
    (hX : ∀ n p, AEMeasurable (X n p) (P n p)) (hY : ∀ p, AEMeasurable (Y p) (Q p))
    (hXY : TendstoUniformlyInDistributionRV P Q X Y) {g : E → F} (hg : Continuous g) :
    TendstoUniformlyInDistributionRV P Q (fun n p ω ↦ g (X n p ω)) (fun p ω' ↦ g (Y p ω')) := by
  have h := TendstoUniformlyInDistribution.continuous_comp hXY hg
  have hmapX : ∀ n p, ((P n p).map (X n p)).map g = (P n p).map (fun ω ↦ g (X n p ω)) :=
    fun n p ↦ AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hX n p)
  have hmapY : ∀ p, ((Q p).map (Y p)).map g = (Q p).map (fun ω' ↦ g (Y p ω')) :=
    fun p ↦ AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hY p)
  simpa only [TendstoUniformlyInDistributionRV, hmapX, hmapY] using h

/-- Specialization of the uniform-over-dimension continuous mapping theorem to continuous
real-valued functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem TendstoUniformlyInDistributionRV.continuous_comp_euclidean {d : ℕ}
    {Ω : ℕ → ι → Type*} {Ω' : ι → Type*}
    [∀ n p, MeasurableSpace (Ω n p)] [∀ p, MeasurableSpace (Ω' p)]
    {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} {Q : (p : ι) → Measure (Ω' p)}
    {X : (n : ℕ) → (p : ι) → Ω n p → EuclideanSpace ℝ (Fin d)}
    {Y : (p : ι) → Ω' p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n p, AEMeasurable (X n p) (P n p)) (hY : ∀ p, AEMeasurable (Y p) (Q p))
    (hXY : TendstoUniformlyInDistributionRV P Q X Y)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    TendstoUniformlyInDistributionRV P Q (fun n p ω ↦ g (X n p ω)) (fun p ω' ↦ g (Y p ω')) :=
  hXY.continuous_comp hX hY hg

end ConvergenceInDistribution

/-! ### Uniform-over-dimension convergence in probability -/

section ConvergenceInProbability

/-- A family of random vectors `X n p` converges in probability to `Y n p` uniformly over `p : ι`
if for every `ε > 0`, `⨆ p, (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)}` tends to `0` as
`n → ∞`. -/
def TendstoUniformlyInProb {ι E : Type*} [PseudoMetricSpace E]
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    (P : (n : ℕ) → (p : ι) → Measure (Ω n p))
    (X Y : (n : ℕ) → (p : ι) → Ω n p → E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ ⨆ p : ι, (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)}) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoUniformlyInProb`. -/
theorem tendstoUniformlyInProb_def {ι E : Type*} [PseudoMetricSpace E]
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    (P : (n : ℕ) → (p : ι) → Measure (Ω n p))
    (X Y : (n : ℕ) → (p : ι) → Ω n p → E) :
    TendstoUniformlyInProb P X Y ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ ⨆ p : ι, (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)}) atTop (𝓝 0) :=
  Iff.rfl

/-- Norm-difference formulation of uniform-over-dimension convergence in probability in a
seminormed additive commutative group. -/
theorem tendstoUniformlyInProb_iff_norm_sub {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    (P : (n : ℕ) → (p : ι) → Measure (Ω n p))
    (X Y : (n : ℕ) → (p : ι) → Ω n p → E) :
    TendstoUniformlyInProb P X Y ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ ⨆ p : ι, (P n p).real {ω | ε < ‖X n p ω - Y n p ω‖}) atTop (𝓝 0) := by
  simp_rw [TendstoUniformlyInProb, dist_eq_norm]

/-- Uniform `ε`-`δ` characterization of uniform-over-dimension convergence in probability for
probability measures. -/
theorem tendstoUniformlyInProb_iff_forall_eps {ι E : Type*} [PseudoMetricSpace E]
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} [∀ n p, IsProbabilityMeasure (P n p)]
    {X Y : (n : ℕ) → (p : ι) → Ω n p → E} :
    TendstoUniformlyInProb P X Y ↔
      ∀ ε > 0, ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ p,
        (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)} < δ := by
  refine forall₂_congr fun ε _ ↦
    tendsto_iSup_zero_iff (fun _ _ ↦ measureReal_nonneg) fun n ↦ ?_
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact measureReal_le_one

/-- Uniform `L²` convergence implies uniform-over-dimension convergence in probability via Markov's
inequality (pointwise uniform form). -/
theorem tendstoUniformlyInProb_of_forall_integral_sq {ι E : Type*} [NormedAddCommGroup E]
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} [∀ n p, IsProbabilityMeasure (P n p)]
    {X Y : (n : ℕ) → (p : ι) → Ω n p → E}
    (hint : ∀ n p, Integrable (fun ω ↦ ‖X n p ω - Y n p ω‖ ^ 2) (P n p))
    (htend : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ p, ∫ ω, ‖X n p ω - Y n p ω‖ ^ 2 ∂(P n p) < δ) :
    TendstoUniformlyInProb P X Y := by
  rw [tendstoUniformlyInProb_iff_forall_eps]
  intro ε hε δ hδ
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨N, hN⟩ := htend (δ * ε ^ 2) (mul_pos hδ hε2)
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hsub : {ω | ε < dist (X n p ω) (Y n p ω)} ⊆
      {ω | ε ^ 2 ≤ ‖X n p ω - Y n p ω‖ ^ 2} := by
    intro ω hω
    simp only [mem_ofPred_eq, dist_eq_norm] at hω ⊢
    exact ((sq_lt_sq₀ hε.le (norm_nonneg _)).mpr hω).le
  have hmarkov : ε ^ 2 * (P n p).real {ω | ε ^ 2 ≤ ‖X n p ω - Y n p ω‖ ^ 2} ≤
      ∫ ω, ‖X n p ω - Y n p ω‖ ^ 2 ∂(P n p) :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) (hint n p) (ε ^ 2)
  have hmono : (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)} ≤
      (P n p).real {ω | ε ^ 2 ≤ ‖X n p ω - Y n p ω‖ ^ 2} :=
    measureReal_mono hsub
  have hmul : ε ^ 2 * (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)} < δ * ε ^ 2 :=
    (mul_le_mul_of_nonneg_left hmono hε2.le).trans_lt (hmarkov.trans_lt (hN n hn p))
  nlinarith

/-- Uniform `L²` convergence implies uniform-over-dimension convergence in probability via Markov's
inequality (supremum form, assuming eventual uniform `L²`-boundedness over `p` to guard Lean's
totalized `sSup` on `ℝ`). -/
theorem tendstoUniformlyInProb_of_tendsto_sup_integral_sq {ι E : Type*} [NormedAddCommGroup E]
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} [∀ n p, IsProbabilityMeasure (P n p)]
    {X Y : (n : ℕ) → (p : ι) → Ω n p → E}
    (hint : ∀ n p, Integrable (fun ω ↦ ‖X n p ω - Y n p ω‖ ^ 2) (P n p))
    (hbdd : ∀ᶠ n in atTop, BddAbove (range fun p : ι ↦ ∫ ω, ‖X n p ω - Y n p ω‖ ^ 2 ∂(P n p)))
    (htend : Tendsto (fun n ↦ ⨆ p : ι, ∫ ω, ‖X n p ω - Y n p ω‖ ^ 2 ∂(P n p)) atTop (𝓝 0)) :
    TendstoUniformlyInProb P X Y := by
  refine tendstoUniformlyInProb_of_forall_integral_sq hint fun δ hδ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbdd
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨max N₁ N₂, fun n hn p ↦ ?_⟩
  have h0 : 0 ≤ ⨆ q : ι, ∫ ω, ‖X n q ω - Y n q ω‖ ^ 2 ∂(P n q) :=
    iSup_nonneg_of_nonneg fun q ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hlt : (⨆ q : ι, ∫ ω, ‖X n q ω - Y n q ω‖ ^ 2 ∂(P n q)) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg h0] using hN₂ n (le_of_max_le_right hn)
  exact (le_ciSup (hN₁ n (le_of_max_le_left hn)) p).trans_lt hlt

/-- Uniform `L¹` convergence implies uniform-over-dimension convergence in probability via Markov's
inequality (pointwise uniform form). -/
theorem tendstoUniformlyInProb_of_forall_integral_norm {ι E : Type*} [NormedAddCommGroup E]
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} [∀ n p, IsProbabilityMeasure (P n p)]
    {X Y : (n : ℕ) → (p : ι) → Ω n p → E}
    (hint : ∀ n p, Integrable (fun ω ↦ ‖X n p ω - Y n p ω‖) (P n p))
    (htend : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ p, ∫ ω, ‖X n p ω - Y n p ω‖ ∂(P n p) < δ) :
    TendstoUniformlyInProb P X Y := by
  rw [tendstoUniformlyInProb_iff_forall_eps]
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := htend (δ * ε) (mul_pos hδ hε)
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hsub : {ω | ε < dist (X n p ω) (Y n p ω)} ⊆
      {ω | ε ≤ ‖X n p ω - Y n p ω‖} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, dist_eq_norm] at hω ⊢
    exact hω.le
  have hmarkov : ε * (P n p).real {ω | ε ≤ ‖X n p ω - Y n p ω‖} ≤
      ∫ ω, ‖X n p ω - Y n p ω‖ ∂(P n p) :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (hint n p) ε
  have hmono : (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)} ≤
      (P n p).real {ω | ε ≤ ‖X n p ω - Y n p ω‖} :=
    measureReal_mono hsub
  have hmul : ε * (P n p).real {ω | ε < dist (X n p ω) (Y n p ω)} < δ * ε :=
    (mul_le_mul_of_nonneg_left hmono hε.le).trans_lt (hmarkov.trans_lt (hN n hn p))
  nlinarith

end ConvergenceInProbability

/-! ### Completed-square Gaussian integral identity -/

section GaussianIntegral

/-- Completed-square real Gaussian integral: for `a > 0` and `b : ℝ`,
`∫ x : ℝ, Real.exp (-a * x ^ 2 + b * x) = √(Real.pi / a) * Real.exp (b ^ 2 / (4 * a))`. -/
theorem integral_exp_neg_mul_sq_add_mul {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2 + b * x) =
      √(Real.pi / a) * Real.exp (b ^ 2 / (4 * a)) := by
  have hcomplete : ∀ x : ℝ,
      Real.exp (-a * x ^ 2 + b * x) =
        Real.exp (b ^ 2 / (4 * a)) * Real.exp (-a * (x - b / (2 * a)) ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp [ha.ne']
    ring
  simp_rw [hcomplete]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) (b / (2 * a)),
    integral_gaussian, mul_comm]

end GaussianIntegral

/-! ### Non-vacuity witnesses -/

section NonVacuity

private example (d : ℕ) :
    ∃ (P : ℕ → ℕ → Measure (EuclideanSpace ℝ (Fin d)))
      (X Y : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ n p, IsProbabilityMeasure (P n p)) ∧
      TendstoUniformlyInProb P X Y := by
  refine ⟨fun _ _ ↦ Measure.dirac 0, fun _ _ x ↦ x, fun _ _ x ↦ x,
    fun _ _ ↦ inferInstance, fun ε hε ↦ ?_⟩
  simp [not_lt.mpr hε.le]

private example :
    ∃ (P : ℕ → ℕ → Measure ℝ) (X Y : ℕ → ℕ → ℝ → ℝ),
      (∀ n p, IsProbabilityMeasure (P n p)) ∧
      TendstoUniformlyInProb P X Y := by
  refine ⟨fun _ _ ↦ Measure.dirac 0, fun n _ _ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ), fun _ _ _ ↦ 0,
    fun _ _ ↦ inferInstance, ?_⟩
  refine tendstoUniformlyInProb_of_forall_integral_sq (fun _ _ ↦ integrable_const _) fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hδ)
  refine ⟨N, fun n hn _ ↦ ?_⟩
  have hnonneg : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [sub_zero, integral_const, probReal_univ, one_smul, Real.norm_eq_abs,
    abs_of_nonneg hnonneg]
  have hle : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hN' : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < Real.sqrt δ := by
    simpa [Nat.cast_add, Nat.cast_one] using hN
  have hlt : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < Real.sqrt δ := hle.trans_lt hN'
  calc ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2
    _ < (Real.sqrt δ) ^ 2 := sq_lt_sq' (by linarith) hlt
    _ = δ := Real.sq_sqrt hδ.le

end NonVacuity

end Papers.arxiv_2403_16328
