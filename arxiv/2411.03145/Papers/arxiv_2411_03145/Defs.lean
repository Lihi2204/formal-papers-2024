module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Dirac-Approximating Families, Truncated Moment Cones, and Moment Sequence Derivatives

This module establishes the foundational Section 2–4 definitions and algebraic/measure-theoretic
APIs for Philipp J. di Dio, *"Absolutely Continuous Representing Measures of Moment Sequences with
an Emphasis on the Regularity of the Densities"* (`arXiv:2411.03145v1`), proved under standard Lean
axioms:

1. **Dirac-approximating families, density regularity, and truncated moment cones**:
   `Papers.arxiv_2411_03145.IsDiracApproxFamily`,
   `Papers.arxiv_2411_03145.HasL1DensityFamily`,
   `Papers.arxiv_2411_03145.HasSmoothDensityFamily`,
   `Papers.arxiv_2411_03145.HasCompactSmoothDensityFamily`, finite nonnegative conic combinations
   of `withDensity` measures and Bochner integral linearity, point-evaluation functionals
   `Papers.arxiv_2411_03145.truncatedEvalDual`, and
   `Papers.arxiv_2411_03145.truncatedMomentCone`.
2. **Distributional derivatives of moment sequences**: univariate
   `Papers.arxiv_2411_03145.momentDeriv`, multivariate real
   `Papers.arxiv_2411_03145.mvMomentDeriv`, real-to-complex sequence embedding
   `Papers.arxiv_2411_03145.ofRealSeq`, and multivariate complex
   `Papers.arxiv_2411_03145.mvComplexMomentDeriv`, together with linearity in the moment sequence,
   semigroup composition laws, and `Fin 1` univariate/multivariate compatibility.

## Main declarations

* `Papers.arxiv_2411_03145.IsDiracApproxFamily`,
  `Papers.arxiv_2411_03145.HasL1DensityFamily`,
  `Papers.arxiv_2411_03145.HasSmoothDensityFamily`,
  `Papers.arxiv_2411_03145.HasCompactSmoothDensityFamily`.
* `Papers.arxiv_2411_03145.finsetSum_smul_withDensity_ofReal`,
  `Papers.arxiv_2411_03145.sum_smul_withDensity_ofReal`,
  `Papers.arxiv_2411_03145.exists_l1Density_sum_smul`,
  `Papers.arxiv_2411_03145.exists_smoothDensity_sum_smul`,
  `Papers.arxiv_2411_03145.exists_compactSmoothDensity_sum_smul`,
  `Papers.arxiv_2411_03145.integrable_finsetSum_ofReal_smul_measure`,
  `Papers.arxiv_2411_03145.integrable_sum_ofReal_smul_measure`,
  `Papers.arxiv_2411_03145.integral_finsetSum_ofReal_smul_measure`,
  `Papers.arxiv_2411_03145.integral_sum_ofReal_smul_measure`.
* `Papers.arxiv_2411_03145.truncatedEvalDual`,
  `Papers.arxiv_2411_03145.truncatedMomentCone`,
  `Papers.arxiv_2411_03145.convex_truncatedMomentCone`,
  `Papers.arxiv_2411_03145.truncatedEvalDual_mem_truncatedMomentCone`.
* `Papers.arxiv_2411_03145.momentDeriv`,
  `Papers.arxiv_2411_03145.mvMomentDeriv`,
  `Papers.arxiv_2411_03145.ofRealSeq`,
  `Papers.arxiv_2411_03145.mvComplexMomentDeriv`,
  `Papers.arxiv_2411_03145.momentDeriv_momentDeriv`,
  `Papers.arxiv_2411_03145.mvMomentDeriv_mvMomentDeriv`,
  `Papers.arxiv_2411_03145.mvComplexMomentDeriv_mvComplexMomentDeriv`.

## Source correspondence

In `main.tex`:

* Section 2:
  `Papers.arxiv_2411_03145.IsDiracApproxFamily`,
  `Papers.arxiv_2411_03145.HasL1DensityFamily`,
  `Papers.arxiv_2411_03145.HasSmoothDensityFamily`,
  `Papers.arxiv_2411_03145.HasCompactSmoothDensityFamily`,
  `Papers.arxiv_2411_03145.truncatedEvalDual`,
  `Papers.arxiv_2411_03145.truncatedMomentCone`.
* Sections 3–4 (`\label{sec:full01}`, lines 478–487):
  `Papers.arxiv_2411_03145.momentDeriv`,
  `Papers.arxiv_2411_03145.mvMomentDeriv`,
  `Papers.arxiv_2411_03145.ofRealSeq`,
  `Papers.arxiv_2411_03145.mvComplexMomentDeriv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff

/-! ### Dirac-Approximating Families, Density Regularity, and Truncated Moment Cones -/

section DiracApprox

variable {X Λ : Type*} [MeasurableSpace X]

/-- A family `δ : Λ → X → Measure X` is a *Dirac-approximating family* for `V : Set (X → ℝ)` if for
every `x : X` there exists `σSeq : ℕ → Λ` along which every `f ∈ V` is Bochner integrable against
`δ (σSeq i) x` for all `i : ℕ` and satisfies `lim_{i → ∞} ∫ y, f y ∂δ (σSeq i) x = f x`. -/
def IsDiracApproxFamily (V : Set (X → ℝ)) (δ : Λ → X → Measure X) : Prop :=
  ∀ x : X, ∃ σSeq : ℕ → Λ, ∀ f ∈ V,
    (∀ i : ℕ, Integrable f (δ (σSeq i) x)) ∧
      Tendsto (fun i : ℕ ↦ ∫ y, f y ∂δ (σSeq i) x) atTop (𝓝 (f x))

/-- Definitional unfolding of `Papers.arxiv_2411_03145.IsDiracApproxFamily`. -/
theorem isDiracApproxFamily_def (V : Set (X → ℝ)) (δ : Λ → X → Measure X) :
    IsDiracApproxFamily V δ = ∀ x : X, ∃ σSeq : ℕ → Λ, ∀ f ∈ V,
      (∀ i : ℕ, Integrable f (δ (σSeq i) x)) ∧
        Tendsto (fun i : ℕ ↦ ∫ y, f y ∂δ (σSeq i) x) atTop (𝓝 (f x)) := by rfl

@[simp, grind =]
theorem isDiracApproxFamily_iff {V : Set (X → ℝ)} {δ : Λ → X → Measure X} :
    IsDiracApproxFamily V δ ↔ ∀ x : X, ∃ σSeq : ℕ → Λ, ∀ f ∈ V,
      (∀ i : ℕ, Integrable f (δ (σSeq i) x)) ∧
        Tendsto (fun i : ℕ ↦ ∫ y, f y ∂δ (σSeq i) x) atTop (𝓝 (f x)) := Iff.rfl

/-- Every nonempty family is vacuously Dirac-approximating for the empty function set. -/
theorem isDiracApproxFamily_empty [Nonempty Λ] (δ : Λ → X → Measure X) :
    IsDiracApproxFamily (∅ : Set (X → ℝ)) δ :=
  let ⟨σ₀⟩ := ‹Nonempty Λ›; fun _ ↦ ⟨fun _ ↦ σ₀, fun _ hf ↦ False.elim hf⟩

/-- Antimonotonicity of `IsDiracApproxFamily` in the test-function set `V`. -/
theorem IsDiracApproxFamily.mono {V₁ V₂ : Set (X → ℝ)} {δ : Λ → X → Measure X}
    (hV : V₁ ⊆ V₂) (hδ : IsDiracApproxFamily V₂ δ) : IsDiracApproxFamily V₁ δ :=
  fun x ↦ let ⟨σSeq, hσ⟩ := hδ x; ⟨σSeq, fun f hf ↦ hσ f (hV hf)⟩

/-- Reindexing the parameter space along `g : Λ' → Λ` transfers `IsDiracApproxFamily`. -/
theorem IsDiracApproxFamily.of_comp {Λ' : Type*} {V : Set (X → ℝ)} {δ : Λ → X → Measure X}
    (g : Λ' → Λ) (hδ : IsDiracApproxFamily V (fun τ x ↦ δ (g τ) x)) :
    IsDiracApproxFamily V δ :=
  fun x ↦ let ⟨τSeq, hτ⟩ := hδ x; ⟨fun i ↦ g (τSeq i), hτ⟩

/-- The exact point-mass family `fun _ x ↦ Measure.dirac x` is a Dirac-approximating family for any
set `V` of measurable functions `X → ℝ`. -/
theorem isDiracApproxFamily_dirac {V : Set (X → ℝ)} (hV : ∀ f ∈ V, Measurable f) :
    IsDiracApproxFamily V (fun (_ : Unit) (x : X) ↦ Measure.dirac x) := fun x ↦
  ⟨fun _ ↦ (), fun f hf ↦ ⟨fun _ ↦ integrable_dirac' (hV f hf).stronglyMeasurable eNorm_lt_top,
    by simp only [integral_dirac' f x (hV f hf).stronglyMeasurable, tendsto_const_nhds]⟩⟩

/-- When singletons in `X` are measurable, `fun _ x ↦ Measure.dirac x` is a Dirac-approximating
family for every `V : Set (X → ℝ)`. -/
theorem isDiracApproxFamily_dirac_of_measurableSingleton [MeasurableSingletonClass X]
    (V : Set (X → ℝ)) : IsDiracApproxFamily V (fun (_ : Unit) (x : X) ↦ Measure.dirac x) :=
  fun _ ↦ ⟨fun _ ↦ (), fun _ _ ↦ ⟨fun _ ↦ integrable_dirac eNorm_lt_top,
    by simp only [integral_dirac, tendsto_const_nhds]⟩⟩

/-- `δ : Λ → X → Measure X` has *nonnegative `L¹` densities* with respect to `μ` if every `δ σ x`
equals `μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))` for some `0 ≤ ρ ∈ L¹(μ)`. -/
def HasL1DensityFamily (μ : Measure X) (δ : Λ → X → Measure X) : Prop :=
  ∀ (σ : Λ) (x : X), ∃ ρ : X → ℝ,
    (∀ y : X, 0 ≤ ρ y) ∧ Integrable ρ μ ∧ δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))

/-- Definitional unfolding of `Papers.arxiv_2411_03145.HasL1DensityFamily`. -/
theorem hasL1DensityFamily_def (μ : Measure X) (δ : Λ → X → Measure X) :
    HasL1DensityFamily μ δ = ∀ (σ : Λ) (x : X), ∃ ρ : X → ℝ,
      (∀ y : X, 0 ≤ ρ y) ∧ Integrable ρ μ ∧
        δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by rfl

@[simp, grind =]
theorem hasL1DensityFamily_iff {μ : Measure X} {δ : Λ → X → Measure X} :
    HasL1DensityFamily μ δ ↔ ∀ (σ : Λ) (x : X), ∃ ρ : X → ℝ,
      (∀ y : X, 0 ≤ ρ y) ∧ Integrable ρ μ ∧
        δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := Iff.rfl

end DiracApprox

section SmoothDensity

variable {E Λ : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `δ : Λ → E → Measure E` has *nonnegative smooth (`C^∞`) `L¹` densities* with respect to `μ`. -/
def HasSmoothDensityFamily (μ : Measure E) (δ : Λ → E → Measure E) : Prop :=
  ∀ (σ : Λ) (x : E), ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ Integrable ρ μ ∧
    δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))

/-- Definitional unfolding of `Papers.arxiv_2411_03145.HasSmoothDensityFamily`. -/
theorem hasSmoothDensityFamily_def (μ : Measure E) (δ : Λ → E → Measure E) :
    HasSmoothDensityFamily μ δ = ∀ (σ : Λ) (x : E), ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧
      ContDiff ℝ ∞ ρ ∧ Integrable ρ μ ∧
        δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by rfl

@[simp, grind =]
theorem hasSmoothDensityFamily_iff {μ : Measure E} {δ : Λ → E → Measure E} :
    HasSmoothDensityFamily μ δ ↔ ∀ (σ : Λ) (x : E), ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧
      ContDiff ℝ ∞ ρ ∧ Integrable ρ μ ∧
        δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := Iff.rfl

/-- `δ : Λ → E → Measure E` has *nonnegative compactly supported smooth (`C_c^∞`) `L¹` densities*
with respect to `μ`. -/
def HasCompactSmoothDensityFamily (μ : Measure E) (δ : Λ → E → Measure E) : Prop :=
  ∀ (σ : Λ) (x : E), ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    Integrable ρ μ ∧ δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))

/-- Definitional unfolding of `Papers.arxiv_2411_03145.HasCompactSmoothDensityFamily`. -/
theorem hasCompactSmoothDensityFamily_def (μ : Measure E) (δ : Λ → E → Measure E) :
    HasCompactSmoothDensityFamily μ δ = ∀ (σ : Λ) (x : E), ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ Integrable ρ μ ∧
        δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by rfl

@[simp, grind =]
theorem hasCompactSmoothDensityFamily_iff {μ : Measure E} {δ : Λ → E → Measure E} :
    HasCompactSmoothDensityFamily μ δ ↔ ∀ (σ : Λ) (x : E), ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ Integrable ρ μ ∧
        δ σ x = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := Iff.rfl

/-- Every smooth `L¹` density family is an `L¹` density family. -/
theorem HasSmoothDensityFamily.hasL1DensityFamily {μ : Measure E} {δ : Λ → E → Measure E}
    (h : HasSmoothDensityFamily μ δ) : HasL1DensityFamily μ δ :=
  fun σ x ↦ let ⟨ρ, hρ₀, _, hρ_int, hδ⟩ := h σ x; ⟨ρ, hρ₀, hρ_int, hδ⟩

/-- Every compactly supported smooth `L¹` density family is a smooth `L¹` density family. -/
theorem HasCompactSmoothDensityFamily.hasSmoothDensityFamily {μ : Measure E}
    {δ : Λ → E → Measure E} (h : HasCompactSmoothDensityFamily μ δ) :
    HasSmoothDensityFamily μ δ :=
  fun σ x ↦ let ⟨ρ, hρ₀, hρ_s, _, hρ_int, hδ⟩ := h σ x; ⟨ρ, hρ₀, hρ_s, hρ_int, hδ⟩

/-- Every compactly supported smooth `L¹` density family is an `L¹` density family. -/
theorem HasCompactSmoothDensityFamily.hasL1DensityFamily {μ : Measure E}
    {δ : Λ → E → Measure E} (h : HasCompactSmoothDensityFamily μ δ) : HasL1DensityFamily μ δ :=
  h.hasSmoothDensityFamily.hasL1DensityFamily

end SmoothDensity

section ConicCombinations

variable {X ι : Type*} [MeasurableSpace X]

private lemma withDensity_add_aemeasurable {μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) : μ.withDensity (f + g) = μ.withDensity f + μ.withDensity g := by
  ext s hs
  rw [withDensity_apply _ hs, add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_add_left' hf.restrict]
  rfl

/-- Finite nonnegative conic combinations of `μ.withDensity (ENNReal.ofReal ∘ ρ i)` collapse into
a single `μ.withDensity` measure with density `∑ i ∈ s, c i * ρ i y` (including `s = ∅`). -/
theorem finsetSum_smul_withDensity_ofReal {μ : Measure X} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {ρ : ι → X → ℝ} (hρ_pos : ∀ i ∈ s, ∀ y : X, 0 ≤ ρ i y)
    (hρ_meas : ∀ i ∈ s, AEMeasurable (ρ i) μ) :
    ∑ i ∈ s, ENNReal.ofReal (c i) • μ.withDensity (fun y ↦ ENNReal.ofReal (ρ i y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (∑ i ∈ s, c i * ρ i y)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hca : 0 ≤ c a := hc a (Finset.mem_insert_self a t)
    have hct : ∀ i ∈ t, 0 ≤ c i := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have hρt_pos : ∀ i ∈ t, ∀ y : X, 0 ≤ ρ i y :=
      fun i hi ↦ hρ_pos i (Finset.mem_insert_of_mem hi)
    have hρt_meas : ∀ i ∈ t, AEMeasurable (ρ i) μ :=
      fun i hi ↦ hρ_meas i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, ih hct hρt_pos hρt_meas,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    have h_aem : AEMeasurable (fun y ↦ ENNReal.ofReal (c a) * ENNReal.ofReal (ρ a y)) μ :=
      (hρ_meas a (Finset.mem_insert_self a t)).ennreal_ofReal.const_mul _
    change (μ.withDensity fun y ↦ ENNReal.ofReal (c a) * ENNReal.ofReal (ρ a y)) +
        (μ.withDensity fun y ↦ ENNReal.ofReal (∑ i ∈ t, c i * ρ i y)) = _
    rw [← withDensity_add_aemeasurable h_aem]
    congr 1; ext y
    rw [Pi.add_apply, ← ENNReal.ofReal_mul hca, Finset.sum_insert hat,
      ENNReal.ofReal_add (mul_nonneg hca (hρ_pos a (Finset.mem_insert_self a t) y))
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hct i hi) (hρt_pos i hi y))]

/-- Finite `Fin k`-indexed nonnegative conic combinations of `μ.withDensity` measures collapse into
a single `μ.withDensity` measure with density `∑ i : Fin k, c i * ρ i y` (including `k = 0`). -/
theorem sum_smul_withDensity_ofReal {μ : Measure X} {k : ℕ} {c : Fin k → ℝ}
    (hc : ∀ i : Fin k, 0 ≤ c i) {ρ : Fin k → X → ℝ} (hρ_pos : ∀ (i : Fin k) (y : X), 0 ≤ ρ i y)
    (hρ_meas : ∀ i : Fin k, AEMeasurable (ρ i) μ) :
    ∑ i : Fin k, ENNReal.ofReal (c i) • μ.withDensity (fun y ↦ ENNReal.ofReal (ρ i y)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (∑ i : Fin k, c i * ρ i y)) :=
  finsetSum_smul_withDensity_ofReal Finset.univ (fun i _ ↦ hc i) (fun i _ ↦ hρ_pos i)
    (fun i _ ↦ hρ_meas i)

/-- Nonnegativity, `L¹(μ)` integrability, and `withDensity` identity for a finite nonnegative conic
combination of `L¹(μ)` densities (including `k = 0`). -/
theorem exists_l1Density_sum_smul {μ : Measure X} {k : ℕ} {c : Fin k → ℝ}
    (hc : ∀ i : Fin k, 0 ≤ c i) {ν : Fin k → Measure X}
    (hν : ∀ i : Fin k, ∃ ρ : X → ℝ, (∀ y : X, 0 ≤ ρ y) ∧ Integrable ρ μ ∧
      ν i = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) :
    ∃ ρ : X → ℝ, (∀ y : X, 0 ≤ ρ y) ∧ Integrable ρ μ ∧
      (∑ i : Fin k, ENNReal.ofReal (c i) • ν i) = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  choose ρ hρ_pos hρ_int hν_eq using hν
  refine ⟨fun y ↦ ∑ i : Fin k, c i * ρ i y,
    fun y ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hρ_pos i y),
    integrable_finsetSum _ fun i _ ↦ (hρ_int i).const_mul (c i), ?_⟩
  simp_rw [hν_eq]
  exact sum_smul_withDensity_ofReal hc hρ_pos fun i ↦ (hρ_int i).1.aemeasurable

/-- Nonnegativity, `C^∞` smoothness, `L¹(μ)` integrability, and `withDensity` identity for a finite
nonnegative conic combination of smooth densities (including `k = 0`). -/
theorem exists_smoothDensity_sum_smul {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure E} {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i : Fin k, 0 ≤ c i)
    {ν : Fin k → Measure E}
    (hν : ∀ i : Fin k, ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ Integrable ρ μ ∧
      ν i = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) :
    ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ Integrable ρ μ ∧
      (∑ i : Fin k, ENNReal.ofReal (c i) • ν i) = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  choose ρ hρ_pos hρ_smooth hρ_int hν_eq using hν
  refine ⟨fun y ↦ ∑ i : Fin k, c i * ρ i y,
    fun y ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hρ_pos i y),
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hρ_smooth i),
    integrable_finsetSum _ fun i _ ↦ (hρ_int i).const_mul (c i), ?_⟩
  simp_rw [hν_eq]
  exact sum_smul_withDensity_ofReal hc hρ_pos fun i ↦ (hρ_int i).1.aemeasurable

/-- Nonnegativity, `C_c^∞` compactly supported smoothness, `L¹(μ)` integrability, and `withDensity`
identity for a finite nonnegative conic combination of compactly supported smooth densities
(including `k = 0`). -/
theorem exists_compactSmoothDensity_sum_smul {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure E} {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i : Fin k, 0 ≤ c i)
    {ν : Fin k → Measure E}
    (hν : ∀ i : Fin k, ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      Integrable ρ μ ∧ ν i = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) :
    ∃ ρ : E → ℝ, (∀ y : E, 0 ≤ ρ y) ∧ ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ Integrable ρ μ ∧
      (∑ i : Fin k, ENNReal.ofReal (c i) • ν i) = μ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  choose ρ hρ_pos hρ_smooth hρ_comp hρ_int hν_eq using hν
  have hcomp_sum : HasCompactSupport (fun y : E ↦ ∑ i : Fin k, c i * ρ i y) := by
    have h := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun i : Fin k ↦ c i • ρ i) fun i _ ↦ (hρ_comp i).smul_left
    have hfun : (∑ i : Fin k, c i • ρ i) = fun y : E ↦ ∑ i : Fin k, c i * ρ i y := by
      ext y; simp [Finset.sum_apply, smul_eq_mul]
    rwa [hfun] at h
  refine ⟨fun y ↦ ∑ i : Fin k, c i * ρ i y,
    fun y ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hρ_pos i y),
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hρ_smooth i), hcomp_sum,
    integrable_finsetSum _ fun i _ ↦ (hρ_int i).const_mul (c i), ?_⟩
  simp_rw [hν_eq]
  exact sum_smul_withDensity_ofReal hc hρ_pos fun i ↦ (hρ_int i).1.aemeasurable

/-- Bochner integrability against a `Finset`-indexed conic combination of measures. -/
theorem integrable_finsetSum_ofReal_smul_measure {F : Type*} [SeminormedAddCommGroup F]
    (s : Finset ι) (c : ι → ℝ) {ν : ι → Measure X} {f : X → F}
    (hf : ∀ i ∈ s, Integrable f (ν i)) : Integrable f (∑ i ∈ s, ENNReal.ofReal (c i) • ν i) :=
  integrable_finsetSum_measure.mpr fun i hi ↦ (hf i hi).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integrability against a `[Fintype ι]`-indexed conic combination of measures. -/
theorem integrable_sum_ofReal_smul_measure [Fintype ι] {F : Type*} [SeminormedAddCommGroup F]
    (c : ι → ℝ) {ν : ι → Measure X} {f : X → F} (hf : ∀ i : ι, Integrable f (ν i)) :
    Integrable f (∑ i : ι, ENNReal.ofReal (c i) • ν i) :=
  integrable_finsetSum_ofReal_smul_measure Finset.univ c fun i _ ↦ hf i

/-- Bochner integral linearity across a `Finset`-indexed nonnegative conic combination of measures
when `0 ≤ c i` and `Integrable f (ν i)` for all `i ∈ s`. -/
theorem integral_finsetSum_ofReal_smul_measure (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {ν : ι → Measure X} {f : X → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    (∫ y, f y ∂∑ i ∈ s, ENNReal.ofReal (c i) • ν i) = ∑ i ∈ s, c i * ∫ y, f y ∂ν i := by
  rw [integral_finsetSum_measure fun i hi ↦ (hf i hi).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hc i hi), smul_eq_mul]

/-- Bochner integral linearity across a `[Fintype ι]`-indexed nonnegative conic combination of
measures when `0 ≤ c i` and `Integrable f (ν i)` for all `i : ι`. -/
theorem integral_sum_ofReal_smul_measure [Fintype ι] {c : ι → ℝ} (hc : ∀ i : ι, 0 ≤ c i)
    {ν : ι → Measure X} {f : X → ℝ} (hf : ∀ i : ι, Integrable f (ν i)) :
    (∫ y, f y ∂∑ i : ι, ENNReal.ofReal (c i) • ν i) = ∑ i : ι, c i * ∫ y, f y ∂ν i :=
  integral_finsetSum_ofReal_smul_measure Finset.univ (fun i _ ↦ hc i) (fun i _ ↦ hf i)

end ConicCombinations

section TruncatedMomentCone

/-- The point-evaluation linear functional `f ↦ (f : X → ℝ) x` on a submodule `V` of `X → ℝ`. -/
def truncatedEvalDual {X : Type*} (V : Submodule ℝ (X → ℝ)) (x : X) : Module.Dual ℝ V :=
  (LinearMap.proj x).comp V.subtype

/-- Definitional unfolding of `Papers.arxiv_2411_03145.truncatedEvalDual`. -/
theorem truncatedEvalDual_def {X : Type*} (V : Submodule ℝ (X → ℝ)) (x : X) :
    truncatedEvalDual V x = (LinearMap.proj x).comp V.subtype := by rfl

@[simp, grind =]
theorem truncatedEvalDual_apply {X : Type*} (V : Submodule ℝ (X → ℝ)) (x : X) (f : V) :
    truncatedEvalDual V x f = (f : X → ℝ) x := by rfl

variable {X : Type*} [MeasurableSpace X]

/-- The *truncated moment cone* of `V : Submodule ℝ (X → ℝ)` on `X`: linear functionals
`L : Module.Dual ℝ V` representable by a positive measure `μ` against which every `f : V` is
Bochner integrable. -/
def truncatedMomentCone (V : Submodule ℝ (X → ℝ)) : Set (Module.Dual ℝ V) :=
  {L | ∃ μ : Measure X, (∀ f : V, Integrable (f : X → ℝ) μ) ∧
    ∀ f : V, L f = ∫ x, (f : X → ℝ) x ∂μ}

/-- Definitional unfolding of `Papers.arxiv_2411_03145.truncatedMomentCone`. -/
theorem truncatedMomentCone_def (V : Submodule ℝ (X → ℝ)) :
    truncatedMomentCone V = {L | ∃ μ : Measure X, (∀ f : V, Integrable (f : X → ℝ) μ) ∧
      ∀ f : V, L f = ∫ x, (f : X → ℝ) x ∂μ} := by rfl

@[simp, grind =]
theorem mem_truncatedMomentCone_iff {V : Submodule ℝ (X → ℝ)} {L : Module.Dual ℝ V} :
    L ∈ truncatedMomentCone V ↔ ∃ μ : Measure X, (∀ f : V, Integrable (f : X → ℝ) μ) ∧
      ∀ f : V, L f = ∫ x, (f : X → ℝ) x ∂μ := Iff.rfl

/-- The zero functional belongs to `truncatedMomentCone V` (represented by `(0 : Measure X)`). -/
theorem zero_mem_truncatedMomentCone (V : Submodule ℝ (X → ℝ)) :
    (0 : Module.Dual ℝ V) ∈ truncatedMomentCone V :=
  ⟨0, fun _ ↦ integrable_zero_measure, fun _ ↦ by simp⟩

/-- `truncatedMomentCone V` is closed under addition. -/
theorem add_mem_truncatedMomentCone {V : Submodule ℝ (X → ℝ)} {L₁ L₂ : Module.Dual ℝ V}
    (h₁ : L₁ ∈ truncatedMomentCone V) (h₂ : L₂ ∈ truncatedMomentCone V) :
    L₁ + L₂ ∈ truncatedMomentCone V := by
  obtain ⟨μ₁, hμ₁_int, hμ₁_eq⟩ := h₁; obtain ⟨μ₂, hμ₂_int, hμ₂_eq⟩ := h₂
  refine ⟨μ₁ + μ₂, fun f ↦ (hμ₁_int f).add_measure (hμ₂_int f), fun f ↦ ?_⟩
  rw [LinearMap.add_apply, hμ₁_eq f, hμ₂_eq f, integral_add_measure (hμ₁_int f) (hμ₂_int f)]

/-- `truncatedMomentCone V` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_truncatedMomentCone {V : Submodule ℝ (X → ℝ)} {c : ℝ} (hc : 0 ≤ c)
    {L : Module.Dual ℝ V} (hL : L ∈ truncatedMomentCone V) : c • L ∈ truncatedMomentCone V := by
  obtain ⟨μ, hμ_int, hμ_eq⟩ := hL
  refine ⟨ENNReal.ofReal c • μ, fun f ↦ (hμ_int f).smul_measure ENNReal.ofReal_ne_top, fun f ↦ ?_⟩
  rw [LinearMap.smul_apply, hμ_eq f, integral_smul_measure, ENNReal.toReal_ofReal hc]

/-- `truncatedMomentCone V` is closed under finite nonnegative linear combinations. -/
theorem sum_smul_mem_truncatedMomentCone {ι : Type*} (s : Finset ι) {V : Submodule ℝ (X → ℝ)}
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) {L : ι → Module.Dual ℝ V}
    (hL : ∀ i ∈ s, L i ∈ truncatedMomentCone V) : (∑ i ∈ s, c i • L i) ∈ truncatedMomentCone V := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero_mem_truncatedMomentCone V
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact add_mem_truncatedMomentCone
      (smul_mem_truncatedMomentCone (hc a (Finset.mem_insert_self a t))
        (hL a (Finset.mem_insert_self a t)))
      (ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)))

/-- `truncatedMomentCone V` is a convex set in `Module.Dual ℝ V`. -/
theorem convex_truncatedMomentCone (V : Submodule ℝ (X → ℝ)) : Convex ℝ (truncatedMomentCone V) :=
  fun _ hL₁ _ hL₂ _ _ ha hb _ ↦ add_mem_truncatedMomentCone (smul_mem_truncatedMomentCone ha hL₁)
    (smul_mem_truncatedMomentCone hb hL₂)

/-- Every `truncatedEvalDual V x` belongs to `truncatedMomentCone V` when all `f : V` are
measurable (represented by `Measure.dirac x`). -/
theorem truncatedEvalDual_mem_truncatedMomentCone {V : Submodule ℝ (X → ℝ)}
    (hV : ∀ f : V, Measurable (f : X → ℝ)) (x : X) :
    truncatedEvalDual V x ∈ truncatedMomentCone V :=
  ⟨Measure.dirac x, fun f ↦ integrable_dirac' (hV f).stronglyMeasurable eNorm_lt_top,
    fun f ↦ by rw [truncatedEvalDual_apply, integral_dirac' _ x (hV f).stronglyMeasurable]⟩

/-- When singletons in `X` are measurable, `truncatedEvalDual V x ∈ truncatedMomentCone V`. -/
theorem truncatedEvalDual_mem_truncatedMomentCone_of_measurableSingleton
    [MeasurableSingletonClass X] (V : Submodule ℝ (X → ℝ)) (x : X) :
    truncatedEvalDual V x ∈ truncatedMomentCone V :=
  ⟨Measure.dirac x, fun _ ↦ integrable_dirac eNorm_lt_top, fun _ ↦ by simp⟩

end TruncatedMomentCone

/-! ### Distributional Derivatives of Moment Sequences -/

section MomentDerivatives

/-- Distributional `r`-th derivative `∂^r s` of a univariate moment sequence `s : ℕ → ℝ`:
`(∂^r s)_k = (-1)^r · r! · k.choose r · s_{k - r}` for `r ≤ k`, and `0` for `k < r`. -/
def momentDeriv (r : ℕ) (s : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ if r ≤ k then (-1 : ℝ) ^ r * (r.factorial * k.choose r : ℝ) * s (k - r) else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.momentDeriv`. -/
theorem momentDeriv_def (r : ℕ) (s : ℕ → ℝ) : momentDeriv r s =
    fun k ↦ if r ≤ k then (-1 : ℝ) ^ r * (r.factorial * k.choose r : ℝ) * s (k - r) else 0 := by
  rfl

theorem momentDeriv_apply (r : ℕ) (s : ℕ → ℝ) (k : ℕ) : momentDeriv r s k =
    if r ≤ k then (-1 : ℝ) ^ r * (r.factorial * k.choose r : ℝ) * s (k - r) else 0 := by rfl

theorem momentDeriv_of_le {r k : ℕ} (h : r ≤ k) (s : ℕ → ℝ) :
    momentDeriv r s k = (-1 : ℝ) ^ r * (r.factorial * k.choose r : ℝ) * s (k - r) := by
  simp [momentDeriv, h]

@[simp, grind =]
theorem momentDeriv_of_lt {r k : ℕ} (h : k < r) (s : ℕ → ℝ) : momentDeriv r s k = 0 := by
  simp [momentDeriv, not_le_of_gt h]

@[simp, grind =]
theorem momentDeriv_zero (s : ℕ → ℝ) : momentDeriv 0 s = s := by ext k; simp [momentDeriv]

@[simp, grind =]
theorem momentDeriv_zero_seq (r : ℕ) : momentDeriv r (0 : ℕ → ℝ) = 0 := by ext k; simp [momentDeriv]

/-- Linearity of `momentDeriv r` with respect to addition of moment sequences. -/
@[simp, grind =]
theorem momentDeriv_add (r : ℕ) (s₁ s₂ : ℕ → ℝ) :
    momentDeriv r (s₁ + s₂) = momentDeriv r s₁ + momentDeriv r s₂ := by
  ext k
  by_cases h : r ≤ k
  · simp [momentDeriv_of_le h, mul_add]
  · simp [momentDeriv_of_lt (lt_of_not_ge h)]

/-- Linearity of `momentDeriv r` with respect to negation of moment sequences. -/
@[simp, grind =]
theorem momentDeriv_neg (r : ℕ) (s : ℕ → ℝ) : momentDeriv r (-s) = -momentDeriv r s := by
  ext k
  by_cases h : r ≤ k
  · simp [momentDeriv_of_le h]
  · simp [momentDeriv_of_lt (lt_of_not_ge h)]

/-- Linearity of `momentDeriv r` with respect to subtraction of moment sequences. -/
@[simp, grind =]
theorem momentDeriv_sub (r : ℕ) (s₁ s₂ : ℕ → ℝ) :
    momentDeriv r (s₁ - s₂) = momentDeriv r s₁ - momentDeriv r s₂ := by
  rw [sub_eq_add_neg, momentDeriv_add, momentDeriv_neg, ← sub_eq_add_neg]

/-- Linearity of `momentDeriv r` with respect to scalar multiplication. -/
@[simp, grind =]
theorem momentDeriv_smul (r : ℕ) (c : ℝ) (s : ℕ → ℝ) :
    momentDeriv r (c • s) = c • momentDeriv r s := by
  ext k
  by_cases h : r ≤ k
  · simp only [Pi.smul_apply, smul_eq_mul, momentDeriv_of_le h]; ring
  · simp [momentDeriv_of_lt (lt_of_not_ge h)]

/-- Linearity of `momentDeriv r` across finite sums of moment sequences. -/
theorem momentDeriv_sum {ι : Type*} (I : Finset ι) (r : ℕ) (f : ι → ℕ → ℝ) :
    momentDeriv r (∑ i ∈ I, f i) = ∑ i ∈ I, momentDeriv r (f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, momentDeriv_add, ih, Finset.sum_insert hat]

/-- The zeroth entry of the first moment-sequence derivative vanishes. -/
@[grind =]
theorem momentDeriv_one_zero (s : ℕ → ℝ) : momentDeriv 1 s 0 = 0 := by simp

@[simp, grind =]
theorem momentDeriv_one_succ (s : ℕ → ℝ) (k : ℕ) :
    momentDeriv 1 s (k + 1) = -((k + 1 : ℝ) * s k) := by
  rw [momentDeriv_of_le (Nat.le_add_left 1 k), Nat.add_sub_cancel_right]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, Nat.choose_one_right, Nat.cast_add]
  ring

private lemma factorial_choose_comp (r₁ r₂ k : ℕ) :
    (r₁.factorial * k.choose r₁ : ℝ) * (r₂.factorial * (k - r₁).choose r₂ : ℝ) =
      ((r₁ + r₂).factorial * k.choose (r₁ + r₂) : ℝ) := by
  have hchoose : k.choose r₁ * (k - r₁).choose r₂ = k.choose (r₁ + r₂) * (r₁ + r₂).choose r₁ := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_mul (n := k) (k := r₁ + r₂) (Nat.le_add_right r₁ r₂)).symm
  have hfac : (r₁ + r₂).choose r₁ * r₂.factorial * r₁.factorial = (r₁ + r₂).factorial := by
    simpa only [Nat.add_comm r₂ r₁] using Nat.add_choose_mul_factorial_mul_factorial r₂ r₁
  have h_nat : r₁.factorial * k.choose r₁ * (r₂.factorial * (k - r₁).choose r₂) =
      (r₁ + r₂).factorial * k.choose (r₁ + r₂) := by
    calc
      r₁.factorial * k.choose r₁ * (r₂.factorial * (k - r₁).choose r₂)
          = r₁.factorial * r₂.factorial * (k.choose r₁ * (k - r₁).choose r₂) := by ring
      _ = r₁.factorial * r₂.factorial * (k.choose (r₁ + r₂) * (r₁ + r₂).choose r₁) := by
            rw [hchoose]
      _ = (r₁ + r₂).choose r₁ * r₂.factorial * r₁.factorial * k.choose (r₁ + r₂) := by ring
      _ = (r₁ + r₂).factorial * k.choose (r₁ + r₂) := by rw [hfac]
  exact_mod_cast h_nat

/-- Semigroup composition law for univariate distributional moment derivatives:
`∂^{r₁} (∂^{r₂} s) = ∂^{r₁ + r₂} s`. -/
@[simp, grind =]
theorem momentDeriv_momentDeriv (r₁ r₂ : ℕ) (s : ℕ → ℝ) :
    momentDeriv r₁ (momentDeriv r₂ s) = momentDeriv (r₁ + r₂) s := by
  ext k
  by_cases h₁ : r₁ ≤ k
  · rw [momentDeriv_of_le h₁]
    by_cases h₂ : r₂ ≤ k - r₁
    · have h₁₂ : r₁ + r₂ ≤ k := by omega
      rw [momentDeriv_of_le h₂, momentDeriv_of_le h₁₂, Nat.sub_sub, pow_add]
      linear_combination
        ((-1 : ℝ) ^ r₁ * (-1 : ℝ) ^ r₂ * s (k - (r₁ + r₂))) * factorial_choose_comp r₁ r₂ k
    · rw [momentDeriv_of_lt (lt_of_not_ge h₂), momentDeriv_of_lt (by omega : k < r₁ + r₂), mul_zero]
  · rw [momentDeriv_of_lt (lt_of_not_ge h₁), momentDeriv_of_lt (by omega : k < r₁ + r₂)]

/-- Distributional multi-index derivative `∂^β s` of a multivariate real moment sequence
`s : (Fin n → ℕ) → ℝ`: `(∂^β s)_α = (-1)^{|β|} · (∏ j, β_j! · α_j.choose β_j) · s_{α - β}`
when `β ≤ α`, and `0` otherwise. -/
def mvMomentDeriv {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) : (Fin n → ℕ) → ℝ :=
  fun α ↦ if β ≤ α then
    (-1 : ℝ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℝ)) * s (α - β) else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.mvMomentDeriv`. -/
theorem mvMomentDeriv_def {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β s = fun α ↦ if β ≤ α then
      (-1 : ℝ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℝ)) * s (α - β)
    else 0 := by rfl

theorem mvMomentDeriv_apply {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (α : Fin n → ℕ) :
    mvMomentDeriv β s α = if β ≤ α then
      (-1 : ℝ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℝ)) * s (α - β)
    else 0 := by rfl

theorem mvMomentDeriv_of_le {n : ℕ} {β α : Fin n → ℕ} (h : β ≤ α) (s : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β s α =
      (-1 : ℝ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℝ)) * s (α - β) := by
  simp [mvMomentDeriv, h]

@[simp, grind =]
theorem mvMomentDeriv_of_not_le {n : ℕ} {β α : Fin n → ℕ} (h : ¬ β ≤ α) (s : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β s α = 0 := by simp [mvMomentDeriv, h]

@[simp, grind =]
theorem mvMomentDeriv_zero {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv (0 : Fin n → ℕ) s = s := by
  ext α
  have h0 : (0 : Fin n → ℕ) ≤ α := fun _ ↦ Nat.zero_le _
  have hsub : α - 0 = α := by ext j; simp
  rw [mvMomentDeriv_of_le h0, hsub]; simp

@[simp, grind =]
theorem mvMomentDeriv_zero_seq {n : ℕ} (β : Fin n → ℕ) :
    mvMomentDeriv β (0 : (Fin n → ℕ) → ℝ) = 0 := by ext α; simp [mvMomentDeriv]

/-- Linearity of `mvMomentDeriv β` with respect to addition of moment sequences. -/
@[simp, grind =]
theorem mvMomentDeriv_add {n : ℕ} (β : Fin n → ℕ) (s₁ s₂ : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β (s₁ + s₂) = mvMomentDeriv β s₁ + mvMomentDeriv β s₂ := by
  ext α
  by_cases h : β ≤ α
  · simp [mvMomentDeriv_of_le h, mul_add]
  · simp [h]

/-- Linearity of `mvMomentDeriv β` with respect to negation of moment sequences. -/
@[simp, grind =]
theorem mvMomentDeriv_neg {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β (-s) = -mvMomentDeriv β s := by
  ext α
  by_cases h : β ≤ α
  · simp [mvMomentDeriv_of_le h]
  · simp [h]

/-- Linearity of `mvMomentDeriv β` with respect to subtraction of moment sequences. -/
@[simp, grind =]
theorem mvMomentDeriv_sub {n : ℕ} (β : Fin n → ℕ) (s₁ s₂ : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β (s₁ - s₂) = mvMomentDeriv β s₁ - mvMomentDeriv β s₂ := by
  rw [sub_eq_add_neg, mvMomentDeriv_add, mvMomentDeriv_neg, ← sub_eq_add_neg]

/-- Linearity of `mvMomentDeriv β` with respect to scalar multiplication. -/
@[simp, grind =]
theorem mvMomentDeriv_smul {n : ℕ} (β : Fin n → ℕ) (c : ℝ) (s : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β (c • s) = c • mvMomentDeriv β s := by
  ext α
  by_cases h : β ≤ α
  · simp only [Pi.smul_apply, smul_eq_mul, mvMomentDeriv_of_le h]; ring
  · simp [h]

/-- Linearity of `mvMomentDeriv β` across finite sums of moment sequences. -/
theorem mvMomentDeriv_sum {ι : Type*} {n : ℕ} (I : Finset ι) (β : Fin n → ℕ)
    (f : ι → (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β (∑ i ∈ I, f i) = ∑ i ∈ I, mvMomentDeriv β (f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, mvMomentDeriv_add, ih, Finset.sum_insert hat]

/-- Semigroup composition law for multivariate real distributional moment derivatives:
`∂^{β₁} (∂^{β₂} s) = ∂^{β₁ + β₂} s`. -/
@[simp, grind =]
theorem mvMomentDeriv_mvMomentDeriv {n : ℕ} (β₁ β₂ : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) :
    mvMomentDeriv β₁ (mvMomentDeriv β₂ s) = mvMomentDeriv (β₁ + β₂) s := by
  ext α
  by_cases h₁ : β₁ ≤ α
  · rw [mvMomentDeriv_of_le h₁]
    by_cases h₂ : β₂ ≤ α - β₁
    · have h₁₂ : β₁ + β₂ ≤ α := fun j ↦ by
        have h₁j : β₁ j ≤ α j := h₁ j; have h₂j : β₂ j ≤ α j - β₁ j := h₂ j
        change β₁ j + β₂ j ≤ α j; omega
      rw [mvMomentDeriv_of_le h₂, mvMomentDeriv_of_le h₁₂]
      have hsub : α - β₁ - β₂ = α - (β₁ + β₂) := by ext j; exact Nat.sub_sub (α j) (β₁ j) (β₂ j)
      have hsum : (∑ j, (β₁ + β₂) j) = (∑ j, β₁ j) + ∑ j, β₂ j := Finset.sum_add_distrib
      have hprod :
          (∏ j, ((β₁ j).factorial * (α j).choose (β₁ j) : ℝ)) *
              (∏ j, ((β₂ j).factorial * ((α - β₁) j).choose (β₂ j) : ℝ)) =
            ∏ j, (((β₁ + β₂) j).factorial * (α j).choose ((β₁ + β₂) j) : ℝ) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ factorial_choose_comp (β₁ j) (β₂ j) (α j)
      rw [hsub, hsum, pow_add]
      linear_combination
        ((-1 : ℝ) ^ (∑ j, β₁ j) * (-1 : ℝ) ^ (∑ j, β₂ j) * s (α - (β₁ + β₂))) * hprod
    · have hnot : ¬ β₁ + β₂ ≤ α := fun h₁₂ ↦ h₂ fun j ↦ by
        have hj : β₁ j + β₂ j ≤ α j := h₁₂ j; change β₂ j ≤ α j - β₁ j; omega
      rw [mvMomentDeriv_of_not_le h₂, mvMomentDeriv_of_not_le hnot, mul_zero]
  · have hnot : ¬ β₁ + β₂ ≤ α := fun h₁₂ ↦ h₁ fun j ↦
      le_trans (Nat.le_add_right (β₁ j) (β₂ j)) (h₁₂ j)
    rw [mvMomentDeriv_of_not_le h₁, mvMomentDeriv_of_not_le hnot]

/-- Compatibility between univariate `momentDeriv r` and `Fin 1`-multivariate `mvMomentDeriv`. -/
theorem mvMomentDeriv_fin_one (r : ℕ) (s : (Fin 1 → ℕ) → ℝ) (α : Fin 1 → ℕ) :
    mvMomentDeriv (fun _ : Fin 1 ↦ r) s α = momentDeriv r (fun k ↦ s (fun _ ↦ k)) (α 0) := by
  have hle_iff : (fun _ : Fin 1 ↦ r) ≤ α ↔ r ≤ α 0 :=
    ⟨fun h ↦ h 0, fun h i ↦ by rw [Fin.eq_zero i]; exact h⟩
  by_cases hr : r ≤ α 0
  · rw [mvMomentDeriv_of_le (hle_iff.mpr hr), momentDeriv_of_le hr]
    have hsub : α - (fun _ : Fin 1 ↦ r) = fun _ ↦ α 0 - r := by ext i; rw [Fin.eq_zero i]; rfl
    simp [hsub]
  · rw [mvMomentDeriv_of_not_le (mt hle_iff.mp hr), momentDeriv_of_lt (lt_of_not_ge hr)]

/-- Expressing univariate `momentDeriv r s k` via `Fin 1`-multivariate `mvMomentDeriv`. -/
theorem momentDeriv_eq_mvMomentDeriv_fin_one (r : ℕ) (s : ℕ → ℝ) (k : ℕ) :
    momentDeriv r s k = mvMomentDeriv (fun _ : Fin 1 ↦ r) (fun α ↦ s (α 0)) (fun _ ↦ k) :=
  (mvMomentDeriv_fin_one r (fun α ↦ s (α 0)) (fun _ ↦ k)).symm

/-- Embedding a real multi-indexed sequence `s : (Fin n → ℕ) → ℝ` into `(Fin n → ℕ) → ℂ`. -/
def ofRealSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ) : (Fin n → ℕ) → ℂ := fun α ↦ (s α : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.ofRealSeq`. -/
theorem ofRealSeq_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) : ofRealSeq s = fun α ↦ (s α : ℂ) := by rfl

@[simp, grind =]
theorem ofRealSeq_apply {n : ℕ} (s : (Fin n → ℕ) → ℝ) (α : Fin n → ℕ) :
    ofRealSeq s α = (s α : ℂ) := by rfl

@[simp, grind =]
theorem ofRealSeq_zero {n : ℕ} : ofRealSeq (0 : (Fin n → ℕ) → ℝ) = 0 := by ext α; simp

@[simp, grind =]
theorem ofRealSeq_add {n : ℕ} (s₁ s₂ : (Fin n → ℕ) → ℝ) :
    ofRealSeq (s₁ + s₂) = ofRealSeq s₁ + ofRealSeq s₂ := by ext α; simp

@[simp, grind =]
theorem ofRealSeq_neg {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    ofRealSeq (-s) = -ofRealSeq s := by ext α; simp

@[simp, grind =]
theorem ofRealSeq_sub {n : ℕ} (s₁ s₂ : (Fin n → ℕ) → ℝ) :
    ofRealSeq (s₁ - s₂) = ofRealSeq s₁ - ofRealSeq s₂ := by ext α; simp

@[simp, grind =]
theorem ofRealSeq_smul {n : ℕ} (c : ℝ) (s : (Fin n → ℕ) → ℝ) :
    ofRealSeq (c • s) = c • ofRealSeq s := by ext α; simp [Complex.real_smul]

/-- Distributional multi-index derivative `∂^β s` of a multivariate complex moment sequence. -/
def mvComplexMomentDeriv {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℂ) : (Fin n → ℕ) → ℂ :=
  fun α ↦ if β ≤ α then
    (-1 : ℂ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℂ)) * s (α - β) else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.mvComplexMomentDeriv`. -/
theorem mvComplexMomentDeriv_def {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β s = fun α ↦ if β ≤ α then
      (-1 : ℂ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℂ)) * s (α - β)
    else 0 := by rfl

theorem mvComplexMomentDeriv_apply {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℂ)
    (α : Fin n → ℕ) : mvComplexMomentDeriv β s α = if β ≤ α then
      (-1 : ℂ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℂ)) * s (α - β)
    else 0 := by rfl

theorem mvComplexMomentDeriv_of_le {n : ℕ} {β α : Fin n → ℕ} (h : β ≤ α) (s : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β s α =
      (-1 : ℂ) ^ (∑ j, β j) * (∏ j, ((β j).factorial * (α j).choose (β j) : ℂ)) * s (α - β) := by
  simp [mvComplexMomentDeriv, h]

@[simp, grind =]
theorem mvComplexMomentDeriv_of_not_le {n : ℕ} {β α : Fin n → ℕ} (h : ¬ β ≤ α)
    (s : (Fin n → ℕ) → ℂ) : mvComplexMomentDeriv β s α = 0 := by simp [mvComplexMomentDeriv, h]

@[simp, grind =]
theorem mvComplexMomentDeriv_zero {n : ℕ} (s : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv (0 : Fin n → ℕ) s = s := by
  ext α
  have h0 : (0 : Fin n → ℕ) ≤ α := fun _ ↦ Nat.zero_le _
  have hsub : α - 0 = α := by ext j; simp
  rw [mvComplexMomentDeriv_of_le h0, hsub]; simp

@[simp, grind =]
theorem mvComplexMomentDeriv_zero_seq {n : ℕ} (β : Fin n → ℕ) :
    mvComplexMomentDeriv β (0 : (Fin n → ℕ) → ℂ) = 0 := by ext α; simp [mvComplexMomentDeriv]

/-- Linearity of `mvComplexMomentDeriv β` with respect to addition of complex sequences. -/
@[simp, grind =]
theorem mvComplexMomentDeriv_add {n : ℕ} (β : Fin n → ℕ) (s₁ s₂ : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β (s₁ + s₂) = mvComplexMomentDeriv β s₁ + mvComplexMomentDeriv β s₂ := by
  ext α
  by_cases h : β ≤ α
  · simp [mvComplexMomentDeriv_of_le h, mul_add]
  · simp [h]

/-- Linearity of `mvComplexMomentDeriv β` with respect to negation of complex sequences. -/
@[simp, grind =]
theorem mvComplexMomentDeriv_neg {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β (-s) = -mvComplexMomentDeriv β s := by
  ext α
  by_cases h : β ≤ α
  · simp [mvComplexMomentDeriv_of_le h]
  · simp [h]

/-- Linearity of `mvComplexMomentDeriv β` with respect to subtraction of complex sequences. -/
@[simp, grind =]
theorem mvComplexMomentDeriv_sub {n : ℕ} (β : Fin n → ℕ) (s₁ s₂ : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β (s₁ - s₂) = mvComplexMomentDeriv β s₁ - mvComplexMomentDeriv β s₂ := by
  rw [sub_eq_add_neg, mvComplexMomentDeriv_add, mvComplexMomentDeriv_neg, ← sub_eq_add_neg]

/-- Linearity of `mvComplexMomentDeriv β` with respect to complex scalar multiplication. -/
@[simp, grind =]
theorem mvComplexMomentDeriv_smul {n : ℕ} (β : Fin n → ℕ) (c : ℂ) (s : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β (c • s) = c • mvComplexMomentDeriv β s := by
  ext α
  by_cases h : β ≤ α
  · simp only [Pi.smul_apply, smul_eq_mul, mvComplexMomentDeriv_of_le h]; ring
  · simp [h]

/-- Linearity of `mvComplexMomentDeriv β` across finite sums of complex sequences. -/
theorem mvComplexMomentDeriv_sum {ι : Type*} {n : ℕ} (I : Finset ι) (β : Fin n → ℕ)
    (f : ι → (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β (∑ i ∈ I, f i) = ∑ i ∈ I, mvComplexMomentDeriv β (f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, mvComplexMomentDeriv_add, ih, Finset.sum_insert hat]

/-- Compatibility of `mvComplexMomentDeriv` with real sequences via `ofRealSeq`. -/
@[simp, grind =]
theorem mvComplexMomentDeriv_ofRealSeq {n : ℕ} (β : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) :
    mvComplexMomentDeriv β (ofRealSeq s) = ofRealSeq (mvMomentDeriv β s) := by
  ext α
  by_cases h : β ≤ α
  · rw [mvComplexMomentDeriv_of_le h, ofRealSeq_apply, ofRealSeq_apply, mvMomentDeriv_of_le h]
    push_cast; rfl
  · simp [h]

/-- Semigroup composition law for multivariate complex distributional moment derivatives:
`∂^{β₁} (∂^{β₂} s) = ∂^{β₁ + β₂} s`. -/
@[simp, grind =]
theorem mvComplexMomentDeriv_mvComplexMomentDeriv {n : ℕ} (β₁ β₂ : Fin n → ℕ)
    (s : (Fin n → ℕ) → ℂ) :
    mvComplexMomentDeriv β₁ (mvComplexMomentDeriv β₂ s) = mvComplexMomentDeriv (β₁ + β₂) s := by
  ext α
  by_cases h₁ : β₁ ≤ α
  · rw [mvComplexMomentDeriv_of_le h₁]
    by_cases h₂ : β₂ ≤ α - β₁
    · have h₁₂ : β₁ + β₂ ≤ α := fun j ↦ by
        have h₁j : β₁ j ≤ α j := h₁ j; have h₂j : β₂ j ≤ α j - β₁ j := h₂ j
        change β₁ j + β₂ j ≤ α j; omega
      rw [mvComplexMomentDeriv_of_le h₂, mvComplexMomentDeriv_of_le h₁₂]
      have hsub : α - β₁ - β₂ = α - (β₁ + β₂) := by ext j; exact Nat.sub_sub (α j) (β₁ j) (β₂ j)
      have hsum : (∑ j, (β₁ + β₂) j) = (∑ j, β₁ j) + ∑ j, β₂ j := Finset.sum_add_distrib
      have hprod_real :
          (∏ j, ((β₁ j).factorial * (α j).choose (β₁ j) : ℝ)) *
              (∏ j, ((β₂ j).factorial * ((α - β₁) j).choose (β₂ j) : ℝ)) =
            ∏ j, (((β₁ + β₂) j).factorial * (α j).choose ((β₁ + β₂) j) : ℝ) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ factorial_choose_comp (β₁ j) (β₂ j) (α j)
      have hprod :
          (∏ j, ((β₁ j).factorial * (α j).choose (β₁ j) : ℂ)) *
              (∏ j, ((β₂ j).factorial * ((α - β₁) j).choose (β₂ j) : ℂ)) =
            ∏ j, (((β₁ + β₂) j).factorial * (α j).choose ((β₁ + β₂) j) : ℂ) := by
        exact_mod_cast hprod_real
      rw [hsub, hsum, pow_add]
      linear_combination
        ((-1 : ℂ) ^ (∑ j, β₁ j) * (-1 : ℂ) ^ (∑ j, β₂ j) * s (α - (β₁ + β₂))) * hprod
    · have hnot : ¬ β₁ + β₂ ≤ α := fun h₁₂ ↦ h₂ fun j ↦ by
        have hj : β₁ j + β₂ j ≤ α j := h₁₂ j; change β₂ j ≤ α j - β₁ j; omega
      rw [mvComplexMomentDeriv_of_not_le h₂, mvComplexMomentDeriv_of_not_le hnot, mul_zero]
  · have hnot : ¬ β₁ + β₂ ≤ α := fun h₁₂ ↦ h₁ fun j ↦
      le_trans (Nat.le_add_right (β₁ j) (β₂ j)) (h₁₂ j)
    rw [mvComplexMomentDeriv_of_not_le h₁, mvComplexMomentDeriv_of_not_le hnot]

end MomentDerivatives

end Papers.arxiv_2411_03145
