module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Differentiability and Approximation of Probability Functions under Gaussian Mixture
   Models", arXiv:2411.02721, https://arxiv.org/abs/2411.02721. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2411_02721.Differentiability

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw

/-!
# Spherical-Radial Monte Carlo Approximation: Uniform Consistency and Asymptotic Normality

Formalizes the naive and spherical-radial Monte Carlo estimators (`\label{eq:sampleaverage}`,
`\label{eq:MCMCprob}`), Theorem 2 (`\label{thm:limitecontinuo}`, uniform strong law of large
numbers over compact `X`), Corollary 1 (`\label{prop:erroresnormales}`, asymptotic normality of
`Φ_N(x)` and `∇Φ_N(x)`), Corollary 2 (convergence in probability), and the asymptotic variance
inequality `\tilde{σ}_x^2 ≥ σ_x^2` from Section 4 and Appendix C of `arXiv:2411.02721`
(2026-07-08).

## Main declarations

* `Papers.«arxiv-2411.02721».naiveMCProb`: naive indicator Monte Carlo estimator `\tilde{Φ}_N(x)`
  (`\eqref{eq:sampleaverage}`).
* `Papers.«arxiv-2411.02721».sphericalMCProb`, `Papers.«arxiv-2411.02721».sphericalMCGrad`:
  spherical-radial Monte Carlo estimators `Φ_N(x)` and `∇Φ_N(x)` (`\eqref{eq:MCMCprob}`),
  together with `[0, 1]` and `κ̂` uniform norm bounds.
* `Papers.«arxiv-2411.02721».theorem2_uniform_slln`: Theorem 2 (`\label{thm:limitecontinuo}`),
  almost-sure uniform convergence of `Φ_N` and `∇Φ_N` to `Φ` and `∇Φ` on any compact set `X`
  satisfying the `z`-uniform Slater and exponential growth conditions.
* `Papers.«arxiv-2411.02721».sphericalAsympVar`, `Papers.«arxiv-2411.02721».sphericalAsympCov`,
  `Papers.«arxiv-2411.02721».corollary1_asymptotic_normality`: Corollary 1
  (`\label{prop:erroresnormales}`), nonnegativity / positive semidefiniteness of `σ_x^2` and
  `Σ_x^2` and central limit theorems for `√N (Φ_N(x) - Φ(x))` and `√N (∇Φ_N(x) - ∇Φ(x))`.
* `Papers.«arxiv-2411.02721».corollary2_tendstoInMeasure`: Corollary 2, convergence in probability
  of `Φ_N(x)` and `∇Φ_N(x)`.
* `Papers.«arxiv-2411.02721».naiveAsympVar`,
  `Papers.«arxiv-2411.02721».sphericalAsympVar_le_naiveAsympVar`: variance reduction inequality
  `σ_x^2 ≤ \tilde{σ}_x^2`.

## Source correspondence

`Differentiability_Gaussian_Mixture_Models.tex` (`arXiv:2411.02721`,
2026-07-08), Section 4 (`\label{SectAprx_prob_MC}`) and Appendix C:

* `\label{eq:sampleaverage}`: `naiveMCProb`.
* `\label{eq:MCMCprob}`: `sphericalMCProb`, `sphericalMCGrad`.
* `\label{thm:limitecontinuo}` (Theorem 2): `theorem2_uniform_slln`.
* `\label{prop:erroresnormales}` (Corollary 1): `sphericalAsympVar`, `sphericalAsympCov`,
  `corollary1_asymptotic_normality`.
* Corollary 2: `corollary2_tendstoInMeasure`.
* Variance comparison: `naiveAsympVar`, `sphericalAsympVar_le_naiveAsympVar`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped Topology InnerProductSpace Matrix ENNReal NNReal Matrix.Norms.Elementwise

namespace Papers.arxiv_2411_02721

/-! ### 1. Monte Carlo Estimators (`\eqref{eq:sampleaverage}`, `\eqref{eq:MCMCprob}`) -/

section Estimators

variable {n m : ℕ} {C : Type*}

/-- Naive indicator Monte Carlo approximation `\tilde{Φ}_N(x) = N⁻¹ ∑_{i < N} 1_{g(x, ξ_i) ≤ 0}`
(`\eqref{eq:sampleaverage}`). -/
def naiveMCProb {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, if g x (ξ i ω) ≤ 0 then 1 else 0

/-- Definitional unfolding of `naiveMCProb`. -/
theorem naiveMCProb_def {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    naiveMCProb g ξ N ω x =
      ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, if g x (ξ i ω) ≤ 0 then 1 else 0 := by
  rw [naiveMCProb]

/-- Evaluation formula for `naiveMCProb`. -/
@[simp, grind =]
theorem naiveMCProb_apply {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    naiveMCProb g ξ N ω x =
      ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, if g x (ξ i ω) ≤ 0 then 1 else 0 := by
  rw [naiveMCProb]

/-- Nonnegativity of `naiveMCProb`. -/
theorem naiveMCProb_nonneg {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ naiveMCProb g ξ N ω x := by
  rw [naiveMCProb_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- Upper bound `naiveMCProb ≤ 1`. -/
theorem naiveMCProb_le_one {Ω : Type*}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    naiveMCProb g ξ N ω x ≤ 1 := by
  rw [naiveMCProb_apply]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : (∑ i ∈ Finset.range N, if g x (ξ i ω) ≤ 0 then (1 : ℝ) else 0) ≤ N := by
      calc (∑ i ∈ Finset.range N, if g x (ξ i ω) ≤ 0 then (1 : ℝ) else 0)
          ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              split_ifs <;> norm_num
        _ = N := by simp
    calc ((N : ℝ))⁻¹ * (∑ i ∈ Finset.range N, if g x (ξ i ω) ≤ 0 then (1 : ℝ) else 0)
        ≤ ((N : ℝ))⁻¹ * N := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = 1 := inv_mul_cancel₀ (hN_pos.ne' : (N : ℝ) ≠ 0)

/-- Spherical-radial Monte Carlo probability estimator `Φ_N(x) = N⁻¹ ∑_{i < N} e_{c_i}(x, v_i)`
(`\eqref{eq:MCMCprob}`). -/
def sphericalMCProb {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, radialProb z L g (c i ω) x (v i ω)

/-- Definitional unfolding of `sphericalMCProb`. -/
theorem sphericalMCProb_def {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalMCProb z L g v c N ω x =
      ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, radialProb z L g (c i ω) x (v i ω) := by
  rw [sphericalMCProb]

/-- Evaluation formula for `sphericalMCProb`. -/
@[simp, grind =]
theorem sphericalMCProb_apply {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalMCProb z L g v c N ω x =
      ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, radialProb z L g (c i ω) x (v i ω) := by
  rw [sphericalMCProb]

/-- Nonnegativity of `sphericalMCProb`. -/
theorem sphericalMCProb_nonneg {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sphericalMCProb z L g v c N ω x := by
  rw [sphericalMCProb_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ radialProb_nonneg z L g (c i ω) x (v i ω))

/-- Upper bound `sphericalMCProb ≤ 1` for `m ≥ 1`. -/
theorem sphericalMCProb_le_one [NeZero m] {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalMCProb z L g v c N ω x ≤ 1 := by
  rw [sphericalMCProb_apply]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : (∑ i ∈ Finset.range N, radialProb z L g (c i ω) x (v i ω)) ≤ N := by
      calc (∑ i ∈ Finset.range N, radialProb z L g (c i ω) x (v i ω))
          ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ radialProb_le_one z L g (c i ω) x (v i ω)
        _ = N := by simp
    calc ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, radialProb z L g (c i ω) x (v i ω)
        ≤ ((N : ℝ))⁻¹ * N := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- Spherical-radial Monte Carlo gradient estimator
`∇Φ_N(x) = N⁻¹ ∑_{i < N} ∇_x e_{c_i}(x, v_i)` (`\eqref{eq:MCMCprob}`). -/
def sphericalMCGrad {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, radialProbGrad z L g (c i ω) x (v i ω)

/-- Definitional unfolding of `sphericalMCGrad`. -/
theorem sphericalMCGrad_def {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalMCGrad z L g v c N ω x =
      ((N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, radialProbGrad z L g (c i ω) x (v i ω) := by
  rw [sphericalMCGrad]

/-- Evaluation formula for `sphericalMCGrad`. -/
@[simp, grind =]
theorem sphericalMCGrad_apply {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalMCGrad z L g v c N ω x =
      ((N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, radialProbGrad z L g (c i ω) x (v i ω) := by
  rw [sphericalMCGrad]

/-- Norm bound `‖∇Φ_N(x)‖ ≤ κ̂` when every sampled summand has norm at most `κ̂`. -/
theorem norm_sphericalMCGrad_le {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) {κHat : ℝ} (hκHat : 0 ≤ κHat)
    (hbound : ∀ i < N, ‖radialProbGrad z L g (c i ω) x (v i ω)‖ ≤ κHat) :
    ‖sphericalMCGrad z L g v c N ω x‖ ≤ κHat := by
  rw [sphericalMCGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hκHat
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : ‖∑ i ∈ Finset.range N, radialProbGrad z L g (c i ω) x (v i ω)‖ ≤
        (N : ℝ) * κHat := by
      calc ‖∑ i ∈ Finset.range N, radialProbGrad z L g (c i ω) x (v i ω)‖
          ≤ ∑ i ∈ Finset.range N, ‖radialProbGrad z L g (c i ω) x (v i ω)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range N, κHat :=
              Finset.sum_le_sum fun i hi ↦ hbound i (Finset.mem_range.mp hi)
        _ = (N : ℝ) * κHat := by simp
    calc ((N : ℝ))⁻¹ * ‖∑ i ∈ Finset.range N, radialProbGrad z L g (c i ω) x (v i ω)‖
        ≤ ((N : ℝ))⁻¹ * ((N : ℝ) * κHat) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = κHat := by field_simp [hN_pos.ne']

/-- Norm bound `‖∇Φ_N(x)‖ ≤ κ̂` when `‖radialProbGrad z L g c₀ x v₀‖ ≤ κ̂` holds uniformly. -/
theorem norm_sphericalMCGrad_le_of_forall {Ω : Type*}
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1) (c : ℕ → Ω → C)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) {κHat : ℝ} (hκHat : 0 ≤ κHat)
    (hbound : ∀ (c₀ : C) (v₀ : sphere (0 : EuclideanSpace ℝ (Fin m)) 1),
      ‖radialProbGrad z L g c₀ x v₀‖ ≤ κHat) :
    ‖sphericalMCGrad z L g v c N ω x‖ ≤ κHat :=
  norm_sphericalMCGrad_le z L g v c N ω x hκHat fun i _ ↦ hbound (c i ω) (v i ω)

end Estimators

/-! ### 2. Theorem 2 (`\label{thm:limitecontinuo}` — Uniform Strong Law of Large Numbers) -/

section UniformSLLN

variable {n m : ℕ} {C : Type*}

private lemma strong_law_ae_comp_hasLaw {α E Ω : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ξ : ℕ → Ω → α}
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P)
    {φ : α → E} (hφ_meas : Measurable φ) (hφ_int : Integrable φ μ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, φ (ξ i ω))
      atTop (𝓝 (∫ p, φ p ∂μ)) := by
  let Y : ℕ → Ω → E := fun i ω ↦ φ (ξ i ω)
  have hY_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Y) := fun i j hij ↦
    (hindep.indepFun hij).comp hφ_meas hφ_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦ by
    have hξ_id : IdentDistrib (ξ i) (ξ 0) P P :=
      ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable,
        (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
    exact hξ_id.comp hφ_meas
  have hY0_int : Integrable (Y 0) P := by
    have hmap : Integrable φ (P.map (ξ 0)) := by rwa [(hlaw 0).map_eq]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable (hlaw 0).aemeasurable).mp hmap
  have hY0_mean : ∫ ω, Y 0 ω ∂P = ∫ p, φ p ∂μ := by
    rw [← (hlaw 0).map_eq, integral_map (hlaw 0).aemeasurable hφ_meas.aestronglyMeasurable]
  simpa only [Y, hY0_mean] using ProbabilityTheory.strong_law_ae Y hY0_int hY_indep hY_ident

private lemma ae_forall_snd_mem_of_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μa : Measure α} {ν : Measure β} [SFinite ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → α × β} (hlaw : ∀ i, HasLaw (ξ i) (μa.prod ν) P)
    {S : Set β} (hS_meas : MeasurableSet S) (hS_null : ν Sᶜ = 0) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, (ξ i ω).2 ∈ S := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hset : {ω : Ω | ¬ (ξ i ω).2 ∈ S} = ξ i ⁻¹' ((Set.univ : Set α) ×ˢ Sᶜ) := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable
    (MeasurableSet.univ.prod hS_meas.compl), (hlaw i).map_eq, Measure.prod_prod, hS_null,
    mul_zero]

private lemma exists_compact_covering_data [NeZero m] [MeasurableSpace C] {ν : Measure C}
    [IsProbabilityMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L) (hη : BoundedMixtureParams z L)
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X) (hXne : X.Nonempty)
    (hsl : ∀ x ∈ X, IsUniformSlaterAt ν z g x) (hexp : ∀ x ∈ X, HasExpGrowthAt g x) :
    ∃ (U_open : Set (EuclideanSpace ℝ (Fin n))) (C_sl : Set C) (κHat δ₀ : ℝ),
      IsOpen U_open ∧ X ⊆ U_open ∧ MeasurableSet C_sl ∧ ν C_slᶜ = 0 ∧
      0 ≤ κHat ∧ 0 < δ₀ ∧
      (∀ xBar ∈ X, Metric.closedBall xBar δ₀ ⊆ U_open) ∧
      (∀ y ∈ U_open, ∀ c ∈ C_sl, g y (z c) < 0) ∧
      (∀ y ∈ U_open, ∀ c ∈ C_sl, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ContinuousAt (fun w ↦ radialProb z L g c w v) y ∧
        ContinuousAt (fun w ↦ radialProbGrad z L g c w v) y ∧
        ‖radialProbGrad z L g c y v‖ ≤ κHat) ∧
      (∀ y ∈ U_open,
        gradient (probFun ν z L g) y =
          ∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C, radialProbGrad z L g p.2 y p.1
            ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) ∧
      ContinuousOn (probFun ν z L g) X ∧
      ContinuousOn (gradient (probFun ν z L g)) X := by
  classical
  have h_loc : ∀ x₀ ∈ X, ∃ (ε : ℝ) (C₀ : Set C) (κ₀ : ℝ),
      0 < ε ∧ MeasurableSet C₀ ∧ ν C₀ᶜ = 0 ∧ 0 ≤ κ₀ ∧
      (∀ y ∈ ball x₀ ε, ∀ c ∈ C₀, g y (z c) < 0) ∧
      (∀ c ∈ C₀, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ContDiffOn ℝ 1 (fun w ↦ radialProb z L g c w v) (ball x₀ ε)) ∧
      (∀ y ∈ ball x₀ ε, ∀ v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ c ∈ C₀,
        gradient (fun w ↦ radialProb z L g c w v) y = radialProbGrad z L g c y v ∧
        ‖radialProbGrad z L g c y v‖ ≤ κ₀) ∧
      ContDiffOn ℝ 1 (probFun ν z L g) (ball x₀ ε) ∧
      (∀ y ∈ ball x₀ ε,
        gradient (probFun ν z L g) y =
          ∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C, radialProbGrad z L g p.2 y p.1
            ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) := by
    intro x₀ hx₀
    obtain ⟨ε₁, hε₁, C₀, κ₁, hκ₁, hC₀_meas, hC₀_null, hsl₀, hcd_lip₀, hgrad₀, _⟩ :=
      theorem01 hη hg hg_cvx (hsl x₀ hx₀) (hexp x₀ hx₀)
    obtain ⟨ε₂, hε₂, κ₂, hκ₂, hcd_prob, _, _, hgrad_prob, _⟩ :=
      theorem1_probFun_gradient hz hL hη hg hg_cvx (hsl x₀ hx₀) (hexp x₀ hx₀)
    refine ⟨min ε₁ ε₂, C₀, max κ₁ κ₂, lt_min hε₁ hε₂, hC₀_meas, hC₀_null,
      le_max_of_le_left hκ₁, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy c hc
      exact hsl₀ y (Metric.ball_subset_ball (min_le_left _ _) hy) c hc
    · intro c hc v
      exact (hcd_lip₀ c hc v).1.mono (Metric.ball_subset_ball (min_le_left _ _))
    · intro y hy v c hc
      obtain ⟨_, hgeq, hle⟩ := hgrad₀ y (Metric.ball_subset_ball (min_le_left _ _) hy) v c hc
      exact ⟨hgeq, hgeq ▸ hle.trans (le_max_left κ₁ κ₂)⟩
    · exact hcd_prob.mono (Metric.ball_subset_ball (min_le_right _ _))
    · intro y hy
      exact hgrad_prob y (Metric.ball_subset_ball (min_le_right _ _) hy)
  choose ε_of C_of κ_of hε_pos hC_meas hC_null hκ_nonneg hsl_ball hcd_rad hgrad_rad
    hcd_prob hgrad_prob using h_loc
  let ε_of' : EuclideanSpace ℝ (Fin n) → ℝ := fun x₀ ↦ if hx : x₀ ∈ X then ε_of x₀ hx else 1
  have hcov : X ⊆ ⋃ x₀ ∈ X, ball x₀ (ε_of' x₀) := by
    intro x hx
    refine Set.mem_biUnion hx ?_
    simp only [ε_of', hx, ↓reduceDIte]
    exact Metric.mem_ball_self (hε_pos x hx)
  obtain ⟨s_set, hsX_set, hs_fin, hsub_s_set⟩ := hX.elim_finite_subcover_image
    (fun x₀ _ ↦ Metric.isOpen_ball (x := x₀) (ε := ε_of' x₀)) hcov
  let s : Finset (EuclideanSpace ℝ (Fin n)) := hs_fin.toFinset
  have hsX : ∀ {x₀}, x₀ ∈ s → x₀ ∈ X := fun hx₀ ↦ hsX_set (hs_fin.mem_toFinset.mp hx₀)
  have hsub_s : X ⊆ ⋃ x₀ ∈ s, ball x₀ (ε_of' x₀) := by
    intro x hx
    obtain ⟨x₀, hx₀_s, hx_ball⟩ := Set.mem_iUnion₂.mp (hsub_s_set hx)
    exact Set.mem_biUnion (hs_fin.mem_toFinset.mpr hx₀_s) hx_ball
  have hs_ne : s.Nonempty := by
    obtain ⟨x_init, hx_init⟩ := hXne
    obtain ⟨x₀, hx₀_s, _⟩ := Set.mem_iUnion₂.mp (hsub_s hx_init)
    exact ⟨x₀, hx₀_s⟩
  let U_open : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x₀ ∈ s, ball x₀ (ε_of' x₀)
  have hU_open : IsOpen U_open := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  let C_of' : EuclideanSpace ℝ (Fin n) → Set C :=
    fun x₀ ↦ if hx : x₀ ∈ X then C_of x₀ hx else Set.univ
  let C_sl : Set C := ⋂ x₀ ∈ s, C_of' x₀
  have hC_sl_meas : MeasurableSet C_sl :=
    Finset.measurableSet_biInter s fun x₀ hx₀ ↦ by
      simp only [C_of', hsX hx₀, ↓reduceDIte]
      exact hC_meas x₀ (hsX hx₀)
  have hC_sl_null : ν C_slᶜ = 0 := by
    have hcompl : C_slᶜ = ⋃ x₀ ∈ (s : Set (EuclideanSpace ℝ (Fin n))), (C_of' x₀)ᶜ := by
      simp only [C_sl, Set.compl_iInter, Finset.mem_coe]
    rw [hcompl, measure_biUnion_null_iff s.countable_toSet]
    intro x₀ hx₀
    have hx₀' : x₀ ∈ s := Finset.mem_coe.mp hx₀
    simp only [C_of', hsX hx₀', ↓reduceDIte]
    exact hC_null x₀ (hsX hx₀')
  let κHat : ℝ := s.sup' hs_ne fun x₀ ↦ if hx : x₀ ∈ X then κ_of x₀ hx else 0
  have hκHat : 0 ≤ κHat := by
    obtain ⟨x₀, hx₀⟩ := hs_ne
    have hle : (if hx : x₀ ∈ X then κ_of x₀ hx else 0) ≤ κHat :=
      Finset.le_sup' (fun x₀ ↦ if hx : x₀ ∈ X then κ_of x₀ hx else 0) hx₀
    simp only [hsX hx₀, ↓reduceDIte] at hle
    exact (hκ_nonneg x₀ (hsX hx₀)).trans hle
  have h_lebesgue : ∃ δ₀ > (0 : ℝ), ∀ xBar ∈ X, Metric.closedBall xBar δ₀ ⊆ U_open := by
    have h_rad : ∀ xBar ∈ X, ∃ r > (0 : ℝ), Metric.ball xBar (2 * r) ⊆ U_open := fun xBar hxBar ↦ by
      obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hU_open xBar (hsub_s hxBar)
      refine ⟨R / 2, half_pos hR, ?_⟩
      simpa only [two_mul, add_halves] using hballR
    choose r_of hr_pos hr_sub using h_rad
    let r_of' : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun xBar ↦ if hx : xBar ∈ X then r_of xBar hx else 1
    obtain ⟨t_set, htX_set, ht_fin, hsub_t_set⟩ := hX.elim_finite_subcover_image
      (fun xBar _ ↦ Metric.isOpen_ball (x := xBar) (ε := r_of' xBar))
      (fun x hx ↦ by
        refine Set.mem_biUnion hx ?_
        simp only [r_of', hx, ↓reduceDIte]
        exact Metric.mem_ball_self (hr_pos x hx))
    let t : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
    have htX : ∀ {xBar}, xBar ∈ t → xBar ∈ X := fun hxBar ↦ htX_set (ht_fin.mem_toFinset.mp hxBar)
    have hsub_t : X ⊆ ⋃ xBar ∈ t, Metric.ball xBar (r_of' xBar) := by
      intro x hx
      obtain ⟨xBar, hxBar_t, hx_ball⟩ := Set.mem_iUnion₂.mp (hsub_t_set hx)
      exact Set.mem_biUnion (ht_fin.mem_toFinset.mpr hxBar_t) hx_ball
    have ht_ne : t.Nonempty := by
      obtain ⟨x_init, hx_init⟩ := hXne
      obtain ⟨xBar, hxBar_t, _⟩ := Set.mem_iUnion₂.mp (hsub_t hx_init)
      exact ⟨xBar, hxBar_t⟩
    let δ₀ : ℝ := t.inf' ht_ne fun xBar ↦ if hx : xBar ∈ X then r_of xBar hx else 1
    have hδ₀ : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro xBar hxBar
      simp only [htX hxBar, ↓reduceDIte]
      exact hr_pos xBar (htX hxBar)
    refine ⟨δ₀, hδ₀, fun xBar hxBar y hy ↦ ?_⟩
    obtain ⟨x₁, hx₁_t, hxBar_ball'⟩ := Set.mem_iUnion₂.mp (hsub_t hxBar)
    have hx₁X : x₁ ∈ X := htX hx₁_t
    have hxBar_ball : xBar ∈ Metric.ball x₁ (r_of x₁ hx₁X) := by
      simpa only [r_of', hx₁X, ↓reduceDIte] using hxBar_ball'
    have hδ₀_le : δ₀ ≤ r_of x₁ hx₁X := by
      have hle : δ₀ ≤ (if hx : x₁ ∈ X then r_of x₁ hx else 1) := Finset.inf'_le _ hx₁_t
      simpa only [hx₁X, ↓reduceDIte] using hle
    have hy_dist : dist y xBar ≤ δ₀ := Metric.mem_closedBall.mp hy
    have hxBar_dist : dist xBar x₁ < r_of x₁ hx₁X := Metric.mem_ball.mp hxBar_ball
    have hy_ball : y ∈ Metric.ball x₁ (2 * r_of x₁ hx₁X) := by
      rw [Metric.mem_ball]
      have htri := dist_triangle y xBar x₁
      linarith
    exact hr_sub x₁ hx₁X hy_ball
  obtain ⟨δ₀, hδ₀, hclosed_sub⟩ := h_lebesgue
  have hball_of' : ∀ {x₀ y : EuclideanSpace ℝ (Fin n)},
      (hx₀X : x₀ ∈ X) → y ∈ ball x₀ (ε_of' x₀) → y ∈ ball x₀ (ε_of x₀ hx₀X) := by
    intro x₀ y hx₀X hy
    simpa only [ε_of', hx₀X, ↓reduceDIte] using hy
  refine ⟨U_open, C_sl, κHat, δ₀, hU_open, hsub_s, hC_sl_meas, hC_sl_null, hκHat, hδ₀,
    hclosed_sub, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy c hc
    obtain ⟨x₀, hx₀_s, hy_ball'⟩ := Set.mem_iUnion₂.mp hy
    have hx₀X : x₀ ∈ X := hsX hx₀_s
    have hy_ball := hball_of' hx₀X hy_ball'
    have hc₀ : c ∈ C_of x₀ hx₀X := by
      have hc' := Set.mem_iInter₂.mp hc x₀ hx₀_s
      simpa only [C_of', hx₀X, ↓reduceDIte] using hc'
    exact hsl_ball x₀ hx₀X y hy_ball c hc₀
  · intro y hy c hc v
    obtain ⟨x₀, hx₀_s, hy_ball'⟩ := Set.mem_iUnion₂.mp hy
    have hx₀X : x₀ ∈ X := hsX hx₀_s
    have hy_ball := hball_of' hx₀X hy_ball'
    have hc₀ : c ∈ C_of x₀ hx₀X := by
      have hc' := Set.mem_iInter₂.mp hc x₀ hx₀_s
      simpa only [C_of', hx₀X, ↓reduceDIte] using hc'
    have hcd := hcd_rad x₀ hx₀X c hc₀ v
    have hcont_e : ContinuousAt (fun w ↦ radialProb z L g c w v) y :=
      (hcd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hy_ball))
    have hcont_grad_f : ContinuousAt (gradient (fun w ↦ radialProb z L g c w v)) y :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
        ((hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
          (Metric.isOpen_ball.mem_nhds hy_ball))
    have hev_grad : gradient (fun w ↦ radialProb z L g c w v) =ᶠ[𝓝 y]
        fun w ↦ radialProbGrad z L g c w v := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with w hw
      exact (hgrad_rad x₀ hx₀X w hw v c hc₀).1
    have hcont_g : ContinuousAt (fun w ↦ radialProbGrad z L g c w v) y :=
      hcont_grad_f.congr_of_eventuallyEq hev_grad.symm
    have hκ_le : κ_of x₀ hx₀X ≤ κHat := by
      have hle : (if hx : x₀ ∈ X then κ_of x₀ hx else 0) ≤ κHat :=
        Finset.le_sup' (fun x₀ ↦ if hx : x₀ ∈ X then κ_of x₀ hx else 0) hx₀_s
      simpa only [hx₀X, ↓reduceDIte] using hle
    have hnorm_le : ‖radialProbGrad z L g c y v‖ ≤ κHat :=
      (hgrad_rad x₀ hx₀X y hy_ball v c hc₀).2.trans hκ_le
    exact ⟨hcont_e, hcont_g, hnorm_le⟩
  · intro y hy
    obtain ⟨x₀, hx₀_s, hy_ball'⟩ := Set.mem_iUnion₂.mp hy
    have hx₀X : x₀ ∈ X := hsX hx₀_s
    exact hgrad_prob x₀ hx₀X y (hball_of' hx₀X hy_ball')
  · intro x hx
    obtain ⟨x₀, hx₀_s, hx_ball'⟩ := Set.mem_iUnion₂.mp (hsub_s hx)
    have hx₀X : x₀ ∈ X := hsX hx₀_s
    exact ((hcd_prob x₀ hx₀X).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (hball_of' hx₀X hx_ball'))).continuousWithinAt
  · intro x hx
    obtain ⟨x₀, hx₀_s, hx_ball'⟩ := Set.mem_iUnion₂.mp (hsub_s hx)
    have hx₀X : x₀ ∈ X := hsX hx₀_s
    have hcont_grad : ContinuousAt (gradient (probFun ν z L g)) x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp
        (((hcd_prob x₀ hx₀X).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
          (Metric.isOpen_ball.mem_nhds (hball_of' hx₀X hx_ball')))
    exact hcont_grad.continuousWithinAt

/-- **Theorem 2 (`\label{thm:limitecontinuo}` — Uniform Strong Law of Large Numbers)**:
Under the `z`-uniform Slater and exponential growth conditions on a compact set `X ⊆ ℝ^n` with
measurable, uniformly bounded mixture parameters and `C¹` convex-in-`ξ` constraint `g`, for any
i.i.d. sequence `{(v_i, c_i)}_{i ∈ ℕ}` drawn from `ν_Θ ⊗ ν`, almost surely both `Φ_N(x)` and
`∇Φ_N(x)` converge uniformly on `X` to `Φ(x)` and `∇Φ(x)` as `N → ∞`. -/
theorem theorem2_uniform_slln [NeZero m] [MeasurableSpace C] {ν : Measure C}
    [IsProbabilityMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L)
    (hη : BoundedMixtureParams z L)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    (hsl : ∀ x ∈ X, IsUniformSlaterAt ν z g x)
    (hexp : ∀ x ∈ X, HasExpGrowthAt g x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1} {c : ℕ → Ω → C}
    (hindep : iIndepFun (fun i ω ↦ (v i ω, c i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (v i ω, c i ω))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν) P) :
    ∀ᵐ ω ∂P,
      (∀ ε > (0 : ℝ), ∀ᶠ N in Filter.atTop, ∀ x ∈ X,
        |sphericalMCProb z L g v c N ω x - probFun ν z L g x| ≤ ε) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ N in Filter.atTop, ∀ x ∈ X,
        ‖sphericalMCGrad z L g v c N ω x - gradient (probFun ν z L g) x‖ ≤ ε) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact Filter.Eventually.of_forall fun _ ↦
      ⟨fun _ _ ↦ Filter.Eventually.of_forall fun _ x hx ↦ absurd hx (Set.notMem_empty x),
       fun _ _ ↦ Filter.Eventually.of_forall fun _ x hx ↦ absurd hx (Set.notMem_empty x)⟩
  obtain ⟨U_open, C_sl, κHat, δ₀, _, hX_sub_U, hC_meas, hC_null, hκHat, hδ₀, hclosed_sub,
    hsl_U, hcont_U, hgrad_U, hcont_prob_X, hcont_grad_X⟩ :=
    exists_compact_covering_data hz hL hη hg hg_cvx hX hXne hsl hexp
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  let μ := μs.prod ν
  have hlaw_μ : ∀ i, HasLaw (fun ω ↦ (v i ω, c i ω)) μ P := hlaw
  let P_sp := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C
  have hS_null : μ {p : P_sp | p.2 ∈ C_sl}ᶜ = 0 := by
    have heq : {p : P_sp | p.2 ∈ C_sl}ᶜ = (Set.univ : Set _) ×ˢ C_slᶜ := by
      ext ⟨v₀, c₀⟩
      change ¬ c₀ ∈ C_sl ↔ v₀ ∈ Set.univ ∧ c₀ ∈ C_slᶜ
      simp
    rw [heq, Measure.prod_prod, hC_null, mul_zero]
  have hS_ae : ∀ᵐ p ∂μ, p.2 ∈ C_sl := by rwa [ae_iff]
  have h_sample_good : ∀ᵐ ω ∂P, ∀ i : ℕ, c i ω ∈ C_sl :=
    ae_forall_snd_mem_of_null hlaw hC_meas hC_null
  have hgx_meas : ∀ y : EuclideanSpace ℝ (Fin n), Measurable (g y) := fun y ↦
    (hg.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  let r : ℕ → ℝ := fun k ↦ δ₀ / ((k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ div_pos hδ₀ (by positivity)
  have hr_le : ∀ k : ℕ, r k ≤ δ₀ := fun k ↦
    div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F_trunc : EuclideanSpace ℝ (Fin n) → P_sp → ℝ := fun y p ↦
    if p.2 ∈ C_sl then radialProb z L g p.2 y p.1 else 0
  let G_trunc : EuclideanSpace ℝ (Fin n) → P_sp → EuclideanSpace ℝ (Fin n) := fun y p ↦
    if p.2 ∈ C_sl then radialProbGrad z L g p.2 y p.1 else 0
  have hF_meas : ∀ y, Measurable (F_trunc y) := fun y ↦
    Measurable.ite (hC_meas.preimage measurable_snd)
      (measurable_radialProb_prod hz hL (hgx_meas y)) measurable_const
  have hG_meas : ∀ y ∈ U_open, Measurable (G_trunc y) := fun y hy ↦
    measurable_radialProbGrad_prod_ite hz hL hg hg_cvx hC_meas (hsl_U y hy)
  have hball_ne : ∀ (xBar : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      Nonempty ↥(Metric.closedBall xBar (r k)) := fun xBar k ↦
    ⟨⟨xBar, Metric.mem_closedBall_self (hr_pos k).le⟩⟩
  let q : ∀ (xBar : EuclideanSpace ℝ (Fin n)) (k : ℕ), ℕ → ↥(Metric.closedBall xBar (r k)) :=
    fun xBar k ↦ have := hball_ne xBar k; Classical.choose (TopologicalSpace.exists_dense_seq _)
  have hq_dense : ∀ xBar k, DenseRange (q xBar k) := fun xBar k ↦ by
    have := hball_ne xBar k
    exact Classical.choose_spec (TopologicalSpace.exists_dense_seq ↥(Metric.closedBall xBar (r k)))
  let Δ₁ : EuclideanSpace ℝ (Fin n) → ℕ → P_sp → ℝ := fun xBar k p ↦
    ⨆ l : ℕ, |F_trunc (q xBar k l).1 p - F_trunc xBar p|
  let Δ₂ : EuclideanSpace ℝ (Fin n) → ℕ → P_sp → ℝ := fun xBar k p ↦
    ⨆ l : ℕ, ‖G_trunc (q xBar k l).1 p - G_trunc xBar p‖
  have hΔ₁_term_le : ∀ xBar k p l, |F_trunc (q xBar k l).1 p - F_trunc xBar p| ≤ 2 :=
    fun xBar k p l ↦ by
    have hF_nn : ∀ y, 0 ≤ F_trunc y p := fun y ↦ by
      dsimp only [F_trunc]; split_ifs
      · exact radialProb_nonneg z L g p.2 y p.1
      · exact le_rfl
    have hF_le1 : ∀ y, F_trunc y p ≤ 1 := fun y ↦ by
      dsimp only [F_trunc]; split_ifs
      · exact radialProb_le_one z L g p.2 y p.1
      · exact zero_le_one
    rw [abs_le]
    refine ⟨by linarith [hF_nn (q xBar k l).1, hF_le1 xBar],
      by linarith [hF_le1 (q xBar k l).1, hF_nn xBar]⟩
  have hΔ₁_bdd : ∀ xBar k p, BddAbove (Set.range fun l : ℕ ↦
      |F_trunc (q xBar k l).1 p - F_trunc xBar p|) := fun xBar k p ↦
    ⟨2, by rintro _ ⟨l, rfl⟩; exact hΔ₁_term_le xBar k p l⟩
  have hΔ₂_term_le : ∀ {xBar} (hxBar : xBar ∈ X) (k : ℕ) (p : P_sp) (l : ℕ),
      ‖G_trunc (q xBar k l).1 p - G_trunc xBar p‖ ≤ 2 * κHat := fun {xBar} hxBar k p l ↦ by
    have hql_U : (q xBar k l).1 ∈ U_open :=
      hclosed_sub xBar hxBar (Metric.closedBall_subset_closedBall (hr_le k) (q xBar k l).2)
    have hG_le : ∀ y ∈ U_open, ‖G_trunc y p‖ ≤ κHat := fun y hy ↦ by
      dsimp only [G_trunc]; split_ifs with hc
      · exact (hcont_U y hy p.2 hc p.1).2.2
      · rw [norm_zero]; exact hκHat
    calc ‖G_trunc (q xBar k l).1 p - G_trunc xBar p‖
        ≤ ‖G_trunc (q xBar k l).1 p‖ + ‖G_trunc xBar p‖ := norm_sub_le _ _
      _ ≤ κHat + κHat := add_le_add (hG_le _ hql_U) (hG_le xBar (hX_sub_U hxBar))
      _ = 2 * κHat := (two_mul κHat).symm
  have hΔ₂_bdd : ∀ {xBar} (hxBar : xBar ∈ X) (k : ℕ) (p : P_sp),
      BddAbove (Set.range fun l : ℕ ↦ ‖G_trunc (q xBar k l).1 p - G_trunc xBar p‖) :=
    fun {xBar} hxBar k p ↦ ⟨2 * κHat, by rintro _ ⟨l, rfl⟩; exact hΔ₂_term_le hxBar k p l⟩
  have hΔ₁_nonneg : ∀ xBar k p, 0 ≤ Δ₁ xBar k p := fun xBar k p ↦
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hΔ₂_nonneg : ∀ xBar k p, 0 ≤ Δ₂ xBar k p := fun xBar k p ↦
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hΔ₁_le2 : ∀ xBar k p, Δ₁ xBar k p ≤ 2 := fun xBar k p ↦
    ciSup_le fun l ↦ hΔ₁_term_le xBar k p l
  have hΔ₂_le2k : ∀ {xBar} (hxBar : xBar ∈ X) (k : ℕ) (p : P_sp), Δ₂ xBar k p ≤ 2 * κHat :=
    fun {xBar} hxBar k p ↦ ciSup_le fun l ↦ hΔ₂_term_le hxBar k p l
  have hΔ₁_meas : ∀ xBar k, Measurable (Δ₁ xBar k) := fun xBar k ↦
    Measurable.iSup fun l ↦ ((hF_meas (q xBar k l).1).sub (hF_meas xBar)).norm
  have hΔ₂_meas : ∀ {xBar} (hxBar : xBar ∈ X) (k : ℕ), Measurable (Δ₂ xBar k) :=
    fun {xBar} hxBar k ↦ Measurable.iSup fun l ↦ by
      have hql_U : (q xBar k l).1 ∈ U_open :=
        hclosed_sub xBar hxBar (Metric.closedBall_subset_closedBall (hr_le k) (q xBar k l).2)
      exact ((hG_meas _ hql_U).sub (hG_meas xBar (hX_sub_U hxBar))).norm
  have hΔ₁_int : ∀ xBar k, Integrable (Δ₁ xBar k) μ := fun xBar k ↦
    Integrable.of_bound (hΔ₁_meas xBar k).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΔ₁_nonneg xBar k p)]
        exact hΔ₁_le2 xBar k p)
  have hΔ₂_int : ∀ {xBar} (hxBar : xBar ∈ X) (k : ℕ), Integrable (Δ₂ xBar k) μ :=
    fun {xBar} hxBar k ↦ Integrable.of_bound (hΔ₂_meas hxBar k).aestronglyMeasurable (2 * κHat)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΔ₂_nonneg xBar k p)]
        exact hΔ₂_le2k hxBar k p)
  have hΔ₁_sup : ∀ {xBar} (hxBar : xBar ∈ X) (k : ℕ) {p : P_sp} (hc : p.2 ∈ C_sl)
      {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.closedBall xBar (r k)),
      |radialProb z L g p.2 y p.1 - radialProb z L g p.2 xBar p.1| ≤ Δ₁ xBar k p := by
    intro xBar hxBar k p hc y hy
    by_contra hlt
    push Not at hlt
    let B := Metric.closedBall xBar (r k)
    have hcont_sub : Continuous (fun u : ↥B ↦
        |radialProb z L g p.2 u.1 p.1 - radialProb z L g p.2 xBar p.1|) := by
      refine Continuous.abs (Continuous.sub ?_ continuous_const)
      rw [continuous_iff_continuousAt]
      intro u
      have hu_U : u.1 ∈ U_open :=
        hclosed_sub xBar hxBar (Metric.closedBall_subset_closedBall (hr_le k) u.2)
      exact (hcont_U u.1 hu_U p.2 hc p.1).1.comp continuousAt_subtype_val
    have hopen : IsOpen {u : ↥B | Δ₁ xBar k p <
        |radialProb z L g p.2 u.1 p.1 - radialProb z L g p.2 xBar p.1|} :=
      isOpen_lt continuous_const hcont_sub
    obtain ⟨l, hl⟩ := (hq_dense xBar k).exists_mem_open hopen ⟨⟨y, hy⟩, hlt⟩
    have heq1 : F_trunc (q xBar k l).1 p = radialProb z L g p.2 (q xBar k l).1 p.1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hc h
    have heq2 : F_trunc xBar p = radialProb z L g p.2 xBar p.1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hc h
    have hle_sup : |F_trunc (q xBar k l).1 p - F_trunc xBar p| ≤ Δ₁ xBar k p :=
      le_ciSup (hΔ₁_bdd xBar k p) l
    rw [heq1, heq2] at hle_sup
    exact not_lt_of_ge hle_sup hl
  have hΔ₂_sup : ∀ {xBar} (hxBar : xBar ∈ X) (k : ℕ) {p : P_sp} (hc : p.2 ∈ C_sl)
      {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.closedBall xBar (r k)),
      ‖radialProbGrad z L g p.2 y p.1 - radialProbGrad z L g p.2 xBar p.1‖ ≤ Δ₂ xBar k p := by
    intro xBar hxBar k p hc y hy
    by_contra hlt
    push Not at hlt
    let B := Metric.closedBall xBar (r k)
    have hcont_sub : Continuous (fun u : ↥B ↦
        ‖radialProbGrad z L g p.2 u.1 p.1 - radialProbGrad z L g p.2 xBar p.1‖) := by
      refine Continuous.norm (Continuous.sub ?_ continuous_const)
      rw [continuous_iff_continuousAt]
      intro u
      have hu_U : u.1 ∈ U_open :=
        hclosed_sub xBar hxBar (Metric.closedBall_subset_closedBall (hr_le k) u.2)
      exact (hcont_U u.1 hu_U p.2 hc p.1).2.1.comp continuousAt_subtype_val
    have hopen : IsOpen {u : ↥B | Δ₂ xBar k p <
        ‖radialProbGrad z L g p.2 u.1 p.1 - radialProbGrad z L g p.2 xBar p.1‖} :=
      isOpen_lt continuous_const hcont_sub
    obtain ⟨l, hl⟩ := (hq_dense xBar k).exists_mem_open hopen ⟨⟨y, hy⟩, hlt⟩
    have heq1 : G_trunc (q xBar k l).1 p = radialProbGrad z L g p.2 (q xBar k l).1 p.1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hc h
    have heq2 : G_trunc xBar p = radialProbGrad z L g p.2 xBar p.1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hc h
    have hle_sup : ‖G_trunc (q xBar k l).1 p - G_trunc xBar p‖ ≤ Δ₂ xBar k p :=
      le_ciSup (hΔ₂_bdd hxBar k p) l
    rw [heq1, heq2] at hle_sup
    exact not_lt_of_ge hle_sup hl
  have hΔ₁_tend_int : ∀ {xBar} (_ : xBar ∈ X),
      Tendsto (fun k : ℕ ↦ ∫ p, Δ₁ xBar k p ∂μ) atTop (𝓝 0) := by
    intro xBar hxBar
    have h_ae_lim : ∀ᵐ p ∂μ, Tendsto (fun k : ℕ ↦ Δ₁ xBar k p) atTop (𝓝 0) := by
      filter_upwards [hS_ae] with p hc
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp
        (hcont_U xBar (hX_sub_U hxBar) p.2 hc p.1).1 (η / 2) (half_pos hη)
      filter_upwards [hr_tend.eventually (gt_mem_nhds hδ₁)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ₁_nonneg xBar k p)]
      have hsup_le : Δ₁ xBar k p ≤ η / 2 := by
        refine ciSup_le fun l ↦ ?_
        have heq1 : F_trunc (q xBar k l).1 p = radialProb z L g p.2 (q xBar k l).1 p.1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hc h
        have heq2 : F_trunc xBar p = radialProb z L g p.2 xBar p.1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hc h
        rw [heq1, heq2, ← Real.dist_eq]
        exact (hball₁ ((Metric.mem_closedBall.mp (q xBar k l).2).trans_lt hk)).le
      exact hsup_le.trans_lt (half_lt_self hη)
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ : P_sp ↦ (2 : ℝ))
      (fun k ↦ (hΔ₁_meas xBar k).aestronglyMeasurable)
      (integrable_const (2 : ℝ))
      (fun k ↦ Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΔ₁_nonneg xBar k p)]
        exact hΔ₁_le2 xBar k p)
      h_ae_lim
  have hΔ₂_tend_int : ∀ {xBar} (hxBar : xBar ∈ X),
      Tendsto (fun k : ℕ ↦ ∫ p, Δ₂ xBar k p ∂μ) atTop (𝓝 0) := by
    intro xBar hxBar
    have h_ae_lim : ∀ᵐ p ∂μ, Tendsto (fun k : ℕ ↦ Δ₂ xBar k p) atTop (𝓝 0) := by
      filter_upwards [hS_ae] with p hc
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp
        (hcont_U xBar (hX_sub_U hxBar) p.2 hc p.1).2.1 (η / 2) (half_pos hη)
      filter_upwards [hr_tend.eventually (gt_mem_nhds hδ₁)] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ₂_nonneg xBar k p)]
      have hsup_le : Δ₂ xBar k p ≤ η / 2 := by
        refine ciSup_le fun l ↦ ?_
        have heq1 : G_trunc (q xBar k l).1 p = radialProbGrad z L g p.2 (q xBar k l).1 p.1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hc h
        have heq2 : G_trunc xBar p = radialProbGrad z L g p.2 xBar p.1 :=
          ite_eq_left_iff.mpr fun h ↦ absurd hc h
        rw [heq1, heq2, ← dist_eq_norm]
        exact (hball₁ ((Metric.mem_closedBall.mp (q xBar k l).2).trans_lt hk)).le
      exact hsup_le.trans_lt (half_lt_self hη)
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ : P_sp ↦ 2 * κHat)
        (fun k ↦ (hΔ₂_meas hxBar k).aestronglyMeasurable)
        (integrable_const (2 * κHat))
        (fun k ↦ Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΔ₂_nonneg xBar k p)]
          exact hΔ₂_le2k hxBar k p)
        h_ae_lim
  have h_unif_seq : ∀ m_eps : ℕ, ∀ᵐ ω ∂P,
      let ε : ℝ := 1 / ((m_eps : ℝ) + 1)
      (∀ᶠ N in Filter.atTop, ∀ x ∈ X,
        |sphericalMCProb z L g v c N ω x - probFun ν z L g x| ≤ ε) ∧
      (∀ᶠ N in Filter.atTop, ∀ x ∈ X,
        ‖sphericalMCGrad z L g v c N ω x - gradient (probFun ν z L g) x‖ ≤ ε) := by
    intro m_eps
    let ε : ℝ := 1 / ((m_eps : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨η₁, hη₁, hunif_prob⟩ := Metric.uniformContinuousOn_iff.mp
      (hX.uniformContinuousOn_of_continuous hcont_prob_X) (ε / 3) (by positivity)
    obtain ⟨η₂, hη₂, hunif_grad⟩ := Metric.uniformContinuousOn_iff.mp
      (hX.uniformContinuousOn_of_continuous hcont_grad_X) (ε / 3) (by positivity)
    let η : ℝ := min η₁ η₂
    have hη_pos : 0 < η := lt_min hη₁ hη₂
    have h_choose_k : ∀ xBar ∈ X, ∃ k : ℕ,
        r k < η ∧ (∫ p, Δ₁ xBar k p ∂μ) < ε / 6 ∧ (∫ p, Δ₂ xBar k p ∂μ) < ε / 6 := by
      intro xBar hxBar
      have hev1 := hr_tend.eventually (gt_mem_nhds hη_pos)
      have hev2 := (hΔ₁_tend_int hxBar).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))
      have hev3 := (hΔ₂_tend_int hxBar).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))
      obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
      exact ⟨k, hk1, hk2, hk3⟩
    choose k_of hk_r hk_Δ₁ hk_Δ₂ using h_choose_k
    let k_of' : EuclideanSpace ℝ (Fin n) → ℕ := fun xBar ↦ if hx : xBar ∈ X then k_of xBar hx else 0
    obtain ⟨F_set, hFX_set, hF_fin, hX_sub_F_set⟩ := hX.elim_finite_subcover_image
      (fun xBar _ ↦ Metric.isOpen_ball (x := xBar) (ε := r (k_of' xBar)))
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (hr_pos _)))
    let F : Finset (EuclideanSpace ℝ (Fin n)) := hF_fin.toFinset
    have hFX : ∀ {xBar}, xBar ∈ F → xBar ∈ X := fun hxBar ↦ hFX_set (hF_fin.mem_toFinset.mp hxBar)
    have hX_sub_F : X ⊆ ⋃ xBar ∈ F, Metric.ball xBar (r (k_of' xBar)) := by
      intro x hx
      obtain ⟨xBar, hxBar_F, hx_ball⟩ := Set.mem_iUnion₂.mp (hX_sub_F_set hx)
      exact Set.mem_biUnion (hF_fin.mem_toFinset.mpr hxBar_F) hx_ball
    have h_center_prob : ∀ xBar ∈ F, ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ sphericalMCProb z L g v c N ω xBar) atTop
          (𝓝 (probFun ν z L g xBar)) := by
      intro xBar _
      let φ : P_sp → ℝ := fun p ↦ radialProb z L g p.2 xBar p.1
      have hφ_meas : Measurable φ := measurable_radialProb_prod hz hL (hgx_meas xBar)
      have hφ_int : Integrable φ μ :=
        Integrable.of_bound hφ_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (radialProb_nonneg z L g p.2 xBar p.1)]
            exact radialProb_le_one z L g p.2 xBar p.1)
      have hmean : ∫ p, φ p ∂μ = probFun ν z L g xBar :=
        (probFun_eq_integral_prod_radialProb hz hL (hgx_meas xBar)).symm
      simpa only [φ, sphericalMCProb_apply, smul_eq_mul, hmean] using
        strong_law_ae_comp_hasLaw hindep hlaw_μ hφ_meas hφ_int
    have h_center_grad : ∀ xBar ∈ F, ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ sphericalMCGrad z L g v c N ω xBar) atTop
          (𝓝 (gradient (probFun ν z L g) xBar)) := by
      intro xBar hxBarF
      have hxBarX : xBar ∈ X := hFX hxBarF
      have hG_int : Integrable (G_trunc xBar) μ :=
        Integrable.of_bound (hG_meas xBar (hX_sub_U hxBarX)).aestronglyMeasurable κHat
          (Filter.Eventually.of_forall fun p ↦ by
            dsimp only [G_trunc]; split_ifs with hc
            · exact (hcont_U xBar (hX_sub_U hxBarX) p.2 hc p.1).2.2
            · rw [norm_zero]; exact hκHat)
      have hmean : ∫ p, G_trunc xBar p ∂μ = gradient (probFun ν z L g) xBar := by
        rw [hgrad_U xBar (hX_sub_U hxBarX)]
        refine integral_congr_ae ?_
        filter_upwards [hS_ae] with p hc
        exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
      have hslln := strong_law_ae_comp_hasLaw hindep hlaw_μ (hG_meas xBar (hX_sub_U hxBarX)) hG_int
      filter_upwards [h_sample_good, hslln] with ω hgood hlim
      have heq_seq : (fun N : ℕ ↦ ((N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, G_trunc xBar (v i ω, c i ω)) =
          fun N : ℕ ↦ sphericalMCGrad z L g v c N ω xBar := by
        funext N
        rw [sphericalMCGrad_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hgood i) h
      rwa [heq_seq, hmean] at hlim
    have h_center_Δ₁ : ∀ xBar ∈ F, ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₁ xBar (k_of' xBar) (v i ω, c i ω)) atTop
          (𝓝 (∫ p, Δ₁ xBar (k_of' xBar) p ∂μ)) := fun xBar _ ↦ by
      simpa only [smul_eq_mul] using
        strong_law_ae_comp_hasLaw hindep hlaw_μ (hΔ₁_meas xBar (k_of' xBar))
          (hΔ₁_int xBar (k_of' xBar))
    have h_center_Δ₂ : ∀ xBar ∈ F, ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₂ xBar (k_of' xBar) (v i ω, c i ω)) atTop
          (𝓝 (∫ p, Δ₂ xBar (k_of' xBar) p ∂μ)) := fun xBar hxBarF ↦ by
      have hxBarX : xBar ∈ X := hFX hxBarF
      simpa only [smul_eq_mul] using
        strong_law_ae_comp_hasLaw hindep hlaw_μ (hΔ₂_meas hxBarX (k_of' xBar))
          (hΔ₂_int hxBarX (k_of' xBar))
    filter_upwards [h_sample_good, (ae_ball_iff F.countable_toSet).mpr h_center_prob,
      (ae_ball_iff F.countable_toSet).mpr h_center_grad,
      (ae_ball_iff F.countable_toSet).mpr h_center_Δ₁,
      (ae_ball_iff F.countable_toSet).mpr h_center_Δ₂] with ω hgood hp hg_lim hΔ₁_lim hΔ₂_lim
    have hev_F : ∀ xBar ∈ F, ∀ᶠ (N : ℕ) in atTop,
        |sphericalMCProb z L g v c N ω xBar - probFun ν z L g xBar| ≤ ε / 3 ∧
        ‖sphericalMCGrad z L g v c N ω xBar - gradient (probFun ν z L g) xBar‖ ≤ ε / 3 ∧
        ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₁ xBar (k_of' xBar) (v i ω, c i ω) ≤ ε / 3 ∧
        ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₂ xBar (k_of' xBar) (v i ω, c i ω) ≤ ε / 3 := by
      intro xBar hxBarF
      have hxBarX : xBar ∈ X := hFX hxBarF
      have hk_eq : k_of' xBar = k_of xBar hxBarX := by simp only [k_of', hxBarX, ↓reduceDIte]
      have hev1 : ∀ᶠ (N : ℕ) in atTop,
          |sphericalMCProb z L g v c N ω xBar - probFun ν z L g xBar| ≤ ε / 3 := by
        filter_upwards [Metric.tendsto_nhds.mp (hp xBar hxBarF) (ε / 3) (by positivity)] with N hN
        rw [Real.dist_eq] at hN; exact hN.le
      have hev2 : ∀ᶠ (N : ℕ) in atTop,
          ‖sphericalMCGrad z L g v c N ω xBar - gradient (probFun ν z L g) xBar‖ ≤ ε / 3 := by
        filter_upwards [Metric.tendsto_nhds.mp (hg_lim xBar hxBarF) (ε / 3) (by positivity)]
          with N hN
        rw [dist_eq_norm] at hN; exact hN.le
      have hev3 : ∀ᶠ (N : ℕ) in atTop, ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₁ xBar (k_of' xBar) (v i ω, c i ω) ≤ ε / 3 := by
        have hlt : ∫ p, Δ₁ xBar (k_of' xBar) p ∂μ < ε / 6 := hk_eq ▸ hk_Δ₁ xBar hxBarX
        have hdiff : 0 < ε / 3 - ∫ p, Δ₁ xBar (k_of' xBar) p ∂μ := by linarith
        filter_upwards [Metric.tendsto_nhds.mp (hΔ₁_lim xBar hxBarF) _ hdiff] with N hN
        rw [Real.dist_eq, abs_lt] at hN
        linarith [hN.2]
      have hev4 : ∀ᶠ (N : ℕ) in atTop, ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₂ xBar (k_of' xBar) (v i ω, c i ω) ≤ ε / 3 := by
        have hlt : ∫ p, Δ₂ xBar (k_of' xBar) p ∂μ < ε / 6 := hk_eq ▸ hk_Δ₂ xBar hxBarX
        have hdiff : 0 < ε / 3 - ∫ p, Δ₂ xBar (k_of' xBar) p ∂μ := by linarith
        filter_upwards [Metric.tendsto_nhds.mp (hΔ₂_lim xBar hxBarF) _ hdiff] with N hN
        rw [Real.dist_eq, abs_lt] at hN
        linarith [hN.2]
      exact hev1.and (hev2.and (hev3.and hev4))
    have hev_all : ∀ᶠ (N : ℕ) in atTop, ∀ xBar ∈ F,
        |sphericalMCProb z L g v c N ω xBar - probFun ν z L g xBar| ≤ ε / 3 ∧
        ‖sphericalMCGrad z L g v c N ω xBar - gradient (probFun ν z L g) xBar‖ ≤ ε / 3 ∧
        ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₁ xBar (k_of' xBar) (v i ω, c i ω) ≤ ε / 3 ∧
        ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
          Δ₂ xBar (k_of' xBar) (v i ω, c i ω) ≤ ε / 3 :=
      (Filter.eventually_all_finset F).mpr hev_F
    refine ⟨?_, ?_⟩
    · filter_upwards [hev_all] with N hN x hxX
      obtain ⟨xBar, hxBarF, hx_ball⟩ := Set.mem_iUnion₂.mp (hX_sub_F hxX)
      have hxBarX : xBar ∈ X := hFX hxBarF
      have hk_eq : k_of' xBar = k_of xBar hxBarX := by simp only [k_of', hxBarX, ↓reduceDIte]
      obtain ⟨h1, _, h3, _⟩ := hN xBar hxBarF
      have hx_closed : x ∈ Metric.closedBall xBar (r (k_of' xBar)) :=
        Metric.ball_subset_closedBall hx_ball
      have hdist_η₁ : dist x xBar < η₁ :=
        (Metric.mem_ball.mp hx_ball).trans
          ((hk_eq ▸ hk_r xBar hxBarX).trans_le (min_le_left _ _))
      have h2 : |probFun ν z L g xBar - probFun ν z L g x| ≤ ε / 3 := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hunif_prob x hxX xBar hxBarX hdist_η₁).le
      have hosc : |sphericalMCProb z L g v c N ω x - sphericalMCProb z L g v c N ω xBar| ≤
          ε / 3 := by
        rw [sphericalMCProb_apply, sphericalMCProb_apply, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), ← Finset.sum_sub_distrib]
        calc ((N : ℝ))⁻¹ * |∑ i ∈ Finset.range N,
              (radialProb z L g (c i ω) x (v i ω) - radialProb z L g (c i ω) xBar (v i ω))|
            ≤ ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
                |radialProb z L g (c i ω) x (v i ω) - radialProb z L g (c i ω) xBar (v i ω)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ ≤ ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
                Δ₁ xBar (k_of' xBar) (v i ω, c i ω) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦
                  hΔ₁_sup hxBarX (k_of' xBar) (p := (v i ω, c i ω)) (hgood i) hx_closed)
                (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ ≤ ε / 3 := h3
      have hsplit : sphericalMCProb z L g v c N ω x - probFun ν z L g x =
          (sphericalMCProb z L g v c N ω x - sphericalMCProb z L g v c N ω xBar) +
            ((sphericalMCProb z L g v c N ω xBar - probFun ν z L g xBar) +
              (probFun ν z L g xBar - probFun ν z L g x)) := by ring
      rw [hsplit]
      calc |(sphericalMCProb z L g v c N ω x - sphericalMCProb z L g v c N ω xBar) +
            ((sphericalMCProb z L g v c N ω xBar - probFun ν z L g xBar) +
              (probFun ν z L g xBar - probFun ν z L g x))|
          ≤ |sphericalMCProb z L g v c N ω x - sphericalMCProb z L g v c N ω xBar| +
              |(sphericalMCProb z L g v c N ω xBar - probFun ν z L g xBar) +
                (probFun ν z L g xBar - probFun ν z L g x)| := abs_add_le _ _
        _ ≤ |sphericalMCProb z L g v c N ω x - sphericalMCProb z L g v c N ω xBar| +
              (|sphericalMCProb z L g v c N ω xBar - probFun ν z L g xBar| +
                |probFun ν z L g xBar - probFun ν z L g x|) := by gcongr; exact abs_add_le _ _
        _ ≤ ε / 3 + (ε / 3 + ε / 3) := by linarith
        _ = ε := by ring
    · filter_upwards [hev_all] with N hN x hxX
      obtain ⟨xBar, hxBarF, hx_ball⟩ := Set.mem_iUnion₂.mp (hX_sub_F hxX)
      have hxBarX : xBar ∈ X := hFX hxBarF
      have hk_eq : k_of' xBar = k_of xBar hxBarX := by simp only [k_of', hxBarX, ↓reduceDIte]
      obtain ⟨_, h1, _, h4⟩ := hN xBar hxBarF
      have hx_closed : x ∈ Metric.closedBall xBar (r (k_of' xBar)) :=
        Metric.ball_subset_closedBall hx_ball
      have hdist_η₂ : dist x xBar < η₂ :=
        (Metric.mem_ball.mp hx_ball).trans
          ((hk_eq ▸ hk_r xBar hxBarX).trans_le (min_le_right _ _))
      have h2 : ‖gradient (probFun ν z L g) xBar - gradient (probFun ν z L g) x‖ ≤ ε / 3 := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact (hunif_grad x hxX xBar hxBarX hdist_η₂).le
      have hosc : ‖sphericalMCGrad z L g v c N ω x - sphericalMCGrad z L g v c N ω xBar‖ ≤
          ε / 3 := by
        rw [sphericalMCGrad_apply, sphericalMCGrad_apply, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), ← Finset.sum_sub_distrib]
        calc ((N : ℝ))⁻¹ * ‖∑ i ∈ Finset.range N,
              (radialProbGrad z L g (c i ω) x (v i ω) - radialProbGrad z L g (c i ω) xBar (v i ω))‖
            ≤ ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
                ‖radialProbGrad z L g (c i ω) x (v i ω) -
                  radialProbGrad z L g (c i ω) xBar (v i ω)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _)
                (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ ≤ ((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N,
                Δ₂ xBar (k_of' xBar) (v i ω, c i ω) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦
                  hΔ₂_sup hxBarX (k_of' xBar) (p := (v i ω, c i ω)) (hgood i) hx_closed)
                (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ ≤ ε / 3 := h4
      have hsplit : sphericalMCGrad z L g v c N ω x - gradient (probFun ν z L g) x =
          (sphericalMCGrad z L g v c N ω x - sphericalMCGrad z L g v c N ω xBar) +
            ((sphericalMCGrad z L g v c N ω xBar - gradient (probFun ν z L g) xBar) +
              (gradient (probFun ν z L g) xBar - gradient (probFun ν z L g) x)) := by abel
      rw [hsplit]
      calc ‖(sphericalMCGrad z L g v c N ω x - sphericalMCGrad z L g v c N ω xBar) +
            ((sphericalMCGrad z L g v c N ω xBar - gradient (probFun ν z L g) xBar) +
              (gradient (probFun ν z L g) xBar - gradient (probFun ν z L g) x))‖
          ≤ ‖sphericalMCGrad z L g v c N ω x - sphericalMCGrad z L g v c N ω xBar‖ +
              ‖(sphericalMCGrad z L g v c N ω xBar - gradient (probFun ν z L g) xBar) +
                (gradient (probFun ν z L g) xBar - gradient (probFun ν z L g) x)‖ :=
            norm_add_le _ _
        _ ≤ ‖sphericalMCGrad z L g v c N ω x - sphericalMCGrad z L g v c N ω xBar‖ +
              (‖sphericalMCGrad z L g v c N ω xBar - gradient (probFun ν z L g) xBar‖ +
                ‖gradient (probFun ν z L g) xBar - gradient (probFun ν z L g) x‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ ε / 3 + (ε / 3 + ε / 3) := by linarith
        _ = ε := by ring
  filter_upwards [ae_all_iff.mpr h_unif_seq] with ω hω
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨m_eps, hm_eps⟩ := exists_nat_one_div_lt hε
    filter_upwards [(hω m_eps).1] with N hN x hx
    exact (hN x hx).trans hm_eps.le
  · obtain ⟨m_eps, hm_eps⟩ := exists_nat_one_div_lt hε
    filter_upwards [(hω m_eps).2] with N hN x hx
    exact (hN x hx).trans hm_eps.le

end UniformSLLN

/-! ### 3. Corollary 1 (`\label{prop:erroresnormales}`) and Corollary 2 -/

section Asymptotics

variable {n m : ℕ} {C : Type*}

/-- Asymptotic variance `σ_x^2 = ∫_{S^{m-1} × C} e_c(x, v)^2 d(ν_Θ ⊗ ν) - Φ(x)^2`
of the spherical-radial probability estimator `\eqref{prop:erroresnormales}`. -/
def sphericalAsympVar [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C, (radialProb z L g p.2 x p.1) ^ 2
    ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) -
    (probFun ν z L g x) ^ 2

/-- Definitional unfolding of `sphericalAsympVar`. -/
theorem sphericalAsympVar_def [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalAsympVar ν z L g x =
      (∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C, (radialProb z L g p.2 x p.1) ^ 2
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) -
        (probFun ν z L g x) ^ 2 := by
  rw [sphericalAsympVar]

/-- Evaluation formula for `sphericalAsympVar`. -/
@[simp, grind =]
theorem sphericalAsympVar_apply [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalAsympVar ν z L g x =
      (∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C, (radialProb z L g p.2 x p.1) ^ 2
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) -
        (probFun ν z L g x) ^ 2 := by
  rw [sphericalAsympVar]

/-- Asymptotic covariance matrix
`Σ_x^2 = ∫_{S^{m-1} × C} ∇_x e_c(x, v) ∇_x e_c(x, v)ᵀ d(ν_Θ ⊗ ν) - ∇Φ(x) ∇Φ(x)ᵀ`
of the spherical-radial gradient estimator `\eqref{prop:erroresnormales}`. -/
def sphericalAsympCov [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C,
    Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
      (radialProbGrad z L g p.2 x p.1).ofLp
    ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) -
    Matrix.vecMulVec (gradient (probFun ν z L g) x).ofLp
      (gradient (probFun ν z L g) x).ofLp

/-- Definitional unfolding of `sphericalAsympCov`. -/
theorem sphericalAsympCov_def [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalAsympCov ν z L g x =
      (∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C,
        Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
          (radialProbGrad z L g p.2 x p.1).ofLp
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) -
        Matrix.vecMulVec (gradient (probFun ν z L g) x).ofLp
          (gradient (probFun ν z L g) x).ofLp := by
  rw [sphericalAsympCov]

/-- Evaluation formula for `sphericalAsympCov`. -/
@[simp, grind =]
theorem sphericalAsympCov_apply [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphericalAsympCov ν z L g x =
      (∫ p : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C,
        Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
          (radialProbGrad z L g p.2 x p.1).ofLp
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν)) -
        Matrix.vecMulVec (gradient (probFun ν z L g) x).ofLp
          (gradient (probFun ν z L g) x).ofLp := by
  rw [sphericalAsympCov]

private lemma tendstoInDistribution_congr_ae_seq {ι E Ω : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    {X Y : ι → Ω → E} {Z : Ω' → E} (hXY : ∀ i, X i =ᵐ[P] Y i)
    (h : TendstoInDistribution X l Z (fun _ ↦ P) P') :
    TendstoInDistribution Y l Z (fun _ ↦ P) P' := by
  refine ⟨fun i ↦ (h.forall_aemeasurable i).congr (hXY i), h.aemeasurable_limit, ?_⟩
  have heq : (fun i ↦ (⟨P.map (Y i), inferInstance⟩ : ProbabilityMeasure E)) =
      fun i ↦ ⟨P.map (X i), inferInstance⟩ := by
    ext1 i
    exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr (hXY i).symm)
  rw [heq]
  exact h.tendsto

/-- **Corollary 1 (`\label{prop:erroresnormales}` — Asymptotic Normality)**:
Under the hypotheses of Theorem 2, for every `x ∈ X`, `σ_x^2 ≥ 0`, `Σ_x^2` is symmetric positive
semidefinite, `√N (Φ_N(x) - Φ(x)) →_d N(0, σ_x^2)`, and `√N (∇Φ_N(x) - ∇Φ(x)) →_d N(0, Σ_x^2)`. -/
theorem corollary1_asymptotic_normality [NeZero m] [MeasurableSpace C] {ν : Measure C}
    [IsProbabilityMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L)
    (hη : BoundedMixtureParams z L)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hsl : ∀ x ∈ X, IsUniformSlaterAt ν z g x)
    (hexp : ∀ x ∈ X, HasExpGrowthAt g x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1} {c : ℕ → Ω → C}
    (hindep : iIndepFun (fun i ω ↦ (v i ω, c i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (v i ω, c i ω))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν) P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    0 ≤ sphericalAsympVar ν z L g x ∧
      (sphericalAsympCov ν z L g x).PosSemidef ∧
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ Real.sqrt N * (sphericalMCProb z L g v c N ω x - probFun ν z L g x))
        Filter.atTop id (fun _ ↦ P)
        (gaussianReal 0 (Real.toNNReal (sphericalAsympVar ν z L g x))) ∧
      TendstoInDistribution
        (fun (N : ℕ) ω ↦ Real.sqrt N •
          (sphericalMCGrad z L g v c N ω x - gradient (probFun ν z L g) x))
        Filter.atTop id (fun _ ↦ P) (multivariateGaussian 0 (sphericalAsympCov ν z L g x)) := by
  classical
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  let μ := μs.prod ν
  let P_sp := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C
  have hgx_meas : Measurable (g x) :=
    (hg.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  let φ : P_sp → ℝ := fun p ↦ radialProb z L g p.2 x p.1
  have hφ_meas : Measurable φ := measurable_radialProb_prod hz hL hgx_meas
  have hφ_Lp : MemLp φ 2 μ :=
    (memLp_top_of_bound hφ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialProb_nonneg z L g p.2 x p.1)]
      exact radialProb_le_one z L g p.2 x p.1)).mono_exponent (by norm_num)
  let Y : ℕ → Ω → ℝ := fun i ω ↦ φ (v i ω, c i ω)
  have hlaw_μ : ∀ i, HasLaw (fun ω ↦ (v i ω, c i ω)) μ P := hlaw
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ p ↦ φ p) (fun _ ↦ hφ_meas)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (⟨(hlaw_μ i).aemeasurable, (hlaw_μ 0).aemeasurable,
      (hlaw_μ i).map_eq.trans (hlaw_μ 0).map_eq.symm⟩ :
      IdentDistrib (fun ω ↦ (v i ω, c i ω)) (fun ω ↦ (v 0 ω, c 0 ω)) P P).comp hφ_meas
  have hY0_Lp : MemLp (Y 0) 2 P :=
    (memLp_map_measure_iff hφ_meas.aestronglyMeasurable (hlaw_μ 0).aemeasurable).mp
      ((hlaw_μ 0).map_eq.symm ▸ hφ_Lp)
  have hY0_mean : ∫ ω, Y 0 ω ∂P = probFun ν z L g x := by
    have h1 : ∫ p, φ p ∂μ = ∫ ω, Y 0 ω ∂P := by
      rw [← (hlaw_μ 0).map_eq, integral_map (hlaw_μ 0).aemeasurable hφ_meas.aestronglyMeasurable]
    exact h1.symm.trans (probFun_eq_integral_prod_radialProb hz hL hgx_meas).symm
  have hY0_sq : ∫ ω, (Y 0 ω) ^ 2 ∂P = ∫ p, (radialProb z L g p.2 x p.1) ^ 2 ∂μ := by
    have h1 : ∫ p, φ p ^ 2 ∂μ = ∫ ω, (Y 0 ω) ^ 2 ∂P := by
      rw [← (hlaw_μ 0).map_eq, integral_map (hlaw_μ 0).aemeasurable
        (hφ_meas.pow_const 2).aestronglyMeasurable]
    exact h1.symm
  have hvar_eq : Var[Y 0; P] = sphericalAsympVar ν z L g x := by
    rw [variance_eq_sub hY0_Lp]
    change ∫ ω, (Y 0 ω) ^ 2 ∂P - (∫ ω, Y 0 ω ∂P) ^ 2 = sphericalAsympVar ν z L g x
    rw [hY0_sq, hY0_mean, sphericalAsympVar_apply]
  have hvar_nn : 0 ≤ sphericalAsympVar ν z L g x := hvar_eq ▸ variance_nonneg (Y 0) P
  have hv_nnreal : Var[Y 0; P].toNNReal = Real.toNNReal (sphericalAsympVar ν z L g x) := by
    rw [hvar_eq]
  have hclt_scalar := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 Var[Y 0; P].toNNReal) (Y := id) HasLaw.id hY0_Lp hY_indep hY_ident
  have hpt_scalar :
      (fun (N : ℕ) ω ↦ (√(N : ℝ))⁻¹ * (∑ i ∈ Finset.range N, Y i ω - (N : ℝ) * ∫ ω', Y 0 ω' ∂P)) =
      fun (N : ℕ) ω ↦ Real.sqrt N * (sphericalMCProb z L g v c N ω x - probFun ν z L g x) := by
    ext N ω
    rw [hY0_mean, sphericalMCProb_apply]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
      have hsq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      calc (√(N : ℝ))⁻¹ * (∑ i ∈ Finset.range N, Y i ω - (N : ℝ) * probFun ν z L g x)
          = (√(N : ℝ))⁻¹ * (∑ i ∈ Finset.range N, Y i ω -
              (Real.sqrt N * Real.sqrt N) * probFun ν z L g x) := by rw [hsq]
        _ = Real.sqrt N * (((Real.sqrt N * Real.sqrt N))⁻¹ * ∑ i ∈ Finset.range N, Y i ω -
              probFun ν z L g x) := by field_simp [hsq_ne]
        _ = Real.sqrt N * (((N : ℝ))⁻¹ * ∑ i ∈ Finset.range N, Y i ω - probFun ν z L g x) := by
              rw [hsq]
  rw [hpt_scalar, hv_nnreal] at hclt_scalar
  obtain ⟨ε₁, hε₁, C_sl, κ₀, hκ₀, hC_meas, hC_null, hsl_Csl, _, _, h_bound⟩ :=
    theorem01 hη hg hg_cvx (hsl x hx) (hexp x hx)
  obtain ⟨ε₂, hε₂, _, _, _, _, _, hgrad_prob, _⟩ :=
    theorem1_probFun_gradient hz hL hη hg hg_cvx (hsl x hx) (hexp x hx)
  have hx_ball₁ : x ∈ ball x ε₁ := Metric.mem_ball_self hε₁
  have hx_ball₂ : x ∈ ball x ε₂ := Metric.mem_ball_self hε₂
  have hS_null : μ {p : P_sp | p.2 ∈ C_sl}ᶜ = 0 := by
    have heq : {p : P_sp | p.2 ∈ C_sl}ᶜ = (Set.univ : Set _) ×ˢ C_slᶜ := by
      ext ⟨v₀, c₀⟩
      change ¬ c₀ ∈ C_sl ↔ v₀ ∈ Set.univ ∧ c₀ ∈ C_slᶜ
      simp
    rw [heq, Measure.prod_prod, hC_null, mul_zero]
  have hS_ae : ∀ᵐ p ∂μ, p.2 ∈ C_sl := by rwa [ae_iff]
  have h_sample_good : ∀ᵐ ω ∂P, ∀ i : ℕ, c i ω ∈ C_sl :=
    ae_forall_snd_mem_of_null hlaw_μ hC_meas hC_null
  let ψ : P_sp → EuclideanSpace ℝ (Fin n) := fun p ↦
    if p.2 ∈ C_sl then radialProbGrad z L g p.2 x p.1 else 0
  have hψ_meas : Measurable ψ :=
    measurable_radialProbGrad_prod_ite hz hL hg hg_cvx hC_meas (hsl_Csl x hx_ball₁)
  have hψ_Lp : MemLp ψ 2 μ :=
    (memLp_top_of_bound hψ_meas.aestronglyMeasurable κ₀
      (Filter.Eventually.of_forall fun p ↦ h_bound x hx_ball₁ p.1 p.2)).mono_exponent
      (by norm_num)
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦ ψ (v i ω, c i ω)
  have hW_indep : iIndepFun W P := hindep.comp (fun _ p ↦ ψ p) (fun _ ↦ hψ_meas)
  have hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i ↦
    (⟨(hlaw_μ i).aemeasurable, (hlaw_μ 0).aemeasurable,
      (hlaw_μ i).map_eq.trans (hlaw_μ 0).map_eq.symm⟩ :
      IdentDistrib (fun ω ↦ (v i ω, c i ω)) (fun ω ↦ (v 0 ω, c 0 ω)) P P).comp hψ_meas
  have hW0_Lp : MemLp (W 0) 2 P :=
    (memLp_map_measure_iff hψ_meas.aestronglyMeasurable (hlaw_μ 0).aemeasurable).mp
      ((hlaw_μ 0).map_eq.symm ▸ hψ_Lp)
  have hψ_mean : ∫ p, ψ p ∂μ = gradient (probFun ν z L g) x := by
    rw [hgrad_prob x hx_ball₂]
    refine integral_congr_ae ?_
    filter_upwards [hS_ae] with p hc
    exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
  have hW0_mean : ∫ ω, W 0 ω ∂P = gradient (probFun ν z L g) x := by
    have h1 : ∫ p, ψ p ∂μ = ∫ ω, W 0 ω ∂P := by
      rw [← (hlaw_μ 0).map_eq, integral_map (hlaw_μ 0).aemeasurable hψ_meas.aestronglyMeasurable]
    exact h1.symm.trans hψ_mean
  have hcov_eq : TauCeti.covMatrix (P.map (W 0)) = sphericalAsympCov ν z L g x := by
    ext a b
    rw [covMatrix_map_apply hW0_Lp a b]
    have hcov_map : cov[fun ω ↦ W 0 ω a, fun ω ↦ W 0 ω b; P] =
        cov[fun p : P_sp ↦ ψ p a, fun p : P_sp ↦ ψ p b; μ] := by
      have ha_meas : Measurable (fun p : P_sp ↦ ψ p a) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable).comp hψ_meas
      have hb_meas : Measurable (fun p : P_sp ↦ ψ p b) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable).comp hψ_meas
      rw [← (hlaw_μ 0).map_eq,
        covariance_map_fun ha_meas.aestronglyMeasurable hb_meas.aestronglyMeasurable
          (hlaw_μ 0).aemeasurable]
    have hψ_coord_Lp : ∀ i : Fin n, MemLp (fun p : P_sp ↦ ψ p i) 2 μ := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hψ_Lp
    have hmean_coord : ∀ i : Fin n, ∫ p, ψ p i ∂μ = (gradient (probFun ν z L g) x) i := fun i ↦ by
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (hψ_Lp.integrable one_le_two)
      calc ∫ p, ψ p i ∂μ = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ p, ψ p ∂μ) := hcomm
        _ = (gradient (probFun ν z L g) x) i := by rw [hψ_mean]; rfl
    have hint_entry : ∀ i j : Fin n,
        Integrable (fun p : P_sp ↦
          (Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
            (radialProbGrad z L g p.2 x p.1).ofLp) i j) μ := fun i j ↦ by
      have h_ae : (fun p : P_sp ↦ ψ p i * ψ p j) =ᵐ[μ]
          fun p : P_sp ↦ (Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
            (radialProbGrad z L g p.2 x p.1).ofLp) i j := by
        filter_upwards [hS_ae] with p hc
        have hψp : ψ p = radialProbGrad z L g p.2 x p.1 := ite_eq_left_iff.mpr fun h ↦ absurd hc h
        rw [hψp]
        rfl
      exact ((hψ_coord_Lp i).integrable_mul (hψ_coord_Lp j)).congr h_ae
    have hexp_mat : (fun p : P_sp ↦
        Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
          (radialProbGrad z L g p.2 x p.1).ofLp) =
        fun p ↦ ∑ i : Fin n, ∑ j : Fin n,
          (Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
            (radialProbGrad z L g p.2 x p.1).ofLp i j) • Matrix.single i j (1 : ℝ) := by
      ext p i j
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    have hentry_eq : ∫ p, ψ p a * ψ p b ∂μ =
        (∫ p, Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
          (radialProbGrad z L g p.2 x p.1).ofLp ∂μ) a b := by
      have h_ae : (fun p : P_sp ↦ ψ p a * ψ p b) =ᵐ[μ]
          fun p : P_sp ↦ (Matrix.vecMulVec (radialProbGrad z L g p.2 x p.1).ofLp
            (radialProbGrad z L g p.2 x p.1).ofLp) a b := by
        filter_upwards [hS_ae] with p hc
        have hψp : ψ p = radialProbGrad z L g p.2 x p.1 := ite_eq_left_iff.mpr fun h ↦ absurd hc h
        rw [hψp]
        rfl
      rw [integral_congr_ae h_ae, hexp_mat,
        integral_finsetSum Finset.univ (fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            (hint_entry i j).smul_const (Matrix.single i j (1 : ℝ)))]
      simp only [integral_finsetSum Finset.univ
        (fun j _ ↦ (hint_entry _ j).smul_const (Matrix.single _ j (1 : ℝ))),
        integral_smul_const]
      rw [Matrix.sum_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp [ite_and]
      rfl
    rw [hcov_map, covariance_eq_sub (hψ_coord_Lp a) (hψ_coord_Lp b)]
    simp only [Pi.mul_apply]
    rw [hentry_eq, hmean_coord a, hmean_coord b, sphericalAsympCov_apply]
    rfl
  have hcov_psd : (sphericalAsympCov ν z L g x).PosSemidef :=
    hcov_eq ▸ posSemidef_covMatrix_map hW0_Lp
  have hclt_vec := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (TauCeti.covMatrix (P.map (W 0)))) (Z := id)
    hW_indep hW_ident hW0_Lp HasLaw.id
  rw [hcov_eq] at hclt_vec
  have hae_vec : ∀ N : ℕ,
      (fun ω ↦ (√(N : ℝ))⁻¹ • (∑ i ∈ Finset.range N, W i ω - (N : ℝ) • ∫ ω', W 0 ω' ∂P)) =ᵐ[P]
      fun ω ↦ Real.sqrt N •
        (sphericalMCGrad z L g v c N ω x - gradient (probFun ν z L g) x) := by
    intro N
    filter_upwards [h_sample_good] with ω hgood
    rw [hW0_mean, sphericalMCGrad_apply]
    have hsum_eq : ∑ i ∈ Finset.range N, W i ω =
        ∑ i ∈ Finset.range N, radialProbGrad z L g (c i ω) x (v i ω) :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hgood i) h
    rw [hsum_eq]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
      have hsq_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      congr 1
      · congr 1
        calc (√(N : ℝ))⁻¹ = Real.sqrt N * (Real.sqrt N * Real.sqrt N)⁻¹ := by field_simp [hsq_ne]
          _ = Real.sqrt N * ((N : ℝ))⁻¹ := by rw [hsq]
      · congr 1
        calc (√(N : ℝ))⁻¹ * (N : ℝ) = (√(N : ℝ))⁻¹ * (Real.sqrt N * Real.sqrt N) := by rw [hsq]
          _ = Real.sqrt N := by field_simp [hsq_ne]
  exact ⟨hvar_nn, hcov_psd, hclt_scalar, tendstoInDistribution_congr_ae_seq hae_vec hclt_vec⟩

/-- **Corollary 2 (Convergence in Probability)**:
Under the hypotheses of Theorem 2, for every `x ∈ X`, `Φ_N(x) →_P Φ(x)` and
`∇Φ_N(x) →_P ∇Φ(x)` as `N → ∞`. -/
theorem corollary2_tendstoInMeasure [NeZero m] [MeasurableSpace C] {ν : Measure C}
    [IsProbabilityMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L)
    (hη : BoundedMixtureParams z L)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hg_cvx : ∀ y, ConvexOn ℝ Set.univ (g y))
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hsl : ∀ x ∈ X, IsUniformSlaterAt ν z g x)
    (hexp : ∀ x ∈ X, HasExpGrowthAt g x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin m)) 1} {c : ℕ → Ω → C}
    (hindep : iIndepFun (fun i ω ↦ (v i ω, c i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (v i ω, c i ω))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).prod ν) P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    TendstoInMeasure P (fun N ω ↦ sphericalMCProb z L g v c N ω x) Filter.atTop
      (fun _ ↦ probFun ν z L g x) ∧
    TendstoInMeasure P (fun N ω ↦ sphericalMCGrad z L g v c N ω x) Filter.atTop
      (fun _ ↦ gradient (probFun ν z L g) x) := by
  obtain ⟨_, _, hclt_scalar, hclt_vec⟩ :=
    corollary1_asymptotic_normality hz hL hη hg hg_cvx hsl hexp hindep hlaw hx
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt N) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hclt_scalar_smul : TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt N • (sphericalMCProb z L g v c N ω x - probFun ν z L g x))
      Filter.atTop id (fun _ ↦ P)
      (gaussianReal 0 (Real.toNNReal (sphericalAsympVar ν z L g x))) := by
    simpa only [smul_eq_mul] using hclt_scalar
  refine ⟨?_, ?_⟩
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    exact tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hsqrt_top
      hclt_scalar_smul hε
  · rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    exact tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hsqrt_top hclt_vec hε

end Asymptotics

/-! ### 4. Variance Comparison (`\tilde{σ}_x^2 ≥ σ_x^2`) -/

section VarianceComparison

variable {n m : ℕ} {C : Type*}

/-- Asymptotic variance `\tilde{σ}_x^2 = Φ(x) - Φ(x)^2` of the naive indicator Monte Carlo
estimator `\tilde{Φ}_N(x)`. -/
def naiveAsympVar [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  probFun ν z L g x - (probFun ν z L g x) ^ 2

/-- Definitional unfolding of `naiveAsympVar`. -/
theorem naiveAsympVar_def [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    naiveAsympVar ν z L g x = probFun ν z L g x - (probFun ν z L g x) ^ 2 := by
  rw [naiveAsympVar]

/-- Evaluation formula for `naiveAsympVar`. -/
@[simp, grind =]
theorem naiveAsympVar_apply [MeasurableSpace C] (ν : Measure C)
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    naiveAsympVar ν z L g x = probFun ν z L g x - (probFun ν z L g x) ^ 2 := by
  rw [naiveAsympVar]

/-- Nonnegativity of `naiveAsympVar` for a probability mixing measure `ν`. -/
theorem naiveAsympVar_nonneg [MeasurableSpace C] (ν : Measure C) [IsProbabilityMeasure ν]
    (z : C → EuclideanSpace ℝ (Fin m)) (L : C → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ naiveAsympVar ν z L g x := by
  rw [naiveAsympVar_apply]
  have h0 : 0 ≤ probFun ν z L g x := probFun_nonneg ν z L g x
  have h1 : probFun ν z L g x ≤ 1 := probFun_le_one ν z L g x
  nlinarith

/-- **Asymptotic variance reduction (`σ_x^2 ≤ \tilde{σ}_x^2`)**:
Because `0 ≤ e_c(x, v) ≤ 1` pointwise on `S^{m-1} × C`, we have `e_c(x, v)^2 ≤ e_c(x, v)`, so the
spherical-radial Monte Carlo estimator `Φ_N(x)` has asymptotic variance no larger than the naive
indicator Monte Carlo estimator `\tilde{Φ}_N(x)`. -/
theorem sphericalAsympVar_le_naiveAsympVar [NeZero m] [MeasurableSpace C] {ν : Measure C}
    [IsProbabilityMeasure ν]
    {z : C → EuclideanSpace ℝ (Fin m)} {L : C → Matrix (Fin m) (Fin m) ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hz : Measurable z) (hL : Measurable L)
    {x : EuclideanSpace ℝ (Fin n)} (hgx : Measurable (g x)) :
    sphericalAsympVar ν z L g x ≤ naiveAsympVar ν z L g x := by
  let μs := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  let μ := μs.prod ν
  let P_sp := sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × C
  have hmeas : Measurable (fun p : P_sp ↦ radialProb z L g p.2 x p.1) :=
    measurable_radialProb_prod hz hL hgx
  have hint1 : Integrable (fun p : P_sp ↦ radialProb z L g p.2 x p.1) μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialProb_nonneg z L g p.2 x p.1)]
      exact radialProb_le_one z L g p.2 x p.1)
  have hint2 : Integrable (fun p : P_sp ↦ (radialProb z L g p.2 x p.1) ^ 2) μ :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        have h0 : 0 ≤ radialProb z L g p.2 x p.1 := radialProb_nonneg z L g p.2 x p.1
        have h1 : radialProb z L g p.2 x p.1 ≤ 1 := radialProb_le_one z L g p.2 x p.1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith)
  have h_int_le : (∫ p : P_sp, (radialProb z L g p.2 x p.1) ^ 2 ∂μ) ≤ probFun ν z L g x := by
    rw [probFun_eq_integral_prod_radialProb hz hL hgx]
    refine integral_mono hint2 hint1 fun p ↦ ?_
    have h0 : 0 ≤ radialProb z L g p.2 x p.1 := radialProb_nonneg z L g p.2 x p.1
    have h1 : radialProb z L g p.2 x p.1 ≤ 1 := radialProb_le_one z L g p.2 x p.1
    nlinarith
  rw [sphericalAsympVar_apply, naiveAsympVar_apply]
  linarith

end VarianceComparison

end Papers.arxiv_2411_02721
