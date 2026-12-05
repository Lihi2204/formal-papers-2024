module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.ExampleCGE
public import Papers.arxiv_2410_11471.MomentBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Girsanov Transform Estimator, MSE Identity, and Numerical Examples 5.2–5.3

Formalization of Section 2.2 (Girsanov transform estimator `\label{eq:girsanov_transform}`) and
Section 5 (MSE identity `\label{eq:mc_mse}` and Examples 5.2–5.3) from Badolle–Gupta–Khammash
(`arXiv:2410.11471`, `main.tex`) under standard Lean axioms:

1. **Girsanov Transform (GT) estimator (`eq:girsanov_transform`)**:
   `girsanovLogRateFirstDeriv`, `girsanovLogRateSecondDeriv`, `girsanovFirstOrderScore`,
   `girsanovSecondOrderScore`, `girsanovSecondOrderEstimator`, logarithmic-derivative
   identities when $\lambda_k(x, \theta) \ne 0$, and the zero-propensity singularity witness
   `girsanov_zero_propensity_singularity` showing non-differentiability of $\log \lambda_0$ at
   $\theta = (0, 1, 1, 1)$ while `cgeNet.secondOrderPathFunctional` remains well-defined and
   integrable.
2. **Monte Carlo MSE and variance-adjusted cost (`eq:mc_mse`)**:
   `mcMSE`, `avgSimTimePerSample`, `varianceAdjustedCost`, and `mcMSE_eq_varianceAdjustedCost_div`.
3. **Example 5.2: Genetic toggle switch (`eq:ts`, Figure 5)**:
   `tsNet`, `tsParam`, `tsInit`, `tsObs`, `tsNet_positiveDriftSet`, pointwise Dynkin drift on the
   positive orthant (`tsNet_satisfiesPropensityDynkinAt_posOrthant`), uniform Dynkin and $C^3$
   regularity on positive parameter boxes (`tsNet_satisfiesPropensityDynkinOn_posBox`,
   `tsNet_satisfiesPropensityDynkinOn_paramBox`, `tsNet_satisfiesPropensityRegularityOn_paramBox`),
   nominal witness `ts_nominal_nonvacuity`, and exact species/parameter swap symmetry
   (`tsNet_species_param_symmetry`).
4. **Example 5.3: Antithetic integral controller (Figure 6)**:
   `aicNet`, `aicParam`, `aicInit`, `aicObs1`, `aicObs2`, `aicNet_positiveDriftSet` (excluding the
   quadratic annihilation reaction $k = 5$), `aicNet_satisfiesPropensityDynkinOn_posBox`,
   `aicNet_satisfiesPropensityRegularityOn_posBox`, `aic_nominal_nonvacuity`, exact controller
   difference generator `aicNet_srnGenerator_controllerDiff`, stationary mean
   `aic_stationary_mean_eq` ($\theta_7 / \theta_5$), and `aic_stationary_mean_literal_ne`.

## Source correspondence

* `main.tex`:
  * Section 2.2 (`\label{eq:girsanov_transform}`, lines 178–188): Girsanov estimator and
    mass-action singularity at $\theta_i = 0$.
  * Section 5 (`\label{eq:mc_mse}`, lines 822–831): Monte Carlo MSE and $\mathcal{M}$.
  * Section 5, Example 5.2 (`\label{eq:ts}`, lines 850–865; Figure 5, lines 930–967).
  * Section 5, Example 5.3 (lines 866–888; Figure 6, lines 971–1008).

## Source notes

* `main.tex:887`: for Example 5.3 with $f(x) = x_2$, the stationary mean from the controller
  difference $g(x) = x_3 - x_4$ is $\theta_7 / \theta_5$ ($5$ at nominal parameters), not
  $\theta_5 / \theta_7$ ($1/5$) as written literally (`aic_stationary_mean_eq`,
  `aic_stationary_mean_literal_ne`).
* `main.tex:859-864` and `main.tex:1006`: `main.tex:864` writes $\lambda_1, \lambda_2$ and
  $\theta_4, \theta_8$ for mutual inhibition and constitutive expression instead of
  $\lambda_1, \lambda_3$ and $\theta_4, \theta_9$, and the Figure 6 caption (`main.tex:1006`)
  repeats the 10-parameter toggle switch values rather than the 7-parameter AIC values from
  line 887.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2410_11471

private lemma coord_le_stateNorm' {N : ℕ} (x : Fin N → ℕ) (c : Fin N) :
    (x c : ℝ) ≤ (stateNorm x : ℝ) := by
  rw [stateNorm_apply, Nat.cast_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ c)

private lemma hasPolyGrowth_coord' {N : ℕ} (c : Fin N) :
    HasPolyGrowth (fun x : Fin N → ℕ ↦ (x c : ℝ)) := by
  rw [hasPolyGrowth_iff]
  refine ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_one, one_mul]
  linarith [coord_le_stateNorm' x c]

private lemma partialDeriv_coord_line {d : ℕ} (θ : Fin d → ℝ) (i m : Fin d) :
    ∀ s : ℝ, (θ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) m =
      θ m + s * (if i = m then (1 : ℝ) else 0) := fun s ↦ by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : i = m
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma hasDerivAt_coord_line {d : ℕ} (θ : Fin d → ℝ) (i m : Fin d) :
    HasDerivAt (fun s : ℝ ↦ (θ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) m)
      (if i = m then (1 : ℝ) else 0) 0 := by
  rw [funext (partialDeriv_coord_line θ i m)]
  exact (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add (θ m)).congr_deriv (by ring)

private lemma partialDeriv_mul_coord' {d : ℕ} (i m : Fin d) (c : ℝ) (ξ : Fin d → ℝ) :
    partialDeriv i (fun v : Fin d → ℝ ↦ v m * c) ξ = if i = m then c else 0 := by
  rw [partialDeriv_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) m * c)
      ((if i = m then (1 : ℝ) else 0) * c) 0 :=
    (hasDerivAt_coord_line ξ i m).mul_const c
  rw [hd.deriv]; split_ifs <;> simp

private lemma isOpen_posOrthant (d : ℕ) : IsOpen {ξ : Fin d → ℝ | ∀ m, 0 < ξ m} := by
  rw [show {ξ : Fin d → ℝ | ∀ m, 0 < ξ m} = ⋂ m : Fin d, {ξ : Fin d → ℝ | 0 < ξ m} by ext; simp]
  exact isOpen_iInter_of_finite fun m ↦ isOpen_lt continuous_const (continuous_apply m)

private lemma abs_kd_le_one {d : ℕ} (i m : Fin d) : |if i = m then (1 : ℝ) else 0| ≤ 1 := by
  split_ifs <;> norm_num

private lemma forall_fin4' {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : Fin 4, P k := fun k ↦ by fin_cases k <;> assumption

private lemma forall_fin7' {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ k : Fin 7, P k := fun k ↦ by fin_cases k <;> assumption

/-! ### 1. Section 2.2: Girsanov Transform Estimator and Zero-Propensity Singularity -/

section Girsanov

variable {N M d : ℕ}

/-- First-order logarithmic propensity derivative
$\frac{\partial \log \lambda_k}{\partial \theta_i}(x, \theta) =
\frac{\partial_{\theta_i} \lambda_k(x, \theta)}{\lambda_k(x, \theta)}$. -/
def girsanovLogRateFirstDeriv (net : ReactionNetwork N M d) (i : Fin d) (k : Fin M)
    (x : Fin N → ℕ) (θ : Fin d → ℝ) : ℝ :=
  partialDeriv i (net.propensity k x) θ / net.propensity k x θ

theorem girsanovLogRateFirstDeriv_def (net : ReactionNetwork N M d) (i : Fin d) (k : Fin M)
    (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    girsanovLogRateFirstDeriv net i k x θ =
      partialDeriv i (net.propensity k x) θ / net.propensity k x θ := by rfl
@[simp, grind =] theorem girsanovLogRateFirstDeriv_apply (net : ReactionNetwork N M d)
    (i : Fin d) (k : Fin M) (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    girsanovLogRateFirstDeriv net i k x θ =
      partialDeriv i (net.propensity k x) θ / net.propensity k x θ := by rfl

/-- Second-order logarithmic propensity derivative
$\frac{\partial^2 \log \lambda_k}{\partial \theta_i \partial \theta_j}(x, \theta) =
\frac{\partial_{i,j}^2 \lambda_k \cdot \lambda_k - \partial_i \lambda_k \, \partial_j \lambda_k}
{\lambda_k^2}$. -/
def girsanovLogRateSecondDeriv (net : ReactionNetwork N M d) (i j : Fin d) (k : Fin M)
    (x : Fin N → ℕ) (θ : Fin d → ℝ) : ℝ :=
  (partialDeriv2 i j (net.propensity k x) θ * net.propensity k x θ -
      partialDeriv i (net.propensity k x) θ * partialDeriv j (net.propensity k x) θ) /
    net.propensity k x θ ^ 2

theorem girsanovLogRateSecondDeriv_def (net : ReactionNetwork N M d) (i j : Fin d) (k : Fin M)
    (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    girsanovLogRateSecondDeriv net i j k x θ =
      (partialDeriv2 i j (net.propensity k x) θ * net.propensity k x θ -
          partialDeriv i (net.propensity k x) θ * partialDeriv j (net.propensity k x) θ) /
        net.propensity k x θ ^ 2 := by rfl
@[simp, grind =] theorem girsanovLogRateSecondDeriv_apply (net : ReactionNetwork N M d)
    (i j : Fin d) (k : Fin M) (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    girsanovLogRateSecondDeriv net i j k x θ =
      (partialDeriv2 i j (net.propensity k x) θ * net.propensity k x θ -
          partialDeriv i (net.propensity k x) θ * partialDeriv j (net.propensity k x) θ) /
        net.propensity k x θ ^ 2 := by rfl

/-- Whenever $\lambda_k(x, \theta) \ne 0$ and the coordinate section is differentiable at $\theta$,
the first-order logarithmic derivative agrees with `girsanovLogRateFirstDeriv`. -/
theorem partialDeriv_log_propensity_eq (net : ReactionNetwork N M d) (i : Fin d) (k : Fin M)
    (x : Fin N → ℕ) {θ : Fin d → ℝ} (hne : net.propensity k x θ ≠ 0)
    (hdiff : DifferentiableAt ℝ
      (fun s : ℝ ↦ net.propensity k x (θ + s • Pi.single i (1 : ℝ))) 0) :
    partialDeriv i (fun ξ ↦ Real.log (net.propensity k x ξ)) θ =
      girsanovLogRateFirstDeriv net i k x θ := by
  rw [partialDeriv_apply, girsanovLogRateFirstDeriv_apply, partialDeriv_apply]
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (net.propensity k x (θ + s • Pi.single i 1)))
      (deriv (fun s : ℝ ↦ net.propensity k x (θ + s • Pi.single i 1)) 0 /
        net.propensity k x θ) 0 := by
    simpa using hdiff.hasDerivAt.log (by simpa using hne)
  exact hlog.deriv

private lemma hasDerivAt_coord_of_contDiffOn {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) (m : Fin d) :
    HasDerivAt (fun s : ℝ ↦ g (ξ + s • Pi.single m (1 : ℝ))) (partialDeriv m g ξ) 0 := by
  have hd := ((hg.differentiableOn (by decide) ξ hξ).differentiableAt
    (hU.mem_nhds hξ)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ ξ + s • (Pi.single m (1 : ℝ) : Fin d → ℝ))
      (Pi.single m (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single m (1 : ℝ))).const_add ξ
  have hcomp := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  dsimp only [Function.comp_def] at hcomp
  rw [partialDeriv_apply]
  exact hcomp.congr_deriv hcomp.deriv.symm

/-- Whenever $\lambda_k(x, \cdot)$ is $C^2$ and nonvanishing on an open set $U$ containing $\theta$,
$\partial_{i,j}^2 \log \lambda_k(x, \theta)$ agrees with `girsanovLogRateSecondDeriv`. -/
theorem partialDeriv2_log_propensity_eq (net : ReactionNetwork N M d) (i j : Fin d) (k : Fin M)
    (x : Fin N → ℕ) {U : Set (Fin d → ℝ)} (hU : IsOpen U) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (hcd : ContDiffOn ℝ 2 (net.propensity k x) U)
    (hne : ∀ ξ ∈ U, net.propensity k x ξ ≠ 0) :
    partialDeriv2 i j (fun ξ ↦ Real.log (net.propensity k x ξ)) θ =
      girsanovLogRateSecondDeriv net i j k x θ := by
  have hcont : Continuous fun s : ℝ ↦ θ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_mem : ∀ᶠ s : ℝ in 𝓝 0, θ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ U :=
    hcont.continuousAt.eventually (hU.mem_nhds (by simpa using hθ))
  have hcd1 : ContDiffOn ℝ 1 (partialDeriv j (net.propensity k x)) U := by
    have hf1 : ContDiffOn ℝ 1 (fun ξ ↦ fderiv ℝ (net.propensity k x) ξ (Pi.single j 1)) U := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
          (hcd.fderiv_of_isOpen hU (by decide))
    refine hf1.congr fun ξ hξ ↦ ?_
    have hd := (hcd.differentiableOn (by decide) ξ hξ).differentiableAt
      (hU.mem_nhds hξ) |>.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ ξ + s • (Pi.single j (1 : ℝ) : Fin d → ℝ))
        (Pi.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add ξ
    rw [partialDeriv_apply]
    simpa [Function.comp_def] using (hd.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv
  have hev_log : (fun s : ℝ ↦ partialDeriv j (fun ξ ↦ Real.log (net.propensity k x ξ))
      (θ + s • Pi.single i (1 : ℝ))) =ᶠ[𝓝 0]
      fun s : ℝ ↦ partialDeriv j (net.propensity k x) (θ + s • Pi.single i 1) /
        net.propensity k x (θ + s • Pi.single i 1) :=
    hev_mem.mono fun s hs ↦ partialDeriv_log_propensity_eq net j k x (hne _ hs)
      (hasDerivAt_coord_of_contDiffOn hU (hcd.of_le (by decide)) hs j).differentiableAt
  have hnum := hasDerivAt_coord_of_contDiffOn hU hcd1 hθ i
  have hden := hasDerivAt_coord_of_contDiffOn hU (hcd.of_le (by decide)) hθ i
  have hdiv := hnum.fun_div hden (by simpa using hne θ hθ)
  rw [partialDeriv2_apply, partialDeriv_apply, hev_log.deriv_eq, hdiv.deriv]
  simp [girsanovLogRateSecondDeriv_apply, partialDeriv2_apply, mul_comm]

/-- First-order Girsanov score
$\sum_{k=1}^M \int_0^T \bigl(\partial_i \log \lambda_k(X_\theta(s), \theta)\,dR_k(s) -
\partial_i \lambda_k(X_\theta(s), \theta)\,ds\bigr)$ along a jump path `ω` with channel sequence
`κ`. -/
def girsanovFirstOrderScore (net : ReactionNetwork N M d) (i : Fin d) (θ : Fin d → ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (κ : ℕ → Fin M) : ℝ :=
  (∑ l ∈ Finset.range ⌊(jumpCountAt ω T).toNNReal⌋₊,
      girsanovLogRateFirstDeriv net i (κ l) (ω l).1 θ) -
    ∑ k : Fin M, ∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ

theorem girsanovFirstOrderScore_def (net : ReactionNetwork N M d) (i : Fin d) (θ : Fin d → ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (κ : ℕ → Fin M) :
    girsanovFirstOrderScore net i θ T ω κ =
      (∑ l ∈ Finset.range ⌊(jumpCountAt ω T).toNNReal⌋₊,
          girsanovLogRateFirstDeriv net i (κ l) (ω l).1 θ) -
        ∑ k : Fin M, ∫ s in (0 : ℝ)..(T : ℝ),
          partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ := by rfl

/-- Second-order Girsanov score
$\sum_{k=1}^M \int_0^T \bigl(\partial_{i,j}^2 \log \lambda_k(X_\theta(s), \theta)\,dR_k(s) -
\partial_{i,j}^2 \lambda_k(X_\theta(s), \theta)\,ds\bigr)$ along a jump path `ω` with channel
sequence `κ`. -/
def girsanovSecondOrderScore (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (κ : ℕ → Fin M) : ℝ :=
  (∑ l ∈ Finset.range ⌊(jumpCountAt ω T).toNNReal⌋₊,
      girsanovLogRateSecondDeriv net i j (κ l) (ω l).1 θ) -
    ∑ k : Fin M, ∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ

theorem girsanovSecondOrderScore_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (κ : ℕ → Fin M) :
    girsanovSecondOrderScore net i j θ T ω κ =
      (∑ l ∈ Finset.range ⌊(jumpCountAt ω T).toNNReal⌋₊,
          girsanovLogRateSecondDeriv net i j (κ l) (ω l).1 θ) -
        ∑ k : Fin M, ∫ s in (0 : ℝ)..(T : ℝ),
          partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ := by rfl

/-- Girsanov transform second-order sensitivity estimator (`\label{eq:girsanov_transform}`,
`main.tex:180-185`):
$f(X_\theta(T))\bigl[\text{secondOrderScore} +
\text{firstOrderScore}_i \cdot \text{firstOrderScore}_j\bigr]$. -/
def girsanovSecondOrderEstimator (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (κ : ℕ → Fin M) : ℝ :=
  f (jumpProcess ω T) * (girsanovSecondOrderScore net i j θ T ω κ +
    girsanovFirstOrderScore net i θ T ω κ * girsanovFirstOrderScore net j θ T ω κ)

theorem girsanovSecondOrderEstimator_def (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞)
    (κ : ℕ → Fin M) : girsanovSecondOrderEstimator net i j θ f T ω κ = f (jumpProcess ω T) *
      (girsanovSecondOrderScore net i j θ T ω κ +
        girsanovFirstOrderScore net i θ T ω κ * girsanovFirstOrderScore net j θ T ω κ) := by rfl
@[simp, grind =] theorem girsanovSecondOrderEstimator_apply (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (κ : ℕ → Fin M) :
    girsanovSecondOrderEstimator net i j θ f T ω κ = f (jumpProcess ω T) *
      (girsanovSecondOrderScore net i j θ T ω κ +
        girsanovFirstOrderScore net i θ T ω κ * girsanovFirstOrderScore net j θ T ω κ) := by rfl

private lemma cge_ae_jumpProcess_const_at_zero (θ : Fin 4 → ℝ) (hθ0 : θ 0 = 0) :
    ∀ᵐ ω ∂cgeNet.srnLaw θ cgeInit, ∀ t : ℝ≥0, jumpProcess ω t = cgeInit := by
  have hzero_ae : ∀ᵐ ω ∂cgeNet.srnLaw θ cgeInit, ω 0 = (cgeInit, (0 : ℝ≥0∞)) := by
    rw [ReactionNetwork.srnLaw_def]; exact jumpChainLaw_ae_eval_zero _ _ _
  have hrate0 : totalJumpRate (cgeNet.srnRate θ) cgeInit = 0 := by
    rw [← cgeNet.totalPropensity_def, cgeNet.totalPropensity_apply, Fin.sum_univ_four]
    simp [cgeNet_propensity_zero, cgeNet_propensity_one, cgeNet_propensity_two,
      cgeNet_propensity_three, cgeInit_apply, hθ0]
  have hwait : waitingKernel (cgeNet.srnRate θ) cgeInit = Measure.dirac ⊤ := by
    rw [waitingKernel_def, hrate0, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
  have hm1 : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × ℝ≥0∞ ↦ (ω 1).2) :=
    measurable_snd.comp (measurable_pi_apply 1)
  have htop_ae : ∀ᵐ ω ∂cgeNet.srnLaw θ cgeInit, (ω 1).2 = ⊤ := by
    have hmap : (cgeNet.srnLaw θ cgeInit).map (fun ω ↦ (ω 1).2) = Measure.dirac ⊤ := by
      have h1 : (cgeNet.srnLaw θ cgeInit).map (fun ω ↦ ω 1) =
          (jumpStepKernel cgeNet.srnJumpMap (cgeNet.srnRate θ) cgeInit).prod
            (waitingKernel (cgeNet.srnRate θ) cgeInit) := by
        rw [ReactionNetwork.srnLaw_def]; exact jumpChainLaw_eval_one _ _ _
      change (cgeNet.srnLaw θ cgeInit).map (Prod.snd ∘ fun ω ↦ ω 1) = Measure.dirac ⊤
      rw [← Measure.map_map measurable_snd (measurable_pi_apply 1), h1, hwait, Measure.map_snd_prod,
        measure_univ, one_smul]
    rw [ae_iff, show {ω : ℕ → (Fin 2 → ℕ) × ℝ≥0∞ | (ω 1).2 ≠ ⊤} =
        (fun ω ↦ (ω 1).2) ⁻¹' {⊤}ᶜ from rfl,
      ← Measure.map_apply hm1 (measurableSet_singleton (⊤ : ℝ≥0∞)).compl, hmap,
      Measure.dirac_apply' _ (measurableSet_singleton (⊤ : ℝ≥0∞)).compl]
    simp
  filter_upwards [hzero_ae, htop_ae] with ω h0 htop t
  have hle : jumpTime ω 0 ≤ (t : ℝ≥0∞) := by simp [jumpTime_zero]
  have hlt : (t : ℝ≥0∞) < jumpTime ω 1 := by
    rw [jumpTime_succ, jumpTime_zero, zero_add, htop]; exact ENNReal.coe_lt_top
  rw [jumpProcess_eq_of_mem hle hlt, h0]

/-- Zero-propensity singularity of the Girsanov transform (`main.tex:186-188`):
for `cgeNet` at $\theta = (0, 1, 1, 1)$ and $x = (0, 0)$, $\lambda_0(x, \theta) = 0$ so
$\log \lambda_0(x, \cdot)$ is not differentiable at $\theta$ (and the formal logarithmic derivative
`girsanovLogRateFirstDeriv` collapses `1 / 0` to `0`), whereas the BPA trajectory functional
`cgeNet.secondOrderPathFunctional 0 1 θ f T` is well-defined and integrable under
`cgeNet.srnLaw θ cgeInit`. -/
theorem girsanov_zero_propensity_singularity (f : (Fin 2 → ℕ) → ℝ) (T : ℝ≥0) :
    let θ : Fin 4 → ℝ := ![0, 1, 1, 1]
    cgeNet.propensity 0 cgeInit θ = 0 ∧
      ¬ DifferentiableAt ℝ (fun ξ : Fin 4 → ℝ ↦ Real.log (cgeNet.propensity 0 cgeInit ξ)) θ ∧
      ¬ DifferentiableAt ℝ
        (fun s : ℝ ↦ Real.log (cgeNet.propensity 0 cgeInit (θ + s • Pi.single 0 1))) 0 ∧
      partialDeriv 0 (cgeNet.propensity 0 cgeInit) θ = 1 ∧
      girsanovLogRateFirstDeriv cgeNet 0 0 cgeInit θ = 0 ∧
      (∀ᵐ ω ∂cgeNet.srnLaw θ cgeInit, ∀ t : ℝ≥0, jumpProcess ω t = cgeInit) ∧
      Integrable (cgeNet.secondOrderPathFunctional 0 1 θ f T) (cgeNet.srnLaw θ cgeInit) := by
  dsimp only
  let θ : Fin 4 → ℝ := ![0, 1, 1, 1]
  have hlam : cgeNet.propensity 0 cgeInit θ = 0 := by simp [θ]
  have hline_val : ∀ s : ℝ, cgeNet.propensity 0 cgeInit (θ + s • Pi.single 0 1) = s := fun s ↦ by
    rw [cgeNet_propensity_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one]
    simp [θ]
  have hnot_line : ¬ DifferentiableAt ℝ
      (fun s : ℝ ↦ Real.log (cgeNet.propensity 0 cgeInit (θ + s • Pi.single 0 1))) 0 := by
    rw [show (fun s : ℝ ↦ Real.log (cgeNet.propensity 0 cgeInit (θ + s • Pi.single 0 1))) =
        Real.log from funext fun s ↦ by rw [hline_val s], Real.differentiableAt_log_iff]
    exact not_not.mpr rfl
  have hnot_full :
      ¬ DifferentiableAt ℝ (fun ξ : Fin 4 → ℝ ↦ Real.log (cgeNet.propensity 0 cgeInit ξ)) θ := by
    intro hd
    have hline : HasDerivAt
        (fun s : ℝ ↦ θ + s • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)) (Pi.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 (1 : ℝ))).const_add θ
    exact hnot_line (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).differentiableAt
  have hpd : partialDeriv 0 (cgeNet.propensity 0 cgeInit) θ = 1 := by
    rw [partialDeriv_apply, show (fun s : ℝ ↦ cgeNet.propensity 0 cgeInit (θ + s • Pi.single 0 1)) =
      id from funext hline_val, deriv_id 0]
  have hlog_deriv : girsanovLogRateFirstDeriv cgeNet 0 0 cgeInit θ = 0 := by
    rw [girsanovLogRateFirstDeriv_apply, hpd, hlam, div_zero]
  have hae : ∀ᵐ ω ∂cgeNet.srnLaw θ cgeInit, ∀ t : ℝ≥0, jumpProcess ω t = cgeInit :=
    cge_ae_jumpProcess_const_at_zero θ (by simp [θ])
  let C : ℝ := ∑ k : Fin 4, (
    (∫ s in (0 : ℝ)..(T : ℝ), partialDeriv2 0 1 (cgeNet.propensity k cgeInit) θ *
      stateDiff (cgeNet.stoich k)
        (fun y ↦ cgeNet.expectedOutput θ y f (Real.toNNReal ((T : ℝ) - s))) cgeInit) +
    (∫ s in (0 : ℝ)..(T : ℝ), partialDeriv 0 (cgeNet.propensity k cgeInit) θ *
      stateDiff (cgeNet.stoich k)
        (fun y ↦ cgeNet.firstOrderSensitivity 1 θ y f (Real.toNNReal ((T : ℝ) - s))) cgeInit) +
    (∫ s in (0 : ℝ)..(T : ℝ), partialDeriv 1 (cgeNet.propensity k cgeInit) θ *
      stateDiff (cgeNet.stoich k)
        (fun y ↦ cgeNet.firstOrderSensitivity 0 θ y f (Real.toNNReal ((T : ℝ) - s))) cgeInit))
  have hint : Integrable (cgeNet.secondOrderPathFunctional 0 1 θ f T) (cgeNet.srnLaw θ cgeInit)
    := by
    refine (integrable_const C).congr ?_
    filter_upwards [hae] with ω hω
    rw [ReactionNetwork.secondOrderPathFunctional_def]
    dsimp only [C]
    simp_rw [hω]
  exact ⟨hlam, hnot_full, hnot_line, hpd, hlog_deriv, hae, hint⟩

end Girsanov

/-! ### 2. Section 5: Monte Carlo MSE and Variance-Adjusted Cost Identity -/

section MonteCarloMSE

/-- Monte Carlo mean-squared error $\mathrm{MSE}(t_{\mathrm{comp}}) = \sigma_Y^2 / \bar{n}$
(`\label{eq:mc_mse}`, `main.tex:825`). -/
def mcMSE (σSq nBar : ℝ) : ℝ := σSq / nBar

theorem mcMSE_def (σSq nBar : ℝ) : mcMSE σSq nBar = σSq / nBar := by rfl
@[simp, grind =] theorem mcMSE_apply (σSq nBar : ℝ) : mcMSE σSq nBar = σSq / nBar := by rfl

/-- Average simulation time per sample $\mathcal{M}_0 = t_{\mathrm{comp}} / \bar{n}$
(`main.tex:828`). -/
def avgSimTimePerSample (tComp nBar : ℝ) : ℝ := tComp / nBar

theorem avgSimTimePerSample_def (tComp nBar : ℝ) :
    avgSimTimePerSample tComp nBar = tComp / nBar := by rfl
@[simp, grind =] theorem avgSimTimePerSample_apply (tComp nBar : ℝ) :
    avgSimTimePerSample tComp nBar = tComp / nBar := by rfl

/-- Variance-adjusted cost per sample $\mathcal{M} = \mathcal{M}_0 \sigma_Y^2$ (`main.tex:828`). -/
def varianceAdjustedCost (M₀ σSq : ℝ) : ℝ := M₀ * σSq

theorem varianceAdjustedCost_def (M₀ σSq : ℝ) : varianceAdjustedCost M₀ σSq = M₀ * σSq := by rfl
@[simp, grind =] theorem varianceAdjustedCost_apply (M₀ σSq : ℝ) :
    varianceAdjustedCost M₀ σSq = M₀ * σSq := by rfl

/-- Multiplicative form of the variance-adjusted cost identity (`main.tex:828-831`):
$t_{\mathrm{comp}} \cdot \mathrm{MSE} = \mathcal{M}$. -/
theorem tComp_mul_mcMSE_eq_varianceAdjustedCost (σSq nBar tComp : ℝ) :
    tComp * mcMSE σSq nBar = varianceAdjustedCost (avgSimTimePerSample tComp nBar) σSq := by
  simp only [mcMSE_apply, avgSimTimePerSample_apply, varianceAdjustedCost_apply]; ring

/-- Quotient form of the variance-adjusted cost identity (`main.tex:830`):
$\mathrm{MSE}(t_{\mathrm{comp}}) = \mathcal{M} / t_{\mathrm{comp}}$ whenever $t_{\mathrm{comp}} \ne
0$ (with $\bar{n} \ne 0$ in the sampling interpretation). -/
theorem mcMSE_eq_varianceAdjustedCost_div {σSq nBar tComp : ℝ} (_hn : nBar ≠ 0) (ht : tComp ≠ 0) :
    mcMSE σSq nBar = varianceAdjustedCost (avgSimTimePerSample tComp nBar) σSq / tComp := by
  simp only [mcMSE_apply, avgSimTimePerSample_apply, varianceAdjustedCost_apply]; field_simp [ht]

end MonteCarloMSE

/-! ### 3. Example 5.2: Genetic Toggle Switch -/

section ToggleSwitch

/-- Genetic toggle switch stochastic reaction network (`\label{eq:ts}`, Figure 5,
`main.tex:850-865`). -/
def tsNet : ReactionNetwork 2 4 10 where
  stoich := fun | 0 => ![1, 0] | 1 => ![-1, 0] | 2 => ![0, 1] | 3 => ![0, -1]
  propensity := fun
    | 0 => fun x θ ↦ θ 0 / (θ 1 + (x 1 : ℝ) ^ θ 2) + θ 3 | 1 => fun x θ ↦ θ 4 * (x 0 : ℝ)
    | 2 => fun x θ ↦ θ 5 / (θ 6 + (x 0 : ℝ) ^ θ 7) + θ 8 | 3 => fun x θ ↦ θ 9 * (x 1 : ℝ)

theorem tsNet_def : tsNet =
    { stoich := fun | 0 => ![1, 0] | 1 => ![-1, 0] | 2 => ![0, 1] | 3 => ![0, -1]
      propensity := fun
        | 0 => fun x θ ↦ θ 0 / (θ 1 + (x 1 : ℝ) ^ θ 2) + θ 3 | 1 => fun x θ ↦ θ 4 * (x 0 : ℝ)
        | 2 => fun x θ ↦ θ 5 / (θ 6 + (x 0 : ℝ) ^ θ 7) + θ 8 | 3 => fun x θ ↦ θ 9 * (x 1 : ℝ) } :=
  by rfl

@[simp, grind =] theorem tsNet_stoich_zero : tsNet.stoich 0 = ![1, 0] := by rfl
@[simp, grind =] theorem tsNet_stoich_one : tsNet.stoich 1 = ![-1, 0] := by rfl
@[simp, grind =] theorem tsNet_stoich_two : tsNet.stoich 2 = ![0, 1] := by rfl
@[simp, grind =] theorem tsNet_stoich_three : tsNet.stoich 3 = ![0, -1] := by rfl
@[simp, grind =] theorem tsNet_propensity_zero (x : Fin 2 → ℕ) (θ : Fin 10 → ℝ) :
    tsNet.propensity 0 x θ = θ 0 / (θ 1 + (x 1 : ℝ) ^ θ 2) + θ 3 := by rfl
@[simp, grind =] theorem tsNet_propensity_one (x : Fin 2 → ℕ) (θ : Fin 10 → ℝ) :
    tsNet.propensity 1 x θ = θ 4 * (x 0 : ℝ) := by rfl
@[simp, grind =] theorem tsNet_propensity_two (x : Fin 2 → ℕ) (θ : Fin 10 → ℝ) :
    tsNet.propensity 2 x θ = θ 5 / (θ 6 + (x 0 : ℝ) ^ θ 7) + θ 8 := by rfl
@[simp, grind =] theorem tsNet_propensity_three (x : Fin 2 → ℕ) (θ : Fin 10 → ℝ) :
    tsNet.propensity 3 x θ = θ 9 * (x 1 : ℝ) := by rfl

/-- Nominal parameters $(1.0, 1.0, 2.5, 0.5, 0.0023, 1.0, 1.0, 1.0, 0.5, 0.0023)$ for Example 5.2.
-/
def tsParam : Fin 10 → ℝ := ![1.0, 1.0, 2.5, 0.5, 0.0023, 1.0, 1.0, 1.0, 0.5, 0.0023]

theorem tsParam_def :
    tsParam = ![1.0, 1.0, 2.5, 0.5, 0.0023, 1.0, 1.0, 1.0, 0.5, 0.0023] := by rfl
@[simp, grind =] theorem tsParam_apply (m : Fin 10) :
    tsParam m = (![1.0, 1.0, 2.5, 0.5, 0.0023, 1.0, 1.0, 1.0, 0.5, 0.0023] : Fin 10 → ℝ) m :=
  by rfl

theorem tsParam_pos (m : Fin 10) : 0 < tsParam m := by fin_cases m <;> norm_num

/-- Initial state $x = (0, 0)$ for Example 5.2. -/
def tsInit : Fin 2 → ℕ := 0

theorem tsInit_def : tsInit = 0 := by rfl
@[simp, grind =] theorem tsInit_apply (c : Fin 2) : tsInit c = 0 := by rfl

/-- Protein output observable $f(x) = x_0$ ($x_1$ in 1-based indexing) for Example 5.2. -/
def tsObs (x : Fin 2 → ℕ) : ℝ := (x 0 : ℝ)

theorem tsObs_def : tsObs = fun x ↦ (x 0 : ℝ) := by rfl
@[simp, grind =] theorem tsObs_apply (x : Fin 2 → ℕ) : tsObs x = (x 0 : ℝ) := by rfl

theorem hasPolyGrowth_tsObs : HasPolyGrowth tsObs := hasPolyGrowth_coord' 0

/-- Only the two protein-production channels ($k = 0, 2$) have positive net stoichiometry. -/
theorem tsNet_positiveDriftSet : positiveDriftSet tsNet.stoich = {0, 2} := by
  ext k; rw [mem_positiveDriftSet_iff]; fin_cases k <;> simp [Fin.sum_univ_two]

private lemma tsNet_nonneg_of_pos {ξ : Fin 10 → ℝ} (hξ : ∀ m, 0 < ξ m) :
    ∀ (k : Fin 4) (x : Fin 2 → ℕ), 0 ≤ tsNet.propensity k x ξ := by
  refine forall_fin4' (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
  · exact add_nonneg (div_nonneg (hξ 0).le (add_pos_of_pos_of_nonneg (hξ 1)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le) (hξ 3).le
  · exact mul_nonneg (hξ 4).le (Nat.cast_nonneg _)
  · exact add_nonneg (div_nonneg (hξ 5).le (add_pos_of_pos_of_nonneg (hξ 6)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le) (hξ 8).le
  · exact mul_nonneg (hξ 9).le (Nat.cast_nonneg _)

private lemma tsNet_admissible_of_pos {ξ : Fin 10 → ℝ}
    (k : Fin 4) (x : Fin 2 → ℕ) (hp : 0 < tsNet.propensity k x ξ) :
    IsAdmissibleStep (tsNet.stoich k) x := by
  rw [isAdmissibleStep_iff, Fin.forall_fin_two]
  revert k hp
  refine forall_fin4' (fun _ ↦ by simp; omega) (fun hp ↦ ?_) (fun _ ↦ by simp; omega) (fun hp ↦ ?_)
  · have hx0 : 0 < x 0 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
    simp; omega
  · have hx1 : 0 < x 1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
    simp; omega

private lemma tsNet_posDrift_le {ξ : Fin 10 → ℝ} (hξ : ∀ m, 0 < ξ m) (x : Fin 2 → ℕ) :
    (∑ k ∈ positiveDriftSet tsNet.stoich, tsNet.propensity k x ξ) ≤
      (ξ 0 / ξ 1 + ξ 3 + ξ 5 / ξ 6 + ξ 8 + 1) * (1 + (stateNorm x : ℝ)) := by
  rw [tsNet_positiveDriftSet, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    tsNet_propensity_zero, tsNet_propensity_two]
  have h0 : ξ 0 / (ξ 1 + (x 1 : ℝ) ^ ξ 2) ≤ ξ 0 / ξ 1 :=
    div_le_div_of_nonneg_left (hξ 0).le (hξ 1)
      (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have h2 : ξ 5 / (ξ 6 + (x 0 : ℝ) ^ ξ 7) ≤ ξ 5 / ξ 6 :=
    div_le_div_of_nonneg_left (hξ 5).le (hξ 6)
      (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hC : 0 ≤ ξ 0 / ξ 1 + ξ 3 + ξ 5 / ξ 6 + ξ 8 + 1 := by
    have := div_pos (hξ 0) (hξ 1); have := div_pos (hξ 5) (hξ 6); linarith [hξ 3, hξ 8]
  have h1 : 1 ≤ 1 + (stateNorm x : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]
  nlinarith

/-- At every parameter $\xi$ in the positive orthant $\{\xi : \forall m, 0 < \xi_m\}$, `tsNet`
has nonnegative propensities and satisfies pointwise Assumption 3.1 (`SatisfiesPropensityDynkinAt`),
since $\frac{\xi_0}{\xi_1 + x_1^{\xi_2}} + \xi_3 \le \frac{\xi_0}{\xi_1} + \xi_3$. (Uniform
`SatisfiesPropensityDynkinOn` holds on every bounded positive box away from $\xi_1 = 0, \xi_6 = 0$,
see `tsNet_satisfiesPropensityDynkinOn_posBox` and `tsNet_satisfiesPropensityDynkinOn_paramBox`.)
-/
theorem tsNet_satisfiesPropensityDynkinAt_posOrthant {ξ : Fin 10 → ℝ} (hξ : ∀ m, 0 < ξ m) :
    (∀ k x, 0 ≤ tsNet.propensity k x ξ) ∧ tsNet.SatisfiesPropensityDynkinAt ξ := by
  refine ⟨fun k x ↦ tsNet_nonneg_of_pos hξ k x, ?_⟩
  rw [ReactionNetwork.satisfiesPropensityDynkinAt_def]
  refine ⟨fun k x hp ↦ tsNet_admissible_of_pos k x hp,
    ξ 0 / ξ 1 + ξ 3 + ξ 5 / ξ 6 + ξ 8 + 1, ?_, tsNet_posDrift_le hξ⟩
  have := div_pos (hξ 0) (hξ 1); have := div_pos (hξ 5) (hξ 6); linarith [hξ 3, hξ 8]

/-- On any bounded positive box $\{\xi : \forall m, \delta < \xi_m < R\}$ with $0 < \delta$, `tsNet`
satisfies uniform `SatisfiesPropensityDynkinOn`. -/
theorem tsNet_satisfiesPropensityDynkinOn_posBox {δ R : ℝ} (hδ : 0 < δ) :
    tsNet.SatisfiesPropensityDynkinOn {ξ : Fin 10 → ℝ | ∀ m, δ < ξ m ∧ ξ m < R} := by
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
  let M : ℝ := max R 1; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let C : ℝ := M / δ + M + M / δ + M + 1
  have hC : 0 < C := by have := div_pos hM hδ; dsimp only [C]; linarith
  refine ⟨fun k x ξ hξ ↦ tsNet_nonneg_of_pos (fun m ↦ hδ.trans (hξ m).1) k x,
    fun k x ξ _ hp ↦ tsNet_admissible_of_pos k x hp, C, hC, fun x ξ hξ ↦ ?_⟩
  have hbound := tsNet_posDrift_le (fun m ↦ hδ.trans (hξ m).1) x
  have h0 : ξ 0 / ξ 1 ≤ M / δ :=
    div_le_div₀ hM.le ((hξ 0).2.le.trans (le_max_left R 1)) hδ (hξ 1).1.le
  have h5 : ξ 5 / ξ 6 ≤ M / δ :=
    div_le_div₀ hM.le ((hξ 5).2.le.trans (le_max_left R 1)) hδ (hξ 6).1.le
  have h3 : ξ 3 ≤ M := (hξ 3).2.le.trans (le_max_left R 1)
  have h8 : ξ 8 ≤ M := (hξ 8).2.le.trans (le_max_left R 1)
  have hleC : ξ 0 / ξ 1 + ξ 3 + ξ 5 / ξ 6 + ξ 8 + 1 ≤ C := by dsimp only [C]; linarith
  exact hbound.trans (mul_le_mul_of_nonneg_right hleC (by positivity))

private lemma paramBox_posBounds {d : ℕ} [NeZero d] {θ : Fin d → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hθ : ∀ m : Fin d, ε < θ m) :
    ∃ δ > (0 : ℝ), ∃ R > (0 : ℝ),
      paramBox θ ε ⊆ {ξ : Fin d → ℝ | ∀ m, δ < ξ m ∧ ξ m < R} := by
  let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun m : Fin d ↦ θ m - ε) / 2
  have hδ_pos : 0 < δ := by
    have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty fun m : Fin d ↦ θ m - ε := by
      rw [Finset.lt_inf'_iff]; intro m _; linarith [hθ m]
    dsimp only [δ]; linarith
  let R : ℝ := 1 + ∑ m : Fin d, (θ m + ε)
  have hsum : 0 ≤ ∑ m : Fin d, (θ m + ε) := Finset.sum_nonneg fun m _ ↦ by linarith [hθ m]
  refine ⟨δ, hδ_pos, R, by linarith, fun ξ hξ m ↦ ?_⟩
  have hm := abs_lt.mp (mem_paramBox_iff.mp hξ m)
  have hinf_le := Finset.inf'_le (fun j : Fin d ↦ θ j - ε) (Finset.mem_univ m)
  have hδ_le : δ < θ m - ε := by have : 0 < θ m - ε := sub_pos.mpr (hθ m); dsimp only [δ]; linarith
  have hsum_le : θ m + ε ≤ ∑ j : Fin d, (θ j + ε) :=
    Finset.single_le_sum (f :=
      fun j : Fin d ↦ θ j + ε) (fun j _ ↦ by linarith [hθ j]) (Finset.mem_univ m)
  exact ⟨by linarith, by dsimp only [R]; linarith⟩

/-- On any open box `paramBox θ ε` compactly inside the positive orthant, `tsNet` satisfies
`SatisfiesPropensityDynkinOn`. -/
theorem tsNet_satisfiesPropensityDynkinOn_paramBox {θ : Fin 10 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hθ : ∀ m : Fin 10, ε < θ m) : tsNet.SatisfiesPropensityDynkinOn (paramBox θ ε) := by
  obtain ⟨δ, hδ_pos, R, _, hsub⟩ := paramBox_posBounds hε hθ
  obtain ⟨hnn, hadm, C, hC, hpos⟩ :=
    (ReactionNetwork.satisfiesPropensityDynkinOn_def tsNet _).mp
      (tsNet_satisfiesPropensityDynkinOn_posBox (R := R) hδ_pos)
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
  exact ⟨fun k x ξ hξ ↦ hnn k x ξ (hsub hξ), fun k x ξ hξ ↦ hadm k x ξ (hsub hξ),
    C, hC, fun x ξ hξ ↦ hpos x ξ (hsub hξ)⟩

private def hillTerm {d : ℕ} (a b c e : Fin d) (val : ℝ) (ξ : Fin d → ℝ) : ℝ :=
  ξ a / (ξ b + val ^ ξ c) + ξ e

private lemma contDiffOn_hillTerm {d : ℕ} (a b c e : Fin d) (n : ℕ) :
    ContDiffOn ℝ 3 (hillTerm a b c e (n : ℝ)) {ξ : Fin d → ℝ | ∀ m, 0 < ξ m} := by
  let V : Set (Fin d → ℝ) := {ξ : Fin d → ℝ | ∀ m, 0 < ξ m}
  have hproj : ∀ m : Fin d, ContDiffOn ℝ 3 (fun ξ : Fin d → ℝ ↦ ξ m) V := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).contDiff.contDiffOn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : Set.EqOn (hillTerm a b c e ((0 : ℕ) : ℝ)) (fun ξ ↦ ξ a / ξ b + ξ e) V :=
    fun ξ hξ ↦ by
      simp only [hillTerm, Nat.cast_zero, Real.zero_rpow (hξ c).ne', add_zero]
    exact (((hproj a).div (hproj b) fun ξ hξ ↦ (hξ b).ne').add (hproj e)).congr heq
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow : ContDiffOn ℝ 3 (fun ξ : Fin d → ℝ ↦ (n : ℝ) ^ ξ c) V :=
      ContDiffOn.rpow contDiffOn_const (hproj c) fun _ _ ↦ hn_pos.ne'
    have hne : ∀ ξ ∈ V, ξ b + (n : ℝ) ^ ξ c ≠ 0 := fun ξ hξ ↦
      (add_pos_of_pos_of_nonneg (hξ b) (Real.rpow_nonneg hn_pos.le _)).ne'
    exact ((hproj a).div ((hproj b).add hpow) hne).add (hproj e)

private lemma hasDerivAt_const_rpow_coord {d : ℕ} (ξ : Fin d → ℝ) (i c : Fin d)
    {val : ℝ} (hval : 0 < val) :
    HasDerivAt (fun s : ℝ ↦ val ^ (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) c)
      ((if i = c then (1 : ℝ) else 0) * Real.log val * val ^ ξ c) 0 := by
  rw [show (fun s : ℝ ↦ val ^ (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) c) =
      fun s : ℝ ↦ Real.exp (Real.log val * (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) c) from
    funext fun s ↦ Real.rpow_def_of_pos hval _]
  refine ((hasDerivAt_coord_line ξ i c).const_mul (Real.log val)).exp.congr_deriv ?_
  rw [zero_smul, add_zero, Real.rpow_def_of_pos hval]; ring

private lemma partialDeriv_hillTerm_zero {d : ℕ} (a b c e j : Fin d) {ξ : Fin d → ℝ}
    (hξ : ∀ m, 0 < ξ m) :
    partialDeriv j (hillTerm a b c e (0 : ℝ)) ξ =
      (if j = a then (1 : ℝ) else 0) / ξ b -
        (if j = b then (1 : ℝ) else 0) * ξ a / (ξ b) ^ 2 + (if j = e then (1 : ℝ) else 0) := by
  have hcont : Continuous fun s : ℝ ↦ ξ + s • (Pi.single j (1 : ℝ) : Fin d → ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : (fun s : ℝ ↦ hillTerm a b c e (0 : ℝ) (ξ + s • Pi.single j 1)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ (ξ + s • (Pi.single j (1 : ℝ) : Fin d → ℝ)) a /
        (ξ + s • (Pi.single j (1 : ℝ) : Fin d → ℝ)) b +
        (ξ + s • (Pi.single j (1 : ℝ) : Fin d → ℝ)) e := by
    refine (hcont.continuousAt.eventually ((isOpen_posOrthant d).mem_nhds (by simpa using hξ))).mono
      fun s hs ↦ ?_
    simp only [hillTerm, Real.zero_rpow (hs c).ne', add_zero]
  have hd := ((hasDerivAt_coord_line ξ j a).fun_div (hasDerivAt_coord_line ξ j b)
    (by simpa using (hξ b).ne')).fun_add (hasDerivAt_coord_line ξ j e)
  rw [partialDeriv_apply, hev.deriv_eq]
  refine (hd.congr_deriv ?_).deriv
  simp only [zero_smul, add_zero]; field_simp [(hξ b).ne']

private lemma partialDeriv_hillTerm_pos {d : ℕ} (a b c e j : Fin d) {val : ℝ} (hval : 0 < val)
    {ξ : Fin d → ℝ} (hξ : ∀ m, 0 < ξ m) :
    partialDeriv j (hillTerm a b c e val) ξ =
      (if j = a then (1 : ℝ) else 0) / (ξ b + val ^ ξ c) -
        (if j = b then (1 : ℝ) else 0) * ξ a / (ξ b + val ^ ξ c) ^ 2 -
        (if j = c then (1 : ℝ) else 0) * Real.log val * ξ a * val ^ ξ c / (ξ b + val ^ ξ c) ^ 2 +
        (if j = e then (1 : ℝ) else 0) := by
  have hden := (hasDerivAt_coord_line ξ j b).fun_add (hasDerivAt_const_rpow_coord ξ j c hval)
  have hden_ne : (ξ + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) b +
      val ^ (ξ + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) c ≠ 0 := by
    simp only [zero_smul, add_zero]
    exact (add_pos_of_pos_of_nonneg (hξ b) (Real.rpow_nonneg hval.le _)).ne'
  have hd := ((hasDerivAt_coord_line ξ j a).fun_div hden hden_ne).fun_add
    (hasDerivAt_coord_line ξ j e)
  rw [partialDeriv_apply]
  refine (hd.congr_deriv ?_).deriv
  simp only [zero_smul, add_zero]; field_simp [hden_ne]; ring

private lemma partialDeriv_hillTerm_bound {d : ℕ} (a b c e j : Fin d) {δ R : ℝ}
    (hδ : 0 < δ) (n : ℕ) {ξ : Fin d → ℝ} (hξ : ∀ m, δ ≤ ξ m ∧ ξ m ≤ R) :
    |partialDeriv j (hillTerm a b c e (n : ℝ)) ξ| ≤
      (1 / δ + R / δ ^ 2 + 1) + (R / δ) * (n : ℝ) := by
  have hpos : ∀ m, 0 < ξ m := fun m ↦ hδ.trans_le (hξ m).1
  have hR_nn : 0 ≤ R := (hpos b).le.trans (hξ b).2
  have hka := abs_kd_le_one j a; have hkb := abs_kd_le_one j b
  have hkc := abs_kd_le_one j c; have hke := abs_kd_le_one j e
  have ha_le : |ξ a| ≤ R := by rw [abs_of_pos (hpos a)]; exact (hξ a).2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, partialDeriv_hillTerm_zero a b c e j hpos]
    have hinv : 1 / ξ b ≤ 1 / δ := one_div_le_one_div_of_le hδ (hξ b).1
    have hinv_nn : 0 ≤ 1 / ξ b := (one_div_pos.mpr (hpos b)).le
    have h1 : |(if j = a then (1 : ℝ) else 0) / ξ b| ≤ 1 / δ := by
      rw [div_eq_mul_one_div, abs_mul, abs_of_nonneg hinv_nn]
      exact (mul_le_mul hka hinv hinv_nn zero_le_one).trans_eq (one_mul _)
    have h2 : |(if j = b then (1 : ℝ) else 0) * ξ a / (ξ b) ^ 2| ≤ R / δ ^ 2 := by
      rw [div_eq_mul_one_div, ← one_div_pow, abs_mul, abs_mul, abs_pow, abs_of_nonneg hinv_nn]
      calc _ ≤ 1 * R * (1 / δ) ^ 2 := by gcongr
        _ = R / δ ^ 2 := by ring
    have htot := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) hke)
    simp only [mul_zero, add_zero]; linarith
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    rw [partialDeriv_hillTerm_pos a b c e j hn_pos hpos]
    set P : ℝ := (n : ℝ) ^ ξ c; set D : ℝ := ξ b + P; set L : ℝ := Real.log (n : ℝ)
    have hP_nn : 0 ≤ P := Real.rpow_nonneg hn_pos.le _
    have hD_ge : δ ≤ D := by dsimp only [D]; linarith [(hξ b).1]
    have hD_pos : 0 < D := lt_of_lt_of_le hδ hD_ge
    have hL_nn : 0 ≤ L := Real.log_nonneg hn1
    have hL_le : L ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hn_pos; dsimp only [L]; linarith
    have hinv : 1 / D ≤ 1 / δ := one_div_le_one_div_of_le hδ hD_ge
    have hinv_nn : 0 ≤ 1 / D := (one_div_pos.mpr hD_pos).le
    have hPD : P / D ≤ 1 := (div_le_one hD_pos).mpr (by dsimp only [D]; linarith [hpos b])
    have hPD_nn : 0 ≤ P / D := div_nonneg hP_nn hD_pos.le
    have h1 : |(if j = a then (1 : ℝ) else 0) / D| ≤ 1 / δ := by
      rw [div_eq_mul_one_div, abs_mul, abs_of_nonneg hinv_nn]
      exact (mul_le_mul hka hinv hinv_nn zero_le_one).trans_eq (one_mul _)
    have h2 : |(if j = b then (1 : ℝ) else 0) * ξ a / D ^ 2| ≤ R / δ ^ 2 := by
      rw [div_eq_mul_one_div, ← one_div_pow, abs_mul, abs_mul, abs_pow, abs_of_nonneg hinv_nn]
      calc _ ≤ 1 * R * (1 / δ) ^ 2 := by gcongr
        _ = R / δ ^ 2 := by ring
    have h3 : |(if j = c then (1 : ℝ) else 0) * L * ξ a * P / D ^ 2| ≤ (R / δ) * (n : ℝ) := by
      rw [show (if j = c then (1 : ℝ) else 0) * L * ξ a * P / D ^ 2 =
          (if j = c then (1 : ℝ) else 0) * L * ξ a * (P / D) * (1 / D) by
            field_simp [hD_pos.ne'],
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hL_nn, abs_of_nonneg hPD_nn,
        abs_of_nonneg hinv_nn]
      calc _ ≤ 1 * (n : ℝ) * R * 1 * (1 / δ) := by gcongr
        _ = (R / δ) * (n : ℝ) := by ring
    have htot := (abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3))
        hke)
    linarith

private lemma partialDeriv2_hillTerm_bound {d : ℕ} (a b c e i j : Fin d) {δ R : ℝ}
    (hδ : 0 < δ) (n : ℕ) {ξ : Fin d → ℝ} (hξ : ∀ m, δ ≤ ξ m ∧ ξ m ≤ R) :
    |partialDeriv2 i j (hillTerm a b c e (n : ℝ)) ξ| ≤
      (2 / δ ^ 2 + 2 * R / δ ^ 3) + (2 / δ + 4 * R / δ ^ 2) * (n : ℝ) +
        (3 * R / δ) * (n : ℝ) ^ 2 := by
  have hpos : ∀ m, 0 < ξ m := fun m ↦ hδ.trans_le (hξ m).1
  have hR_nn : 0 ≤ R := (hpos b).le.trans (hξ b).2
  have hcont : Continuous fun s : ℝ ↦ ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_pos : ∀ᶠ s : ℝ in 𝓝 0, ∀ m, 0 < (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) m :=
    hcont.continuousAt.eventually ((isOpen_posOrthant d).mem_nhds (by simpa using hpos))
  have ha_le : |ξ a| ≤ R := by rw [abs_of_pos (hpos a)]; exact (hξ a).2
  have hka := abs_kd_le_one j a; have hkb := abs_kd_le_one j b; have hkc := abs_kd_le_one j c
  have hia := abs_kd_le_one i a; have hib := abs_kd_le_one i b; have hic := abs_kd_le_one i c
  set ka : ℝ := if j = a then 1 else 0; set kb : ℝ := if j = b then 1 else 0
  set kc : ℝ := if j = c then 1 else 0; set ke : ℝ := if j = e then 1 else 0
  set ia : ℝ := if i = a then 1 else 0; set ib : ℝ := if i = b then 1 else 0
  set ic : ℝ := if i = c then 1 else 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero]
    have hev : (fun s : ℝ ↦ partialDeriv j (hillTerm a b c e (0 : ℝ))
        (ξ + s • Pi.single i 1)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ ka / (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) b -
          kb * (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) a /
            ((ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) b) ^ 2 + ke :=
      hev_pos.mono fun s hs ↦ partialDeriv_hillTerm_zero a b c e j hs
    have hb0 : (ξ + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) b ≠ 0 := by
      simpa using (hpos b).ne'
    have hd := (((hasDerivAt_const (0 : ℝ) ka).fun_div (hasDerivAt_coord_line ξ i b) hb0).fun_sub
      (((hasDerivAt_coord_line ξ i a).const_mul kb).fun_div ((hasDerivAt_coord_line ξ i b).pow 2)
        (pow_ne_zero 2 hb0))).fun_add (hasDerivAt_const (0 : ℝ) ke)
    change HasDerivAt (fun s : ℝ ↦ ka / (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) b -
      kb * (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) a /
        ((ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) b) ^ 2 + ke) _ 0 at hd
    rw [partialDeriv2_apply, partialDeriv_apply, hev.deriv_eq, hd.deriv]
    simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hinv : 1 / ξ b ≤ 1 / δ := one_div_le_one_div_of_le hδ (hξ b).1
    have hinv_nn : 0 ≤ 1 / ξ b := (one_div_pos.mpr (hpos b)).le
    have hsimp : (0 * ξ b - ka * (if i = b then (1 : ℝ) else 0)) / ξ b ^ 2 -
          ((kb * (if i = a then (1 : ℝ) else 0)) * ξ b ^ 2 -
            kb * ξ a * (2 * ξ b * (if i = b then (1 : ℝ) else 0))) / (ξ b ^ 2) ^ 2 + 0 =
        -(ka * ib * (1 / ξ b) ^ 2) -
          (kb * ia * (1 / ξ b) ^ 2 - 2 * kb * ξ a * ib * (1 / ξ b) ^ 3) := by
      dsimp only [ia, ib, ka, kb]; field_simp [(hpos b).ne']; ring
    rw [show (0 * ξ b - ka * if i = b then 1 else 0) / ξ b ^ 2 -
        ((kb * if i = a then 1 else 0) * ξ b ^ 2 -
          kb * ξ a * (2 * ξ b * if i = b then 1 else 0)) / (ξ b ^ 2) ^ 2 = _ from by
        simpa only [add_zero] using hsimp]
    have h1 : |-(ka * ib * (1 / ξ b) ^ 2)| ≤ 1 / δ ^ 2 := by
      rw [abs_neg, abs_mul, abs_mul, abs_pow, abs_of_nonneg hinv_nn]
      calc _ ≤ 1 * 1 * (1 / δ) ^ 2 := by gcongr
        _ = 1 / δ ^ 2 := by ring
    have h2 : |kb * ia * (1 / ξ b) ^ 2| ≤ 1 / δ ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hinv_nn]
      calc _ ≤ 1 * 1 * (1 / δ) ^ 2 := by gcongr
        _ = 1 / δ ^ 2 := by ring
    have h3 : |2 * kb * ξ a * ib * (1 / ξ b) ^ 3| ≤ 2 * R / δ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos two_pos, abs_of_nonneg hinv_nn]
      calc _ ≤ 2 * 1 * R * 1 * (1 / δ) ^ 3 := by gcongr
        _ = 2 * R / δ ^ 3 := by ring
    have htot := (abs_sub _ _).trans (add_le_add h1 ((abs_sub _ _).trans (add_le_add h2 h3)))
    exact htot.trans_eq (by
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]; ring)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    set L : ℝ := Real.log (n : ℝ)
    have hL_nn : 0 ≤ L := Real.log_nonneg hn1
    have hL_le : L ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hn_pos; dsimp only [L]; linarith
    let Pfun : ℝ → ℝ := fun s ↦ (n : ℝ) ^ (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) c
    let Dfun : ℝ → ℝ := fun s ↦ (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) b + Pfun s
    have hP_deriv : HasDerivAt Pfun (ic * L * (n : ℝ) ^ ξ c) 0 :=
      hasDerivAt_const_rpow_coord ξ i c hn_pos
    have hD_deriv : HasDerivAt Dfun (ib + ic * L * (n : ℝ) ^ ξ c) 0 :=
      (hasDerivAt_coord_line ξ i b).fun_add hP_deriv
    have hD0_pos : 0 < Dfun 0 := by
      dsimp only [Dfun, Pfun]; simp only [zero_smul, add_zero]
      exact add_pos_of_pos_of_nonneg (hpos b) (Real.rpow_nonneg hn_pos.le _)
    have hev : (fun s : ℝ ↦ partialDeriv j (hillTerm a b c e (n : ℝ))
        (ξ + s • Pi.single i 1)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ ka / Dfun s -
          kb * (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) a / (Dfun s) ^ 2 -
          kc * L * (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) a * Pfun s / (Dfun s) ^ 2 +
          ke :=
      hev_pos.mono fun s hs ↦ by
        dsimp only; rw [partialDeriv_hillTerm_pos a b c e j hn_pos hs]
    have hd1 := (hasDerivAt_const (0 : ℝ) ka).fun_div hD_deriv hD0_pos.ne'
    have hd2 := ((hasDerivAt_coord_line ξ i a).const_mul kb).fun_div
      (hD_deriv.pow 2) (pow_ne_zero 2 hD0_pos.ne')
    have hd3 := ((((hasDerivAt_coord_line ξ i a).const_mul (kc * L)).fun_mul hP_deriv)).fun_div
      (hD_deriv.pow 2) (pow_ne_zero 2 hD0_pos.ne')
    have hd := ((hd1.fun_sub hd2).fun_sub hd3).fun_add (hasDerivAt_const (0 : ℝ) ke)
    change HasDerivAt (fun s : ℝ ↦ ka / Dfun s -
      kb * (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) a / (Dfun s) ^ 2 -
      kc * L * (ξ + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) a * Pfun s / (Dfun s) ^ 2 +
      ke) _ 0 at hd
    rw [partialDeriv2_apply, partialDeriv_apply, hev.deriv_eq, hd.deriv]
    dsimp only [Dfun, Pfun]
    simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    set P : ℝ := (n : ℝ) ^ ξ c; set D : ℝ := ξ b + P
    have hP_nn : 0 ≤ P := Real.rpow_nonneg hn_pos.le _
    have hD_ge : δ ≤ D := by dsimp only [D]; linarith [(hξ b).1]
    have hD_pos : 0 < D := lt_of_lt_of_le hδ hD_ge
    have hinv : 1 / D ≤ 1 / δ := one_div_le_one_div_of_le hδ hD_ge
    have hinv_nn : 0 ≤ 1 / D := (one_div_pos.mpr hD_pos).le
    have hPD : P / D ≤ 1 := (div_le_one hD_pos).mpr (by dsimp only [D]; linarith [hpos b])
    have hPD_nn : 0 ≤ P / D := div_nonneg hP_nn hD_pos.le
    have hsimp : (0 * D - ka * (ib + ic * L * P)) / D ^ 2 -
        (kb * (if i = a then (1 : ℝ) else 0) * D ^ 2 -
          kb * ξ a * (2 * D * (ib + ic * L * P))) / (D ^ 2) ^ 2 -
        ((kc * L * (if i = a then (1 : ℝ) else 0) * P + kc * L * ξ a * (ic * L * P)) * D ^ 2 -
          kc * L * ξ a * P * (2 * D * (ib + ic * L * P))) / (D ^ 2) ^ 2 + 0 =
        -(ka * (ib * (1 / D) ^ 2 + ic * L * (P / D) * (1 / D))) -
          (kb * ia * (1 / D) ^ 2 -
            2 * kb * ξ a * (ib * (1 / D) ^ 3 + ic * L * (P / D) * (1 / D) ^ 2)) -
          kc * L * (ia * (P / D) * (1 / D) + ξ a * ic * L * (P / D) * (1 / D) -
            2 * ξ a * (P / D) * (ib * (1 / D) ^ 2 + ic * L * (P / D) * (1 / D))) := by
      dsimp only [ia, ib, ic, ka, kb, kc, ke]; field_simp [hD_pos.ne']; ring
    rw [show (0 * D - ka * (ib + ic * L * P)) / D ^ 2 -
        ((kb * if i = a then 1 else 0) * D ^ 2 - kb * ξ a * (2 * D * (ib + ic * L * P))) /
          (D ^ 2) ^ 2 -
        (((kc * L * if i = a then 1 else 0) * P + kc * L * ξ a * (ic * L * P)) * D ^ 2 -
          kc * L * ξ a * P * (2 * D * (ib + ic * L * P))) / (D ^ 2) ^ 2 = _ from by
        simpa only [add_zero] using hsimp]
    have hD1 : |ib * (1 / D) ^ 2 + ic * L * (P / D) * (1 / D)| ≤ 1 / δ ^ 2 + (1 / δ) * (n : ℝ) := by
      calc _ ≤ |ib| * (1 / D) ^ 2 + |ic| * L * (P / D) * (1 / D) := by
            refine (abs_add_le _ _).trans_eq ?_
            simp only [abs_mul, abs_pow, abs_of_nonneg hinv_nn, abs_of_nonneg hL_nn,
              abs_of_nonneg hPD_nn]
        _ ≤ 1 * (1 / δ) ^ 2 + 1 * (n : ℝ) * 1 * (1 / δ) := by gcongr
        _ = _ := by ring
    have hD2 : |ib * (1 / D) ^ 3 + ic * L * (P / D) * (1 / D) ^ 2| ≤
        1 / δ ^ 3 + (1 / δ ^ 2) * (n : ℝ) := by
      calc _ ≤ |ib| * (1 / D) ^ 3 + |ic| * L * (P / D) * (1 / D) ^ 2 := by
            refine (abs_add_le _ _).trans_eq ?_
            simp only [abs_mul, abs_pow, abs_of_nonneg hinv_nn, abs_of_nonneg hL_nn,
              abs_of_nonneg hPD_nn]
        _ ≤ 1 * (1 / δ) ^ 3 + 1 * (n : ℝ) * 1 * (1 / δ) ^ 2 := by gcongr
        _ = _ := by ring
    have hT1 : |-(ka * (ib * (1 / D) ^ 2 + ic * L * (P / D) * (1 / D)))| ≤
        1 / δ ^ 2 + (1 / δ) * (n : ℝ) := by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul hka hD1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hT2 : |kb * ia * (1 / D) ^ 2 -
        2 * kb * ξ a * (ib * (1 / D) ^ 3 + ic * L * (P / D) * (1 / D) ^ 2)| ≤
        1 / δ ^ 2 + 2 * R * (1 / δ ^ 3 + (1 / δ ^ 2) * (n : ℝ)) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hinv_nn]
        calc _ ≤ 1 * 1 * (1 / δ) ^ 2 := by gcongr
          _ = 1 / δ ^ 2 := by ring
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
        calc _ ≤ 2 * 1 * R * (1 / δ ^ 3 + (1 / δ ^ 2) * (n : ℝ)) := by gcongr
          _ = _ := by ring
    have hT3 : |kc * L * (ia * (P / D) * (1 / D) + ξ a * ic * L * (P / D) * (1 / D) -
        2 * ξ a * (P / D) * (ib * (1 / D) ^ 2 + ic * L * (P / D) * (1 / D)))| ≤
        (n : ℝ) * (1 / δ + R * (n : ℝ) / δ + 2 * R * (1 / δ ^ 2 + (1 / δ) * (n : ℝ))) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hL_nn]
      refine mul_le_mul (by calc |kc| * L ≤ 1 * (n : ℝ) := by gcongr
        _ = (n : ℝ) := one_mul _) ?_ (abs_nonneg _) (Nat.cast_nonneg _)
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg hPD_nn, abs_of_nonneg hinv_nn]
        calc _ ≤ 1 * 1 * (1 / δ) := by gcongr
          _ = 1 / δ := by ring
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hL_nn, abs_of_nonneg hPD_nn,
        abs_of_nonneg hinv_nn]
        calc _ ≤ R * 1 * (n : ℝ) * 1 * (1 / δ) := by gcongr
          _ = R * (n : ℝ) / δ := by ring
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hPD_nn]
        calc _ ≤ 2 * R * 1 * (1 / δ ^ 2 + (1 / δ) * (n : ℝ)) := by gcongr
          _ = _ := by ring
    have htot := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hT1 hT2)) hT3)
    exact htot.trans_eq (by ring)

private lemma hillTerm_poly_first {d : ℕ} {U : Set (Fin d → ℝ)} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hU_bd : ∀ ξ ∈ U, ∀ m, δ ≤ ξ m ∧ ξ m ≤ R)
    (a b c e idx : Fin d) {N : ℕ} (sp : Fin N) :
    ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv idx (hillTerm a b c e (x sp : ℝ)) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r) := by
  let C : ℝ := max (1 / δ + R / δ ^ 2 + 1) (R / δ)
  refine ⟨C, by positivity, 1, zero_le_one, fun x ξ hξ ↦ ?_⟩
  have hb := partialDeriv_hillTerm_bound a b c e idx hδ (x sp) (hU_bd ξ hξ)
  have hx := coord_le_stateNorm' x sp
  have hC1 : 1 / δ + R / δ ^ 2 + 1 ≤ C := le_max_left _ _
  have hC2 : R / δ ≤ C := le_max_right _ _
  have hRδ : 0 ≤ R / δ := div_nonneg hR hδ.le
  rw [Real.rpow_one]; nlinarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]

private lemma hillTerm_poly_second {d : ℕ} {U : Set (Fin d → ℝ)} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hU_bd : ∀ ξ ∈ U, ∀ m, δ ≤ ξ m ∧ ξ m ≤ R)
    (a b c e i j : Fin d) {N : ℕ} (sp : Fin N) :
    ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv2 i j (hillTerm a b c e (x sp : ℝ)) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r) := by
  let A : ℝ := 2 / δ ^ 2 + 2 * R / δ ^ 3; let B : ℝ := 2 / δ + 4 * R / δ ^ 2; let D : ℝ := 3 * R / δ
  refine ⟨A + B + D, by positivity, 2, by positivity, fun x ξ hξ ↦ ?_⟩
  have hb := partialDeriv2_hillTerm_bound a b c e i j hδ (x sp) (hU_bd ξ hξ)
  have hx := coord_le_stateNorm' x sp
  have hsq : ((x sp : ℕ) : ℝ) ^ 2 ≤ (stateNorm x : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2
  have hx_le : ((x sp : ℕ) : ℝ) ≤ 1 + (stateNorm x : ℝ) ^ 2 :=
    hx.trans (by nlinarith [sq_nonneg ((stateNorm x : ℝ) - 1)])
  have hr2 : (stateNorm x : ℝ) ^ (2 : ℝ) = (stateNorm x : ℝ) ^ 2 := by norm_cast
  have hABD : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D := ⟨by positivity, by positivity, by positivity⟩
  rw [hr2]; nlinarith [sq_nonneg (stateNorm x : ℝ), hABD.1, hABD.2.1, hABD.2.2]

private lemma tsNet_regularity_of_box {U : Set (Fin 10 → ℝ)} (hU_sub : U ⊆ {ξ | ∀ m, 0 < ξ m})
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hU_bd : ∀ ξ ∈ U, ∀ m, δ ≤ ξ m ∧ ξ m ≤ R)
    (i j : Fin 10) : tsNet.SatisfiesPropensityRegularityOn U i j := by
  rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
  have hcd : ∀ k : Fin 4, ∀ x : Fin 2 → ℕ, ContDiffOn ℝ 3 (tsNet.propensity k x) U := fun k x ↦ by
    revert k; refine forall_fin4' ((contDiffOn_hillTerm 0 1 2 3 (x 1)).mono hU_sub)
      (by rw [funext (tsNet_propensity_one x)]; fun_prop)
      ((contDiffOn_hillTerm 5 6 7 8 (x 0)).mono hU_sub)
      (by rw [funext (tsNet_propensity_three x)]; fun_prop)
  have hlin1 : ∀ (idx target : Fin 10) (sp : Fin 2), ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin 2 → ℕ, ∀ ξ ∈ U,
        |partialDeriv idx (fun v : Fin 10 → ℝ ↦ v target * (x sp : ℝ)) ξ| ≤
          C * (1 + (stateNorm x : ℝ) ^ r) := fun idx target sp ↦
    ⟨1, zero_le_one, 1, zero_le_one, fun x ξ _ ↦ by
      rw [partialDeriv_mul_coord', Real.rpow_one, one_mul]
      have hx := coord_le_stateNorm' x sp
      by_cases h : idx = target
      · simp only [h, ↓reduceIte, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (x sp))]; linarith
      · simp only [h, ↓reduceIte, abs_zero]; positivity⟩
  have hlin2 : ∀ (target : Fin 10) (sp : Fin 2), ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin 2 → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (fun v : Fin 10 → ℝ ↦ v target * (x sp : ℝ)) ξ| ≤
          C * (1 + (stateNorm x : ℝ) ^ r) := fun target sp ↦
    ⟨0, le_rfl, 0, le_rfl, fun x ξ _ ↦ by
      rw [partialDeriv2_apply, partialDeriv_apply, show (fun s : ℝ ↦
        partialDeriv j (fun v : Fin 10 → ℝ ↦ v target * (x sp : ℝ))
          (ξ + s • (Pi.single i (1 : ℝ) : Fin 10 → ℝ))) =
        fun _ ↦ if j = target then (x sp : ℝ) else 0 from
          funext fun _ ↦ partialDeriv_mul_coord' j target _ _, deriv_const, abs_zero, zero_mul]⟩
  have h1 : ∀ idx : Fin 10, ∀ k : Fin 4,
      ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin 2 → ℕ, ∀ ξ ∈ U,
        |partialDeriv idx (tsNet.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r) := fun idx ↦
    forall_fin4' (hillTerm_poly_first hδ hR hU_bd 0 1 2 3 idx 1) (hlin1 idx 4 0)
      (hillTerm_poly_first hδ hR hU_bd 5 6 7 8 idx 0) (hlin1 idx 9 1)
  exact ⟨hcd, h1 i, h1 j, forall_fin4' (hillTerm_poly_second hδ hR hU_bd 0 1 2 3 i j 1)
    (hlin2 4 0) (hillTerm_poly_second hδ hR hU_bd 5 6 7 8 i j 0) (hlin2 9 1)⟩

/-- On any bounded positive box $\{\xi : \forall m, \delta < \xi_m < R\}$ with $0 < \delta$,
`tsNet` satisfies `SatisfiesPropensityRegularityOn` for every parameter pair `(i, j)`. -/
theorem tsNet_satisfiesPropensityRegularityOn_posBox {δ R : ℝ} (hδ : 0 < δ) (i j : Fin 10) :
    tsNet.SatisfiesPropensityRegularityOn {ξ : Fin 10 → ℝ | ∀ m, δ < ξ m ∧ ξ m < R} i j :=
  tsNet_regularity_of_box (fun _ hξ m ↦ hδ.trans (hξ m).1) hδ (le_max_right R 0)
    (fun _ hξ m ↦ ⟨(hξ m).1.le, (hξ m).2.le.trans (le_max_left R 0)⟩) i j

/-- On any open box `paramBox θ ε` compactly inside the positive orthant, `tsNet` satisfies
`SatisfiesPropensityRegularityOn` for every parameter pair `(i, j)`. -/
theorem tsNet_satisfiesPropensityRegularityOn_paramBox {θ : Fin 10 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hθ : ∀ m : Fin 10, ε < θ m) (i j : Fin 10) :
    tsNet.SatisfiesPropensityRegularityOn (paramBox θ ε) i j := by
  obtain ⟨δ, hδ_pos, R, hR_pos, hsub⟩ := paramBox_posBounds hε hθ
  exact tsNet_regularity_of_box (fun ξ hξ m ↦ hδ_pos.trans (hsub hξ m).1) hδ_pos hR_pos.le
    (fun ξ hξ m ↦ ⟨(hsub hξ m).1.le, (hsub hξ m).2.le⟩) i j

/-- Nominal non-vacuity witness for Example 5.2: at `tsParam` and `tsInit = 0`, `tsNet`
satisfies `SatisfiesPropensityDynkinOn` and `SatisfiesPropensityRegularityOn` on the open box
`paramBox tsParam (1 / 1000)` for all `(i, j) : Fin 10 × Fin 10`, and `tsObs` has polynomial
growth. -/
theorem ts_nominal_nonvacuity :
    tsParam ∈ paramBox tsParam (1 / 1000) ∧
      IsOpen (paramBox tsParam (1 / 1000)) ∧
      tsNet.SatisfiesPropensityDynkinOn (paramBox tsParam (1 / 1000)) ∧
      (∀ i j : Fin 10, tsNet.SatisfiesPropensityRegularityOn (paramBox tsParam (1 / 1000)) i j) ∧
      HasPolyGrowth tsObs ∧
      tsInit = 0 :=
  ⟨self_mem_paramBox tsParam (by norm_num), isOpen_paramBox tsParam (1 / 1000),
   tsNet_satisfiesPropensityDynkinOn_paramBox (by norm_num) (fun m ↦ by fin_cases m <;> norm_num),
   fun i j ↦ tsNet_satisfiesPropensityRegularityOn_paramBox (by norm_num)
     (fun m ↦ by fin_cases m <;> norm_num) i j,
   hasPolyGrowth_tsObs, rfl⟩

/-- Species swap `(x 0, x 1) ↦ (x 1, x 0)` for the two-species toggle switch. -/
def swapSpecies (x : Fin 2 → ℕ) : Fin 2 → ℕ := ![x 1, x 0]

theorem swapSpecies_def (x : Fin 2 → ℕ) : swapSpecies x = ![x 1, x 0] := by rfl
@[simp, grind =] theorem swapSpecies_zero (x : Fin 2 → ℕ) : swapSpecies x 0 = x 1 := by rfl
@[simp, grind =] theorem swapSpecies_one (x : Fin 2 → ℕ) : swapSpecies x 1 = x 0 := by rfl

theorem swapSpecies_involutive : Function.Involutive swapSpecies := fun x ↦ by
  ext c; fin_cases c <;> simp

/-- Parameter block swap `(0..4) ↔ (5..9)` for `tsNet`. -/
def swapTSParam (θ : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ![θ 5, θ 6, θ 7, θ 8, θ 9, θ 0, θ 1, θ 2, θ 3, θ 4]

theorem swapTSParam_def (θ : Fin 10 → ℝ) :
    swapTSParam θ = ![θ 5, θ 6, θ 7, θ 8, θ 9, θ 0, θ 1, θ 2, θ 3, θ 4] := by rfl
@[simp, grind =] theorem swapTSParam_apply (θ : Fin 10 → ℝ) (m : Fin 10) :
    swapTSParam θ m = (![θ 5, θ 6, θ 7, θ 8, θ 9, θ 0, θ 1, θ 2, θ 3, θ 4] : Fin 10 → ℝ) m :=
  by rfl

theorem swapTSParam_involutive : Function.Involutive swapTSParam := fun θ ↦ by
  ext m; fin_cases m <;> rfl

/-- Reaction-channel involution `(0 ↔ 2, 1 ↔ 3)` for `tsNet`. -/
def swapTSReaction : Equiv.Perm (Fin 4) where
  toFun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  invFun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

@[simp, grind =] theorem swapTSReaction_zero : swapTSReaction 0 = 2 := by rfl
@[simp, grind =] theorem swapTSReaction_one : swapTSReaction 1 = 3 := by rfl
@[simp, grind =] theorem swapTSReaction_two : swapTSReaction 2 = 0 := by rfl
@[simp, grind =] theorem swapTSReaction_three : swapTSReaction 3 = 1 := by rfl

private lemma tsNet_propensity_swap (k : Fin 4) (x : Fin 2 → ℕ) (θ : Fin 10 → ℝ) :
    tsNet.propensity (swapTSReaction k) (swapSpecies x) (swapTSParam θ) =
      tsNet.propensity k x θ := by
  fin_cases k <;> simp

private lemma tsNet_srnJumpMap_swap (k : Fin 4) (x : Fin 2 → ℕ) :
    tsNet.srnJumpMap (swapTSReaction k) (swapSpecies x) = swapSpecies (tsNet.srnJumpMap k x) := by
  rw [ReactionNetwork.srnJumpMap_apply, ReactionNetwork.srnJumpMap_apply]
  have hadm_eq : IsAdmissibleStep (tsNet.stoich (swapTSReaction k)) (swapSpecies x) ↔
      IsAdmissibleStep (tsNet.stoich k) x := by
    rw [isAdmissibleStep_iff, isAdmissibleStep_iff, Fin.forall_fin_two, Fin.forall_fin_two]
    fin_cases k <;> simp [swapSpecies]
  by_cases hadm : IsAdmissibleStep (tsNet.stoich k) x
  · have hadm' := hadm_eq.mpr hadm
    have h0 := displaceState_apply_of_admissible hadm 0
    have h1 := displaceState_apply_of_admissible hadm 1
    have h0' := displaceState_apply_of_admissible hadm' 0
    have h1' := displaceState_apply_of_admissible hadm' 1
    ext c; zify; fin_cases c
    · change ((displaceState (tsNet.stoich (swapTSReaction k)) (swapSpecies x) 0 : ℕ) : ℤ) =
        ((swapSpecies (displaceState (tsNet.stoich k) x) 0 : ℕ) : ℤ)
      rw [swapSpecies_zero, h0', h1]; fin_cases k <;> simp [swapSpecies]
    · change ((displaceState (tsNet.stoich (swapTSReaction k)) (swapSpecies x) 1 : ℕ) : ℤ) =
        ((swapSpecies (displaceState (tsNet.stoich k) x) 1 : ℕ) : ℤ)
      rw [swapSpecies_one, h1', h0]; fin_cases k <;> simp [swapSpecies]
  · have hadm' : ¬ IsAdmissibleStep (tsNet.stoich (swapTSReaction k)) (swapSpecies x) := by
      rwa [hadm_eq]
    rw [displaceState_of_not_admissible hadm', displaceState_of_not_admissible hadm]

private lemma jumpStepPMF_eq_ite {S ι : Type*} [Fintype ι] (Δ : ι → S → S) (Φ : ι → S → ℝ)
    (x : S) : jumpStepPMF Δ Φ x = if hpos : 0 < ∑ i : ι, max (Φ i x) 0 then
      (PMF.ofFintype (fun i : ι ↦ ENNReal.ofReal (max (Φ i x) 0 / ∑ j : ι, max (Φ j x) 0)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (le_max_right _ _) hpos.le),
          ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])).map (fun i ↦ Δ i x)
    else PMF.pure x := rfl

/-- Exact species/parameter swap symmetry of `tsNet` (`main.tex:864`): swapping species
`(x 0, x 1) ↔ (x 1, x 0)` and parameter blocks `(0..4) ↔ (5..9)` preserves propensities (up to
the reaction permutation `swapTSReaction`), the path law, and `tsNet.expectedOutput`. -/
theorem tsNet_species_param_symmetry (θ : Fin 10 → ℝ) (x : Fin 2 → ℕ)
    (f : (Fin 2 → ℕ) → ℝ) (t : ℝ≥0) :
    (∀ k : Fin 4, tsNet.propensity (swapTSReaction k) (swapSpecies x) (swapTSParam θ) =
        tsNet.propensity k x θ) ∧
      tsNet.expectedOutput (swapTSParam θ) (swapSpecies x) f t =
        tsNet.expectedOutput θ x (f ∘ swapSpecies) t := by
  refine ⟨fun k ↦ tsNet_propensity_swap k x θ, ?_⟩
  let Φ : (Fin 2 → ℕ) × ℝ≥0∞ → (Fin 2 → ℕ) × ℝ≥0∞ := Prod.map swapSpecies id
  have hΦ : Measurable Φ := measurable_of_countable swapSpecies |>.prodMap measurable_id
  have htot : ∀ y : Fin 2 → ℕ,
      totalJumpRate (tsNet.srnRate (swapTSParam θ)) (swapSpecies y) =
        totalJumpRate (tsNet.srnRate θ) y := fun y ↦ by
    rw [totalJumpRate_apply, totalJumpRate_apply]
    refine (Fintype.sum_equiv swapTSReaction _ _ fun k ↦ ?_).symm
    rw [ReactionNetwork.srnRate_apply, ReactionNetwork.srnRate_apply, tsNet_propensity_swap]
  have hstep : ∀ p : (Fin 2 → ℕ) × ℝ≥0∞,
      (jumpChainKernel tsNet.srnJumpMap (tsNet.srnRate θ) p).map Φ =
        jumpChainKernel tsNet.srnJumpMap (tsNet.srnRate (swapTSParam θ)) (Φ p) := fun p ↦ by
    rw [jumpChainKernel_apply, jumpChainKernel_apply]
    have hprod : ((jumpStepKernel tsNet.srnJumpMap (tsNet.srnRate θ) p.1).prod
        (waitingKernel (tsNet.srnRate θ) p.1)).map Φ =
        ((jumpStepKernel tsNet.srnJumpMap (tsNet.srnRate θ) p.1).map swapSpecies).prod
          (waitingKernel (tsNet.srnRate θ) p.1) := by
      refine (Measure.prod_eq fun A C hA hC ↦ ?_).symm
      rw [Measure.map_apply hΦ (hA.prod hC),
        show Φ ⁻¹' (A ×ˢ C) = (swapSpecies ⁻¹' A) ×ˢ C from rfl,
        Measure.prod_prod, Measure.map_apply (measurable_of_countable swapSpecies) hA]
    dsimp only [Φ] at hprod ⊢; rw [hprod]; dsimp only [Prod.map_fst, Prod.map_snd, id_eq]
    have hwait : waitingKernel (tsNet.srnRate θ) p.1 =
        waitingKernel (tsNet.srnRate (swapTSParam θ)) (swapSpecies p.1) := by
      rw [waitingKernel_def, waitingKernel_def, htot p.1]
    have hjump : (jumpStepKernel tsNet.srnJumpMap (tsNet.srnRate θ) p.1).map swapSpecies =
        jumpStepKernel tsNet.srnJumpMap (tsNet.srnRate (swapTSParam θ)) (swapSpecies p.1) := by
      refine Measure.ext_of_singleton fun z ↦ ?_
      rw [Measure.map_apply (measurable_of_countable swapSpecies) (measurableSet_singleton z),
        jumpStepKernel_def, jumpStepKernel_def, Kernel.ofPMF_apply, Kernel.ofPMF_apply]
      have hpre : swapSpecies ⁻¹' ({z} : Set (Fin 2 → ℕ)) = {swapSpecies z} := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, swapSpecies_involutive], fun h ↦ by rw [h,
          swapSpecies_involutive]⟩
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      have hsum_pos : (∑ k : Fin 4, max (tsNet.srnRate θ k p.1) 0) =
          ∑ k : Fin 4, max (tsNet.srnRate (swapTSParam θ) k (swapSpecies p.1)) 0 :=
        Fintype.sum_equiv swapTSReaction _ _ fun k ↦ by
          rw [ReactionNetwork.srnRate_apply, ReactionNetwork.srnRate_apply, tsNet_propensity_swap]
      rw [jumpStepPMF_eq_ite, jumpStepPMF_eq_ite]
      split_ifs with h1 h2 h3
      · simp only [PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) fun k hk ↦ (hk (Finset.mem_univ k)).elim]
        refine Fintype.sum_equiv swapTSReaction _ _ fun k ↦ ?_
        have hjm : (swapSpecies z = tsNet.srnJumpMap k p.1) ↔
            (z = tsNet.srnJumpMap (swapTSReaction k) (swapSpecies p.1)) := by
          rw [tsNet_srnJumpMap_swap]
          exact ⟨fun h ↦ by rw [← h, swapSpecies_involutive],
            fun h ↦ by rw [h, swapSpecies_involutive]⟩
        simp only [PMF.ofFintype_apply]
        split_ifs with ha hb hc
        · rw [← hsum_pos, ReactionNetwork.srnRate_apply, ReactionNetwork.srnRate_apply,
            tsNet_propensity_swap]
        · exact absurd (hjm.mp ha) hb
        · exact absurd (hjm.mpr hc) ha
        · rfl
      · exact absurd (hsum_pos ▸ h1) h2
      · exact absurd (hsum_pos.symm ▸ h3) h1
      · simp only [PMF.pure_apply]
        have hxy : (swapSpecies z = p.1) ↔ (z = swapSpecies p.1) :=
          ⟨fun h ↦ by rw [← h, swapSpecies_involutive], fun h ↦ by rw [h, swapSpecies_involutive]⟩
        split_ifs with ha hb hc
        · rfl
        · exact absurd (hxy.mp ha) hb
        · exact absurd (hxy.mpr hc) ha
        · rfl
    rw [hwait, hjump]
  have hlaw : (tsNet.srnLaw θ x).map (fun ω n ↦ Φ (ω n)) =
      tsNet.srnLaw (swapTSParam θ) (swapSpecies x) := by
    rw [ReactionNetwork.srnLaw_def, ReactionNetwork.srnLaw_def, jumpChainLaw_def, jumpChainLaw_def]
    have hcomp := MeasureTheory.Measure.markovChainLaw_map_comp
      (Measure.dirac (x, (0 : ℝ≥0∞)))
      (jumpChainKernel tsNet.srnJumpMap (tsNet.srnRate θ))
      (jumpChainKernel tsNet.srnJumpMap (tsNet.srnRate (swapTSParam θ))) hΦ hstep
    simpa [Φ, Measure.map_dirac' hΦ] using hcomp
  rw [ReactionNetwork.expectedOutput_def, ReactionNetwork.expectedOutput_def, ← hlaw]
  have hm_map : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × ℝ≥0∞ ↦ fun n ↦ Φ (ω n)) :=
    measurable_pi_iff.mpr fun n ↦ hΦ.comp (measurable_pi_apply n)
  have hm_f : Measurable (fun ω : ℕ → (Fin 2 → ℕ) × ℝ≥0∞ ↦ f (jumpProcess ω t)) :=
    (measurable_of_countable f).comp (measurable_jumpProcess t)
  rw [integral_map hm_map.aemeasurable hm_f.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hjmp : jumpProcess (fun n ↦ Φ (ω n)) t = swapSpecies (jumpProcess ω t) := by
    simp only [jumpProcess_def, jumpCountAt_def, jumpTime_def, Φ, Prod.map_fst, Prod.map_snd, id_eq]
    rfl
  dsimp only; rw [hjmp]; rfl

end ToggleSwitch

/-! ### 4. Example 5.3: Antithetic Integral Controller -/

section AntitheticIntegralController

/-- Antithetic integral controller stochastic reaction network (`main.tex:866-888`, Figure 6).
Species `0, 1, 2, 3` correspond to $\mathbf{S_1}, \mathbf{S_2}, \mathbf{S_3}, \mathbf{S_4}$ in
1-based paper indexing. -/
def aicNet : ReactionNetwork 4 7 7 where
  stoich := fun
    | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![-1, 0, 0, 0] | 3 => ![0, -1, 0, 0]
    | 4 => ![0, 0, 0, 1] | 5 => ![0, 0, -1, -1] | 6 => ![0, 0, 1, 0]
  propensity := fun
    | 0 => fun x θ ↦ θ 0 * (x 2 : ℝ) | 1 => fun x θ ↦ θ 1 * (x 0 : ℝ)
    | 2 => fun x θ ↦ θ 2 * (x 0 : ℝ) | 3 => fun x θ ↦ θ 3 * (x 1 : ℝ)
    | 4 => fun x θ ↦ θ 4 * (x 1 : ℝ) | 5 => fun x θ ↦ θ 5 * (x 2 : ℝ) * (x 3 : ℝ)
    | 6 => fun _ θ ↦ θ 6

theorem aicNet_def : aicNet =
    { stoich := fun
        | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![-1, 0, 0, 0] | 3 => ![0, -1, 0, 0]
        | 4 => ![0, 0, 0, 1] | 5 => ![0, 0, -1, -1] | 6 => ![0, 0, 1, 0]
      propensity := fun
        | 0 => fun x θ ↦ θ 0 * (x 2 : ℝ) | 1 => fun x θ ↦ θ 1 * (x 0 : ℝ)
        | 2 => fun x θ ↦ θ 2 * (x 0 : ℝ) | 3 => fun x θ ↦ θ 3 * (x 1 : ℝ)
        | 4 => fun x θ ↦ θ 4 * (x 1 : ℝ) | 5 => fun x θ ↦ θ 5 * (x 2 : ℝ) * (x 3 : ℝ)
        | 6 => fun _ θ ↦ θ 6 } := by rfl

@[simp, grind =] theorem aicNet_stoich_zero : aicNet.stoich 0 = ![1, 0, 0, 0] := by rfl
@[simp, grind =] theorem aicNet_stoich_one : aicNet.stoich 1 = ![0, 1, 0, 0] := by rfl
@[simp, grind =] theorem aicNet_stoich_two : aicNet.stoich 2 = ![-1, 0, 0, 0] := by rfl
@[simp, grind =] theorem aicNet_stoich_three : aicNet.stoich 3 = ![0, -1, 0, 0] := by rfl
@[simp, grind =] theorem aicNet_stoich_four : aicNet.stoich 4 = ![0, 0, 0, 1] := by rfl
@[simp, grind =] theorem aicNet_stoich_five : aicNet.stoich 5 = ![0, 0, -1, -1] := by rfl
@[simp, grind =] theorem aicNet_stoich_six : aicNet.stoich 6 = ![0, 0, 1, 0] := by rfl
@[simp, grind =] theorem aicNet_propensity_zero (x : Fin 4 → ℕ) (θ : Fin 7 → ℝ) :
    aicNet.propensity 0 x θ = θ 0 * (x 2 : ℝ) := by rfl
@[simp, grind =] theorem aicNet_propensity_one (x : Fin 4 → ℕ) (θ : Fin 7 → ℝ) :
    aicNet.propensity 1 x θ = θ 1 * (x 0 : ℝ) := by rfl
@[simp, grind =] theorem aicNet_propensity_two (x : Fin 4 → ℕ) (θ : Fin 7 → ℝ) :
    aicNet.propensity 2 x θ = θ 2 * (x 0 : ℝ) := by rfl
@[simp, grind =] theorem aicNet_propensity_three (x : Fin 4 → ℕ) (θ : Fin 7 → ℝ) :
    aicNet.propensity 3 x θ = θ 3 * (x 1 : ℝ) := by rfl
@[simp, grind =] theorem aicNet_propensity_four (x : Fin 4 → ℕ) (θ : Fin 7 → ℝ) :
    aicNet.propensity 4 x θ = θ 4 * (x 1 : ℝ) := by rfl
@[simp, grind =] theorem aicNet_propensity_five (x : Fin 4 → ℕ) (θ : Fin 7 → ℝ) :
    aicNet.propensity 5 x θ = θ 5 * (x 2 : ℝ) * (x 3 : ℝ) := by rfl
@[simp, grind =] theorem aicNet_propensity_six (x : Fin 4 → ℕ) (θ : Fin 7 → ℝ) :
    aicNet.propensity 6 x θ = θ 6 := by rfl

/-- Nominal parameters $(0.6, 1.7329, 0.3466, 0.0023, 0.1, 10.0, 0.5)$ for Example 5.3. -/
def aicParam : Fin 7 → ℝ := ![0.6, 1.7329, 0.3466, 0.0023, 0.1, 10.0, 0.5]

theorem aicParam_def : aicParam = ![0.6, 1.7329, 0.3466, 0.0023, 0.1, 10.0, 0.5] := by rfl

@[simp, grind =] theorem aicParam_apply (m : Fin 7) :
    aicParam m = (![0.6, 1.7329, 0.3466, 0.0023, 0.1, 10.0, 0.5] : Fin 7 → ℝ) m := by rfl

theorem aicParam_pos (m : Fin 7) : 0 < aicParam m := by fin_cases m <;> norm_num

/-- Initial state $x = (0, 0, 0, 0)$ for Example 5.3. -/
def aicInit : Fin 4 → ℕ := 0

theorem aicInit_def : aicInit = 0 := by rfl
@[simp, grind =] theorem aicInit_apply (c : Fin 4) : aicInit c = 0 := by rfl

/-- First protein output observable $f(x) = x_1$ ($x_2$ in 1-based indexing) for Example 5.3. -/
def aicObs1 (x : Fin 4 → ℕ) : ℝ := (x 1 : ℝ)

theorem aicObs1_def : aicObs1 = fun x ↦ (x 1 : ℝ) := by rfl
@[simp, grind =] theorem aicObs1_apply (x : Fin 4 → ℕ) : aicObs1 x = (x 1 : ℝ) := by rfl

/-- Second protein output observable $f(x) = x_1^2$ ($x_2^2$ in 1-based indexing) for Example 5.3.
-/
def aicObs2 (x : Fin 4 → ℕ) : ℝ := (x 1 : ℝ) ^ 2

theorem aicObs2_def : aicObs2 = fun x ↦ (x 1 : ℝ) ^ 2 := by rfl
@[simp, grind =] theorem aicObs2_apply (x : Fin 4 → ℕ) : aicObs2 x = (x 1 : ℝ) ^ 2 := by rfl

theorem hasPolyGrowth_aicObs1 : HasPolyGrowth aicObs1 := hasPolyGrowth_coord' 1

theorem hasPolyGrowth_aicObs2 : HasPolyGrowth aicObs2 := by
  rw [hasPolyGrowth_iff]
  refine ⟨1, zero_le_one, 2, by positivity, fun x ↦ ?_⟩
  rw [aicObs2_apply, abs_of_nonneg (sq_nonneg _), one_mul]
  have hr2 : (stateNorm x : ℝ) ^ (2 : ℝ) = (stateNorm x : ℝ) ^ 2 := by norm_cast
  have hle : (x 1 : ℝ) ^ 2 ≤ (stateNorm x : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (coord_le_stateNorm' x 1) 2
  rw [hr2]; linarith

/-- Positive-drift reaction set for `aicNet`: `positiveDriftSet aicNet.stoich = {0, 1, 4, 6}`.
In particular, the quadratic annihilation reaction `k = 5` (`![0, 0, -1, -1]`) has net
stoichiometry `-2 < 0` and is excluded from `positiveDriftSet`. -/
theorem aicNet_positiveDriftSet : positiveDriftSet aicNet.stoich = {0, 1, 4, 6} := by
  ext k; rw [mem_positiveDriftSet_iff]; fin_cases k <;> simp [Fin.sum_univ_four]

/-- On any bounded open positive region $\{\xi : \forall m, 0 < \xi_m < R\}$, `aicNet` satisfies
`SatisfiesPropensityDynkinOn`. -/
theorem aicNet_satisfiesPropensityDynkinOn_posBox {R : ℝ} (hR : 0 < R) :
    aicNet.SatisfiesPropensityDynkinOn {ξ : Fin 7 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} := by
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
  refine ⟨fun k x ξ hξ ↦ ?_, fun k x ξ _ hp ↦ ?_, 4 * R, by positivity, fun x ξ hξ ↦ ?_⟩
  · revert k; refine forall_fin7'
      (mul_nonneg (hξ 0).1.le (Nat.cast_nonneg _)) (mul_nonneg (hξ 1).1.le (Nat.cast_nonneg _))
      (mul_nonneg (hξ 2).1.le (Nat.cast_nonneg _)) (mul_nonneg (hξ 3).1.le (Nat.cast_nonneg _))
      (mul_nonneg (hξ 4).1.le (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (hξ 5).1.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (hξ 6).1.le
  · rw [isAdmissibleStep_iff]; revert k hp
    refine forall_fin7' (fun _ c ↦ by fin_cases c <;> simp; omega)
      (fun _ c ↦ by fin_cases c <;> simp; omega)
      (fun hp c ↦ by
        have hx0 : 0 < x 0 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
        fin_cases c <;> simp; omega)
      (fun hp c ↦ by
        have hx1 : 0 < x 1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
        fin_cases c <;> simp; omega)
      (fun _ c ↦ by fin_cases c <;> simp; omega)
      (fun hp c ↦ by
        have hx2 : 0 < x 2 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
        have hx3 : 0 < x 3 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
        fin_cases c <;> simp <;> omega)
      (fun _ c ↦ by fin_cases c <;> simp; omega)
  · rw [aicNet_positiveDriftSet, show (∑ k ∈ ({0, 1, 4, 6} : Finset (Fin 7)),
        aicNet.propensity k x ξ) = ξ 0 * (x 2 : ℝ) + ξ 1 * (x 0 : ℝ) + ξ 4 * (x 1 : ℝ) + ξ 6 by
      simp [Finset.sum_insert]; ring]
    have h0 := mul_le_mul (hξ 0).2.le (coord_le_stateNorm' x 2) (Nat.cast_nonneg _) hR.le
    have h1 := mul_le_mul (hξ 1).2.le (coord_le_stateNorm' x 0) (Nat.cast_nonneg _) hR.le
    have h4 := mul_le_mul (hξ 4).2.le (coord_le_stateNorm' x 1) (Nat.cast_nonneg _) hR.le
    have h6 : ξ 6 ≤ R := (hξ 6).2.le; nlinarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]

/-- On any open box `paramBox θ ε` compactly inside the positive orthant, `aicNet` satisfies
`SatisfiesPropensityDynkinOn`. -/
theorem aicNet_satisfiesPropensityDynkinOn_paramBox {θ : Fin 7 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hθ : ∀ m : Fin 7, ε < θ m) : aicNet.SatisfiesPropensityDynkinOn (paramBox θ ε) := by
  obtain ⟨δ, hδ_pos, R, hR_pos, hsub⟩ := paramBox_posBounds hε hθ
  have hsub' : paramBox θ ε ⊆ {ξ : Fin 7 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} := fun ξ hξ m ↦
    ⟨hδ_pos.trans (hsub hξ m).1, (hsub hξ m).2⟩
  obtain ⟨hnn, hadm, C, hC, hpos⟩ := (ReactionNetwork.satisfiesPropensityDynkinOn_def aicNet _).mp
    (aicNet_satisfiesPropensityDynkinOn_posBox hR_pos)
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
  exact ⟨fun k x ξ hξ ↦ hnn k x ξ (hsub' hξ), fun k x ξ hξ ↦ hadm k x ξ (hsub' hξ),
    C, hC, fun x ξ hξ ↦ hpos x ξ (hsub' hξ)⟩

private lemma partialDeriv_aic (k i : Fin 7) (x : Fin 4 → ℕ) (ξ : Fin 7 → ℝ) :
    partialDeriv i (aicNet.propensity k x) ξ =
      match k with
      | 0 => if i = 0 then (x 2 : ℝ) else 0 | 1 => if i = 1 then (x 0 : ℝ) else 0
      | 2 => if i = 2 then (x 0 : ℝ) else 0 | 3 => if i = 3 then (x 1 : ℝ) else 0
      | 4 => if i = 4 then (x 1 : ℝ) else 0 | 5 => if i = 5 then (x 2 : ℝ) * (x 3 : ℝ) else 0
      | 6 => if i = 6 then 1 else 0 := by
  revert k; refine forall_fin7'
    (by rw [funext (aicNet_propensity_zero x)]; exact partialDeriv_mul_coord' i 0 (x 2 : ℝ) ξ)
    (by rw [funext (aicNet_propensity_one x)]; exact partialDeriv_mul_coord' i 1 (x 0 : ℝ) ξ)
    (by rw [funext (aicNet_propensity_two x)]; exact partialDeriv_mul_coord' i 2 (x 0 : ℝ) ξ)
    (by rw [funext (aicNet_propensity_three x)]; exact partialDeriv_mul_coord' i 3 (x 1 : ℝ) ξ)
    (by rw [funext (aicNet_propensity_four x)]; exact partialDeriv_mul_coord' i 4 (x 1 : ℝ) ξ)
    (by simpa [mul_assoc] using partialDeriv_mul_coord' i 5 ((x 2 : ℝ) * (x 3 : ℝ)) ξ)
    (by simpa using partialDeriv_mul_coord' i 6 1 ξ)

/-- All second-order parameter partial derivatives of `aicNet` propensities vanish identically. -/
theorem aicNet_partialDeriv2_eq_zero (k i j : Fin 7) (x : Fin 4 → ℕ) (ξ : Fin 7 → ℝ) :
    partialDeriv2 i j (aicNet.propensity k x) ξ = 0 := by
  rw [partialDeriv2_apply, partialDeriv_apply,
    show (fun s : ℝ ↦ partialDeriv j (aicNet.propensity k x)
      (ξ + s • (Pi.single i (1 : ℝ) : Fin 7 → ℝ))) =
      fun _ ↦ partialDeriv j (aicNet.propensity k x) ξ from
      funext fun _ ↦ by rw [partialDeriv_aic, partialDeriv_aic], deriv_const]

/-- `aicNet` satisfies `SatisfiesPropensityRegularityOn` globally on $\mathbb{R}^7$ for every
parameter index pair `(i, j)`. -/
theorem aicNet_satisfiesPropensityRegularityOn_univ (i j : Fin 7) :
    aicNet.SatisfiesPropensityRegularityOn Set.univ i j := by
  rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
  have hbound : ∀ (m k : Fin 7) (x : Fin 4 → ℕ) (ξ : Fin 7 → ℝ),
      |partialDeriv m (aicNet.propensity k x) ξ| ≤ 1 * (1 + (stateNorm x : ℝ) ^ (2 : ℝ)) := by
    intro m k x ξ
    rw [partialDeriv_aic, one_mul, show (stateNorm x : ℝ) ^ (2 : ℝ) =
      (stateNorm x : ℝ) ^ 2 by norm_cast]
    have hnn : 0 ≤ (stateNorm x : ℝ) := Nat.cast_nonneg _
    have hlin : ∀ c : Fin 4, (x c : ℝ) ≤ 1 + (stateNorm x : ℝ) ^ 2 := fun c ↦ by
      have hc := coord_le_stateNorm' x c; nlinarith [sq_nonneg ((stateNorm x : ℝ) - 1)]
    have hprod : (x 2 : ℝ) * (x 3 : ℝ) ≤ (stateNorm x : ℝ) ^ 2 :=
      (mul_le_mul (coord_le_stateNorm' x 2) (coord_le_stateNorm' x 3)
        (Nat.cast_nonneg _) hnn).trans (le_of_eq (sq _).symm)
    fin_cases k <;> dsimp only <;> split_ifs <;> first
      | (rw [abs_zero]; positivity)
      | (rw [abs_one]; nlinarith [sq_nonneg (stateNorm x : ℝ)])
      | (rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hlin _)
      | (rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]; linarith)
  refine ⟨fun k x ↦ ?_, fun k ↦ ⟨1, zero_le_one, 2, by positivity, fun x ξ _ ↦ hbound i k x ξ⟩,
    fun k ↦ ⟨1, zero_le_one, 2, by positivity, fun x ξ _ ↦ hbound j k x ξ⟩,
    fun k ↦ ⟨0, le_rfl, 0, le_rfl, fun x ξ _ ↦ by
      rw [aicNet_partialDeriv2_eq_zero, abs_zero, zero_mul]⟩⟩
  revert k; refine forall_fin7' (by rw [funext (aicNet_propensity_zero x)]; fun_prop)
    (by rw [funext (aicNet_propensity_one x)]; fun_prop)
    (by rw [funext (aicNet_propensity_two x)]; fun_prop)
    (by rw [funext (aicNet_propensity_three x)]; fun_prop)
    (by rw [funext (aicNet_propensity_four x)]; fun_prop)
    (by rw [funext (aicNet_propensity_five x)]; fun_prop)
    (by rw [funext (aicNet_propensity_six x)]; fun_prop)

private lemma aic_regularity_mono {U : Set (Fin 7 → ℝ)} {i j : Fin 7}
    (h : aicNet.SatisfiesPropensityRegularityOn Set.univ i j) :
    aicNet.SatisfiesPropensityRegularityOn U i j := by
  rw [ReactionNetwork.satisfiesPropensityRegularityOn_def] at h ⊢
  rcases h with ⟨hcd, h1, h2, h3⟩
  refine ⟨fun k x ↦ (hcd k x).mono (Set.subset_univ U),
    fun k ↦ let ⟨C, hC, r, hr, hb⟩ := h1 k; ⟨C, hC, r, hr, fun x ξ _ ↦ hb x ξ trivial⟩,
    fun k ↦ let ⟨C, hC, r, hr, hb⟩ := h2 k; ⟨C, hC, r, hr, fun x ξ _ ↦ hb x ξ trivial⟩,
    fun k ↦ let ⟨C, hC, r, hr, hb⟩ := h3 k; ⟨C, hC, r, hr, fun x ξ _ ↦ hb x ξ trivial⟩⟩

/-- On any bounded open positive region $\{\xi : \forall m, 0 < \xi_m < R\}$, `aicNet` satisfies
`SatisfiesPropensityRegularityOn` for every parameter pair `(i, j)`. -/
theorem aicNet_satisfiesPropensityRegularityOn_posBox (R : ℝ) (i j : Fin 7) :
    aicNet.SatisfiesPropensityRegularityOn {ξ : Fin 7 → ℝ | ∀ m, 0 < ξ m ∧ ξ m < R} i j :=
  aic_regularity_mono (aicNet_satisfiesPropensityRegularityOn_univ i j)

/-- On any open box `paramBox θ ε`, `aicNet` satisfies `SatisfiesPropensityRegularityOn` for
every parameter pair `(i, j)`. -/
theorem aicNet_satisfiesPropensityRegularityOn_paramBox (θ : Fin 7 → ℝ) (ε : ℝ) (i j : Fin 7) :
    aicNet.SatisfiesPropensityRegularityOn (paramBox θ ε) i j :=
  aic_regularity_mono (aicNet_satisfiesPropensityRegularityOn_univ i j)

/-- Nominal non-vacuity witness for Example 5.3: at `aicParam` and `aicInit = 0`, `aicNet`
satisfies `SatisfiesPropensityDynkinOn` and `SatisfiesPropensityRegularityOn` on the open box
`paramBox aicParam (1 / 1000)` for all `(i, j) : Fin 7 × Fin 7`, and both `aicObs1` and `aicObs2`
have polynomial growth. -/
theorem aic_nominal_nonvacuity :
    aicParam ∈ paramBox aicParam (1 / 1000) ∧
      IsOpen (paramBox aicParam (1 / 1000)) ∧
      aicNet.SatisfiesPropensityDynkinOn (paramBox aicParam (1 / 1000)) ∧
      (∀ i j : Fin 7,
        aicNet.SatisfiesPropensityRegularityOn (paramBox aicParam (1 / 1000)) i j) ∧
      HasPolyGrowth aicObs1 ∧
      HasPolyGrowth aicObs2 ∧
      aicInit = 0 :=
  ⟨self_mem_paramBox aicParam (by norm_num), isOpen_paramBox aicParam (1 / 1000),
   aicNet_satisfiesPropensityDynkinOn_paramBox (by norm_num) (fun m ↦ by fin_cases m <;> norm_num),
   fun i j ↦ aicNet_satisfiesPropensityRegularityOn_paramBox aicParam (1 / 1000) i j,
   hasPolyGrowth_aicObs1, hasPolyGrowth_aicObs2, rfl⟩

/-- Antithetic controller difference function $g(x) = x_2 - x_3$ ($x_3 - x_4$ in 1-based indexing).
-/
def aicControllerDiff (x : Fin 4 → ℕ) : ℝ := (x 2 : ℝ) - (x 3 : ℝ)

theorem aicControllerDiff_def : aicControllerDiff = fun x : Fin 4 → ℕ ↦ (x 2 : ℝ) - (x 3 : ℝ) :=
  by rfl
@[simp, grind =] theorem aicControllerDiff_apply (x : Fin 4 → ℕ) :
    aicControllerDiff x = (x 2 : ℝ) - (x 3 : ℝ) := by rfl

private lemma aic_displace_coord {k : Fin 7} {x : Fin 4 → ℕ} {c : Fin 4}
    (hadm : IsAdmissibleStep (aicNet.stoich k) x) :
    (displaceState (aicNet.stoich k) x c : ℝ) = (x c : ℝ) + (aicNet.stoich k c : ℝ) := by
  exact_mod_cast displaceState_apply_of_admissible hadm c

private lemma aic_stateDiff_controllerDiff (k : Fin 7) (x : Fin 4 → ℕ) :
    stateDiff (aicNet.stoich k) aicControllerDiff x =
      match k with | 4 => -1 | 6 => 1 | _ => 0 := by
  by_cases hadm : IsAdmissibleStep (aicNet.stoich k) x
  · rw [stateDiff_apply, aicControllerDiff_apply, aicControllerDiff_apply,
      aic_displace_coord hadm, aic_displace_coord hadm]
    fin_cases k <;> simp
  · rw [stateDiff_apply, displaceState_of_not_admissible hadm, sub_self]
    have hadm0146 : ∀ k' ∈ ({0, 1, 4, 6} : Finset (Fin 7)), IsAdmissibleStep (aicNet.stoich k') x :=
      fun k' hk' ↦ by
        rw [isAdmissibleStep_iff]; fin_cases k' <;>
          first | exact absurd hk' (by decide) | (intro c; fin_cases c <;> simp; omega)
    fin_cases k <;> first | exact absurd (hadm0146 _ (by decide)) hadm | rfl

/-- Exact generator action on the antithetic integral controller difference
$g(x) = x_2 - x_3$ ($x_3 - x_4$ in 1-based indexing):
$(\mathbb{A}_\theta g)(x) = \theta_6 - \theta_4 x_1$ ($\theta_7 - \theta_5 x_2$ in 1-based
indexing).
-/
theorem aicNet_srnGenerator_controllerDiff (θ : Fin 7 → ℝ) (x : Fin 4 → ℕ) :
    aicNet.srnGenerator θ aicControllerDiff x = θ 6 - θ 4 * (x 1 : ℝ) := by
  rw [ReactionNetwork.srnGenerator_apply, Fin.sum_univ_seven]
  simp only [aicNet_propensity_zero, aicNet_propensity_one, aicNet_propensity_two,
    aicNet_propensity_three, aicNet_propensity_four, aicNet_propensity_five,
    aicNet_propensity_six, aic_stateDiff_controllerDiff]
  ring

/-- Stationary mean of the controlled protein `aicObs1` ($x_2$ in 1-based indexing) for Example 5.3:
for any stationary probability measure $\pi$ satisfying $\int (\mathbb{A}_\theta g)\,d\pi = 0$ on
$g(x) = x_2 - x_3$ ($x_3 - x_4$), if $\theta_4 \ne 0$ then
$\int \mathrm{aicObs1}\,d\pi = \theta_6 / \theta_4$ ($\theta_7 / \theta_5$ in 1-based indexing,
not $\theta_5 / \theta_7$ as written in `main.tex:887`). -/
theorem aic_stationary_mean_eq {θ : Fin 7 → ℝ} (hθ4 : θ 4 ≠ 0) {π : Measure (Fin 4 → ℕ)}
    [IsProbabilityMeasure π] (hint : Integrable aicObs1 π)
    (hstat : ∫ x, aicNet.srnGenerator θ aicControllerDiff x ∂π = 0) :
    ∫ x, aicObs1 x ∂π = θ 6 / θ 4 := by
  have heq : (fun x ↦ aicNet.srnGenerator θ aicControllerDiff x) =
      fun x ↦ θ 6 - θ 4 * aicObs1 x := funext fun x ↦ by
    rw [aicNet_srnGenerator_controllerDiff, aicObs1_apply]
  rw [heq, integral_sub (integrable_const _) (hint.const_mul (θ 4)), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hstat
  exact eq_div_of_mul_eq hθ4 (by linarith)

/-- At the nominal AIC parameters `aicParam`, the true stationary mean $\theta_6 / \theta_4 = 5$
(`aicParam 6 / aicParam 4`) differs from the literal `main.tex:887` ratio
$\theta_4 / \theta_6 = 1/5$ (`aicParam 4 / aicParam 6`). -/
theorem aic_stationary_mean_literal_ne :
    aicParam 6 / aicParam 4 ≠ aicParam 4 / aicParam 6 ∧
      aicParam 6 / aicParam 4 = 5 ∧ aicParam 4 / aicParam 6 = 1 / 5 := by
  norm_num [aicParam_apply]

end AntitheticIntegralController

end Papers.arxiv_2410_11471

end
