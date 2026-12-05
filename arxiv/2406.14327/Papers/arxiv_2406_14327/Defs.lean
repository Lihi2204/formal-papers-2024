module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Kumar Roy, "Application of
   Haldane's statistical correlation theory in classical systems", arXiv:2406.14327 (v1),
   https://arxiv.org/abs/2406.14327v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Definitions for Non-Linear Haldane Statistical Correlation Theory

Core definitions for Projesh Kumar Roy, *Application of Haldane's statistical correlation theory
in classical systems* (`arXiv:2406.14327v1`, `CFES_part2.tex`).

## Main declarations

- `Papers.arxiv_2406_14327.linearHaldaneDegeneracy`: linear Haldane effective degeneracy
  $\tilde{g}_i = g_i - \sum_j \gamma_{ij} \Delta n_j$ (`eqn:haldane`).
- `Papers.arxiv_2406_14327.cfesConstraint`: Classical Fractional Exclusion Statistics (CFES)
  constraint functional $S_a = \sum_i n_i^a / g_i^{a-1}$ (`eqn:constraint`, using integer exponent
  $(a : \mathbb{Z}) - 1$ so $S_0 = \sum_i g_i$).
- `Papers.arxiv_2406_14327.IsOrigCFESSolution`: original dilute CFES equilibrium population
  relation (`eqn:orig_CFES`).
- `Papers.arxiv_2406_14327.beMbEntropyBridge`: Bose-Einstein to Maxwell-Boltzmann entropy bridge
  identity (`CFES_part2.tex`, line 72).
- `Papers.arxiv_2406_14327.stateResolvedDegeneracy`: state-resolved non-linear Haldane
  degeneracy $\tilde{g}_i = g_i - \sum_j \sum_k \gamma_{ij} n_{jk}^m$ (`eqn:nonlinear_haldane`).
- `Papers.arxiv_2406_14327.IsEqualAPriori`: equal-a-priori uniform state occupation predicate
  $n_{jk} = n_j / g_j$ (`sect:zero_moment_theorem`).
- `Papers.arxiv_2406_14327.centralMoment`: $m$-th deviation functional $\sigma_m$ across
  degenerate states of an energy level (`eqn:std_dev`).
- `Papers.arxiv_2406_14327.nonlinearHaldaneDegeneracy`: reduced non-linear Haldane effective
  degeneracy $\tilde{g}_i = g_i - \sum_j \gamma_{ij} (n_j^m / g_j^{m-1})$
  (`eqn:nonlinear_haldane_modified`).
- `Papers.arxiv_2406_14327.nonlinearHaldaneDegeneracyZpow`: integer-exponent extension of
  `nonlinearHaldaneDegeneracy` for $m \in \mathbb{Z}$ (`sect:self_corr`, line 175).
- `Papers.arxiv_2406_14327.idealMBMicrostates`,
  `Papers.arxiv_2406_14327.stirlingLogIdealMB`,
  `Papers.arxiv_2406_14327.modifiedMBMicrostates`,
  `Papers.arxiv_2406_14327.stirlingLogModifiedMB`, and
  `Papers.arxiv_2406_14327.maxEntLagrangian`: ideal and correlation-modified Maxwell-Boltzmann
  microstate counts, Stirling continuous logarithmic entropies, and MaxEnt Lagrangian
  (`eqn:microstates_modified`, `eqn:maxent`).
- `Papers.arxiv_2406_14327.diagCoupling`, `Papers.arxiv_2406_14327.IsCFESModifiedSolution`,
  `Papers.arxiv_2406_14327.IsSelfCorrelatingCFESSolution`,
  `Papers.arxiv_2406_14327.IsSelfCorrelatingCFESSolutionZpow`,
  `Papers.arxiv_2406_14327.retrospectiveConstraint`,
  `Papers.arxiv_2406_14327.retrospectiveMaxEntLagrangian`, and
  `Papers.arxiv_2406_14327.maxOccupancy`: self-correlating CFES relations, constraint $S_m$,
  retrospective MaxEnt Lagrangian, and maximum occupancy (`eqn:CFES_modified`, `eqn:CFES`,
  `eqn:constraint_new`, `eqn:max_occupancy`).
- `Papers.arxiv_2406_14327.powerSeriesStateDegeneracy`,
  `Papers.arxiv_2406_14327.powerSeriesDegeneracy`,
  `Papers.arxiv_2406_14327.powerSeriesNegStateDegeneracy`,
  `Papers.arxiv_2406_14327.powerSeriesNegDegeneracy`,
  `Papers.arxiv_2406_14327.stirlingLogPowerSeriesMB`,
  `Papers.arxiv_2406_14327.powerSeriesMaxEntLagrangian`,
  `Papers.arxiv_2406_14327.IsPowerSeriesCFESSolution`, and
  `Papers.arxiv_2406_14327.IsExponentialCFESSolution`: power-series non-linear correlation
  models, negative-exponent Laurent series, MaxEnt entropy, and exponential specialization
  (`eqn:power_series_corr` through `eqn:exponential_distribution`).

## Source correspondence

All definitions correspond 1-to-1 to compiled equations in
`CFES_part2.tex` (`arXiv:2406.14327v1`).

## Formalization Notes

See `README.md#formalization-notes` for compiled-source statement discrepancies.
-/

public section

namespace Papers.arxiv_2406_14327

open scoped BigOperators

section HaldaneAndCFES

section FiniteLevels

variable {ι : Type*} [Fintype ι]

/-- Linear Haldane statistical correlation reduction of available degenerate states at level `i`:
$\tilde{g}_i = g_i - \sum_j \gamma_{ij} \Delta n_j$ (`eqn:haldane`). -/
@[expose] def linearHaldaneDegeneracy (g : ι → ℝ) (γ : ι → ι → ℝ) (Δn : ι → ℝ) (i : ι) : ℝ :=
  g i - ∑ j : ι, γ i j * Δn j

/-- Untagged definitional unfolding for `linearHaldaneDegeneracy`. -/
theorem linearHaldaneDegeneracy_def (g : ι → ℝ) (γ : ι → ι → ℝ) (Δn : ι → ℝ) :
    linearHaldaneDegeneracy g γ Δn = fun i ↦ g i - ∑ j : ι, γ i j * Δn j := rfl

/-- Evaluation lemma for `linearHaldaneDegeneracy`. -/
@[simp]
theorem linearHaldaneDegeneracy_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (Δn : ι → ℝ) (i : ι) :
    linearHaldaneDegeneracy g γ Δn i = g i - ∑ j : ι, γ i j * Δn j := rfl

/-- Classical Fractional Exclusion Statistics (CFES) special constraint functional
$S_a = \sum_i n_i^a / g_i^{(a : \mathbb{Z}) - 1}$ (`eqn:constraint`, line 72), using integer
exponent `(a : ℤ) - 1` so $a = 0$ gives $\sum_i g_i = G$. -/
@[expose] noncomputable def cfesConstraint (g n : ι → ℝ) (a : ℕ) : ℝ :=
  ∑ i : ι, n i ^ a / g i ^ ((a : ℤ) - 1)

/-- Untagged definitional unfolding for `cfesConstraint`. -/
theorem cfesConstraint_def (g n : ι → ℝ) (a : ℕ) :
    cfesConstraint g n a = ∑ i : ι, n i ^ a / g i ^ ((a : ℤ) - 1) := rfl

/-- Evaluation lemma for `cfesConstraint`. -/
@[simp]
theorem cfesConstraint_apply (g n : ι → ℝ) (a : ℕ) :
    cfesConstraint g n a = ∑ i : ι, n i ^ a / g i ^ ((a : ℤ) - 1) := rfl

end FiniteLevels

/-- Original dilute CFES equilibrium population relation (`eqn:orig_CFES`):
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)} \{1 - a b (n_i / g_i)^{a - 1}\}$. -/
@[expose] def IsOrigCFESSolution {ι : Type*} (g ε n : ι → ℝ) (α β b : ℝ) (a : ℕ) : Prop :=
  ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) * (1 - (a : ℝ) * b * (n i / g i) ^ (a - 1))

/-- Equivalence characterization for `IsOrigCFESSolution`. -/
@[simp]
theorem isOrigCFESSolution_iff {ι : Type*} (g ε n : ι → ℝ) (α β b : ℝ) (a : ℕ) :
    IsOrigCFESSolution g ε n α β b a ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
        (1 - (a : ℝ) * b * (n i / g i) ^ (a - 1)) := Iff.rfl

/-- Bose-Einstein to Maxwell-Boltzmann entropy bridge identity (`CFES_part2.tex`, line 72):
$S_{\mathrm{BE}} = S_{\mathrm{MB}} + [\sum_{a=0}^\infty f_a S_a - (N \ln N + G)]$. -/
@[expose] noncomputable def beMbEntropyBridge (sMB : ℝ) (f s : ℕ → ℝ) (N G : ℝ) : ℝ :=
  sMB + ((∑' a : ℕ, f a * s a) - (N * Real.log N + G))

/-- Evaluation lemma for `beMbEntropyBridge`. -/
@[simp]
theorem beMbEntropyBridge_apply (sMB : ℝ) (f s : ℕ → ℝ) (N G : ℝ) :
    beMbEntropyBridge sMB f s N G =
      sMB + ((∑' a : ℕ, f a * s a) - (N * Real.log N + G)) := rfl

end HaldaneAndCFES

section NonlinearHaldane

/-- Equal-a-priori uniform distribution of total population `n_j` across the `gDeg j`
degenerate states of energy level `j` (`sect:zero_moment_theorem`, line 94):
$n_{jk} = n_j / g_j$. -/
@[expose] def IsEqualAPriori {ι : Type*} (gDeg : ι → ℕ) (n : ι → ℝ)
    (nState : ∀ j : ι, Fin (gDeg j) → ℝ) : Prop :=
  ∀ (j : ι) (k : Fin (gDeg j)), nState j k = n j / (gDeg j : ℝ)

/-- Equivalence characterization for `IsEqualAPriori`. -/
@[simp]
theorem isEqualAPriori_iff {ι : Type*} (gDeg : ι → ℕ) (n : ι → ℝ)
    (nState : ∀ j : ι, Fin (gDeg j) → ℝ) :
    IsEqualAPriori gDeg n nState ↔
      ∀ (j : ι) (k : Fin (gDeg j)), nState j k = n j / (gDeg j : ℝ) := Iff.rfl

/-- $m$-th empirical power-deviation functional $\sigma_m$ over the degenerate states of level `j`
(`eqn:std_dev`):
$\sigma_m = \frac{\sum_k n_{jk}^m}{g_j} - \left(\frac{\sum_k n_{jk}}{g_j}\right)^m$. -/
@[expose] noncomputable def centralMoment {g : ℕ} (nState : Fin g → ℝ) (m : ℕ) : ℝ :=
  (∑ k : Fin g, nState k ^ m) / (g : ℝ) - ((∑ k : Fin g, nState k) / (g : ℝ)) ^ m

/-- Evaluation lemma for `centralMoment`. -/
@[simp]
theorem centralMoment_apply {g : ℕ} (nState : Fin g → ℝ) (m : ℕ) :
    centralMoment nState m =
      (∑ k : Fin g, nState k ^ m) / (g : ℝ) - ((∑ k : Fin g, nState k) / (g : ℝ)) ^ m := rfl

section FiniteLevels

variable {ι : Type*} [Fintype ι]

/-- State-resolved non-linear Haldane effective degeneracy (`eqn:nonlinear_haldane`):
$\tilde{g}_i = g_i - \sum_j \sum_{k \in \mathrm{Fin}(g_j)} \gamma_{ij} n_{jk}^m$. -/
@[expose] def stateResolvedDegeneracy (gDeg : ι → ℕ) (γ : ι → ι → ℝ)
    (nState : ∀ j : ι, Fin (gDeg j) → ℝ) (m : ℕ) (i : ι) : ℝ :=
  (gDeg i : ℝ) - ∑ j : ι, ∑ k : Fin (gDeg j), γ i j * nState j k ^ m

/-- Evaluation lemma for `stateResolvedDegeneracy`. -/
@[simp]
theorem stateResolvedDegeneracy_apply (gDeg : ι → ℕ) (γ : ι → ι → ℝ)
    (nState : ∀ j : ι, Fin (gDeg j) → ℝ) (m : ℕ) (i : ι) :
    stateResolvedDegeneracy gDeg γ nState m i =
      (gDeg i : ℝ) - ∑ j : ι, ∑ k : Fin (gDeg j), γ i j * nState j k ^ m := rfl

/-- Reduced non-linear Haldane effective degeneracy (`eqn:nonlinear_haldane_modified`):
$\tilde{g}_i = g_i - \sum_j \gamma_{ij} (n_j^m / g_j^{(m : \mathbb{Z}) - 1})$. -/
@[expose] noncomputable def nonlinearHaldaneDegeneracy (g : ι → ℝ) (γ : ι → ι → ℝ) (n : ι → ℝ)
    (m : ℕ) (i : ι) : ℝ :=
  g i - ∑ j : ι, γ i j * (n j ^ m / g j ^ ((m : ℤ) - 1))

/-- Untagged definitional unfolding for `nonlinearHaldaneDegeneracy`. -/
theorem nonlinearHaldaneDegeneracy_def (g : ι → ℝ) (γ : ι → ι → ℝ) (n : ι → ℝ) (m : ℕ) :
    nonlinearHaldaneDegeneracy g γ n m =
      fun i ↦ g i - ∑ j : ι, γ i j * (n j ^ m / g j ^ ((m : ℤ) - 1)) := rfl

/-- Evaluation lemma for `nonlinearHaldaneDegeneracy`. -/
@[simp]
theorem nonlinearHaldaneDegeneracy_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (n : ι → ℝ) (m : ℕ)
    (i : ι) :
    nonlinearHaldaneDegeneracy g γ n m i =
      g i - ∑ j : ι, γ i j * (n j ^ m / g j ^ ((m : ℤ) - 1)) := rfl

/-- Integer-exponent variant of `nonlinearHaldaneDegeneracy` for analyzing physicality bounds on
$m \in \mathbb{Z}$ (`sect:self_corr`, line 175). -/
@[expose] noncomputable def nonlinearHaldaneDegeneracyZpow (g : ι → ℝ) (γ : ι → ι → ℝ) (n : ι → ℝ)
    (m : ℤ) (i : ι) : ℝ :=
  g i - ∑ j : ι, γ i j * (n j ^ m / g j ^ (m - 1))

/-- Evaluation lemma for `nonlinearHaldaneDegeneracyZpow`. -/
@[simp]
theorem nonlinearHaldaneDegeneracyZpow_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (n : ι → ℝ) (m : ℤ)
    (i : ι) :
    nonlinearHaldaneDegeneracyZpow g γ n m i =
      g i - ∑ j : ι, γ i j * (n j ^ m / g j ^ (m - 1)) := rfl

end FiniteLevels

end NonlinearHaldane

section SelfCorrelating

/-- Self-correlating diagonal coupling matrix $\gamma_{ij} = \gamma \delta_{ij}$ (`sect:self_corr`,
line 154). -/
@[expose] def diagCoupling {ι : Type*} [DecidableEq ι] (γ : ℝ) (i j : ι) : ℝ :=
  if i = j then γ else 0

/-- Evaluation lemma for `diagCoupling` on the diagonal. -/
@[simp]
theorem diagCoupling_self {ι : Type*} [DecidableEq ι] (γ : ℝ) (i : ι) :
    diagCoupling γ i i = γ := by
  simp [diagCoupling]

/-- Evaluation lemma for `diagCoupling` off the diagonal. -/
@[simp]
theorem diagCoupling_of_ne {ι : Type*} [DecidableEq ι] (γ : ℝ) {i j : ι} (h : i ≠ j) :
    diagCoupling γ i j = 0 := by
  simp [diagCoupling, h]

/-- Self-correlating CFES equilibrium population equation (`eqn:CFES`):
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)} \{1 - (m + 1)\gamma (n_i^m / g_i^m)\}$. -/
@[expose] def IsSelfCorrelatingCFESSolution {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ) (m : ℕ) :
    Prop :=
  ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
    (1 - ((m : ℝ) + 1) * γ * (n i ^ m / g i ^ m))

/-- Equivalence characterization for `IsSelfCorrelatingCFESSolution`. -/
@[simp]
theorem isSelfCorrelatingCFESSolution_iff {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ) (m : ℕ) :
    IsSelfCorrelatingCFESSolution g ε n α β γ m ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
        (1 - ((m : ℝ) + 1) * γ * (n i ^ m / g i ^ m)) := Iff.rfl

/-- Integer-exponent self-correlating CFES equilibrium population equation (`eqn:CFES`, line 175):
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)} \{1 - (m + 1)\gamma (n_i^m / g_i^m)\}$ for
$m \in \mathbb{Z}$. -/
@[expose] def IsSelfCorrelatingCFESSolutionZpow {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ)
    (m : ℤ) : Prop :=
  ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
    (1 - ((m : ℝ) + 1) * γ * (n i ^ m / g i ^ m))

/-- Equivalence characterization for `IsSelfCorrelatingCFESSolutionZpow`. -/
@[simp]
theorem isSelfCorrelatingCFESSolutionZpow_iff {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ)
    (m : ℤ) :
    IsSelfCorrelatingCFESSolutionZpow g ε n α β γ m ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
        (1 - ((m : ℝ) + 1) * γ * (n i ^ m / g i ^ m)) := Iff.rfl

/-- Maximum single-state occupancy $n_c = \{(m + 1)\gamma\}^{-1/m}$ for $\gamma > 0$
(`eqn:max_occupancy`). -/
@[expose] noncomputable def maxOccupancy (γ : ℝ) (m : ℕ) : ℝ :=
  (1 / (((m : ℝ) + 1) * γ)) ^ ((1 : ℝ) / (m : ℝ))

/-- Evaluation lemma for `maxOccupancy`. -/
@[simp]
theorem maxOccupancy_apply (γ : ℝ) (m : ℕ) :
    maxOccupancy γ m = (1 / (((m : ℝ) + 1) * γ)) ^ ((1 : ℝ) / (m : ℝ)) := rfl

section FiniteLevels

variable {ι : Type*} [Fintype ι]

/-- Ideal Maxwell-Boltzmann microstate count for distinguishable particles (`sect:self_corr`,
line 130): $W_{\mathrm{MB}}^{\mathrm{id}} = \prod_i g_i^{\nu_i} / \nu_i!$. -/
@[expose] noncomputable def idealMBMicrostates (g : ι → ℝ) (ν : ι → ℕ) : ℝ :=
  ∏ i : ι, g i ^ ν i / (Nat.factorial (ν i) : ℝ)

/-- Evaluation lemma for `idealMBMicrostates`. -/
@[simp]
theorem idealMBMicrostates_apply (g : ι → ℝ) (ν : ι → ℕ) :
    idealMBMicrostates g ν = ∏ i : ι, g i ^ ν i / (Nat.factorial (ν i) : ℝ) := rfl

/-- Continuous Stirling approximation to the ideal log-microstate entropy
$\ln W_{\mathrm{MB}}^{\mathrm{id}}(\nu) \approx \sum_k (\nu_k \ln g_k - (\nu_k \ln \nu_k - \nu_k))$
(`sect:self_corr`, lines 130–146). -/
@[expose] noncomputable def stirlingLogIdealMB (g ν : ι → ℝ) : ℝ :=
  ∑ k : ι, (ν k * Real.log (g k) - (ν k * Real.log (ν k) - ν k))

/-- Evaluation lemma for `stirlingLogIdealMB`. -/
@[simp]
theorem stirlingLogIdealMB_apply (g ν : ι → ℝ) :
    stirlingLogIdealMB g ν =
      ∑ k : ι, (ν k * Real.log (g k) - (ν k * Real.log (ν k) - ν k)) := rfl

/-- Correlation-modified Maxwell-Boltzmann microstate count (`eqn:microstates_modified`):
$W_{\mathrm{MB}} = W_{\mathrm{MB}}^{\mathrm{id}} \prod_i \{1 - \frac{1}{g_i} \sum_j \gamma_{ij}
(\nu_j^m / g_j^{(m : \mathbb{Z}) - 1})\}^{\nu_i}$. -/
@[expose] noncomputable def modifiedMBMicrostates (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℕ) (m : ℕ) :
    ℝ :=
  idealMBMicrostates g ν *
    ∏ i : ι, (1 - (1 / g i) * ∑ j : ι, γ i j * ((ν j : ℝ) ^ m / g j ^ ((m : ℤ) - 1))) ^ ν i

/-- Evaluation lemma for `modifiedMBMicrostates`. -/
@[simp]
theorem modifiedMBMicrostates_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℕ) (m : ℕ) :
    modifiedMBMicrostates g γ ν m =
      idealMBMicrostates g ν *
        ∏ i : ι,
          (1 - (1 / g i) * ∑ j : ι, γ i j * ((ν j : ℝ) ^ m / g j ^ ((m : ℤ) - 1))) ^ ν i := rfl

/-- Continuous Stirling logarithmic microstate entropy $\ln W_{\mathrm{MB}}(\nu)$ for MaxEnt
variational differentiation (`eqn:maxent`):
$\ln W_{\mathrm{MB}}^{\mathrm{id}}(\nu) + \sum_k \nu_k \ln(\tilde{g}_k(\nu) / g_k)$. -/
@[expose] noncomputable def stirlingLogModifiedMB (g : ι → ℝ) (γ : ι → ι → ℝ) (m : ℕ)
    (ν : ι → ℝ) : ℝ :=
  stirlingLogIdealMB g ν +
    ∑ k : ι, ν k * Real.log (1 - (1 / g k) * ∑ j : ι, γ k j * (ν j ^ m / g j ^ ((m : ℤ) - 1)))

/-- Evaluation lemma for `stirlingLogModifiedMB`. -/
@[simp]
theorem stirlingLogModifiedMB_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (m : ℕ) (ν : ι → ℝ) :
    stirlingLogModifiedMB g γ m ν =
      stirlingLogIdealMB g ν +
        ∑ k : ι,
          ν k * Real.log (1 - (1 / g k) * ∑ j : ι, γ k j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) :=
  rfl

/-- MaxEnt Lagrangian incorporating particle-number constraint $\alpha \sum_k \nu_k$ and energy
constraint $\beta \sum_k \epsilon_k \nu_k$ (`sect:self_corr`, lines 130–154):
$\mathcal{L}(\nu) = \ln W_{\mathrm{MB}}(\nu) - \alpha \sum_k \nu_k - \beta \sum_k \epsilon_k \nu_k$.
-/
@[expose] noncomputable def maxEntLagrangian (g ε : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ)
    (ν : ι → ℝ) : ℝ :=
  stirlingLogModifiedMB g γ m ν - α * ∑ k : ι, ν k - β * ∑ k : ι, ε k * ν k

/-- Evaluation lemma for `maxEntLagrangian`. -/
@[simp]
theorem maxEntLagrangian_apply (g ε : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ) (ν : ι → ℝ) :
    maxEntLagrangian g ε γ α β m ν =
      stirlingLogModifiedMB g γ m ν - α * ∑ k : ι, ν k - β * ∑ k : ι, ε k * ν k := rfl

/-- Dilute first-order modified CFES equilibrium population relation (`eqn:CFES_modified`,
line 149):
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)} \{\tilde{g}_i / g_i - m \gamma_{ii} (n_i^m / g_i^m)\}$.
-/
@[expose] def IsCFESModifiedSolution (g ε n : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ) : Prop :=
  ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
    (nonlinearHaldaneDegeneracy g γ n m i / g i - (m : ℝ) * γ i i * (n i ^ m / g i ^ m))

/-- Equivalence characterization for `IsCFESModifiedSolution`. -/
@[simp]
theorem isCFESModifiedSolution_iff (g ε n : ι → ℝ) (γ : ι → ι → ℝ) (α β : ℝ) (m : ℕ) :
    IsCFESModifiedSolution g ε n γ α β m ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
        (nonlinearHaldaneDegeneracy g γ n m i / g i - (m : ℝ) * γ i i * (n i ^ m / g i ^ m)) :=
  Iff.rfl

/-- Retrospective special constraint $S_m = \sum_i n_i^{m+1} / g_i^m$ (`eqn:constraint_new`). -/
@[expose] noncomputable def retrospectiveConstraint (g n : ι → ℝ) (m : ℕ) : ℝ :=
  ∑ i : ι, n i ^ (m + 1) / g i ^ m

/-- Evaluation lemma for `retrospectiveConstraint`. -/
@[simp]
theorem retrospectiveConstraint_apply (g n : ι → ℝ) (m : ℕ) :
    retrospectiveConstraint g n m = ∑ i : ι, n i ^ (m + 1) / g i ^ m := rfl

/-- Retrospective MaxEnt Lagrangian maximizing ideal Maxwell-Boltzmann log-microstate entropy
subject to constant particle number ($\alpha$), constant energy ($\beta$), and the special
constraint $S_m$ with multiplier $\gamma$ (`sect:self_corr`, lines 161–166):
$\mathcal{L}_{\mathrm{ret}}(\nu) = \ln W_{\mathrm{MB}}^{\mathrm{id}}(\nu) - \alpha \sum_k \nu_k
- \beta \sum_k \epsilon_k \nu_k - \gamma S_m(g, \nu)$. -/
@[expose] noncomputable def retrospectiveMaxEntLagrangian (g ε : ι → ℝ) (α β γ : ℝ) (m : ℕ)
    (ν : ι → ℝ) : ℝ :=
  stirlingLogIdealMB g ν - α * ∑ k : ι, ν k - β * ∑ k : ι, ε k * ν k -
    γ * retrospectiveConstraint g ν m

/-- Evaluation lemma for `retrospectiveMaxEntLagrangian`. -/
@[simp]
theorem retrospectiveMaxEntLagrangian_apply (g ε : ι → ℝ) (α β γ : ℝ) (m : ℕ) (ν : ι → ℝ) :
    retrospectiveMaxEntLagrangian g ε α β γ m ν =
      stirlingLogIdealMB g ν - α * ∑ k : ι, ν k - β * ∑ k : ι, ε k * ν k -
        γ * retrospectiveConstraint g ν m := rfl

end FiniteLevels

end SelfCorrelating

section ExtendedModels

/-- Self-correlating power-series CFES equilibrium population relation
(`eqn:power_series_corr_distribution`):
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)} \{1 - \gamma \sum_{l=0}^\infty (l + 1) b_l
(n_i^l / g_i^l)\}$. -/
@[expose] def IsPowerSeriesCFESSolution {ι : Type*} (g ε n : ι → ℝ) (b : ℕ → ℝ) (α β γ : ℝ) :
    Prop :=
  ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
    (1 - γ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n i ^ l / g i ^ l)))

/-- Equivalence characterization for `IsPowerSeriesCFESSolution`. -/
@[simp]
theorem isPowerSeriesCFESSolution_iff {ι : Type*} (g ε n : ι → ℝ) (b : ℕ → ℝ) (α β γ : ℝ) :
    IsPowerSeriesCFESSolution g ε n b α β γ ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) *
        (1 - γ * (∑' l : ℕ, ((l : ℝ) + 1) * b l * (n i ^ l / g i ^ l))) := Iff.rfl

/-- Exponential correlation model equilibrium population relation (`eqn:exponential_distribution`):
$n_i = g_i e^{-(\alpha + \beta \epsilon_i)} \{1 - \gamma e^{n_i / g_i}\}$. -/
@[expose] def IsExponentialCFESSolution {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ) : Prop :=
  ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) * (1 - γ * Real.exp (n i / g i))

/-- Equivalence characterization for `IsExponentialCFESSolution`. -/
@[simp]
theorem isExponentialCFESSolution_iff {ι : Type*} (g ε n : ι → ℝ) (α β γ : ℝ) :
    IsExponentialCFESSolution g ε n α β γ ↔
      ∀ i : ι, n i = g i * Real.exp (-(α + β * ε i)) * (1 - γ * Real.exp (n i / g i)) :=
  Iff.rfl

section FiniteLevels

variable {ι : Type*} [Fintype ι]

/-- State-resolved power-series non-linear Haldane degeneracy (`eqn:power_series_corr`, corrected
free index `i`): $\tilde{g}_i = g_i - \sum_j \sum_k \gamma_{ij} \sum_{l=0}^\infty b_l n_{jk}^l$. -/
@[expose] noncomputable def powerSeriesStateDegeneracy (gDeg : ι → ℕ) (γ : ι → ι → ℝ) (b : ℕ → ℝ)
    (nState : ∀ j : ι, Fin (gDeg j) → ℝ) (i : ι) : ℝ :=
  (gDeg i : ℝ) - ∑ j : ι, ∑ k : Fin (gDeg j), γ i j * (∑' l : ℕ, b l * nState j k ^ l)

/-- Evaluation lemma for `powerSeriesStateDegeneracy`. -/
@[simp]
theorem powerSeriesStateDegeneracy_apply (gDeg : ι → ℕ) (γ : ι → ι → ℝ) (b : ℕ → ℝ)
    (nState : ∀ j : ι, Fin (gDeg j) → ℝ) (i : ι) :
    powerSeriesStateDegeneracy gDeg γ b nState i =
      (gDeg i : ℝ) -
        ∑ j : ι, ∑ k : Fin (gDeg j), γ i j * (∑' l : ℕ, b l * nState j k ^ l) := rfl

/-- Equal-a-priori reduced power-series Haldane degeneracy (`eqn:power_series_corr_modified`,
corrected free index `i`, using integer exponent `(l : ℤ) - 1` so `l = 0` yields `b 0 * g j`):
$\tilde{g}_i = g_i - \sum_j \gamma_{ij} \sum_{l=0}^\infty b_l (n_j^l / g_j^{(l : \mathbb{Z}) - 1})$.
-/
@[expose] noncomputable def powerSeriesDegeneracy (g : ι → ℝ) (γ : ι → ι → ℝ) (b : ℕ → ℝ)
    (n : ι → ℝ) (i : ι) : ℝ :=
  g i - ∑ j : ι, γ i j * (∑' l : ℕ, b l * (n j ^ l / g j ^ ((l : ℤ) - 1)))

/-- Evaluation lemma for `powerSeriesDegeneracy`. -/
@[simp]
theorem powerSeriesDegeneracy_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (b : ℕ → ℝ) (n : ι → ℝ)
    (i : ι) :
    powerSeriesDegeneracy g γ b n i =
      g i -
        ∑ j : ι, γ i j * (∑' l : ℕ, b l * (n j ^ l / g j ^ ((l : ℤ) - 1))) := rfl

/-- Laurent-type state-resolved power-series degeneracy summed over negative integer exponents
$l \le -1$ (`CFES_part2.tex`, line 198):
$\tilde{g}_i = g_i - \sum_j \sum_k \gamma_{ij} \sum_{p=1}^{\infty} c_p n_{jk}^{-p}$. -/
@[expose] noncomputable def powerSeriesNegStateDegeneracy (gDeg : ι → ℕ) (γ : ι → ι → ℝ)
    (cNeg : ℕ → ℝ) (nState : ∀ j : ι, Fin (gDeg j) → ℝ) (i : ι) : ℝ :=
  (gDeg i : ℝ) -
    ∑ j : ι, ∑ k : Fin (gDeg j), γ i j * (∑' p : ℕ, cNeg (p + 1) * nState j k ^ (-(p + 1 : ℤ)))

/-- Evaluation lemma for `powerSeriesNegStateDegeneracy`. -/
@[simp]
theorem powerSeriesNegStateDegeneracy_apply (gDeg : ι → ℕ) (γ : ι → ι → ℝ) (cNeg : ℕ → ℝ)
    (nState : ∀ j : ι, Fin (gDeg j) → ℝ) (i : ι) :
    powerSeriesNegStateDegeneracy gDeg γ cNeg nState i =
      (gDeg i : ℝ) -
        ∑ j : ι, ∑ k : Fin (gDeg j),
          γ i j * (∑' p : ℕ, cNeg (p + 1) * nState j k ^ (-(p + 1 : ℤ))) := rfl

/-- Reduced Laurent-type power-series degeneracy summed over negative exponents $l \le -1$
(`CFES_part2.tex`, line 198):
$\tilde{g}_i = g_i - \sum_j \gamma_{ij} \sum_{p=1}^{\infty} c_p (n_j^{-p} / g_j^{-p - 1})$. -/
@[expose] noncomputable def powerSeriesNegDegeneracy (g : ι → ℝ) (γ : ι → ι → ℝ) (cNeg : ℕ → ℝ)
    (n : ι → ℝ) (i : ι) : ℝ :=
  g i - ∑ j : ι, γ i j *
    (∑' p : ℕ, cNeg (p + 1) * (n j ^ (-(p + 1 : ℤ)) / g j ^ (-(p + 1 : ℤ) - 1)))

/-- Evaluation lemma for `powerSeriesNegDegeneracy`. -/
@[simp]
theorem powerSeriesNegDegeneracy_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (cNeg : ℕ → ℝ)
    (n : ι → ℝ) (i : ι) :
    powerSeriesNegDegeneracy g γ cNeg n i =
      g i - ∑ j : ι, γ i j *
        (∑' p : ℕ, cNeg (p + 1) * (n j ^ (-(p + 1 : ℤ)) / g j ^ (-(p + 1 : ℤ) - 1))) := rfl

/-- Continuous Stirling logarithmic microstate entropy for the power-series correlation model
(`sect:extended`, lines 193–203):
$\ln W_{\mathrm{MB}}^{\mathrm{id}}(\nu) + \sum_k \nu_k \ln(\tilde{g}_k(\nu) / g_k)$ where
$\tilde{g}_k = \mathrm{powerSeriesDegeneracy}\, g\, \gamma\, b\, \nu\, k$. -/
@[expose] noncomputable def stirlingLogPowerSeriesMB (g : ι → ℝ) (γ : ι → ι → ℝ) (b : ℕ → ℝ)
    (ν : ι → ℝ) : ℝ :=
  stirlingLogIdealMB g ν + ∑ k : ι, ν k * Real.log (powerSeriesDegeneracy g γ b ν k / g k)

/-- Evaluation lemma for `stirlingLogPowerSeriesMB`. -/
@[simp]
theorem stirlingLogPowerSeriesMB_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (b : ℕ → ℝ) (ν : ι → ℝ) :
    stirlingLogPowerSeriesMB g γ b ν =
      stirlingLogIdealMB g ν +
        ∑ k : ι, ν k * Real.log (powerSeriesDegeneracy g γ b ν k / g k) := rfl

/-- MaxEnt Lagrangian for the power-series correlation model (`sect:extended`, lines 198–203):
$\mathcal{L}_{\mathrm{ps}}(\nu) = \ln W_{\mathrm{MB}}^{\mathrm{ps}}(\nu) - \alpha \sum_k \nu_k
- \beta \sum_k \epsilon_k \nu_k$. -/
@[expose] noncomputable def powerSeriesMaxEntLagrangian (g ε : ι → ℝ) (γ : ι → ι → ℝ)
    (b : ℕ → ℝ) (α β : ℝ) (ν : ι → ℝ) : ℝ :=
  stirlingLogPowerSeriesMB g γ b ν - α * ∑ k : ι, ν k - β * ∑ k : ι, ε k * ν k

/-- Evaluation lemma for `powerSeriesMaxEntLagrangian`. -/
@[simp]
theorem powerSeriesMaxEntLagrangian_apply (g ε : ι → ℝ) (γ : ι → ι → ℝ) (b : ℕ → ℝ)
    (α β : ℝ) (ν : ι → ℝ) :
    powerSeriesMaxEntLagrangian g ε γ b α β ν =
      stirlingLogPowerSeriesMB g γ b ν - α * ∑ k : ι, ν k - β * ∑ k : ι, ε k * ν k := rfl

end FiniteLevels

end ExtendedModels

end Papers.arxiv_2406_14327
