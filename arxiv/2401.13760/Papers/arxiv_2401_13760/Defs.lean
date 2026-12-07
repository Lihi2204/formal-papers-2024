module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayue Wang, Ben Boukai, "Early Detection
   of Treatment's Side Effect: A Sequential Approach", arXiv:2401.13760 (v2),
   https://arxiv.org/abs/2401.13760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Binomial.Tail
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Cdf
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.Quantile

/-!
# Definitions and Fixed-Sample Foundations for Curtailed Sequential Side-Effect Detection

Formalizes the canonical probability space, fixed-sample UMP testing framework under standard Lean
axioms, normal-approximation sample-size and critical-value formulas, curtailed negative-binomial
sequential stopping rule, Average Sample Number ($\mathrm{ASN}$) and coefficient of variation,
post-test proportion estimator, standardized asymptotic pivot, Wald-type confidence interval, and
COVID-19 case-study decision checks from Jiayue Wang and Ben Boukai, *Early Detection of Treatment's
Side Effect: A Sequential Approach* (`arXiv:2401.13760v2`).

## Main declarations

* `Papers.arxiv_2401_13760.bernoulliSeqMeasure`: product Bernoulli measure $P_\theta$ on
  `ℕ → ℕ` for independent binary responses $X_i \sim \mathcal{B}(1, \theta)$.
* `Papers.arxiv_2401_13760.partialSum`: cumulative side-effect count
  $S_n(\omega) = \sum_{i < n} X_i(\omega)$.
* `Papers.arxiv_2401_13760.fixedSampleTest`, `Papers.arxiv_2401_13760.fixedSamplePower`:
  non-randomized fixed-sample test $\mathrm{T}_{\mathrm{fix}}$ and its power function
  $\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta) = P_\theta(S_N > k)$.
* `Papers.arxiv_2401_13760.isUMPTest_binomialThreshold`: Karlin–Rubin UMP optimality of the
  non-randomized binomial upper-tail test for $H_0 : \theta \le \theta_0$ against
  $H_1 : \theta > \theta_0$.
* `Papers.arxiv_2401_13760.normalQuantile`, `Papers.arxiv_2401_13760.normalCriticalValue`:
  lower quantile $z_p = \Phi^{-1}(p)$ and upper critical value $\Phi^{-1}(1 - p)$.
* `Papers.arxiv_2401_13760.optimalSampleSizeApprox`,
  `Papers.arxiv_2401_13760.optimalCriticalValueApprox`,
  `Papers.arxiv_2401_13760.localSampleSize`,
  `Papers.arxiv_2401_13760.localCriticalValue`: rounded normal-approximation fixed and
  local-alternative designs (`optimalCriticalValueApprox` and `localSampleSize` match `(9)` and
  `(33)` verbatim), together with literal lower-quantile counterparts
  `Papers.arxiv_2401_13760.literalSampleSizeApprox`,
  `Papers.arxiv_2401_13760.literalLocalSampleSize`, and
  `Papers.arxiv_2401_13760.literalLocalCriticalValue`.
* `Papers.arxiv_2401_13760.stoppingTime`, `Papers.arxiv_2401_13760.curtailedSampleSize`:
  sequential stopping time $M_k = \inf\{n > k : S_n \ge k + 1\}$ and curtailed sample size
  $M^* = \min\{M_k, N\}$.
* `Papers.arxiv_2401_13760.unboundedSequentialRejectsAt`,
  `Papers.arxiv_2401_13760.curtailedSequentialTest`,
  `Papers.arxiv_2401_13760.curtailedSequentialPower`: sequential decision rules
  $\mathrm{T}_{\mathrm{seq}}$ and $\mathrm{T}^*_{\mathrm{seq}}$ and power function
  $\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta)$.
* `Papers.arxiv_2401_13760.asn`, `Papers.arxiv_2401_13760.curtailedCoeffVar`,
  `Papers.arxiv_2401_13760.relativeSavings`: Average Sample Number $\mathrm{ASN}^*(\theta)$,
  coefficient of variation $\mathrm{CV}(\theta)$, and relative sample savings $(N - M^*) / N$.
* `Papers.arxiv_2401_13760.postTestEstimator`, `Papers.arxiv_2401_13760.standardizedPivot`,
  `Papers.arxiv_2401_13760.waldConfidenceInterval`: post-test estimator $\hat{\theta}_{M^*}$,
  standardized statistic $\mathcal{U}_\delta$, and asymptotic confidence interval.

## Source correspondence

* `1-d_c.tex:305-362` (Equations `(1)`–`(9)`): hypotheses, fixed-sample test
  $\mathrm{T}_{\mathrm{fix}}$, incomplete-beta representation, size/Type-II error bounds, and
  normal approximations.
* `1-d_c.tex:365-410` (Equations `(10)`–`(14)`, Remark 1, `fig1.tex`): stopping time
  $M_{k^*}$, $\mathrm{T}_{\mathrm{seq}}$, curtailed sample size $M^*$,
  $\mathrm{T}^*_{\mathrm{seq}}$, and power characterization.
* `1-d_c.tex:538-605` (Equation `(26)`): coefficient of variation and post-test estimator
  $\hat{\theta}_{M^*}$.
* `1-d_c.tex:630-640, 757-800` (Equations `(33)`, `(34)`, `(38)`, `(41)`):
  local-alternative parameterizations, standardized pivot $\mathcal{U}_\delta$, and confidence
  interval.
* `1-d_c.tex:826-866` (Section 4, `drnr.tex`): COVID-19 allergic-reaction case-study scenarios.

## Formalization notes

See `README.md#formalization-notes` regarding the lower-quantile versus upper-critical-value
notation $z_p$ in `(8)` and `(34)`. Equations `(9)` and `(33)` use the literal source formulas
($z_{1-\alpha}$ and $(z_\alpha, z_\beta)$ squared, respectively), while `(8)` and `(34)` repair
the sign/subscript discrepancy in $z_\beta$ and $z_\alpha$ alongside explicit literal counterparts
and machine-checked counterexamples in `LocalAsymptotics.lean`.
-/

public section

namespace Papers.arxiv_2401_13760

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Canonical Bernoulli Sequence Space and Partial Sums -/

/-- Clamps a real parameter $\theta$ into the unit interval $[0, 1]$ so measures parameterized by
`unitInterval` can be written directly as functions of $\theta \in (0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def clampUnitInterval (θ : ℝ) : unitInterval :=
  ⟨min 1 (max θ 0), le_min zero_le_one (le_max_right θ 0), min_le_left 1 (max θ 0)⟩

lemma clampUnitInterval_def (θ : ℝ) :
    clampUnitInterval θ =
      ⟨min 1 (max θ 0), le_min zero_le_one (le_max_right θ 0), min_le_left 1 (max θ 0)⟩ := by
  rfl

@[simp]
lemma coe_clampUnitInterval_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (clampUnitInterval θ : ℝ) = θ := by
  simp [clampUnitInterval, max_eq_left hθ.1, min_eq_right hθ.2]

lemma coe_clampUnitInterval_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (clampUnitInterval θ : ℝ) = θ :=
  coe_clampUnitInterval_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩

/-- Single-trial `{0, 1}`-valued Bernoulli measure $\mathcal{B}(1, \theta)$ on `ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliTrialMeasure (θ : ℝ) : Measure ℕ :=
  Ber((1 : ℕ), 0, clampUnitInterval θ)

lemma bernoulliTrialMeasure_def (θ : ℝ) :
    bernoulliTrialMeasure θ = Ber((1 : ℕ), 0, clampUnitInterval θ) := by
  rfl

/-- `bernoulliTrialMeasure θ` is a probability measure on `ℕ` for every $\theta \in \mathbb{R}$. -/
instance isProbabilityMeasure_bernoulliTrialMeasure (θ : ℝ) :
    IsProbabilityMeasure (bernoulliTrialMeasure θ) := by
  rw [bernoulliTrialMeasure_def]
  infer_instance

/-- Canonical infinite-product measure
$P_\theta = \bigotimes_{i \in \mathbb{N}} \mathcal{B}(1, \theta)$ on the sample-path space `ℕ → ℕ`
for sequential binary observations $X_0, X_1, \dots$. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliSeqMeasure (θ : ℝ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure θ)

lemma bernoulliSeqMeasure_def (θ : ℝ) :
    bernoulliSeqMeasure θ = Measure.infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure θ) := by
  rfl

/-- `bernoulliSeqMeasure θ` is a probability measure on `ℕ → ℕ` for every
$\theta \in \mathbb{R}$. -/
instance isProbabilityMeasure_bernoulliSeqMeasure (θ : ℝ) :
    IsProbabilityMeasure (bernoulliSeqMeasure θ) := by
  rw [bernoulliSeqMeasure_def]
  infer_instance

/-- The $i$-th binary observation $X_i(\omega) = \omega(i)$ (`ℕ`-valued) on `ℕ → ℕ`. -/
@[nolint defsWithUnderscore]
def obs (i : ℕ) (ω : ℕ → ℕ) : ℕ := ω i

lemma obs_def (i : ℕ) (ω : ℕ → ℕ) : obs i ω = ω i := by rfl

@[simp]
lemma obs_apply (i : ℕ) (ω : ℕ → ℕ) : obs i ω = ω i := by rfl

@[fun_prop]
lemma measurable_obs (i : ℕ) : Measurable (obs i) := measurable_pi_apply i

/-- Mutual independence of the sequential observations $(X_i)_{i \in \mathbb{N}}$ under
$P_\theta$. -/
theorem iIndepFun_obs (θ : ℝ) : iIndepFun obs (bernoulliSeqMeasure θ) := by
  have heq : obs = fun (i : ℕ) (ω : ℕ → ℕ) ↦ ω i := by
    ext i ω
    exact obs_def i ω
  rw [heq, bernoulliSeqMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ bernoulliTrialMeasure θ)

/-- Each observation $X_i$ has law $\mathcal{B}(1, \theta)$ under $P_\theta$. -/
theorem hasLaw_obs (θ : ℝ) (i : ℕ) :
    HasLaw (obs i) (bernoulliTrialMeasure θ) (bernoulliSeqMeasure θ) where
  aemeasurable := (measurable_obs i).aemeasurable
  map_eq := by
    have heq : obs i = fun ω : ℕ → ℕ ↦ ω i := funext (obs_def i)
    rw [heq, bernoulliSeqMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliTrialMeasure θ) i

/-- Real-valued $i$-th observation $(X_i(\omega) : \mathbb{R})$ has law `Ber(1, 0, θ)` on `ℝ`. -/
theorem hasLaw_real_obs (θ : ℝ) (i : ℕ) :
    HasLaw (fun ω : ℕ → ℕ ↦ (obs i ω : ℝ))
      Ber((1 : ℝ), 0, clampUnitInterval θ) (bernoulliSeqMeasure θ) := by
  have h1 : HasLaw (obs i) Ber((1 : ℕ), 0, clampUnitInterval θ) (bernoulliSeqMeasure θ) := by
    rw [← bernoulliTrialMeasure_def]
    exact hasLaw_obs θ i
  exact (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure (clampUnitInterval θ)).comp h1

/-- Identical distribution of $(X_i)_{i \in \mathbb{N}}$ under $P_\theta$. -/
theorem identDistrib_obs (θ : ℝ) (i j : ℕ) :
    IdentDistrib (obs i) (obs j) (bernoulliSeqMeasure θ) (bernoulliSeqMeasure θ) := by
  have hi : obs i = fun ω : ℕ → ℕ ↦ ω i := funext (obs_def i)
  have hj : obs j = fun ω : ℕ → ℕ ↦ ω j := funext (obs_def j)
  rw [hi, hj, bernoulliSeqMeasure_def]
  exact Measure.identDistrib_eval_infinitePi (bernoulliTrialMeasure θ) i j

/-- Cumulative side-effect count $S_n(\omega) = \sum_{i < n} X_i(\omega)$ among the first $n$
inspected individuals. -/
@[nolint defsWithUnderscore]
def partialSum (n : ℕ) (ω : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ω i

lemma partialSum_def (n : ℕ) (ω : ℕ → ℕ) :
    partialSum n ω = ∑ i ∈ Finset.range n, ω i := by rfl

@[simp]
lemma partialSum_zero (ω : ℕ → ℕ) : partialSum 0 ω = 0 := by
  simp [partialSum_def]

@[simp]
lemma partialSum_succ (n : ℕ) (ω : ℕ → ℕ) :
    partialSum (n + 1) ω = partialSum n ω + ω n := by
  simp [partialSum_def, Finset.sum_range_succ]

/-- Monotonicity of sample paths $n \mapsto S_n(\omega)$ in `ℕ`: every step is nonnegative, so
$\{S_n \ge j\} \subseteq \{S_{n+1} \ge j\}$. -/
theorem monotone_partialSum (ω : ℕ → ℕ) : Monotone (fun n ↦ partialSum n ω) := by
  intro m n hmn
  dsimp only
  rw [partialSum_def, partialSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

@[fun_prop]
lemma measurable_partialSum (n : ℕ) : Measurable (partialSum n) := by
  have heq : partialSum n = fun ω : ℕ → ℕ ↦ ∑ i ∈ Finset.range n, ω i :=
    funext (partialSum_def n)
  rw [heq]
  fun_prop

/-- Under $P_\theta$, the partial sum $S_N$ follows the binomial distribution
$\mathcal{B}(N, \theta)$. -/
theorem hasLaw_partialSum (θ : ℝ) (N : ℕ) :
    HasLaw (partialSum N) Bin(N, clampUnitInterval θ) (bernoulliSeqMeasure θ) := by
  have hindep : iIndepFun (fun i : Fin N ↦ obs i) (bernoulliSeqMeasure θ) :=
    (iIndepFun_obs θ).precomp Fin.val_injective
  have hlaw : ∀ i : Fin N,
      HasLaw (obs i) Ber((1 : ℕ), 0, clampUnitInterval θ) (bernoulliSeqMeasure θ) := by
    intro i
    rw [← bernoulliTrialMeasure_def]
    exact hasLaw_obs θ i
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw
  have hfeq : (fun ω : ℕ → ℕ ↦ ∑ i : Fin N, obs i ω) = partialSum N := by
    ext ω
    simp [partialSum_def, Fin.sum_univ_eq_sum_range]
  rw [Fintype.card_fin, hfeq] at hsum
  exact hsum

/-- Almost-everywhere binary range $X_i(\omega) \le 1$ under $P_\theta$. -/
theorem ae_obs_le_one (θ : ℝ) (i : ℕ) :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ, obs i ω ≤ 1 := by
  have h1 : HasLaw (obs i) Bin(1, clampUnitInterval θ) (bernoulliSeqMeasure θ) := by
    rw [ProbabilityTheory.binomial_one_eq_bernoulliMeasure, ← bernoulliTrialMeasure_def]
    exact hasLaw_obs θ i
  exact ProbabilityTheory.ae_le_of_hasLaw_binomial h1

/-- Almost-everywhere single-step increment bound $S_{n+1}(\omega) \le S_n(\omega) + 1$ under
$P_\theta$. -/
theorem ae_partialSum_succ_le (θ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ, partialSum (n + 1) ω ≤ partialSum n ω + 1 := by
  filter_upwards [ae_obs_le_one θ n] with ω hω
  rw [obs_apply] at hω
  rw [partialSum_succ]
  omega

/-- Almost-everywhere bound $S_n(\omega) \le n$ under $P_\theta$. -/
theorem ae_partialSum_le (θ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂bernoulliSeqMeasure θ, partialSum n ω ≤ n :=
  ProbabilityTheory.ae_le_of_hasLaw_binomial (hasLaw_partialSum θ n)

/-! ### 2. Fixed-Sample Test $\mathrm{T}_{\mathrm{fix}}$, Power Function, Incomplete Beta & UMP -/

/-- Null hypothesis parameter region $H_0 : \theta \in (0, \theta_0]$. -/
@[nolint defsWithUnderscore]
def nullRegion (θ₀ : ℝ) : Set ℝ := Ioc 0 θ₀

@[simp]
lemma mem_nullRegion_iff {θ₀ θ : ℝ} : θ ∈ nullRegion θ₀ ↔ 0 < θ ∧ θ ≤ θ₀ := by rfl

/-- Alternative hypothesis parameter region $H_1 : \theta \in (\theta_0, 1)$. -/
@[nolint defsWithUnderscore]
def altRegion (θ₀ : ℝ) : Set ℝ := Ioo θ₀ 1

@[simp]
lemma mem_altRegion_iff {θ₀ θ : ℝ} : θ ∈ altRegion θ₀ ↔ θ₀ < θ ∧ θ < 1 := by rfl

/-- Non-randomized fixed-sample test $\mathrm{T}_{\mathrm{fix}}$, encoded as its `{0, 1}`-valued
rejection indicator $\mathbf{1}[S_N(\omega) > k]$. -/
@[nolint defsWithUnderscore]
def fixedSampleTest (N k : ℕ) (ω : ℕ → ℕ) : ℝ :=
  if k < partialSum N ω then 1 else 0

lemma fixedSampleTest_def (N k : ℕ) (ω : ℕ → ℕ) :
    fixedSampleTest N k ω = if k < partialSum N ω then 1 else 0 := by rfl

@[simp]
lemma fixedSampleTest_apply (N k : ℕ) (ω : ℕ → ℕ) :
    fixedSampleTest N k ω = if k < partialSum N ω then 1 else 0 := by rfl

/-- `fixedSampleTest N k` is a valid measurable `{0, 1}`-valued randomized test. -/
theorem isRandomizedTest_fixedSampleTest (N k : ℕ) :
    IsRandomizedTest (fixedSampleTest N k) := by
  rw [isRandomizedTest_iff]
  have heq : fixedSampleTest N k = fun ω ↦ if k < partialSum N ω then (1 : ℝ) else 0 :=
    funext (fixedSampleTest_def N k)
  refine ⟨?_, fun ω ↦ ?_⟩
  · rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_partialSum N))
      measurable_const measurable_const
  · rw [fixedSampleTest_apply]
    split_ifs <;> simp

/-- Power function $\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta) = P_\theta(S_N > k)$ of the fixed-sample
test. -/
@[nolint defsWithUnderscore]
noncomputable def fixedSamplePower (N k : ℕ) (θ : ℝ) : ℝ :=
  (bernoulliSeqMeasure θ).real {ω | k < partialSum N ω}

lemma fixedSamplePower_def (N k : ℕ) (θ : ℝ) :
    fixedSamplePower N k θ = (bernoulliSeqMeasure θ).real {ω | k < partialSum N ω} := by rfl

/-- The power function `fixedSamplePower N k θ` equals the expectation
`testPower (fixedSampleTest N k) (bernoulliSeqMeasure θ)`. -/
theorem testPower_fixedSampleTest (N k : ℕ) (θ : ℝ) :
    testPower (fixedSampleTest N k) (bernoulliSeqMeasure θ) = fixedSamplePower N k θ := by
  have hmeas : MeasurableSet {ω : ℕ → ℕ | k < partialSum N ω} :=
    measurableSet_lt measurable_const (measurable_partialSum N)
  have heq : fixedSampleTest N k = ({ω : ℕ → ℕ | k < partialSum N ω}).indicator 1 := by
    ext ω
    simp [Set.indicator_apply]
  rw [heq, testPower_indicator_one hmeas, fixedSamplePower_def]

/-- Under $P_\theta$, the fixed-sample power equals the binomial upper-tail probability
$\mathrm{Bin}(N, \theta)\{j \mid k + 1 \le j\}$. -/
theorem fixedSamplePower_eq_binomial_tail (N k : ℕ) (θ : ℝ) :
    fixedSamplePower N k θ = Bin(N, clampUnitInterval θ).real {j | k + 1 ≤ j} := by
  rw [fixedSamplePower_def]
  have hev : {ω : ℕ → ℕ | k < partialSum N ω} = {ω | k + 1 ≤ partialSum N ω} := by
    ext ω; simp only [mem_ofPred_eq]; omega
  rw [hev]
  exact (hasLaw_partialSum θ N).measureReal_eq (p := fun j : ℕ ↦ k + 1 ≤ j) .of_discrete

/-- For $\theta \in [0, 1]$, the binomial upper-tail power
$\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta) = P_\theta(S_N > k)$ equals the regularized incomplete
beta value $\mathcal{I}_\theta(k + 1, N - k)$. -/
theorem fixedSamplePower_eq_regularizedIncompleteBeta (N k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    fixedSamplePower N k θ =
      TauCeti.regularizedIncompleteBeta (k + 1 : ℝ) ((N : ℝ) - k) θ := by
  rw [fixedSamplePower_eq_binomial_tail,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta,
    coe_clampUnitInterval_of_mem_Icc hθ]
  push_cast
  ring_nf

/-- Strict monotonicity of $\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta)$ on $[0, 1]$ when $k < N$. -/
theorem strictMonoOn_fixedSamplePower {N k : ℕ} (hkN : k < N) :
    StrictMonoOn (fixedSamplePower N k) (Icc 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [fixedSamplePower_eq_regularizedIncompleteBeta N k hθ₁,
    fixedSamplePower_eq_regularizedIncompleteBeta N k hθ₂]
  have ha : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hb : (0 : ℝ) < (N : ℝ) - k := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast hkN
    linarith
  exact TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb hθ₁ hθ₂ hlt

/-- Monotonicity of $\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta)$ on $[0, 1]$ for every
$N, k \in \mathbb{N}$ (for $k \ge N$, $\Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta) = 0$ identically). -/
theorem monotoneOn_fixedSamplePower (N k : ℕ) :
    MonotoneOn (fixedSamplePower N k) (Icc 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [fixedSamplePower_eq_regularizedIncompleteBeta N k hθ₁,
    fixedSamplePower_eq_regularizedIncompleteBeta N k hθ₂]
  exact TauCeti.regularizedIncompleteBeta_monotone _ _ hle

/-- Actual Type-I size
$\tilde{\alpha} = \sup_{\theta \in (0, \theta_0]} \Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta)$. -/
@[nolint defsWithUnderscore]
noncomputable def actualSize (N k : ℕ) (θ₀ : ℝ) : ℝ :=
  sSup (fixedSamplePower N k '' nullRegion θ₀)

lemma actualSize_def (N k : ℕ) (θ₀ : ℝ) :
    actualSize N k θ₀ = sSup (fixedSamplePower N k '' nullRegion θ₀) := by rfl

/-- Actual Type-II error $\tilde{\beta}(\theta_1) = 1 - \Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta_1)
= P_{\theta_1}(S_N \le k)$. -/
@[nolint defsWithUnderscore]
noncomputable def actualTypeIIError (N k : ℕ) (θ₁ : ℝ) : ℝ :=
  1 - fixedSamplePower N k θ₁

lemma actualTypeIIError_def (N k : ℕ) (θ₁ : ℝ) :
    actualTypeIIError N k θ₁ = 1 - fixedSamplePower N k θ₁ := by rfl

/-- Complementary formula $\tilde{\beta}(\theta_1) = P_{\theta_1}(S_N \le k)$. -/
theorem actualTypeIIError_eq_measureReal_le (N k : ℕ) (θ₁ : ℝ) :
    actualTypeIIError N k θ₁ = (bernoulliSeqMeasure θ₁).real {ω | partialSum N ω ≤ k} := by
  have hmeas : MeasurableSet {ω : ℕ → ℕ | k < partialSum N ω} :=
    measurableSet_lt measurable_const (measurable_partialSum N)
  have hcompl : ({ω : ℕ → ℕ | k < partialSum N ω})ᶜ = {ω | partialSum N ω ≤ k} := by
    ext ω; simp
  rw [actualTypeIIError_def, fixedSamplePower_def, ← hcompl,
    probReal_compl_eq_one_sub hmeas]

/-- For $\theta_0 \in (0, 1]$, by monotonicity of $\Pi_{\mathrm{T}_{\mathrm{fix}}}$, the supremum
Type-I error over $(0, \theta_0]$ is attained at $\theta_0$:
$\tilde{\alpha} = \Pi_{\mathrm{T}_{\mathrm{fix}}}(\theta_0)$. -/
theorem actualSize_eq_fixedSamplePower (N k : ℕ) {θ₀ : ℝ} (hθ₀0 : 0 < θ₀) (hθ₀1 : θ₀ ≤ 1) :
    actualSize N k θ₀ = fixedSamplePower N k θ₀ := by
  rw [actualSize_def]
  apply le_antisymm
  · refine csSup_le ⟨fixedSamplePower N k θ₀, ⟨θ₀, ⟨hθ₀0, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨θ, hθ_null, rfl⟩
    rw [mem_nullRegion_iff] at hθ_null
    exact monotoneOn_fixedSamplePower N k ⟨hθ_null.1.le, hθ_null.2.trans hθ₀1⟩
      ⟨hθ₀0.le, hθ₀1⟩ hθ_null.2
  · refine le_csSup ⟨1, ?_⟩ ⟨θ₀, by simp [hθ₀0], rfl⟩
    rintro _ ⟨θ, -, rfl⟩
    rw [← testPower_fixedSampleTest]
    exact (isRandomizedTest_fixedSampleTest N k).testPower_le_one (bernoulliSeqMeasure θ)

private lemma integrable_and_integral_finset_sum_dirac (s : Finset ℕ) (g : ℕ → ℝ) :
    Integrable g (∑ i ∈ s, Measure.dirac i) ∧
      ∫ j, g j ∂(∑ i ∈ s, Measure.dirac i) = ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hdir : Integrable g (Measure.dirac a) := integrable_dirac (by simp)
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact hdir.add_measure ih.1
      · rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure hdir ih.1,
          integral_dirac, ih.2]

private lemma integral_finset_sum_dirac (s : Finset ℕ) (g : ℕ → ℝ) :
    ∫ j, g j ∂(∑ i ∈ s, Measure.dirac i) = ∑ i ∈ s, g i :=
  (integrable_and_integral_finset_sum_dirac s g).2

/-- Non-randomized upper-tail test $\mathbf{1}[j > k]$ on the sufficient count space `ℕ` is
uniformly most powerful (`IsUMPTest`) at its exact size
$\tilde{\alpha} = \mathrm{Bin}(N, \theta_0)(k, \infty)$ for testing
$H_0 : \theta \in (0, \theta_0]$ against $H_1 : \theta \in (\theta_0, 1)$ under the binomial family
$(\mathrm{Bin}(N, \theta))_{\theta \in (0, 1)}$. -/
theorem isUMPTest_binomialThreshold (N k : ℕ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1) :
    IsUMPTest (fun θ : Ioo (0 : ℝ) 1 ↦ Bin(N, ⟨θ.1, θ.2.1.le, θ.2.2.le⟩))
      {θ | θ.1 ≤ θ₀} {θ | θ₀ < θ.1}
      (testPower (statThresholdTest (fun j : ℕ ↦ (j : ℝ)) (k : ℝ) 0)
        Bin(N, ⟨θ₀, hθ₀.1.le, hθ₀.2.le⟩))
      (statThresholdTest (fun j : ℕ ↦ (j : ℝ)) (k : ℝ) 0) := by
  let μ : Measure ℕ := ∑ j ∈ Finset.Iic N, Measure.dirac j
  let f : Ioo (0 : ℝ) 1 → ℕ → ℝ := fun θ j ↦
    if j ≤ N then (N.choose j : ℝ) * θ.1 ^ j * (1 - θ.1) ^ (N - j) else 0
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hf_nonneg : ∀ (θ : Ioo (0 : ℝ) 1) (j : ℕ), 0 ≤ f θ j := fun θ j ↦ by
    dsimp [f]
    split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg θ.2.1.le _))
        (pow_nonneg (sub_nonneg.mpr θ.2.2.le) _)
    · exact le_rfl
  have hf_int : ∀ θ : Ioo (0 : ℝ) 1, Integrable (f θ) μ := fun θ ↦ by
    refine Integrable.of_mem_Icc 0 ((2 ^ N : ℕ) : ℝ)
      (Measurable.of_discrete).aemeasurable (ae_of_all μ fun j ↦ ⟨hf_nonneg θ j, ?_⟩)
    dsimp [f]
    split_ifs with hj
    · have h0a : 0 ≤ θ.1 ^ j := pow_nonneg θ.2.1.le j
      have h0b : 0 ≤ (1 - θ.1) ^ (N - j) := pow_nonneg (sub_nonneg.mpr θ.2.2.le) _
      have h1 : θ.1 ^ j ≤ 1 := pow_le_one₀ θ.2.1.le θ.2.2.le
      have h2 : (1 - θ.1) ^ (N - j) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr θ.2.2.le) (by linarith [θ.2.1])
      have h3 : (N.choose j : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_le_two_pow N j)
      have hprod : θ.1 ^ j * (1 - θ.1) ^ (N - j) ≤ 1 := by nlinarith
      calc (N.choose j : ℝ) * θ.1 ^ j * (1 - θ.1) ^ (N - j)
          = (N.choose j : ℝ) * (θ.1 ^ j * (1 - θ.1) ^ (N - j)) := by ring
        _ ≤ (N.choose j : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ ≤ ((2 ^ N : ℕ) : ℝ) := by linarith
    · positivity
  have hrep : ∀ (θ : Ioo (0 : ℝ) 1) (ψ : ℕ → ℝ), IsRandomizedTest ψ →
      testPower ψ Bin(N, ⟨θ.1, θ.2.1.le, θ.2.2.le⟩) = ∫ j, ψ j * f θ j ∂μ := by
    intro θ ψ _
    rw [testPower_def, ProbabilityTheory.integral_binomial]
    dsimp [μ]
    rw [integral_finset_sum_dirac]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Finset.mem_Iic.mp hj
    dsimp [f]
    rw [ite_eq_left hjN]
    change (N.choose j : ℝ) * θ.1 ^ j * (1 - θ.1) ^ (N - j) * ψ j =
      ψ j * ((N.choose j : ℝ) * θ.1 ^ j * (1 - θ.1) ^ (N - j))
    ring
  have hmlr : HasMonotoneLikelihoodRatio μ (fun j : ℕ ↦ (j : ℝ)) f := by
    rw [hasMonotoneLikelihoodRatio_iff]
    intro θ₁ θ₂ hle
    have h1_pos : 0 < 1 - θ₁.1 := sub_pos.mpr θ₁.2.2
    have h2_pos : 0 < 1 - θ₂.1 := sub_pos.mpr θ₂.2.2
    let r1 : ℝ := θ₁.1 / (1 - θ₁.1)
    let r2 : ℝ := θ₂.1 / (1 - θ₂.1)
    have hr1_pos : 0 < r1 := div_pos θ₁.2.1 h1_pos
    have hr_ratio : 1 ≤ r2 / r1 := by
      rw [one_le_div hr1_pos]
      dsimp [r1, r2]
      rw [div_le_div_iff₀ h1_pos h2_pos]
      nlinarith [θ₁.2.1, θ₁.2.2, θ₂.2.1, θ₂.2.2, (Subtype.mk_le_mk.mp hle : θ₁.1 ≤ θ₂.1)]
    let c : ℝ := ((1 - θ₂.1) / (1 - θ₁.1)) ^ N
    have hc_nonneg : 0 ≤ c := pow_nonneg (div_nonneg h2_pos.le h1_pos.le) N
    refine ⟨fun u : ℝ ↦ c * (r2 / r1) ^ u, ?_, ?_, ?_⟩
    · intro u v huv
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr_ratio huv) hc_nonneg
    · intro u
      exact mul_nonneg hc_nonneg (Real.rpow_nonneg (by linarith) u)
    · refine ae_of_all μ fun j ↦ ?_
      dsimp [f]
      split_ifs with hj
      · rw [Real.rpow_natCast]
        dsimp [c, r1, r2]
        have hθ1_ne : θ₁.1 ≠ 0 := θ₁.2.1.ne'
        have h1_ne : 1 - θ₁.1 ≠ 0 := h1_pos.ne'
        have h2_ne : 1 - θ₂.1 ≠ 0 := h2_pos.ne'
        have hpow2 : (1 - θ₂.1) ^ j * (1 - θ₂.1) ^ (N - j) = (1 - θ₂.1) ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        have hpow1 : (1 - θ₁.1) ^ j * (1 - θ₁.1) ^ (N - j) = (1 - θ₁.1) ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        rw [div_pow, show r2 / r1 = (θ₂.1 * (1 - θ₁.1)) / ((1 - θ₂.1) * θ₁.1) by
          dsimp [r1, r2]; field_simp [hθ1_ne, h1_ne, h2_ne], div_pow, mul_pow, mul_pow]
        field_simp [hθ1_ne, h1_ne, h2_ne]
        linear_combination (N.choose j : ℝ) * θ₂.1 ^ j * (1 - θ₁.1) ^ N * hpow2 -
          (N.choose j : ℝ) * θ₂.1 ^ j * (1 - θ₂.1) ^ N * hpow1
      · ring
  have hump := isUMPTest_statThresholdTest (Measurable.of_discrete) hf_nonneg hf_int hrep hmlr
    ⟨θ₀, hθ₀⟩ (k : ℝ) (left_mem_Icc.mpr zero_le_one)
  rw [isUMPTest_iff] at hump ⊢
  exact ⟨hump.1, hump.2.1, fun φ hφ hsize θ₁ hθ₁ ↦ hump.2.2 φ hφ hsize θ₁ (le_of_lt hθ₁)⟩

/-! ### 3. Normal-Approximation Sample Size and Local Designs -/

/-- Standard normal cumulative distribution function
$\Phi(x) = \mathrm{cdf}(\mathcal{N}(0, 1))(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

lemma stdNormalCdf_def (x : ℝ) : stdNormalCdf x = cdf (gaussianReal 0 1) x := by rfl

/-- Lower standard normal quantile $z_p = \Phi^{-1}(p)$. -/
@[nolint defsWithUnderscore]
noncomputable def normalQuantile (p : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile p

lemma normalQuantile_def (p : ℝ) : normalQuantile p = (gaussianReal 0 1).quantile p := by rfl

/-- Upper-tail standard normal critical value $z^{(u)}_p = \Phi^{-1}(1 - p) = -z_p$, satisfying
$1 - \Phi(z^{(u)}_p) = p$ for $p \in (0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def normalCriticalValue (p : ℝ) : ℝ :=
  normalQuantile (1 - p)

lemma normalCriticalValue_def (p : ℝ) :
    normalCriticalValue p = normalQuantile (1 - p) := by rfl

/-- Nearest nonnegative integer (`ℕ`-clamped `round`) used in the rounded sample-size and
critical-value formulas `[x]`. -/
@[nolint defsWithUnderscore]
noncomputable def nearestNat (x : ℝ) : ℕ :=
  (round x).toNat

lemma nearestNat_def (x : ℝ) : nearestNat x = (round x).toNat := by rfl

/-- Normal-approximation fixed sample size $N^*(\alpha, \beta, \theta_0, \theta_1)$ written with
upper critical values $z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$ and
$z_{1-\beta} = \Phi^{-1}(1 - \beta)$ (Schader and Schmid, 1989). -/
@[nolint defsWithUnderscore]
noncomputable def optimalSampleSizeApprox (α β θ₀ θ₁ : ℝ) : ℕ :=
  nearestNat
    (((normalCriticalValue α * √(θ₀ * (1 - θ₀)) +
        normalCriticalValue β * √(θ₁ * (1 - θ₁))) / (θ₁ - θ₀)) ^ 2)

lemma optimalSampleSizeApprox_def (α β θ₀ θ₁ : ℝ) :
    optimalSampleSizeApprox α β θ₀ θ₁ =
      nearestNat
        (((normalCriticalValue α * √(θ₀ * (1 - θ₀)) +
            normalCriticalValue β * √(θ₁ * (1 - θ₁))) / (θ₁ - θ₀)) ^ 2) := by rfl

/-- Literal normal-approximation sample-size formula combining
$z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$ with the lower quantile $z_\beta = \Phi^{-1}(\beta)$. -/
@[nolint defsWithUnderscore]
noncomputable def literalSampleSizeApprox (α β θ₀ θ₁ : ℝ) : ℕ :=
  nearestNat
    (((normalQuantile (1 - α) * √(θ₀ * (1 - θ₀)) +
        normalQuantile β * √(θ₁ * (1 - θ₁))) / (θ₁ - θ₀)) ^ 2)

lemma literalSampleSizeApprox_def (α β θ₀ θ₁ : ℝ) :
    literalSampleSizeApprox α β θ₀ θ₁ =
      nearestNat
        (((normalQuantile (1 - α) * √(θ₀ * (1 - θ₀)) +
            normalQuantile β * √(θ₁ * (1 - θ₁))) / (θ₁ - θ₀)) ^ 2) := by rfl

/-- Normal-approximation critical value Eq. `(9)` (`1-d_c.tex:359`):
$k^* = [N^*(z_{1-\alpha}\sqrt{\theta_0(1 - \theta_0) / N^*} + \theta_0) - 1/2]$, using the literal
quantile $z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def optimalCriticalValueApprox (N : ℕ) (α θ₀ : ℝ) : ℕ :=
  nearestNat ((N : ℝ) * (normalQuantile (1 - α) * √(θ₀ * (1 - θ₀) / (N : ℝ)) + θ₀) - 1 / 2)

lemma optimalCriticalValueApprox_def (N : ℕ) (α θ₀ : ℝ) :
    optimalCriticalValueApprox N α θ₀ =
      nearestNat
        ((N : ℝ) * (normalQuantile (1 - α) * √(θ₀ * (1 - θ₀) / (N : ℝ)) + θ₀) - 1 / 2) := by rfl

/-- Unrounded local-alternative sample-size expression Eq. `(33)` (`1-d_c.tex:634`) using the
literal lower quantiles $z_\alpha = \Phi^{-1}(\alpha)$ and $z_\beta = \Phi^{-1}(\beta)$ for
$\theta_1 = \theta_0(1 + \delta)$ (which coincides with the upper-critical-value square on
$\alpha, \beta \in (0, 1)$ since $z_{1-p} = -z_p$). -/
@[nolint defsWithUnderscore]
noncomputable def localSampleSizeReal (α β θ₀ δ : ℝ) : ℝ :=
  (normalQuantile α / δ * √((1 - θ₀) / θ₀) +
    normalQuantile β * √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ))) ^ 2

lemma localSampleSizeReal_def (α β θ₀ δ : ℝ) :
    localSampleSizeReal α β θ₀ δ =
      (normalQuantile α / δ * √((1 - θ₀) / θ₀) +
        normalQuantile β * √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ))) ^ 2 := by rfl

/-- Optimal local-alternative sample size $N^*_\delta$ matching Eq. `(33)` (`1-d_c.tex:634`). -/
@[nolint defsWithUnderscore]
noncomputable def localSampleSize (α β θ₀ δ : ℝ) : ℕ :=
  nearestNat (localSampleSizeReal α β θ₀ δ)

lemma localSampleSize_def (α β θ₀ δ : ℝ) :
    localSampleSize α β θ₀ δ = nearestNat (localSampleSizeReal α β θ₀ δ) := by rfl

/-- Optimal local-alternative critical value $k^*_\delta$ with
$z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$ (matching `(9)`, `1-d_c.tex:941`, and Tables 1–4; see
`literalLocalCriticalValue` for the literal `(34)` formula with $z_\alpha$). -/
@[nolint defsWithUnderscore]
noncomputable def localCriticalValue (α β θ₀ δ : ℝ) : ℕ :=
  optimalCriticalValueApprox (localSampleSize α β θ₀ δ) α θ₀

lemma localCriticalValue_def (α β θ₀ δ : ℝ) :
    localCriticalValue α β θ₀ δ =
      optimalCriticalValueApprox (localSampleSize α β θ₀ δ) α θ₀ := by rfl

/-- Literal lower-quantile local-alternative sample-size formula Eq. `(33)` using
$z_p = \Phi^{-1}(p)$ (definitionally equal to `localSampleSize`). -/
@[nolint defsWithUnderscore]
noncomputable def literalLocalSampleSize (α β θ₀ δ : ℝ) : ℕ :=
  nearestNat
    ((normalQuantile α / δ * √((1 - θ₀) / θ₀) +
      normalQuantile β * √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ))) ^ 2)

lemma literalLocalSampleSize_def (α β θ₀ δ : ℝ) :
    literalLocalSampleSize α β θ₀ δ =
      nearestNat
        ((normalQuantile α / δ * √((1 - θ₀) / θ₀) +
          normalQuantile β * √((1 + δ) / δ ^ 2 * (1 / θ₀ - 1 - δ))) ^ 2) := by rfl

/-- Literal lower-quantile local-alternative critical-value formula Eq. `(34)`
(`1-d_c.tex:638`) using $z_\alpha = \Phi^{-1}(\alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def literalLocalCriticalValue (N : ℕ) (α θ₀ : ℝ) : ℕ :=
  nearestNat ((N : ℝ) * (normalQuantile α * √(θ₀ * (1 - θ₀) / (N : ℝ)) + θ₀) - 1 / 2)

lemma literalLocalCriticalValue_def (N : ℕ) (α θ₀ : ℝ) :
    literalLocalCriticalValue N α θ₀ =
      nearestNat ((N : ℝ) * (normalQuantile α * √(θ₀ * (1 - θ₀) / (N : ℝ)) + θ₀) - 1 / 2) := by rfl

/-! ### 4. Sequential Stopping Time, Curtailed Rule $\mathrm{T}^*_{\mathrm{seq}}$, ASN & Pivot -/

/-- Sequential stopping time $M_k(\omega) = \inf\{n > k : S_n(\omega) \ge k + 1\}$, totalized via
`sInf` on `ℕ` (equal to `0` if $\{n > k : S_n(\omega) \ge k + 1\}$ is empty, which has
$P_\theta$-probability $0$ for every $\theta \in (0, 1]$). -/
@[nolint defsWithUnderscore]
noncomputable def stoppingTime (k : ℕ) (ω : ℕ → ℕ) : ℕ :=
  sInf {n : ℕ | k < n ∧ k + 1 ≤ partialSum n ω}

lemma stoppingTime_def (k : ℕ) (ω : ℕ → ℕ) :
    stoppingTime k ω = sInf {n : ℕ | k < n ∧ k + 1 ≤ partialSum n ω} := by rfl

/-- Event that the sample path $\omega$ eventually accumulates $k + 1$ side-effect occurrences
at some index $n > k$. -/
@[nolint defsWithUnderscore]
def hitsThreshold (k : ℕ) (ω : ℕ → ℕ) : Prop :=
  ∃ n > k, k + 1 ≤ partialSum n ω

lemma hitsThreshold_def (k : ℕ) (ω : ℕ → ℕ) :
    hitsThreshold k ω = (∃ n > k, k + 1 ≤ partialSum n ω) := by rfl

@[simp]
lemma hitsThreshold_iff {k : ℕ} {ω : ℕ → ℕ} :
    hitsThreshold k ω ↔ ∃ n > k, k + 1 ≤ partialSum n ω := by rfl

/-- Unbounded sequential decision rule $\mathrm{T}_{\mathrm{seq}}$ at step $n$: stops and rejects
$H_0$ at sample size $n$ when $M_k(\omega) = n$ and $S_n(\omega) \ge k + 1$. -/
@[nolint defsWithUnderscore]
def unboundedSequentialRejectsAt (k n : ℕ) (ω : ℕ → ℕ) : Prop :=
  stoppingTime k ω = n ∧ k + 1 ≤ partialSum n ω

@[simp]
lemma unboundedSequentialRejectsAt_iff {k n : ℕ} {ω : ℕ → ℕ} :
    unboundedSequentialRejectsAt k n ω ↔ stoppingTime k ω = n ∧ k + 1 ≤ partialSum n ω := by rfl

/-- Curtailed effective sample size $M^*(\omega) = \min\{M_k(\omega), N\}$ when
`hitsThreshold k ω` holds, and $N$ when the path never reaches $k + 1$ successes (guarding the
empty-set `sInf = 0` totalization of `ℕ`). -/
@[nolint defsWithUnderscore]
noncomputable def curtailedSampleSize (N k : ℕ) (ω : ℕ → ℕ) : ℕ :=
  by classical exact if hitsThreshold k ω then min (stoppingTime k ω) N else N

lemma curtailedSampleSize_of_hits {N k : ℕ} {ω : ℕ → ℕ} (h : hitsThreshold k ω) :
    curtailedSampleSize N k ω = min (stoppingTime k ω) N := by
  unfold curtailedSampleSize
  exact ite_eq_left h

lemma curtailedSampleSize_of_not_hits {N k : ℕ} {ω : ℕ → ℕ} (h : ¬ hitsThreshold k ω) :
    curtailedSampleSize N k ω = N := by
  unfold curtailedSampleSize
  exact ite_eq_right h

/-- Event that the unbounded sequential stopping time terminates on or before the maximal horizon
$N$, guarding `hitsThreshold k ω` so `sInf ∅ = 0` on never-hitting paths is not misclassified as
at most $N$. -/
@[nolint defsWithUnderscore]
def stopsBy (N k : ℕ) (ω : ℕ → ℕ) : Prop :=
  hitsThreshold k ω ∧ stoppingTime k ω ≤ N

lemma stopsBy_def (N k : ℕ) (ω : ℕ → ℕ) :
    stopsBy N k ω = (hitsThreshold k ω ∧ stoppingTime k ω ≤ N) := by rfl

@[simp]
lemma stopsBy_iff {N k : ℕ} {ω : ℕ → ℕ} :
    stopsBy N k ω ↔ hitsThreshold k ω ∧ stoppingTime k ω ≤ N := by rfl

/-- Curtailed sequential test $\mathrm{T}^*_{\mathrm{seq}}$, returning `1` (stop and reject $H_0$)
if `stopsBy N k ω` holds and `0` (do not reject $H_0$) otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def curtailedSequentialTest (N k : ℕ) (ω : ℕ → ℕ) : ℝ :=
  by classical exact if stopsBy N k ω then 1 else 0

lemma curtailedSequentialTest_of_stopsBy {N k : ℕ} {ω : ℕ → ℕ} (h : stopsBy N k ω) :
    curtailedSequentialTest N k ω = 1 := by
  unfold curtailedSequentialTest
  exact ite_eq_left h

lemma curtailedSequentialTest_of_not_stopsBy {N k : ℕ} {ω : ℕ → ℕ} (h : ¬ stopsBy N k ω) :
    curtailedSequentialTest N k ω = 0 := by
  unfold curtailedSequentialTest
  exact ite_eq_right h

/-- Power function $\Pi_{\mathrm{T}^*_{\mathrm{seq}}}(\theta) = P_\theta(M_k \le N)$ of the
curtailed sequential test. -/
@[nolint defsWithUnderscore]
noncomputable def curtailedSequentialPower (N k : ℕ) (θ : ℝ) : ℝ :=
  (bernoulliSeqMeasure θ).real {ω | stopsBy N k ω}

lemma curtailedSequentialPower_def (N k : ℕ) (θ : ℝ) :
    curtailedSequentialPower N k θ = (bernoulliSeqMeasure θ).real {ω | stopsBy N k ω} := by rfl

/-- Average Sample Number $\mathrm{ASN}^*(\theta) = E_\theta(M^*)$ of the curtailed sequential
test. -/
@[nolint defsWithUnderscore]
noncomputable def asn (N k : ℕ) (θ : ℝ) : ℝ :=
  ∫ ω, (curtailedSampleSize N k ω : ℝ) ∂bernoulliSeqMeasure θ

lemma asn_def (N k : ℕ) (θ : ℝ) :
    asn N k θ = ∫ ω, (curtailedSampleSize N k ω : ℝ) ∂bernoulliSeqMeasure θ := by rfl

/-- Coefficient of variation $\mathrm{CV}(\theta) = \sqrt{\mathrm{Var}_\theta(M^*)} / E_\theta(M^*)$
of the curtailed sample size. -/
@[nolint defsWithUnderscore]
noncomputable def curtailedCoeffVar (N k : ℕ) (θ : ℝ) : ℝ :=
  √(Var[fun ω ↦ (curtailedSampleSize N k ω : ℝ); bernoulliSeqMeasure θ]) / asn N k θ

lemma curtailedCoeffVar_def (N k : ℕ) (θ : ℝ) :
    curtailedCoeffVar N k θ =
      √(Var[fun ω ↦ (curtailedSampleSize N k ω : ℝ); bernoulliSeqMeasure θ]) / asn N k θ := by rfl

/-- Relative sample-size savings $(N - M^*(\omega)) / N$. -/
@[nolint defsWithUnderscore]
noncomputable def relativeSavings (N k : ℕ) (ω : ℕ → ℕ) : ℝ :=
  ((N : ℝ) - (curtailedSampleSize N k ω : ℝ)) / (N : ℝ)

lemma relativeSavings_def (N k : ℕ) (ω : ℕ → ℕ) :
    relativeSavings N k ω = ((N : ℝ) - (curtailedSampleSize N k ω : ℝ)) / (N : ℝ) := by rfl

/-- Post-test proportion estimator
$\hat{\theta}_{M^*}(\omega) = \frac{S_N(\omega)}{N}\mathbf{1}[S_N(\omega) \le k]
  + \frac{k + 1}{M_k(\omega)}\mathbf{1}[M_k(\omega) \le N]$. -/
@[nolint defsWithUnderscore]
noncomputable def postTestEstimator (N k : ℕ) (ω : ℕ → ℕ) : ℝ :=
  by
    classical
    exact (if partialSum N ω ≤ k then (partialSum N ω : ℝ) / (N : ℝ) else 0) +
      (if stopsBy N k ω then ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω : ℝ) else 0)

lemma postTestEstimator_of_stopsBy {N k : ℕ} {ω : ℕ → ℕ}
    (hnot : ¬ partialSum N ω ≤ k) (hstop : stopsBy N k ω) :
    postTestEstimator N k ω = ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω : ℝ) := by
  unfold postTestEstimator
  rw [ite_eq_right hnot, ite_eq_left hstop, zero_add]

lemma postTestEstimator_of_not_stopsBy {N k : ℕ} {ω : ℕ → ℕ}
    (hle : partialSum N ω ≤ k) (hnot : ¬ stopsBy N k ω) :
    postTestEstimator N k ω = (partialSum N ω : ℝ) / (N : ℝ) := by
  unfold postTestEstimator
  rw [ite_eq_left hle, ite_eq_right hnot, add_zero]

lemma postTestEstimator_eq_add_ite (N k : ℕ) (ω : ℕ → ℕ) [Decidable (stopsBy N k ω)] :
    postTestEstimator N k ω =
      (if partialSum N ω ≤ k then (partialSum N ω : ℝ) / (N : ℝ) else 0) +
        (if stopsBy N k ω then ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω : ℝ) else 0) := by
  unfold postTestEstimator
  congr 2

/-- Standardized post-test pivot
$\mathcal{U}_{N, k, \theta}(\omega) = \sqrt{M^*}(\hat{\theta}_{M^*} - \theta)$. -/
@[nolint defsWithUnderscore]
noncomputable def standardizedPivot (N k : ℕ) (θ : ℝ) (ω : ℕ → ℕ) : ℝ :=
  √(curtailedSampleSize N k ω : ℝ) * (postTestEstimator N k ω - θ)

lemma standardizedPivot_def (N k : ℕ) (θ : ℝ) (ω : ℕ → ℕ) :
    standardizedPivot N k θ ω =
      √(curtailedSampleSize N k ω : ℝ) * (postTestEstimator N k ω - θ) := by rfl

/-- Local-alternative standardized pivot
$\mathcal{U}_\delta = \sqrt{M^*_\delta}(\hat{\theta}_{M^*_\delta} - \theta)$ parameterized by
$(\alpha, \beta, \theta_0, \delta)$. -/
@[nolint defsWithUnderscore]
noncomputable def localStandardizedPivot (α β θ₀ δ θ : ℝ) (ω : ℕ → ℕ) : ℝ :=
  standardizedPivot (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ ω

lemma localStandardizedPivot_def (α β θ₀ δ θ : ℝ) (ω : ℕ → ℕ) :
    localStandardizedPivot α β θ₀ δ θ ω =
      standardizedPivot (localSampleSize α β θ₀ δ) (localCriticalValue α β θ₀ δ) θ ω := by rfl

/-- Approximate $(1 - \gamma)$ Wald-type post-test confidence interval using the two-sided standard
normal upper critical value $z^{(u)}_{\gamma / 2} = \Phi^{-1}(1 - \gamma / 2)$ around
$\hat{\theta}_{M^*}$. -/
@[nolint defsWithUnderscore]
noncomputable def waldConfidenceInterval (N k : ℕ) (γ : ℝ) (ω : ℕ → ℕ) : Set ℝ :=
  let θHat := postTestEstimator N k ω
  let margin := normalCriticalValue (γ / 2) *
    √(θHat * (1 - θHat) / (curtailedSampleSize N k ω : ℝ))
  Icc (θHat - margin) (θHat + margin)

lemma waldConfidenceInterval_def (N k : ℕ) (γ : ℝ) (ω : ℕ → ℕ) :
    waldConfidenceInterval N k γ ω =
      Icc (postTestEstimator N k ω - normalCriticalValue (γ / 2) *
          √(postTestEstimator N k ω * (1 - postTestEstimator N k ω) /
            (curtailedSampleSize N k ω : ℝ)))
        (postTestEstimator N k ω + normalCriticalValue (γ / 2) *
          √(postTestEstimator N k ω * (1 - postTestEstimator N k ω) /
            (curtailedSampleSize N k ω : ℝ))) := by rfl

/-! ### 5. COVID-19 Side-Effect Case-Study Scenarios (`1-d_c.tex:826-866`, `drnr.tex`) -/

/-- For $53$ observed side-effect incidents among $19821$ participants:
* Under $(N^*, k^*) = (19821, 115)$ with $S_{19821}(\omega_1) = 53 \le 115$, the fixed-sample test
  does not reject $H_0$.
* Under $(N^*, k^*) = (20934, 52)$ with $M_{52}(\omega_2) = 19821 \le 20934$ and
  $S_{19821}(\omega_2) = 53$, the curtailed sequential test stops at $M^* = 19821$, rejects $H_0$,
  and yields terminal estimate $\hat{\theta}_{M^*}(\omega_2) = 53 / 19821$ whenever
  $S_{20934}(\omega_2) > 52$. -/
theorem covidCaseStudy_scenarios {ω₁ ω₂ : ℕ → ℕ}
    (h₁ : partialSum 19821 ω₁ = 53)
    (h₂_hit : stoppingTime 52 ω₂ = 19821)
    (h₂_sum : partialSum 19821 ω₂ = 53) :
    fixedSampleTest 19821 115 ω₁ = 0 ∧
      curtailedSequentialTest 20934 52 ω₂ = 1 ∧
      curtailedSampleSize 20934 52 ω₂ = 19821 ∧
      postTestEstimator 20934 52 ω₂ = 53 / 19821 := by
  have hex₂ : hitsThreshold 52 ω₂ := ⟨19821, by omega, by omega⟩
  have hstops₂ : stopsBy 20934 52 ω₂ := ⟨hex₂, by omega⟩
  have hnotle₂ : ¬ partialSum 20934 ω₂ ≤ 52 := by
    have hmono := monotone_partialSum ω₂ (by omega : 19821 ≤ 20934)
    dsimp only at hmono
    omega
  refine ⟨?_, curtailedSequentialTest_of_stopsBy hstops₂, ?_, ?_⟩
  · rw [fixedSampleTest_apply, h₁]
    norm_num
  · rw [curtailedSampleSize_of_hits hex₂, h₂_hit]
    omega
  · rw [postTestEstimator_of_stopsBy hnotle₂ hstops₂, h₂_hit]
    norm_num

end Papers.arxiv_2401_13760
