module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher E. Miles, Robert J. Webber,
   "Variational Markov chain mixtures with automatic component selection", arXiv:2406.04653
   (v1), https://arxiv.org/abs/2406.04653, DOI: https://doi.org/10.1007/s11222-026-10842-8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04653.MarkovMixtureModel
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Probability.Distributions.DirichletDivergence
public import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Variational EM Algorithm, Automatic Component Selection, and Empirical Accuracy

This module formalizes Section 4 and Section 6 of `arXiv:2406.04653v1` (with the variational
lower bound ELBO and
exact Bayesian marginal likelihood formalized in `Papers.arxiv_2406_04653.VariationalELBO`):
1. **Bayesian Dirichlet priors and variational updates**: component prior $\bm{1}_k / k$
   (`vemPriorComponentAlpha`), state prior $\bm{1}_s$ (`vemPriorStateAlpha`), Dirichlet updates
   (`vemComponentDirichlet`, `vemInitDirichlet`, `vemTransDirichlet`), ARD pruning threshold
   (`vemComponentDirichlet_eq_one_div_iff`), and mass conservation (`sum_vemComponentDirichlet`,
   `sum_vemInitDirichlet`, `sum_vemTransDirichlet`).
2. **Dirichlet posterior mean and variance** (`\label{eq:point}`, lines 455–462): posterior mean
   (`dirichletMean`), simplex/stochastic-matrix validity, variance (`dirichletVariance`), and
   measure-theoretic bridges to `TauCeti.Probability.dirichletMeasure`.
3. **Digamma updates, canonical multivariate Beta, and MAP assignment** (`\label{alg:variational}`,
   lines 419–449): digamma exponential updates (`vemSubnormWeight`, `vemSubnormInit`,
   `vemSubnormTrans`), log-expectation bridges via
   `ProbabilityTheory.integral_log_eval_dirichletMeasure` (`log_vemSubnormWeight_eq_integral`,
   `log_vemSubnormInit_eq_integral`, `log_vemSubnormTrans_eq_integral`), canonical
   `ProbabilityTheory.mvBeta` (`multivariateBeta`), convergence criterion (`vemConverged`), and
   MAP assignment (`vemAssignLabel`, `le_vemAssignLabel`).
4. **Section 6 empirical accuracy and application state models**: empirical accuracy
(`empiricalAccuracy`)
   bridged to `ProbabilityTheory.classificationAccuracy`, ultrarunner 4-state pacing
   (`ultrarunnerState`), and MISA gene circuit state space and rates (`MISAState`,
   `misaProductionRate`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None in this module; see `Papers.arxiv_2406_04653.VariationalELBO` for the Algorithm 3 Step 6
ELBO sign erratum.
-/

public section

open scoped BigOperators Matrix
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2406_04653

/-! ### 1. Bayesian Prior Hyperparameters and Variational Dirichlet Updates -/

section VariationalDirichlet
variable {S : Type*} {N k T : ℕ}

/-- Sparsity-inducing Dirichlet prior hyperparameter vector $\bm{1}_k / k$ on mixture weights
$\bm{\mu} \sim \mathrm{Dir}(\bm{1}_k / k)$ (`\label{eq:new_model}`, lines 365, 376–377). -/
noncomputable def vemPriorComponentAlpha (k : ℕ) : Fin k → ℝ := fun _ ↦ 1 / (k : ℝ)

lemma vemPriorComponentAlpha_def (k : ℕ) :
    vemPriorComponentAlpha k = fun _ ↦ 1 / (k : ℝ) := by unfold vemPriorComponentAlpha; rfl

@[simp, grind =]
lemma vemPriorComponentAlpha_apply (k : ℕ) (i : Fin k) :
    vemPriorComponentAlpha k i = 1 / (k : ℝ) := by unfold vemPriorComponentAlpha; rfl

/-- Each coordinate of $\bm{1}_k / k$ is nonnegative. -/
theorem vemPriorComponentAlpha_nonneg (k : ℕ) (i : Fin k) :
    0 ≤ vemPriorComponentAlpha k i := by rw [vemPriorComponentAlpha_apply]; positivity

/-- For $k \ge 1$, each coordinate of the component Dirichlet prior $\bm{1}_k / k$ is positive. -/
theorem vemPriorComponentAlpha_pos [NeZero k] (i : Fin k) :
    0 < vemPriorComponentAlpha k i := by
  rw [vemPriorComponentAlpha_apply]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))

/-- For $k \ge 1$, the prior hyperparameters $\bm{1}_k / k$ sum to $1$. -/
theorem sum_vemPriorComponentAlpha [NeZero k] :
    (∑ i : Fin k, vemPriorComponentAlpha k i) = 1 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp [vemPriorComponentAlpha_apply, hk]

/-- For $k \ge 1$, the component prior vector $\bm{1}_k / k$ lies in the probability simplex. -/
theorem isProbDist_vemPriorComponentAlpha [NeZero k] :
    IsProbDist (vemPriorComponentAlpha k) :=
  ⟨vemPriorComponentAlpha_nonneg k, sum_vemPriorComponentAlpha⟩

/-- Uninformative flat Dirichlet prior hyperparameter vector $\bm{1}_s$ on initial state
distributions $\bm{\nu}_i$ and transition rows $\bm{P}_i(\alpha, \cdot)$ (`\label{eq:new_model}`,
lines 366–367 and 375). -/
def vemPriorStateAlpha (S : Type*) : S → ℝ := fun _ ↦ 1

lemma vemPriorStateAlpha_def (S : Type*) :
    vemPriorStateAlpha S = fun _ ↦ 1 := by unfold vemPriorStateAlpha; rfl

@[simp, grind =]
lemma vemPriorStateAlpha_apply (S : Type*) (α : S) :
    vemPriorStateAlpha S α = 1 := by unfold vemPriorStateAlpha; rfl

/-- Each coordinate of $\bm{1}_s$ is strictly positive. -/
theorem vemPriorStateAlpha_pos (S : Type*) (α : S) :
    0 < vemPriorStateAlpha S α := by simp [vemPriorStateAlpha_apply]

/-- Each coordinate of $\bm{1}_s$ is nonnegative. -/
theorem vemPriorStateAlpha_nonneg (S : Type*) (α : S) :
    0 ≤ vemPriorStateAlpha S α := by simp [vemPriorStateAlpha_apply]

/-- On a finite state space $S$ of cardinality $s$, the flat prior parameters $\bm{1}_s$ sum to
$s$. -/
theorem sum_vemPriorStateAlpha [Fintype S] :
    (∑ α : S, vemPriorStateAlpha S α) = (Fintype.card S : ℝ) := by
  simp [vemPriorStateAlpha_apply]

/-- Variational Dirichlet concentration parameter update
$\hat{N}(i) = \frac{1}{k} + \sum_{n=1}^N \hat{\mathbb{P}}\{Z^n = i\}$ for
$\bm{\mu} \sim \mathrm{Dir}(\hat{\bm{N}})$ (`\label{eq:the_posteriors}`, lines 391, 412–413). -/
noncomputable def vemComponentDirichlet (γ : Fin N → Fin k → ℝ) (i : Fin k) : ℝ :=
  1 / (k : ℝ) + ∑ n : Fin N, γ n i

lemma vemComponentDirichlet_def (γ : Fin N → Fin k → ℝ) :
    vemComponentDirichlet γ = fun i ↦ 1 / (k : ℝ) + ∑ n : Fin N, γ n i := by
  unfold vemComponentDirichlet; rfl

@[simp, grind =]
lemma vemComponentDirichlet_apply (γ : Fin N → Fin k → ℝ) (i : Fin k) :
    vemComponentDirichlet γ i = 1 / (k : ℝ) + ∑ n : Fin N, γ n i := by
  unfold vemComponentDirichlet; rfl

/-- Variational Dirichlet concentration parameter update
$\hat{N}_i(\alpha) = 1 + \sum_{n=1}^N \hat{\mathbb{P}}\{Z^n = i\} U^n(\alpha)$ for
$\bm{\nu}_i \sim \mathrm{Dir}(\hat{\bm{N}}_i)$ (`\label{eq:the_posteriors}`, lines 392 and
414–415). -/
def vemInitDirichlet [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) (α : S) : ℝ :=
  1 + ∑ n : Fin N, γ n i * (initCount (Y n) α : ℝ)

lemma vemInitDirichlet_def [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) :
    vemInitDirichlet Y γ = fun i α ↦ 1 + ∑ n : Fin N, γ n i * (initCount (Y n) α : ℝ) := by
  unfold vemInitDirichlet; rfl

@[simp, grind =]
lemma vemInitDirichlet_apply [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) (α : S) :
    vemInitDirichlet Y γ i α = 1 + ∑ n : Fin N, γ n i * (initCount (Y n) α : ℝ) := by
  unfold vemInitDirichlet; rfl

/-- Variational Dirichlet concentration parameter update
$\hat{N}_{i,\alpha}(\beta) = 1 + \sum_{n=1}^N \hat{\mathbb{P}}\{Z^n = i\} V^n(\alpha, \beta)$
for $\bm{P}_i(\alpha, \cdot) \sim \mathrm{Dir}(\hat{\bm{N}}_{i,\alpha})$
(`\label{eq:the_posteriors}`, lines 393 and 416–417). -/
def vemTransDirichlet [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) (α β : S) : ℝ :=
  1 + ∑ n : Fin N, γ n i * (transCount (Y n) α β : ℝ)

lemma vemTransDirichlet_def [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) :
    vemTransDirichlet Y γ =
      fun i α β ↦ 1 + ∑ n : Fin N, γ n i * (transCount (Y n) α β : ℝ) := by
  unfold vemTransDirichlet; rfl

@[simp, grind =]
lemma vemTransDirichlet_apply [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) (α β : S) :
    vemTransDirichlet Y γ i α β =
      1 + ∑ n : Fin N, γ n i * (transCount (Y n) α β : ℝ) := by
  unfold vemTransDirichlet; rfl

/-- Under nonnegative responsibilities $\gamma^n(i) \ge 0$, $1 / k \le \hat{N}(i)$ (line 467). -/
theorem one_div_le_vemComponentDirichlet {γ : Fin N → Fin k → ℝ} {i : Fin k}
    (hγ : ∀ n, 0 ≤ γ n i) : 1 / (k : ℝ) ≤ vemComponentDirichlet γ i := by
  rw [vemComponentDirichlet_apply, le_add_iff_nonneg_right]; exact sum_nonneg fun n _ ↦ hγ n

/-- For $k \ge 1$ and nonnegative responsibilities $\gamma^n(i) \ge 0$, $\hat{N}(i) > 0$. -/
theorem vemComponentDirichlet_pos [NeZero k] {γ : Fin N → Fin k → ℝ} {i : Fin k}
    (hγ : ∀ n, 0 ≤ γ n i) : 0 < vemComponentDirichlet γ i :=
  lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k)))
    (one_div_le_vemComponentDirichlet hγ)

/-- Under nonnegative responsibilities $\gamma^n(i) \ge 0$, $1 \le \hat{N}_i(\alpha)$. -/
theorem one_le_vemInitDirichlet [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    {γ : Fin N → Fin k → ℝ} {i : Fin k} (hγ : ∀ n, 0 ≤ γ n i) (α : S) :
    1 ≤ vemInitDirichlet Y γ i α := by
  rw [vemInitDirichlet_apply, le_add_iff_nonneg_right]
  exact sum_nonneg fun n _ ↦ mul_nonneg (hγ n) (Nat.cast_nonneg _)

/-- Under nonnegative responsibilities $\gamma^n(i) \ge 0$, $\hat{N}_i(\alpha) > 0$. -/
theorem vemInitDirichlet_pos [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    {γ : Fin N → Fin k → ℝ} {i : Fin k} (hγ : ∀ n, 0 ≤ γ n i) (α : S) :
    0 < vemInitDirichlet Y γ i α :=
  lt_of_lt_of_le zero_lt_one (one_le_vemInitDirichlet Y hγ α)

/-- Under nonnegative responsibilities $\gamma^n(i) \ge 0$, $1 \le \hat{N}_{i,\alpha}(\beta)$. -/
theorem one_le_vemTransDirichlet [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    {γ : Fin N → Fin k → ℝ} {i : Fin k} (hγ : ∀ n, 0 ≤ γ n i) (α β : S) :
    1 ≤ vemTransDirichlet Y γ i α β := by
  rw [vemTransDirichlet_apply, le_add_iff_nonneg_right]
  exact sum_nonneg fun n _ ↦ mul_nonneg (hγ n) (Nat.cast_nonneg _)

/-- Under nonnegative responsibilities $\gamma^n(i) \ge 0$, $\hat{N}_{i,\alpha}(\beta) > 0$. -/
theorem vemTransDirichlet_pos [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    {γ : Fin N → Fin k → ℝ} {i : Fin k} (hγ : ∀ n, 0 ≤ γ n i) (α β : S) :
    0 < vemTransDirichlet Y γ i α β :=
  lt_of_lt_of_le zero_lt_one (one_le_vemTransDirichlet Y hγ α β)

/-- **Automatic relevance determination (ARD) pruning threshold** (lines 466–468): under
nonnegative responsibilities $\gamma^n(i) \ge 0$, $\hat{N}(i) = 1 / k$ if and only if
$\forall n,\, \gamma^n(i) = 0$. -/
theorem vemComponentDirichlet_eq_one_div_iff {γ : Fin N → Fin k → ℝ} {i : Fin k}
    (hγ : ∀ n, 0 ≤ γ n i) :
    vemComponentDirichlet γ i = 1 / (k : ℝ) ↔ ∀ n : Fin N, γ n i = 0 := by
  rw [vemComponentDirichlet_apply, add_eq_left, sum_eq_zero_iff_of_nonneg (fun n _ ↦ hγ n)]
  simp

/-- Conservation of total component Dirichlet mass: when $k \ge 1$ and each $\gamma^n$ is a
probability distribution on `Fin k`, $\sum_{i=1}^k \hat{N}(i) = 1 + N$. -/
theorem sum_vemComponentDirichlet [NeZero k] {γ : Fin N → Fin k → ℝ}
    (hγ : ∀ n, IsProbDist (γ n)) :
    (∑ i : Fin k, vemComponentDirichlet γ i) = 1 + (N : ℝ) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp only [vemComponentDirichlet_apply, sum_add_distrib]
  rw [sum_comm]; simp_rw [(hγ _).sum_eq_one]; simp [hk]

/-- Conservation of initial-state Dirichlet mass for component $i$:
$\sum_{\alpha \in S} \hat{N}_i(\alpha) = s + \sum_{n=1}^N \gamma^n(i)$. -/
theorem sum_vemInitDirichlet [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) (γ : Fin N → Fin k → ℝ) (i : Fin k) :
    (∑ α : S, vemInitDirichlet Y γ i α) = (Fintype.card S : ℝ) + ∑ n : Fin N, γ n i := by
  simp only [vemInitDirichlet_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  congr 1; rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sum, ← Nat.cast_sum, sum_initCount_eq_one, Nat.cast_one, mul_one]

/-- Row sum of transition Dirichlet parameters:
$\sum_{\beta \in S} \hat{N}_{i,\alpha}(\beta) =
s + \sum_{n=1}^N \gamma^n(i) \sum_{\beta \in S} V^n(\alpha, \beta)$. -/
theorem sum_vemTransDirichlet_row [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) (γ : Fin N → Fin k → ℝ) (i : Fin k) (α : S) :
    (∑ β : S, vemTransDirichlet Y γ i α β) =
      (Fintype.card S : ℝ) +
        ∑ n : Fin N, γ n i * (∑ β : S, (transCount (Y n) α β : ℝ)) := by
  simp only [vemTransDirichlet_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  congr 1; rw [sum_comm]
  exact sum_congr rfl fun n _ ↦ (mul_sum _ _ _).symm

/-- Total transition Dirichlet mass across all $(\alpha, \beta) \in S \times S$:
$\sum_{\alpha,\beta} \hat{N}_{i,\alpha}(\beta) = s^2 + T \sum_{n=1}^N \gamma^n(i)$. -/
theorem sum_vemTransDirichlet [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) (γ : Fin N → Fin k → ℝ) (i : Fin k) :
    (∑ α : S, ∑ β : S, vemTransDirichlet Y γ i α β) =
      (Fintype.card S : ℝ) ^ 2 + (T : ℝ) * ∑ n : Fin N, γ n i := by
  simp_rw [sum_vemTransDirichlet_row, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [sq, sum_comm]; congr 1; rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sum]; simp_rw [← Nat.cast_sum, sum_transCount_eq]; ring

end VariationalDirichlet

/-! ### 2. Dirichlet Posterior Mean and Variance Formulas -/

section DirichletMoments
variable {ι S : Type*} {N k T : ℕ}

/-- Dirichlet posterior mean point estimate
$\mathbb{E}[\mu(i)] = \frac{\alpha(i)}{\sum_j \alpha(j)}$ (`\label{eq:point}`, line 457). -/
noncomputable def dirichletMean [Fintype ι] (α : ι → ℝ) (i : ι) : ℝ :=
  α i / ∑ j : ι, α j

lemma dirichletMean_def [Fintype ι] (α : ι → ℝ) :
    dirichletMean α = fun i ↦ α i / ∑ j : ι, α j := by unfold dirichletMean; rfl

@[simp, grind =]
lemma dirichletMean_apply [Fintype ι] (α : ι → ℝ) (i : ι) :
    dirichletMean α i = α i / ∑ j : ι, α j := by unfold dirichletMean; rfl

/-- When all parameters $\alpha(j)$ are nonnegative, the posterior mean is nonnegative. -/
theorem dirichletMean_nonneg [Fintype ι] {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (i : ι) :
    0 ≤ dirichletMean α i :=
  div_nonneg (hα i) (sum_nonneg fun j _ ↦ hα j)

/-- Whenever $\sum_j \alpha(j) \ne 0$, the Dirichlet posterior means sum to $1$. -/
theorem sum_dirichletMean [Fintype ι] {α : ι → ℝ} (hsum : (∑ j : ι, α j) ≠ 0) :
    (∑ i : ι, dirichletMean α i) = 1 := by
  simp only [dirichletMean_apply, ← sum_div]; exact div_self hsum

/-- When $\alpha(j) \ge 0$ and $\sum_j \alpha(j) > 0$, `dirichletMean α` is a probability
distribution on $\iota$. -/
theorem isProbDist_dirichletMean [Fintype ι] {α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hsum : 0 < ∑ j : ι, α j) : IsProbDist (dirichletMean α) :=
  ⟨dirichletMean_nonneg hα, sum_dirichletMean hsum.ne'⟩

/-- For $k \ge 1$ and $\gamma^n(i) \ge 0$, the posterior mean of `vemComponentDirichlet γ` is a
valid probability distribution on `Fin k` (`\label{eq:point}`, line 457). -/
theorem isProbDist_dirichletMean_vemComponentDirichlet [NeZero k] {γ : Fin N → Fin k → ℝ}
    (hγ : ∀ n i, 0 ≤ γ n i) : IsProbDist (dirichletMean (vemComponentDirichlet γ)) := by
  have hpos : ∀ i : Fin k, 0 < vemComponentDirichlet γ i :=
    fun i ↦ vemComponentDirichlet_pos (fun n ↦ hγ n i)
  exact isProbDist_dirichletMean (fun i ↦ (hpos i).le)
    (sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty)

/-- On a nonempty finite $S$ under $\gamma^n(i) \ge 0$, the posterior mean of
`vemInitDirichlet Y γ i` is a valid probability distribution on $S$. -/
theorem isProbDist_dirichletMean_vemInitDirichlet [Fintype S] [DecidableEq S] [Nonempty S]
    (Y : Fin N → Fin (T + 1) → S) {γ : Fin N → Fin k → ℝ} {i : Fin k} (hγ : ∀ n, 0 ≤ γ n i) :
    IsProbDist (dirichletMean (vemInitDirichlet Y γ i)) := by
  have hpos : ∀ α : S, 0 < vemInitDirichlet Y γ i α := fun α ↦ vemInitDirichlet_pos Y hγ α
  exact isProbDist_dirichletMean (fun α ↦ (hpos α).le)
    (sum_pos (fun α _ ↦ hpos α) Finset.univ_nonempty)

/-- On a nonempty finite $S$ under $\gamma^n(i) \ge 0$, the matrix of Dirichlet posterior means of
`vemTransDirichlet Y γ i α` is row-stochastic. -/
theorem isStochasticMatrix_dirichletMean_vemTransDirichlet [Fintype S] [DecidableEq S]
    [Nonempty S] (Y : Fin N → Fin (T + 1) → S) {γ : Fin N → Fin k → ℝ} {i : Fin k}
    (hγ : ∀ n, 0 ≤ γ n i) :
    IsStochasticMatrix (Matrix.of fun α β ↦ dirichletMean (vemTransDirichlet Y γ i α) β) := by
  have hrow : ∀ α : S, IsProbDist (dirichletMean (vemTransDirichlet Y γ i α)) := fun α ↦ by
    have hpos : ∀ β : S, 0 < vemTransDirichlet Y γ i α β := fun β ↦ vemTransDirichlet_pos Y hγ α β
    exact isProbDist_dirichletMean (fun β ↦ (hpos β).le)
      (sum_pos (fun β _ ↦ hpos β) Finset.univ_nonempty)
  exact ⟨fun α β ↦ (hrow α).nonneg β, fun α ↦ (hrow α).sum_eq_one⟩

/-- Dirichlet posterior variance formula
$\mathrm{Var}[\mu(i)] = \frac{\alpha(i) \sum_{j \ne i} \alpha(j)}
{(\sum_{j} \alpha(j))^2 (\sum_{j} \alpha(j) + 1)}$ (lines 460–462). -/
noncomputable def dirichletVariance [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (i : ι) : ℝ :=
  (α i * ∑ j ∈ Finset.univ.erase i, α j) / ((∑ j : ι, α j) ^ 2 * (∑ j : ι, α j + 1))

lemma dirichletVariance_def [Fintype ι] [DecidableEq ι] (α : ι → ℝ) :
    dirichletVariance α = fun i ↦
      (α i * ∑ j ∈ Finset.univ.erase i, α j) / ((∑ j : ι, α j) ^ 2 * (∑ j : ι, α j + 1)) := by
  unfold dirichletVariance; rfl

@[simp, grind =]
lemma dirichletVariance_apply [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (i : ι) :
    dirichletVariance α i =
      (α i * ∑ j ∈ Finset.univ.erase i, α j) / ((∑ j : ι, α j) ^ 2 * (∑ j : ι, α j + 1)) := by
  unfold dirichletVariance; rfl

/-- Equivalent representation $\mathrm{Var}[\mu(i)] = \frac{\bar{\mu}(i)(1 - \bar{\mu}(i))}
{\sum_j \alpha(j) + 1}$. -/
theorem dirichletVariance_eq_dirichletMean_mul_one_sub_div [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hsum : (∑ j : ι, α j) ≠ 0) (i : ι) :
    dirichletVariance α i =
      dirichletMean α i * (1 - dirichletMean α i) / (∑ j : ι, α j + 1) := by
  rw [dirichletVariance_apply, dirichletMean_apply, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  field_simp [hsum]

/-- When all Dirichlet parameters $\alpha(j)$ are nonnegative, the variance is nonnegative. -/
theorem dirichletVariance_nonneg [Fintype ι] [DecidableEq ι] {α : ι → ℝ}
    (hα : ∀ j, 0 ≤ α j) (i : ι) : 0 ≤ dirichletVariance α i := by
  rw [dirichletVariance_apply]
  have hsum : 0 ≤ ∑ j : ι, α j := sum_nonneg fun j _ ↦ hα j
  have herase : 0 ≤ ∑ j ∈ Finset.univ.erase i, α j := sum_nonneg fun j _ ↦ hα j
  have hai : 0 ≤ α i := hα i
  positivity

/-- Upper bound $\mathrm{Var}[\mu(i)] \le \frac{1}{4 (\sum_j \alpha(j) + 1)}$ when
$\sum_j \alpha(j) > 0$. -/
theorem dirichletVariance_le_one_div_four_mul [Fintype ι] [DecidableEq ι] {α : ι → ℝ}
    (hsum : 0 < ∑ j : ι, α j) (i : ι) :
    dirichletVariance α i ≤ 1 / (4 * (∑ j : ι, α j + 1)) := by
  rw [dirichletVariance_eq_dirichletMean_mul_one_sub_div hsum.ne']
  have hq : dirichletMean α i * (1 - dirichletMean α i) ≤ 1 / 4 := by
    have hsq : 0 ≤ (dirichletMean α i - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  calc dirichletMean α i * (1 - dirichletMean α i) / (∑ j : ι, α j + 1)
      ≤ (1 / 4) / (∑ j : ι, α j + 1) := div_le_div_of_nonneg_right hq (by linarith)
    _ = 1 / (4 * (∑ j : ι, α j + 1)) := div_div 1 4 (∑ j : ι, α j + 1)

/-- Measure-theoretic mean bridge (`\label{eq:point}`, lines 455–458): under `dirichletMeasure α`,
$\mathbb{E}[x(i)] = \mathrm{dirichletMean}\,\alpha\,i$. -/
theorem integral_eval_dirichletMeasure_eq_dirichletMean [Fintype ι] {α : ι → ℝ}
    (hα : ∀ j, 0 < α j) (i : ι) :
    ∫ x, x i ∂dirichletMeasure α = dirichletMean α i := by
  rw [integral_eval_dirichletMeasure hα i, dirichletMean_apply]

/-- Measure-theoretic variance bridge (lines 460–462): under `dirichletMeasure α`,
$\mathrm{Var}[x(i)] = \mathrm{dirichletVariance}\,\alpha\,i$. -/
theorem variance_eval_dirichletMeasure_eq_dirichletVariance [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ j, 0 < α j) (i : ι) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x i; dirichletMeasure α] = dirichletVariance α i := by
  rw [variance_eval_dirichletMeasure hα i, dirichletVariance_apply,
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]

/-- Posterior mean bridge on `vemComponentDirichlet γ`. -/
theorem integral_eval_dirichletMeasure_vemComponentDirichlet [NeZero k]
    {γ : Fin N → Fin k → ℝ} (hγ : ∀ n j, 0 ≤ γ n j) (i : Fin k) :
    ∫ x, x i ∂dirichletMeasure (vemComponentDirichlet γ) =
      dirichletMean (vemComponentDirichlet γ) i :=
  integral_eval_dirichletMeasure_eq_dirichletMean
    (fun j ↦ vemComponentDirichlet_pos (fun n ↦ hγ n j)) i

/-- Posterior variance bridge on `vemComponentDirichlet γ` (`\label{eq:the_posteriors}`,
lines 460–462). -/
theorem variance_eval_dirichletMeasure_vemComponentDirichlet [NeZero k]
    {γ : Fin N → Fin k → ℝ} (hγ : ∀ n j, 0 ≤ γ n j) (i : Fin k) :
    Var[fun x : EuclideanSpace ℝ (Fin k) ↦ x i;
      dirichletMeasure (vemComponentDirichlet γ)] =
      dirichletVariance (vemComponentDirichlet γ) i :=
  variance_eval_dirichletMeasure_eq_dirichletVariance
    (fun j ↦ vemComponentDirichlet_pos (fun n ↦ hγ n j)) i

end DirichletMoments

/-! ### 3. Digamma Updates, Canonical Multivariate Beta, and MAP Assignment -/

section VariationalAlgorithm
variable {ι S : Type*} {N k T : ℕ}

/-- On $x > 0$, `Real.digamma` equals $\frac{d}{dx} \log \Gamma(x)$ (`\label{alg:variational}`,
line 428). -/
theorem digamma_eq_deriv_log_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    Real.digamma x = deriv (Real.log ∘ Real.Gamma) x :=
  Real.digamma_eq_deriv_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Sub-normalized mixture weight update
$\hat{\mu}(i) = \exp\bigl(\psi(\hat{N}(i)) - \psi(\sum_{j=1}^k \hat{N}(j))\bigr)$
(`\label{alg:variational}`, lines 421–422 and 428). -/
noncomputable def vemSubnormWeight (N_vec : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.exp (Real.digamma (N_vec i) - Real.digamma (∑ j : Fin k, N_vec j))

lemma vemSubnormWeight_def (N_vec : Fin k → ℝ) :
    vemSubnormWeight N_vec =
      fun i ↦ Real.exp (Real.digamma (N_vec i) - Real.digamma (∑ j : Fin k, N_vec j)) := by
  unfold vemSubnormWeight; rfl

@[simp, grind =]
lemma vemSubnormWeight_apply (N_vec : Fin k → ℝ) (i : Fin k) :
    vemSubnormWeight N_vec i =
      Real.exp (Real.digamma (N_vec i) - Real.digamma (∑ j : Fin k, N_vec j)) := by
  unfold vemSubnormWeight; rfl

/-- Every digamma sub-normalized component weight $\hat{\mu}(i)$ is strictly positive. -/
theorem vemSubnormWeight_pos (N_vec : Fin k → ℝ) (i : Fin k) :
    0 < vemSubnormWeight N_vec i := by rw [vemSubnormWeight_apply]; exact Real.exp_pos _

/-- Exact logarithmic identity $\log \hat{\mu}(i) = \psi(\hat{N}(i)) - \psi(\sum_j \hat{N}(j))$
(`\label{alg:variational}`, line 421). -/
theorem log_vemSubnormWeight (N_vec : Fin k → ℝ) (i : Fin k) :
    Real.log (vemSubnormWeight N_vec i) =
      Real.digamma (N_vec i) - Real.digamma (∑ j : Fin k, N_vec j) := by
  rw [vemSubnormWeight_apply, Real.log_exp]

/-- Measure-theoretic digamma log-expectation bridge (`\label{alg:variational}`, lines 421–422):
for $k \ge 1$ and $\hat{N}(j) > 0$,
$\log \hat{\mu}(i) = \int \log x(i)\,d\mathrm{Dir}(\hat{\bm{N}})(x)$. -/
theorem log_vemSubnormWeight_eq_integral [NeZero k] {N_vec : Fin k → ℝ}
    (hN : ∀ j, 0 < N_vec j) (i : Fin k) :
    Real.log (vemSubnormWeight N_vec i) = ∫ x, Real.log (x i) ∂dirichletMeasure N_vec := by
  rw [log_vemSubnormWeight, integral_log_eval_dirichletMeasure hN i]

/-- Sub-normalized initial-state weight update
$\hat{\nu}_i(\alpha) = \exp\bigl(\psi(\hat{N}_i(\alpha)) -
\psi(\sum_{\beta=1}^s \hat{N}_i(\beta))\bigr)$ (`\label{alg:variational}`, lines 423–424). -/
noncomputable def vemSubnormInit [Fintype S]
    (N_init : Fin k → S → ℝ) (i : Fin k) (α : S) : ℝ :=
  Real.exp (Real.digamma (N_init i α) - Real.digamma (∑ β : S, N_init i β))

lemma vemSubnormInit_def [Fintype S] (N_init : Fin k → S → ℝ) :
    vemSubnormInit N_init =
      fun i α ↦ Real.exp (Real.digamma (N_init i α) - Real.digamma (∑ β : S, N_init i β)) := by
  unfold vemSubnormInit; rfl

@[simp, grind =]
lemma vemSubnormInit_apply [Fintype S]
    (N_init : Fin k → S → ℝ) (i : Fin k) (α : S) :
    vemSubnormInit N_init i α =
      Real.exp (Real.digamma (N_init i α) - Real.digamma (∑ β : S, N_init i β)) := by
  unfold vemSubnormInit; rfl

/-- Every digamma sub-normalized initial weight $\hat{\nu}_i(\alpha)$ is strictly positive. -/
theorem vemSubnormInit_pos [Fintype S]
    (N_init : Fin k → S → ℝ) (i : Fin k) (α : S) :
    0 < vemSubnormInit N_init i α := by rw [vemSubnormInit_apply]; exact Real.exp_pos _

/-- Exact logarithmic identity
$\log \hat{\nu}_i(\alpha) = \psi(\hat{N}_i(\alpha)) - \psi(\sum_\beta \hat{N}_i(\beta))$
(`\label{alg:variational}`, line 423). -/
theorem log_vemSubnormInit [Fintype S]
    (N_init : Fin k → S → ℝ) (i : Fin k) (α : S) :
    Real.log (vemSubnormInit N_init i α) =
      Real.digamma (N_init i α) - Real.digamma (∑ β : S, N_init i β) := by
  rw [vemSubnormInit_apply, Real.log_exp]

/-- Measure-theoretic digamma log-expectation bridge (`\label{alg:variational}`, lines 423–424):
for nonempty finite $S$ and $\hat{N}_i(\beta) > 0$,
$\log \hat{\nu}_i(\alpha) = \int \log x(\alpha)\,d\mathrm{Dir}(\hat{\bm{N}}_i)(x)$. -/
theorem log_vemSubnormInit_eq_integral [Fintype S] [Nonempty S]
    {N_init : Fin k → S → ℝ} {i : Fin k} (hN : ∀ β, 0 < N_init i β) (α : S) :
    Real.log (vemSubnormInit N_init i α) = ∫ x, Real.log (x α) ∂dirichletMeasure (N_init i) := by
  rw [log_vemSubnormInit, integral_log_eval_dirichletMeasure hN α]

/-- Sub-normalized transition matrix update
$\hat{P}_i(\alpha, \beta) = \exp\bigl(\psi(\hat{N}_{i,\alpha}(\beta)) -
\psi(\sum_{\gamma=1}^s \hat{N}_{i,\alpha}(\gamma))\bigr)$ (`\label{alg:variational}`,
lines 425–426). -/
noncomputable def vemSubnormTrans [Fintype S]
    (N_trans : Fin k → S → S → ℝ) (i : Fin k) : Matrix S S ℝ :=
  Matrix.of fun α β ↦
    Real.exp (Real.digamma (N_trans i α β) - Real.digamma (∑ γ : S, N_trans i α γ))

lemma vemSubnormTrans_def [Fintype S]
    (N_trans : Fin k → S → S → ℝ) (i : Fin k) :
    vemSubnormTrans N_trans i =
      Matrix.of fun α β ↦
        Real.exp (Real.digamma (N_trans i α β) - Real.digamma (∑ γ : S, N_trans i α γ)) := by
  unfold vemSubnormTrans; rfl

@[simp, grind =]
lemma vemSubnormTrans_apply [Fintype S]
    (N_trans : Fin k → S → S → ℝ) (i : Fin k) (α β : S) :
    vemSubnormTrans N_trans i α β =
      Real.exp (Real.digamma (N_trans i α β) - Real.digamma (∑ γ : S, N_trans i α γ)) := by
  unfold vemSubnormTrans; rfl

/-- Every digamma sub-normalized transition weight $\hat{P}_i(\alpha, \beta)$ is positive. -/
theorem vemSubnormTrans_pos [Fintype S]
    (N_trans : Fin k → S → S → ℝ) (i : Fin k) (α β : S) :
    0 < vemSubnormTrans N_trans i α β := by rw [vemSubnormTrans_apply]; exact Real.exp_pos _

/-- Exact logarithmic identity $\log \hat{P}_i(\alpha, \beta) =
\psi(\hat{N}_{i,\alpha}(\beta)) - \psi(\sum_\gamma \hat{N}_{i,\alpha}(\gamma))$
(`\label{alg:variational}`, line 425). -/
theorem log_vemSubnormTrans [Fintype S]
    (N_trans : Fin k → S → S → ℝ) (i : Fin k) (α β : S) :
    Real.log (vemSubnormTrans N_trans i α β) =
      Real.digamma (N_trans i α β) - Real.digamma (∑ γ : S, N_trans i α γ) := by
  rw [vemSubnormTrans_apply, Real.log_exp]

/-- Measure-theoretic digamma log-expectation bridge (`\label{alg:variational}`, lines 425–426):
for nonempty finite $S$ and $\hat{N}_{i,\alpha}(\gamma) > 0$,
$\log \hat{P}_i(\alpha, \beta) = \int \log x(\beta)\,d\mathrm{Dir}(\hat{\bm{N}}_{i,\alpha})$. -/
theorem log_vemSubnormTrans_eq_integral [Fintype S] [Nonempty S]
    {N_trans : Fin k → S → S → ℝ} {i : Fin k} {α : S}
    (hN : ∀ γ, 0 < N_trans i α γ) (β : S) :
    Real.log (vemSubnormTrans N_trans i α β) =
      ∫ x, Real.log (x β) ∂dirichletMeasure (N_trans i α) := by
  rw [log_vemSubnormTrans, integral_log_eval_dirichletMeasure hN β]

/-- Multivariate Beta function
$B(\bm{N}) = \bigl(\prod_i \Gamma(N_i)\bigr) / \Gamma\bigl(\sum_i N_i\bigr)$
(`\label{alg:variational}`, line 445), defined as an abbreviation for the canonical
`ProbabilityTheory.mvBeta`. -/
noncomputable abbrev multivariateBeta [Fintype ι] (α : ι → ℝ) : ℝ :=
  ProbabilityTheory.mvBeta α

lemma multivariateBeta_def [Fintype ι] (α : ι → ℝ) :
    multivariateBeta α = (∏ i : ι, Real.Gamma (α i)) / Real.Gamma (∑ i : ι, α i) :=
  ProbabilityTheory.mvBeta_def α

/-- For any nonempty finite index type $\iota$ and positive parameters $\alpha(i) > 0$,
$B(\bm{\alpha}) > 0$. -/
theorem multivariateBeta_pos [Fintype ι] [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    0 < multivariateBeta α :=
  ProbabilityTheory.mvBeta_pos hα

/-- Variational EM stopping criterion $|\Delta \mathcal{L}| < 10^{-12} \cdot N T$
(`\label{alg:variational}`, line 446). -/
def vemConverged (N T : ℕ) (L_prev L_curr : ℝ) : Prop :=
  |L_curr - L_prev| < (10 : ℝ) ^ (-12 : ℤ) * (N : ℝ) * (T : ℝ)

@[simp, grind =]
lemma vemConverged_iff (N T : ℕ) (L_prev L_curr : ℝ) :
    vemConverged N T L_prev L_curr ↔
      |L_curr - L_prev| < (10 : ℝ) ^ (-12 : ℤ) * (N : ℝ) * (T : ℝ) := by
  unfold vemConverged; rfl

/-- Maximum a posteriori (MAP) component label assignment
$\hat{Z}^n = \mathrm{argmax}_{1 \le i \le k} \hat{\mathbb{P}}\{Z^n = i\}$
(`\label{alg:variational}`, line 448), implemented via `ProbabilityTheory.mapClassify`. -/
noncomputable def vemAssignLabel [NeZero k] (γ : Fin N → Fin k → ℝ) (n : Fin N) : Fin k :=
  mapClassify (fun _ : Fin k ↦ (1 : ℝ)) (fun i m ↦ γ m i) n

lemma vemAssignLabel_def [NeZero k] (γ : Fin N → Fin k → ℝ) :
    vemAssignLabel γ = fun n ↦ mapClassify (fun _ : Fin k ↦ (1 : ℝ)) (fun i m ↦ γ m i) n := by
  unfold vemAssignLabel; rfl

@[simp, grind =]
lemma vemAssignLabel_apply [NeZero k] (γ : Fin N → Fin k → ℝ) (n : Fin N) :
    vemAssignLabel γ n = mapClassify (fun _ : Fin k ↦ (1 : ℝ)) (fun i m ↦ γ m i) n := by
  unfold vemAssignLabel; rfl

/-- **MAP label optimality** (`\label{alg:variational}`, line 448): for every $n$ and $i$,
$\gamma^n(i) \le \gamma^n(\hat{Z}^n)$. -/
theorem le_vemAssignLabel [NeZero k] (γ : Fin N → Fin k → ℝ) (n : Fin N) (i : Fin k) :
    γ n i ≤ γ n (vemAssignLabel γ n) := by
  simpa [vemAssignLabel_apply, bayesDiscriminant_apply] using
    isMaxDiscriminantClass_mapClassify (fun _ : Fin k ↦ (1 : ℝ)) (fun j m ↦ γ m j) n i

end VariationalAlgorithm

/-! ### 4. Section 6 Empirical Classification Accuracy and Application State Models -/

section Experiments
variable {κ : Type*} {N : ℕ}

/-- Empirical classification accuracy
$\mathrm{acc} = \frac{1}{N} \sum_{n=1}^N \mathds{1}\{Z^n = \hat{Z}^n\}$ (`\label{eq:acc}`,
line 635). -/
noncomputable def empiricalAccuracy [DecidableEq κ] (Z ZHat : Fin N → κ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, if Z n = ZHat n then (1 : ℝ) else 0

lemma empiricalAccuracy_def [DecidableEq κ] (Z ZHat : Fin N → κ) :
    empiricalAccuracy Z ZHat =
      (1 / (N : ℝ)) * ∑ n : Fin N, if Z n = ZHat n then (1 : ℝ) else 0 := by
  unfold empiricalAccuracy; rfl

@[simp, grind =]
lemma empiricalAccuracy_apply [DecidableEq κ] (Z ZHat : Fin N → κ) :
    empiricalAccuracy Z ZHat =
      (1 / (N : ℝ)) * ∑ n : Fin N, if Z n = ZHat n then (1 : ℝ) else 0 := by
  unfold empiricalAccuracy; rfl

/-- Exact bridge identifying `empiricalAccuracy Z ZHat` with
`ProbabilityTheory.classificationAccuracy Finset.univ ZHat Z`. -/
theorem empiricalAccuracy_eq_classificationAccuracy [DecidableEq κ] (Z ZHat : Fin N → κ) :
    empiricalAccuracy Z ZHat = classificationAccuracy (Finset.univ : Finset (Fin N)) ZHat Z := by
  rw [empiricalAccuracy_apply, classificationAccuracy_apply]
  have hcard :
      ((Finset.univ.filter fun n : Fin N ↦ ZHat n = Z n).card : ℝ) =
        ∑ n : Fin N, if Z n = ZHat n then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : Z n = ZHat n
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcard, Finset.card_univ, Fintype.card_fin, one_div_mul_eq_div]

/-- Empirical classification accuracy is symmetric in $Z$ and $\hat{Z}$. -/
theorem empiricalAccuracy_comm [DecidableEq κ] (Z ZHat : Fin N → κ) :
    empiricalAccuracy Z ZHat = empiricalAccuracy ZHat Z := by
  simp only [empiricalAccuracy_apply]; congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases h : Z n = ZHat n
  · simp [h]
  · simp [h, Ne.symm h]

/-- Empirical classification accuracy is nonnegative. -/
theorem empiricalAccuracy_nonneg [DecidableEq κ] (Z ZHat : Fin N → κ) :
    0 ≤ empiricalAccuracy Z ZHat := by
  rw [empiricalAccuracy_eq_classificationAccuracy]; exact classificationAccuracy_nonneg _ _ _

/-- Empirical classification accuracy is at most $1$. -/
theorem empiricalAccuracy_le_one [DecidableEq κ] (Z ZHat : Fin N → κ) :
    empiricalAccuracy Z ZHat ≤ 1 := by
  rw [empiricalAccuracy_eq_classificationAccuracy]; exact classificationAccuracy_le_one _ _ _

/-- For $N \ge 1$, `empiricalAccuracy Z ZHat = 1` iff $Z^n = \hat{Z}^n$ for all $n$. -/
theorem empiricalAccuracy_eq_one_iff [NeZero N] [DecidableEq κ] (Z ZHat : Fin N → κ) :
    empiricalAccuracy Z ZHat = 1 ↔ ∀ n : Fin N, Z n = ZHat n := by
  rw [empiricalAccuracy_eq_classificationAccuracy,
    classificationAccuracy_eq_one_iff Finset.univ_nonempty]
  exact ⟨fun h n ↦ (h n (Finset.mem_univ n)).symm, fun h n _ ↦ (h n).symm⟩

/-- Four-state Markov categorization of hourly ultrarunner speed relative to average speed
(`\label{sec:ultrarunners}`, lines 728–732): `0` ("resting", `< 0.5`), `1` ("normal",
`[0.5, 1.5]`), `2` ("strained", `> 1.5`), and `3` ("ended", `active = false`). -/
noncomputable def ultrarunnerState (relSpeed : ℝ) (active : Bool) : Fin 4 :=
  if !active then 3
  else if relSpeed < (1 / 2 : ℝ) then 0
  else if relSpeed ≤ (3 / 2 : ℝ) then 1
  else 2

/-- When `active = false`, the runner is in the `"ended"` state `3 : Fin 4` (line 732). -/
@[simp, grind =]
theorem ultrarunnerState_ended (relSpeed : ℝ) :
    ultrarunnerState relSpeed false = 3 := by unfold ultrarunnerState; rfl

/-- An active runner with relative speed $< 0.5$ is in `"resting"` state `0 : Fin 4` (line 729). -/
theorem ultrarunnerState_resting {relSpeed : ℝ} (h : relSpeed < 1 / 2) :
    ultrarunnerState relSpeed true = 0 := by
  unfold ultrarunnerState; split_ifs <;> first | rfl | contradiction

/-- An active runner with relative speed in $[0.5, 1.5]$ is in `"normal"` state `1 : Fin 4`
(line 730). -/
theorem ultrarunnerState_normal {relSpeed : ℝ} (hlow : 1 / 2 ≤ relSpeed)
    (hhigh : relSpeed ≤ 3 / 2) : ultrarunnerState relSpeed true = 1 := by
  unfold ultrarunnerState; split_ifs <;> first | rfl | contradiction | linarith

/-- An active runner with relative speed $> 1.5$ is in `"strained"` state `2 : Fin 4`
(line 731). -/
theorem ultrarunnerState_strained {relSpeed : ℝ} (h : 3 / 2 < relSpeed) :
    ultrarunnerState relSpeed true = 2 := by
  unfold ultrarunnerState; split_ifs <;> first | rfl | contradiction | linarith

/-- State space $\{00, 01, 10, 11\}^2 \times \mathbb{N}^2$ of the mutual-inhibition,
self-activation (MISA) gene circuit $X_t$ (`\label{sec:gene}`, line 798). -/
abbrev MISAState : Type := (Bool × Bool) × (Bool × Bool) × (ℕ × ℕ)

/-- Protein production rate $g_{ij}$ of a MISA gene in condition $(i, j) \in \{0, 1\}^2$:
$g_{10} = 100$ and $g_{00} = g_{01} = g_{11} = 10$ (`\label{sec:gene}`, lines 776–781). -/
def misaProductionRate (cond : Bool × Bool) : ℝ :=
  if cond = (true, false) then 100 else 10

lemma misaProductionRate_def :
    misaProductionRate = fun cond ↦ if cond = (true, false) then 100 else 10 := by
  unfold misaProductionRate; rfl

@[simp, grind =]
lemma misaProductionRate_apply (cond : Bool × Bool) :
    misaProductionRate cond = if cond = (true, false) then 100 else 10 := by
  unfold misaProductionRate; rfl

/-- In state $ij = 10$, the MISA protein production rate is $g_{10} = 100$ (line 781). -/
theorem misaProductionRate_true_false :
    misaProductionRate (true, false) = 100 := by rw [misaProductionRate_apply]; rfl

/-- In states $ij \in \{00, 01, 11\}$, the MISA protein production rate is $g_{ij} = 10$
(line 781). -/
theorem misaProductionRate_of_ne {cond : Bool × Bool} (h : cond ≠ (true, false)) :
    misaProductionRate cond = 10 := by simp [misaProductionRate_apply, h]

/-- In every gene condition $ij \in \{0, 1\}^2$, $10 \le g_{ij} \le 100$. -/
theorem misaProductionRate_bounds (cond : Bool × Bool) :
    10 ≤ misaProductionRate cond ∧ misaProductionRate cond ≤ 100 := by
  rw [misaProductionRate_apply]; split_ifs <;> constructor <;> norm_num

end Experiments

end Papers.arxiv_2406_04653
