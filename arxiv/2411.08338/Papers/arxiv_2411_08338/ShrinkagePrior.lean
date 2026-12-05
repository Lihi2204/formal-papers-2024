module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Kaoru Irie, Takeru Matsuda,
"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian
isotonic regression", arXiv:2411.08338 (v1), https://arxiv.org/abs/2411.08338. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Distributions.HalfCauchyMixture
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.BetaPrime.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Log-Difference Monotone Variance Cone, Horseshoe Shrinkage Prior, and GIG Gibbs Conditionals

Formalization of Subsection 2.2 (lines 286–359) and Subsection 2.3 up to Subsection 2.3.1
(lines 361–418) of Yuto Miyatake, Kaoru Irie, and Takeru Matsuda, *"Quantifying uncertainty in
the numerical integration of evolution equations based on Bayesian isotonic regression"*
(`arXiv:2411.08338v1`).

Under the diagonal-covariance reduction of Subsection 2.2, each coordinatewise sequence of total
residual variances $\sigma_1^2, \dots, \sigma_n^2$ is constrained to the monotone cone
$0 < \gamma^2 \le \sigma_1^2 \le \sigma_2^2 \le \dots \le \sigma_n^2$. Re-expressing the variances
through cumulative sums of log-differences $\eta_1 = \log \sigma_1^2$ and
$\eta_j = \log \sigma_j^2 - \log \sigma_{j-1}^2$ ($j = 2, \dots, n$) maps the monotone variance
cone bijectively onto the orthant $[\log \gamma^2, \infty) \times [0, \infty)^{n-1}$ with a
lower-triangular Jacobian determinant $\prod_{i=1}^n \sigma_i^2$. Placing a truncated-normal scale
mixture over a two-stage Gamma–Gamma rate hierarchy on the local scales $\tau_j$ and global scale
$\lambda$ yields exact Carvalho–Polson–Scott half-Cauchy priors on $\sqrt{\tau_j}$ and
$\sqrt{\lambda}$ with an origin shrinkage spike and heavy polynomial tails, while keeping all six
full conditional posterior distributions of the latent collection
$\Upsilon = (\nu, \tau, \xi, \lambda)$ in closed Gamma and generalized inverse Gaussian (GIG)
form. Finally, for small GIG parameter $b \to 0^+$, we establish the exact Gamma limit law and
the detailed-balance / invariance guarantees of the independent Metropolis–Hastings transition
kernel.

## Main declarations

- **Log-difference variance transformation, monotone cone bijection, and Jacobian**:
  - `etaToVariance`, `varianceToEta`, `etaToVariance_pos`, `varianceToEta_etaToVariance`,
    `etaToVariance_varianceToEta`.
  - `log_sub_log_nonneg_iff`, `le_iff_one_le_div`, `monotone_etaToVariance_iff`.
  - `monotoneVarianceEquiv`, `monotoneVarianceEquiv_apply`, `monotoneVarianceEquiv_symm_apply`.
  - `etaToVarianceJacobianMatrix`, `isLowerTriangular_etaToVarianceJacobianMatrix`,
    `det_etaToVarianceJacobianMatrix`, `inv_det_etaToVarianceJacobianMatrix_varianceToEta`,
    `hasFDerivAt_etaToVariance`, `fderiv_etaToVariance_det`.
- **Hierarchical horseshoe-type shrinkage prior and marginal half-Cauchy properties**:
  - `ShrinkageLatent`, `ShrinkageLatent.IsPos`, `shrinkageStepPriorPDFReal`,
    `shrinkagePriorPDFReal`.
  - `shrinkageLocalInitialMarginal_eq_betaPrimeMeasure`,
    `shrinkageLocalIncrementMarginal_eq_betaPrimeMeasure`,
    `hasLaw_sqrt_local_global_halfCauchy`, `tendsto_localConditionalPrior_nhdsGT_zero`,
    `not_integrable_localIncrementMarginal`.
- **Univariate residual likelihood, joint posterior kernel, and likelihood factor counterexample**:
  - `univariateResidualLikelihood`, `gaussianPDFReal_etaToVariance_eq`,
    `exactJointPosteriorKernel`, `repairedUnnormalizedPosteriorDisplay`,
    `posteriorPriorNormConst`, `exactJointPosteriorKernel_eq_const_mul_repairedDisplay`,
    `displayedSqrtSigmaFactor`, `displayedSqrtSigmaLikelihood_ne_gaussianPDFReal`.
- **All six full conditional posteriors for $\Upsilon = (\nu, \tau, \xi, \lambda)$**:
  - `ShrinkageLatent.withNu`, `ShrinkageLatent.withTau`, `ShrinkageLatent.withXi`,
    `ShrinkageLatent.withLam`, `posFinIndexSet`, `card_posFinIndexSet`.
  - `conditionalPosterior_nu_zero`, `conditionalPosterior_tau_zero`,
    `conditionalPosterior_nu_pos`, `conditionalPosterior_tau_pos`, `conditionalPosterior_xi`,
    `conditionalPosterior_lam`, `gigPDFReal_eq_paperFormula`.
- **Small-$b$ GIG Gamma limit, parameter-order counterexample, and independent
  Metropolis–Hastings**:
  - `tendsto_gigPDFReal_small_b_gammaPDFReal`, `tendsto_L1_gigPDFReal_small_b_gammaPDFReal`,
    `gig_small_b_limit_ne_displayed_gamma`.
  - `gigIndepMHProposal`, `gigIndepMHKernel`, `mhAcceptProb_gigIndepMH_eq_ofReal_min`,
    `isMarkovKernel_gigIndepMHKernel`, `isReversible_gigIndepMHKernel`,
    `invariant_gigIndepMHKernel`, `exists_shrinkagePrior_gibbs_witness`.

## Source correspondence

- `Bayes_v1.tex` (`arXiv:2411.08338v1`):
  - Subsection 2.2, `\eqref{eq:eta_def}`, cone constraints, and Remark 3 (lines 286–318):
    `etaToVariance`, `varianceToEta`, `etaToVariance_pos`, `varianceToEta_etaToVariance`,
    `etaToVariance_varianceToEta`, `log_sub_log_nonneg_iff`, `le_iff_one_le_div`,
    `monotone_etaToVariance_iff`, `monotoneVarianceEquiv`, `etaToVarianceJacobianMatrix`,
    `det_etaToVarianceJacobianMatrix`, `hasFDerivAt_etaToVariance`, `fderiv_etaToVariance_det`.
  - Subsection 2.2, hierarchical truncated-normal / Gamma shrinkage prior (lines 322–359):
    `ShrinkageLatent`, `ShrinkageLatent.IsPos`, `shrinkageStepPriorPDFReal`,
    `shrinkagePriorPDFReal`, `shrinkageLocalInitialMarginal_eq_betaPrimeMeasure`,
    `shrinkageLocalIncrementMarginal_eq_betaPrimeMeasure`,
    `hasLaw_sqrt_local_global_halfCauchy`, `tendsto_localConditionalPrior_nhdsGT_zero`,
    `not_integrable_localIncrementMarginal`.
  - Subsection 2.3, joint posterior density display (lines 363–380):
    `univariateResidualLikelihood`, `gaussianPDFReal_etaToVariance_eq`,
    `exactJointPosteriorKernel`, `repairedUnnormalizedPosteriorDisplay`,
    `posteriorPriorNormConst`, `exactJointPosteriorKernel_eq_const_mul_repairedDisplay`,
    `displayedSqrtSigmaFactor`, `displayedSqrtSigmaLikelihood_ne_gaussianPDFReal`.
  - Subsection 2.3.1, full conditional posteriors for $\Upsilon$ and GIG formula (lines 385–401):
    `conditionalPosterior_nu_zero`, `conditionalPosterior_tau_zero`,
    `conditionalPosterior_nu_pos`, `conditionalPosterior_tau_pos`,
    `conditionalPosterior_xi`, `conditionalPosterior_lam`, `gigPDFReal_eq_paperFormula`.
  - Subsection 2.3.1, Remark 4 and Footnote 2 (lines 404–417):
    `tendsto_gigPDFReal_small_b_gammaPDFReal`, `tendsto_L1_gigPDFReal_small_b_gammaPDFReal`,
    `gig_small_b_limit_ne_displayed_gamma`, `gigIndepMHProposal`, `gigIndepMHKernel`,
    `mhAcceptProb_gigIndepMH_eq_ofReal_min`, `isMarkovKernel_gigIndepMHKernel`,
    `isReversible_gigIndepMHKernel`, `invariant_gigIndepMHKernel`,
    `exists_shrinkagePrior_gibbs_witness`.

## Formalization Notes

- **Univariate Gaussian normalizing factor in the joint posterior display (`Bayes_v1.tex`,
  line 370, `arXiv:2411.08338v1`)**: The unnumbered display for $\pi(\Sigma, \Upsilon \mid r)$
  writes $\prod_{i=1}^n (2\pi \sigma_i)^{-1/2} \exp(-r_i^2 / (2\sigma_i^2))$ with $\sigma_i$
  instead of $\sigma_i^2$ inside the square root. Because $\sigma_i$ varies with $\eta$, replacing
  $(2\pi \sigma_i^2)^{-1/2}$ by $(2\pi \sigma_i)^{-1/2}$ alters the functional dependence on
  $\sigma_i$ rather than merely rescaling by a constant
  (`displayedSqrtSigmaLikelihood_ne_gaussianPDFReal`), whereas `univariateResidualLikelihood` and
  `repairedUnnormalizedPosteriorDisplay` carry the exact factor $(2\pi \sigma_i^2)^{-1/2}$
  (`exactJointPosteriorKernel_eq_const_mul_repairedDisplay`).
- **Small-$b$ Gamma limit parameters in Remark 4 and Footnote 2 (`Bayes_v1.tex`, lines 408–409,
  `arXiv:2411.08338v1`)**: For $p > 0$ and $a > 0$, the GIG kernel
  $x^{p-1} \exp(-(a x + b / x)/2)$ converges as $b \to 0^+$ to $x^{p-1} \exp(-(a/2)x)$, which is
  the kernel of $\mathrm{Ga}(p, a/2)$ under the paper's shape-rate parameterization (line 343).
  Remark 4 (line 408) writes $\mathrm{Ga}(a, p)$ with swapped shape and rate and missing factor
  $1/2$, while Footnote 2 (line 409) writes $\mathrm{Ga}(p, a)$ missing the factor $1/2$. Both
  printed Gamma densities differ strictly from the true small-$b$ limit $\mathrm{Ga}(p, a/2)$
  (`gig_small_b_limit_ne_displayed_gamma`), while the independent Metropolis–Hastings kernel
  using proposal $\mathrm{Ga}(p, a)$ and exact acceptance ratio on line 411 remains reversible and
  invariant for $\mathrm{GIG}(a, b, p)$ (`isReversible_gigIndepMHKernel`,
  `invariant_gigIndepMHKernel`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_08338

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

/-! ### 1. Log-difference variance transformation, monotone cone bijection, and Jacobian -/

section LogDifferenceTransform

/-- Forward variance parameterization $\sigma_i^2(\eta) = \exp\bigl(\sum_{l \le i} \eta_l\bigr)$
mapping $0$-indexed log-differences $\eta : \mathrm{Fin}\,n \to \mathbb{R}$ to positive residual
variances. -/
def etaToVariance {n : ℕ} (η : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (∑ l ∈ Finset.Iic i, η l)

theorem etaToVariance_def {n : ℕ} (η : Fin n → ℝ) :
    etaToVariance η = fun i : Fin n ↦ Real.exp (∑ l ∈ Finset.Iic i, η l) := rfl

@[simp, grind =]
theorem etaToVariance_apply {n : ℕ} (η : Fin n → ℝ) (i : Fin n) :
    etaToVariance η i = Real.exp (∑ l ∈ Finset.Iic i, η l) := rfl

/-- Inverse log-difference transformation mapping a variance sequence
$\sigma^2 : \mathrm{Fin}\,n \to \mathbb{R}$ to $\eta_0 = \log \sigma_0^2$ and
$\eta_j = \log \sigma_j^2 - \log \sigma_{j-1}^2$ for $j > 0$. -/
def varianceToEta {n : ℕ} (σSq : Fin n → ℝ) (j : Fin n) : ℝ :=
  if (j : ℕ) = 0 then Real.log (σSq j)
  else Real.log (σSq j) - Real.log (σSq ⟨(j : ℕ) - 1, by omega⟩)

theorem varianceToEta_def {n : ℕ} (σSq : Fin n → ℝ) :
    varianceToEta σSq = fun j : Fin n ↦
      if (j : ℕ) = 0 then Real.log (σSq j)
      else Real.log (σSq j) - Real.log (σSq ⟨(j : ℕ) - 1, by omega⟩) := rfl

@[simp, grind =]
theorem varianceToEta_apply {n : ℕ} (σSq : Fin n → ℝ) (j : Fin n) :
    varianceToEta σSq j =
      if (j : ℕ) = 0 then Real.log (σSq j)
      else Real.log (σSq j) - Real.log (σSq ⟨(j : ℕ) - 1, by omega⟩) := rfl

/-- At index `0`, `varianceToEta σSq 0 = Real.log (σSq 0)`. -/
theorem varianceToEta_zero {n : ℕ} [NeZero n] (σSq : Fin n → ℝ) :
    varianceToEta σSq 0 = Real.log (σSq 0) := by
  simp [varianceToEta_apply]

/-- Every variance coordinate `etaToVariance η i` is strictly positive. -/
theorem etaToVariance_pos {n : ℕ} (η : Fin n → ℝ) (i : Fin n) :
    0 < etaToVariance η i :=
  Real.exp_pos _

/-- At index `0`, `etaToVariance η 0 = Real.exp (η 0)`. -/
theorem etaToVariance_zero {n : ℕ} [NeZero n] (η : Fin n → ℝ) :
    etaToVariance η 0 = Real.exp (η 0) := by
  have hIic : (Finset.Iic (0 : Fin n)) = {0} := by
    ext l
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, Fin.val_zero]
    omega
  rw [etaToVariance_apply, hIic, Finset.sum_singleton]

private lemma sum_Iic_split_pred {n : ℕ} (f : Fin n → ℝ) (j : Fin n) (hj : (j : ℕ) ≠ 0) :
    (∑ l ∈ Finset.Iic j, f l) =
      (∑ l ∈ Finset.Iic (⟨(j : ℕ) - 1, by omega⟩ : Fin n), f l) + f j := by
  let jPrev : Fin n := ⟨(j : ℕ) - 1, by omega⟩
  have hnotMem : j ∉ Finset.Iic jPrev := by
    simp only [Finset.mem_Iic, Fin.le_def, jPrev]
    omega
  have hIic : Finset.Iic j = insert j (Finset.Iic jPrev) := by
    ext l
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, jPrev]
    omega
  rw [hIic, Finset.sum_insert hnotMem, add_comm]

/-- Left-inverse identity `varianceToEta (etaToVariance η) = η` for every
`η : Fin n → ℝ`. -/
@[simp]
theorem varianceToEta_etaToVariance {n : ℕ} (η : Fin n → ℝ) :
    varianceToEta (etaToVariance η) = η := by
  ext j
  rw [varianceToEta_apply]
  split_ifs with hj
  · have hj0 : (Finset.Iic j) = {j} := by
      ext l
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
      omega
    rw [etaToVariance_apply, hj0, Finset.sum_singleton, Real.log_exp]
  · rw [etaToVariance_apply, etaToVariance_apply, Real.log_exp, Real.log_exp,
      sum_Iic_split_pred η j hj]
    ring

private lemma sum_Iic_varianceToEta {n : ℕ} (σSq : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n),
      (∑ l ∈ Finset.Iic (⟨k, hk⟩ : Fin n), varianceToEta σSq l) = Real.log (σSq ⟨k, hk⟩)
  | 0, hk => by
      have hIic : Finset.Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
        ext l
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        omega
      rw [hIic, Finset.sum_singleton, varianceToEta_apply]
      simp
  | k + 1, hk => by
      have hne : ((⟨k + 1, hk⟩ : Fin n) : ℕ) ≠ 0 := Nat.succ_ne_zero k
      rw [sum_Iic_split_pred (varianceToEta σSq) ⟨k + 1, hk⟩ hne]
      have hprev : (⟨((⟨k + 1, hk⟩ : Fin n) : ℕ) - 1, by omega⟩ : Fin n) =
          ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
      rw [hprev, sum_Iic_varianceToEta σSq k (Nat.lt_of_succ_lt hk), varianceToEta_apply,
        ite_eq_right hne, hprev]
      ring

/-- Right-inverse identity `etaToVariance (varianceToEta σSq) = σSq` for every strictly positive
variance sequence `σSq : Fin n → ℝ`. -/
theorem etaToVariance_varianceToEta {n : ℕ} {σSq : Fin n → ℝ} (hpos : ∀ i, 0 < σSq i) :
    etaToVariance (varianceToEta σSq) = σSq := by
  ext ⟨k, hk⟩
  rw [etaToVariance_apply, sum_Iic_varianceToEta σSq k hk, Real.exp_log (hpos ⟨k, hk⟩)]

/-- Nonnegativity of a log-variance increment $\log \sigma_{\mathrm{curr}}^2 -
\log \sigma_{\mathrm{prev}}^2 \ge 0$ is equivalent to $\sigma_{\mathrm{prev}}^2 \le
\sigma_{\mathrm{curr}}^2$ for positive variances. -/
theorem log_sub_log_nonneg_iff {σSqPrev σSqCurr : ℝ}
    (hprev : 0 < σSqPrev) (hcurr : 0 < σSqCurr) :
    0 ≤ Real.log σSqCurr - Real.log σSqPrev ↔ σSqPrev ≤ σSqCurr := by
  rw [sub_nonneg, Real.log_le_log_iff hprev hcurr]

/-- Variance monotonicity $\sigma_{\mathrm{prev}}^2 \le \sigma_{\mathrm{curr}}^2$ is equivalent to
the step-ratio bound $1 \le \sigma_{\mathrm{curr}}^2 / \sigma_{\mathrm{prev}}^2$ for positive
$\sigma_{\mathrm{prev}}^2$. -/
theorem le_iff_one_le_div {σSqPrev σSqCurr : ℝ} (hprev : 0 < σSqPrev) :
    σSqPrev ≤ σSqCurr ↔ 1 ≤ σSqCurr / σSqPrev :=
  (one_le_div hprev).symm

private lemma monotone_fin_iff_succ {n : ℕ} {f : Fin n → ℝ} :
    Monotone f ↔ ∀ j : Fin n, (hj : 0 < (j : ℕ)) → f ⟨(j : ℕ) - 1, by omega⟩ ≤ f j := by
  constructor
  · intro hmono j hj
    exact hmono (by simp [Fin.le_def])
  · intro hstep a b hab
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only [Fin.le_def] at hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : a + d < n := by omega
      have hprev := ih h1 (Nat.le_add_right a d)
      have h2 := hstep ⟨a + d + 1, hb⟩ (by simp)
      exact hprev.trans h2

/-- Under the log-difference parameterization `etaToVariance`, the monotone variance constraint
$\gamma^2 \le \sigma_1^2 \le \dots \le \sigma_n^2$ (`0 < γSq`, `[NeZero n]`) is equivalent to
$\log \gamma^2 \le \eta_0$ together with $\eta_j \ge 0$ for every $j > 0$. -/
theorem monotone_etaToVariance_iff {n : ℕ} [NeZero n] {γSq : ℝ} (hγ : 0 < γSq)
    (η : Fin n → ℝ) :
    ((∀ i : Fin n, γSq ≤ etaToVariance η i) ∧ Monotone (etaToVariance η)) ↔
      (Real.log γSq ≤ η 0 ∧ ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) := by
  constructor
  · rintro ⟨hlow, hmono⟩
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have h0 := hlow 0
      rw [etaToVariance_zero] at h0
      exact (Real.log_le_iff_le_exp hγ).mpr h0
    · have hstep := monotone_fin_iff_succ.mp hmono j hj
      have hlog := (log_sub_log_nonneg_iff (etaToVariance_pos η _) (etaToVariance_pos η j)).mpr
        hstep
      have hdiff : varianceToEta (etaToVariance η) j = η j :=
        congr_fun (varianceToEta_etaToVariance η) j
      rw [varianceToEta_apply, ite_eq_right (Nat.ne_of_gt hj)] at hdiff
      rwa [hdiff] at hlog
  · rintro ⟨h0, hnonneg⟩
    have hmono : Monotone (etaToVariance η) := by
      refine monotone_fin_iff_succ.mpr fun j hj ↦ ?_
      rw [etaToVariance_apply, etaToVariance_apply, Real.exp_le_exp,
        sum_Iic_split_pred η j (Nat.ne_of_gt hj)]
      linarith [hnonneg j hj]
    refine ⟨fun i ↦ ?_, hmono⟩
    have hbase : γSq ≤ etaToVariance η 0 := by
      rw [etaToVariance_zero]
      exact (Real.log_le_iff_le_exp hγ).mp h0
    exact hbase.trans (hmono (Fin.zero_le i))

/-- Explicit equivalence between the monotone variance cone
`{σSq : Fin n → ℝ // (∀ i, γSq ≤ σSq i) ∧ Monotone σSq}` and the shifted non-negative orthant
`{η : Fin n → ℝ // Real.log γSq ≤ η 0 ∧ ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j}` for `0 < γSq` and
`[NeZero n]`. -/
def monotoneVarianceEquiv (n : ℕ) [NeZero n] {γSq : ℝ} (hγ : 0 < γSq) :
    {σSq : Fin n → ℝ // (∀ i, γSq ≤ σSq i) ∧ Monotone σSq} ≃
      {η : Fin n → ℝ // Real.log γSq ≤ η 0 ∧ ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j} where
  toFun σSq :=
    ⟨varianceToEta σSq.1, by
      have hpos : ∀ i, 0 < σSq.1 i := fun i ↦ lt_of_lt_of_le hγ (σSq.2.1 i)
      have heq := etaToVariance_varianceToEta hpos
      refine (monotone_etaToVariance_iff hγ (varianceToEta σSq.1)).mp ?_
      rw [heq]
      exact σSq.2⟩
  invFun η := ⟨etaToVariance η.1, (monotone_etaToVariance_iff hγ η.1).mpr η.2⟩
  left_inv σSq := by
    ext i
    have hpos : ∀ k, 0 < σSq.1 k := fun k ↦ lt_of_lt_of_le hγ (σSq.2.1 k)
    exact congr_fun (etaToVariance_varianceToEta hpos) i
  right_inv η := by
    ext i
    exact congr_fun (varianceToEta_etaToVariance η.1) i

@[simp, grind =]
theorem monotoneVarianceEquiv_apply (n : ℕ) [NeZero n] {γSq : ℝ} (hγ : 0 < γSq)
    (σSq : {σSq : Fin n → ℝ // (∀ i, γSq ≤ σSq i) ∧ Monotone σSq}) :
    (monotoneVarianceEquiv n hγ σSq).1 = varianceToEta σSq.1 := rfl

@[simp, grind =]
theorem monotoneVarianceEquiv_symm_apply (n : ℕ) [NeZero n] {γSq : ℝ} (hγ : 0 < γSq)
    (η : {η : Fin n → ℝ // Real.log γSq ≤ η 0 ∧ ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j}) :
    ((monotoneVarianceEquiv n hγ).symm η).1 = etaToVariance η.1 := rfl

/-- Lower-triangular Jacobian matrix $J(\eta)_{i,j} = \mathbf{1}_{j \le i}\,\sigma_i^2(\eta)$ of
`etaToVariance` at `η : Fin n → ℝ`. -/
def etaToVarianceJacobianMatrix {n : ℕ} (η : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if j ≤ i then etaToVariance η i else 0

theorem etaToVarianceJacobianMatrix_def {n : ℕ} (η : Fin n → ℝ) :
    etaToVarianceJacobianMatrix η =
      Matrix.of fun i j : Fin n ↦ if j ≤ i then etaToVariance η i else 0 := rfl

@[simp, grind =]
theorem etaToVarianceJacobianMatrix_apply {n : ℕ} (η : Fin n → ℝ) (i j : Fin n) :
    etaToVarianceJacobianMatrix η i j = if j ≤ i then etaToVariance η i else 0 := rfl

/-- `etaToVarianceJacobianMatrix η` is lower triangular (`Matrix.IsLowerTriangular`). -/
theorem isLowerTriangular_etaToVarianceJacobianMatrix {n : ℕ} (η : Fin n → ℝ) :
    (etaToVarianceJacobianMatrix η).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := hij
  rw [etaToVarianceJacobianMatrix_apply, ite_eq_right (not_le_of_gt hlt)]

/-- The Jacobian determinant of `etaToVariance` at `η` equals $\prod_{i=1}^n \sigma_i^2(\eta)$. -/
theorem det_etaToVarianceJacobianMatrix {n : ℕ} (η : Fin n → ℝ) :
    (etaToVarianceJacobianMatrix η).det = ∏ i : Fin n, etaToVariance η i := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_etaToVarianceJacobianMatrix η)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Inverse-transformation Jacobian determinant factor: at $\eta = \mathrm{varianceToEta}(\sigma^2)$
for strictly positive variances $\sigma^2$, the inverse Jacobian determinant equals
$\prod_{i=1}^n (\sigma_i^2)^{-1}$. -/
theorem inv_det_etaToVarianceJacobianMatrix_varianceToEta {n : ℕ} {σSq : Fin n → ℝ}
    (hpos : ∀ i, 0 < σSq i) :
    ((etaToVarianceJacobianMatrix (varianceToEta σSq))⁻¹).det = ∏ i : Fin n, (σSq i)⁻¹ := by
  rw [Matrix.det_nonsing_inv, det_etaToVarianceJacobianMatrix,
    etaToVariance_varianceToEta hpos, Ring.inverse_eq_inv, Finset.prod_inv_distrib]

/-- Exact Fréchet derivative of `etaToVariance` on `Fin n → ℝ`, represented by the continuous
linear map associated to `etaToVarianceJacobianMatrix η`. -/
theorem hasFDerivAt_etaToVariance {n : ℕ} (η : Fin n → ℝ) :
    HasFDerivAt etaToVariance
      ((etaToVarianceJacobianMatrix η).toLin'.toContinuousLinearMap) η := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun x : Fin n → ℝ ↦ etaToVariance x i)
      (Real.exp (∑ l ∈ Finset.Iic i, η l) •
        ∑ l ∈ Finset.Iic i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l) η := by
    intro i
    have hlin : HasFDerivAt (fun x : Fin n → ℝ ↦ ∑ l ∈ Finset.Iic i, x l)
        (∑ l ∈ Finset.Iic i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l) η :=
      HasFDerivAt.fun_sum fun l _ ↦ hasFDerivAt_apply l η
    exact ((Real.hasDerivAt_exp (∑ l ∈ Finset.Iic i, η l)).comp_hasFDerivAt η hlin).congr_fderiv
      (by ext h; simp [mul_comm])
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.pi_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, etaToVarianceJacobianMatrix_apply]
  have hsum : (∑ j : Fin n, (if j ≤ i then etaToVariance η i else 0) * h j) =
      ∑ j ∈ Finset.Iic i, etaToVariance η i * h j := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  rw [hsum, ← Finset.mul_sum, etaToVariance_apply]

/-- Linear-algebraic determinant of the Fréchet derivative `fderiv ℝ etaToVariance η` equals
$\prod_{i=1}^n \sigma_i^2(\eta)$. -/
theorem fderiv_etaToVariance_det {n : ℕ} (η : Fin n → ℝ) :
    LinearMap.det ((fderiv ℝ etaToVariance η).toLinearMap) = ∏ i : Fin n, etaToVariance η i := by
  rw [(hasFDerivAt_etaToVariance η).fderiv]
  change LinearMap.det (etaToVarianceJacobianMatrix η).toLin' = _
  rw [LinearMap.det_toLin', det_etaToVarianceJacobianMatrix]

end LogDifferenceTransform

/-! ### 2. Hierarchical horseshoe-type shrinkage prior and marginal half-Cauchy properties -/

section HierarchicalShrinkagePrior

/-- Collection $\Upsilon = (\nu, \tau, \xi, \lambda)$ of latent, local, and global scale parameters
in the hierarchical horseshoe-type shrinkage prior for $n$ observation steps. -/
@[ext]
structure ShrinkageLatent (n : ℕ) where
  /-- Coordinatewise latent rate parameters $\nu_1, \dots, \nu_n$ for the local scales $\tau_j$. -/
  ν : Fin n → ℝ
  /-- Coordinatewise local shrinkage scale parameters $\tau_1, \dots, \tau_n$. -/
  τ : Fin n → ℝ
  /-- Latent rate parameter $\xi$ for the global shrinkage scale $\lambda$. -/
  ξ : ℝ
  /-- Global shrinkage scale parameter $\lambda$ governing $\eta_2, \dots, \eta_n$. -/
  lam : ℝ

/-- Strict positivity predicate on $\Upsilon = (\nu, \tau, \xi, \lambda)$ defining the open
parameter support $(0, \infty)^n \times (0, \infty)^n \times (0, \infty) \times (0, \infty)$. -/
def ShrinkageLatent.IsPos {n : ℕ} (u : ShrinkageLatent n) : Prop :=
  (∀ i : Fin n, 0 < u.ν i) ∧ (∀ i : Fin n, 0 < u.τ i) ∧ 0 < u.ξ ∧ 0 < u.lam

theorem ShrinkageLatent.isPos_def {n : ℕ} (u : ShrinkageLatent n) :
    u.IsPos = ((∀ i : Fin n, 0 < u.ν i) ∧ (∀ i : Fin n, 0 < u.τ i) ∧ 0 < u.ξ ∧ 0 < u.lam) := rfl

@[simp, grind =]
theorem ShrinkageLatent.isPos_iff {n : ℕ} {u : ShrinkageLatent n} :
    u.IsPos ↔ (∀ i : Fin n, 0 < u.ν i) ∧ (∀ i : Fin n, 0 < u.τ i) ∧ 0 < u.ξ ∧ 0 < u.lam := Iff.rfl

/-- Per-coordinate hierarchical prior density factor at index `j : Fin n`: for `(j : ℕ) = 0`,
$\mathrm{N}_{\ge \log \gamma^2}(\eta_0; \log \gamma^2, \tau_0)\,\mathrm{Ga}(\tau_0 \mid 1, \nu_0)\,
\mathrm{Ga}(\nu_0 \mid \tfrac{1}{2}, 1)$; for `(j : ℕ) > 0`,
$\mathrm{N}_{\ge 0}(\eta_j; 0, \lambda \tau_j)\,\mathrm{Ga}(\tau_j \mid \tfrac{1}{2}, \nu_j)\,
\mathrm{Ga}(\nu_j \mid \tfrac{1}{2}, 1)$. -/
def shrinkageStepPriorPDFReal {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ) (u : ShrinkageLatent n)
    (j : Fin n) : ℝ :=
  if (j : ℕ) = 0 then
    TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (u.τ j).toNNReal
        (Set.Ici (Real.log γSq)) (η j) *
      gammaPDFReal 1 (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j)
  else
    TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * u.τ j).toNNReal (Set.Ici 0) (η j) *
      gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j)

theorem shrinkageStepPriorPDFReal_def {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ)
    (u : ShrinkageLatent n) (j : Fin n) :
    shrinkageStepPriorPDFReal γSq η u j =
      if (j : ℕ) = 0 then
        TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (u.τ j).toNNReal
            (Set.Ici (Real.log γSq)) (η j) *
          gammaPDFReal 1 (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j)
      else
        TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * u.τ j).toNNReal (Set.Ici 0) (η j) *
          gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j) := rfl

@[simp]
theorem shrinkageStepPriorPDFReal_zero {n : ℕ} [NeZero n] (γSq : ℝ) (η : Fin n → ℝ)
    (u : ShrinkageLatent n) :
    shrinkageStepPriorPDFReal γSq η u 0 =
      TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (u.τ 0).toNNReal
          (Set.Ici (Real.log γSq)) (η 0) *
        gammaPDFReal 1 (u.ν 0) (u.τ 0) * gammaPDFReal (1 / 2) 1 (u.ν 0) := by
  simp [shrinkageStepPriorPDFReal_def]

/-- Explicit unfolding of `shrinkageStepPriorPDFReal` at positive step indices `(j : ℕ) > 0`. -/
theorem shrinkageStepPriorPDFReal_of_pos {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ)
    (u : ShrinkageLatent n) {j : Fin n} (hj : 0 < (j : ℕ)) :
    shrinkageStepPriorPDFReal γSq η u j =
      TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * u.τ j).toNNReal (Set.Ici 0) (η j) *
        gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j) := by
  rw [shrinkageStepPriorPDFReal_def]
  split_ifs with h0
  · exact False.elim (Nat.ne_of_gt hj h0)
  · rfl

/-- Full joint hierarchical shrinkage prior density $\pi(\eta, \Upsilon)$ combining all $n$
coordinate factors with the global shrinkage hierarchy
$\mathrm{Ga}(\lambda \mid \tfrac{1}{2}, \xi)\,\mathrm{Ga}(\xi \mid \tfrac{1}{2}, 1)$. -/
def shrinkagePriorPDFReal {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ) (u : ShrinkageLatent n) : ℝ :=
  (∏ j : Fin n, shrinkageStepPriorPDFReal γSq η u j) *
    (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ)

theorem shrinkagePriorPDFReal_def {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ) (u : ShrinkageLatent n) :
    shrinkagePriorPDFReal γSq η u =
      (∏ j : Fin n, shrinkageStepPriorPDFReal γSq η u j) *
        (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) := rfl

@[simp, grind =]
theorem shrinkagePriorPDFReal_apply {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ) (u : ShrinkageLatent n) :
    shrinkagePriorPDFReal γSq η u =
      (∏ j : Fin n, shrinkageStepPriorPDFReal γSq η u j) *
        (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) := rfl

/-- Marginal prior law of the initial local variance scale $\tau_1$ after integrating out
$\nu_1 \sim \mathrm{Ga}(\tfrac{1}{2}, 1)$ from $\tau_1 \mid \nu_1 \sim \mathrm{Ga}(1, \nu_1)$:
equals `TauCeti.Probability.betaPrimeMeasure 1 (1 / 2)`. -/
theorem shrinkageLocalInitialMarginal_eq_betaPrimeMeasure :
    gammaRateMixtureMeasure 1 (1 / 2) = TauCeti.Probability.betaPrimeMeasure 1 (1 / 2) :=
  gammaRateMixtureMeasure_eq_betaPrimeMeasure one_pos (by norm_num)

/-- Marginal prior law of each increment local scale $\tau_j$ ($j \ge 2$) and of the global scale
$\lambda$ after integrating out $\nu_j, \xi \sim \mathrm{Ga}(\tfrac{1}{2}, 1)$ from
$\mathrm{Ga}(\tfrac{1}{2}, \cdot)$: equals `TauCeti.Probability.betaPrimeMeasure (1 / 2) (1 / 2)`
and pushes forward under `Real.sqrt` to the standard half-Cauchy law
`TauCeti.Probability.halfStudentTMeasure 1 1`. -/
theorem shrinkageLocalIncrementMarginal_eq_betaPrimeMeasure :
    gammaRateMixtureMeasure (1 / 2) (1 / 2) =
        TauCeti.Probability.betaPrimeMeasure (1 / 2) (1 / 2) ∧
      (gammaRateMixtureMeasure (1 / 2) (1 / 2)).map Real.sqrt =
        TauCeti.Probability.halfStudentTMeasure 1 1 :=
  ⟨gammaRateMixtureMeasure_eq_betaPrimeMeasure (by norm_num) (by norm_num),
    map_sqrt_gammaRateMixtureMeasure_half⟩

/-- If a local shrinkage parameter $\tau_j$ ($j \ge 2$) and the global parameter $\lambda$ follow
the marginalized Gamma–Gamma rate mixture `gammaRateMixtureMeasure (1 / 2) (1 / 2)` on `(Ω, P)`,
then both $\sqrt{\tau_j}$ and $\sqrt{\lambda}$ follow the standard half-Cauchy distribution
`TauCeti.Probability.halfStudentTMeasure 1 1`. -/
theorem hasLaw_sqrt_local_global_halfCauchy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ_j lam : Ω → ℝ}
    (hτ : HasLaw τ_j (gammaRateMixtureMeasure (1 / 2) (1 / 2)) P)
    (hlam : HasLaw lam (gammaRateMixtureMeasure (1 / 2) (1 / 2)) P) :
    HasLaw (fun ω ↦ Real.sqrt (τ_j ω)) (TauCeti.Probability.halfStudentTMeasure 1 1) P ∧
      HasLaw (fun ω ↦ Real.sqrt (lam ω)) (TauCeti.Probability.halfStudentTMeasure 1 1) P :=
  ⟨hasLaw_sqrt_of_hasLaw_gammaRateMixtureMeasure_half hτ,
    hasLaw_sqrt_of_hasLaw_gammaRateMixtureMeasure_half hlam⟩

/-- Origin shrinkage spike of the conditional local prior $\tau_j \mid \nu_j \sim
\mathrm{Ga}(\tfrac{1}{2}, \nu_j)$: for every positive latent rate $\nu_j > 0$, the conditional
density diverges to $+\infty$ as $\tau_j \to 0^+$. -/
theorem tendsto_localConditionalPrior_nhdsGT_zero {n : ℕ} {u : ShrinkageLatent n}
    (hu : u.IsPos) (j : Fin n) :
    Filter.Tendsto (gammaPDFReal (1 / 2) (u.ν j)) (𝓝[>] 0) Filter.atTop :=
  tendsto_gammaPDFReal_half_nhdsGT_zero (hu.1 j)

/-- Heavy polynomial tail of the marginalized local/global variance prior: neither $\tau_j$ nor
$\sqrt{\tau_j}$ has a finite first moment under `gammaRateMixtureMeasure (1 / 2) (1 / 2)`. -/
theorem not_integrable_localIncrementMarginal :
    ¬ Integrable id (gammaRateMixtureMeasure (1 / 2) (1 / 2)) ∧
      ¬ Integrable Real.sqrt (gammaRateMixtureMeasure (1 / 2) (1 / 2)) :=
  ⟨not_integrable_id_gammaRateMixtureMeasure_half,
    not_integrable_sqrt_gammaRateMixtureMeasure_half⟩

end HierarchicalShrinkagePrior

/-! ### 3. Univariate residual likelihood, joint posterior kernel, and Erratum 2 counterexample -/

section JointPosteriorAndErratum2

/-- Univariate Gaussian residual likelihood $p(r; \Sigma(\eta)) = \prod_{i=1}^n
\phi(r_i; 0, \sigma_i^2(\eta))$ with $\sigma_i^2(\eta) = \mathrm{etaToVariance}(\eta)_i$. -/
def univariateResidualLikelihood {n : ℕ} (η : Fin n → ℝ) (r : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal 0 (etaToVariance η i).toNNReal (r i)

theorem univariateResidualLikelihood_def {n : ℕ} (η : Fin n → ℝ) (r : Fin n → ℝ) :
    univariateResidualLikelihood η r =
      ∏ i : Fin n, gaussianPDFReal 0 (etaToVariance η i).toNNReal (r i) := rfl

@[simp, grind =]
theorem univariateResidualLikelihood_apply {n : ℕ} (η : Fin n → ℝ) (r : Fin n → ℝ) :
    univariateResidualLikelihood η r =
      ∏ i : Fin n, gaussianPDFReal 0 (etaToVariance η i).toNNReal (r i) := rfl

/-- Closed-form identity for each single-step Gaussian residual likelihood factor:
$(2\pi\,\sigma_i^2(\eta))^{-1/2} \exp(-r_i^2 / (2\sigma_i^2(\eta)))$ with $\sigma_i^2(\eta) =
\mathrm{etaToVariance}(\eta)_i$ inside the square root. -/
theorem gaussianPDFReal_etaToVariance_eq {n : ℕ} (η : Fin n → ℝ) (r_i : ℝ) (i : Fin n) :
    gaussianPDFReal 0 (etaToVariance η i).toNNReal r_i =
      (Real.sqrt (2 * Real.pi * etaToVariance η i))⁻¹ *
        Real.exp (-r_i ^ 2 / (2 * etaToVariance η i)) := by
  have hpos := etaToVariance_pos η i
  rw [gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ hpos.le]

/-- Product closed-form representation of `univariateResidualLikelihood`. -/
theorem univariateResidualLikelihood_eq_prod {n : ℕ} (η : Fin n → ℝ) (r : Fin n → ℝ) :
    univariateResidualLikelihood η r =
      ∏ i : Fin n, (Real.sqrt (2 * Real.pi * etaToVariance η i))⁻¹ *
        Real.exp (-(r i) ^ 2 / (2 * etaToVariance η i)) := by
  rw [univariateResidualLikelihood_def]
  exact Finset.prod_congr rfl fun i _ ↦ gaussianPDFReal_etaToVariance_eq η (r i) i

/-- Exact joint unnormalized posterior density $\pi(\Sigma(\eta), \Upsilon) p(r; \Sigma(\eta))$
expressed in $(\eta, \Upsilon)$ coordinates as `univariateResidualLikelihood η r *
shrinkagePriorPDFReal γSq η u`. -/
def exactJointPosteriorKernel {n : ℕ} (γSq : ℝ) (r : Fin n → ℝ) (η : Fin n → ℝ)
    (u : ShrinkageLatent n) : ℝ :=
  univariateResidualLikelihood η r * shrinkagePriorPDFReal γSq η u

theorem exactJointPosteriorKernel_def {n : ℕ} (γSq : ℝ) (r : Fin n → ℝ) (η : Fin n → ℝ)
    (u : ShrinkageLatent n) :
    exactJointPosteriorKernel γSq r η u =
      univariateResidualLikelihood η r * shrinkagePriorPDFReal γSq η u := rfl

@[simp, grind =]
theorem exactJointPosteriorKernel_apply {n : ℕ} (γSq : ℝ) (r : Fin n → ℝ) (η : Fin n → ℝ)
    (u : ShrinkageLatent n) :
    exactJointPosteriorKernel γSq r η u =
      univariateResidualLikelihood η r * shrinkagePriorPDFReal γSq η u := rfl

/-- Index subset $\{j \in \mathrm{Fin}\,n \mid 0 < j\}$ corresponding to paper indices
$j = 2, \dots, n$. -/
def posFinIndexSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ 0 < (j : ℕ))

theorem posFinIndexSet_def (n : ℕ) :
    posFinIndexSet n = Finset.univ.filter (fun j : Fin n ↦ 0 < (j : ℕ)) := rfl

@[simp, grind =]
theorem mem_posFinIndexSet {n : ℕ} {j : Fin n} :
    j ∈ posFinIndexSet n ↔ 0 < (j : ℕ) := by
  simp [posFinIndexSet]

/-- For `n ≥ 1` (`[NeZero n]`), `posFinIndexSet n` has cardinality `n - 1`. -/
@[simp]
theorem card_posFinIndexSet (n : ℕ) [NeZero n] :
    (posFinIndexSet n).card = n - 1 := by
  have h0 : (0 : Fin n) ∉ posFinIndexSet n := by simp
  have huniv : insert (0 : Fin n) (posFinIndexSet n) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, mem_posFinIndexSet, Finset.mem_univ, iff_true]
    rcases eq_or_ne j 0 with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (Nat.pos_of_ne_zero fun hval ↦ hne (Fin.ext hval))
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_insert_of_notMem h0, Finset.card_fin] at hcard
  omega

private lemma prod_fin_eq_zero_mul_posFinIndexSet {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (∏ j : Fin n, f j) = f 0 * ∏ j ∈ posFinIndexSet n, f j := by
  have h0 : (0 : Fin n) ∉ posFinIndexSet n := by simp
  have huniv : insert (0 : Fin n) (posFinIndexSet n) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, mem_posFinIndexSet, Finset.mem_univ, iff_true]
    rcases eq_or_ne j 0 with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (Nat.pos_of_ne_zero fun hval ↦ hne (Fin.ext hval))
  rw [← huniv, Finset.prod_insert h0]

/-- Repaired explicit unnormalized posterior kernel matching the display in Subsection 2.3 with the
correct variance factor $(2\pi \sigma_i^2(\eta))^{-1/2}$ in place of $(2\pi \sigma_i)^{-1/2}$. -/
def repairedUnnormalizedPosteriorDisplay {n : ℕ} [NeZero n] (γSq : ℝ) (r : Fin n → ℝ)
    (η : Fin n → ℝ) (u : ShrinkageLatent n) : ℝ :=
  (∏ i : Fin n, (Real.sqrt (2 * Real.pi * etaToVariance η i))⁻¹ *
      Real.exp (-(r i) ^ 2 / (2 * etaToVariance η i))) *
    ((u.τ 0) ^ (-(1 / 2 : ℝ)) * Real.exp (-(η 0 - Real.log γSq) ^ 2 / (2 * u.τ 0)) *
      (u.ν 0 * Real.exp (-(u.ν 0 * u.τ 0))) *
      ((u.ν 0) ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ν 0))) *
    (∏ j ∈ posFinIndexSet n,
      u.lam ^ (-(1 / 2 : ℝ)) * (u.τ j) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(η j) ^ 2 / (2 * (u.lam * u.τ j))) *
        ((u.ν j) ^ (1 / 2 : ℝ) * (u.τ j) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u.ν j * u.τ j))) *
        ((u.ν j) ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ν j))) *
    (u.ξ ^ (1 / 2 : ℝ) * u.lam ^ (-(1 / 2 : ℝ)) * Real.exp (-(u.ξ * u.lam)) *
      (u.ξ ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ξ)))

theorem repairedUnnormalizedPosteriorDisplay_def {n : ℕ} [NeZero n] (γSq : ℝ) (r : Fin n → ℝ)
    (η : Fin n → ℝ) (u : ShrinkageLatent n) :
    repairedUnnormalizedPosteriorDisplay γSq r η u =
      (∏ i : Fin n, (Real.sqrt (2 * Real.pi * etaToVariance η i))⁻¹ *
          Real.exp (-(r i) ^ 2 / (2 * etaToVariance η i))) *
        ((u.τ 0) ^ (-(1 / 2 : ℝ)) * Real.exp (-(η 0 - Real.log γSq) ^ 2 / (2 * u.τ 0)) *
          (u.ν 0 * Real.exp (-(u.ν 0 * u.τ 0))) *
          ((u.ν 0) ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ν 0))) *
        (∏ j ∈ posFinIndexSet n,
          u.lam ^ (-(1 / 2 : ℝ)) * (u.τ j) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(η j) ^ 2 / (2 * (u.lam * u.τ j))) *
            ((u.ν j) ^ (1 / 2 : ℝ) * (u.τ j) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u.ν j * u.τ j))) *
            ((u.ν j) ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ν j))) *
        (u.ξ ^ (1 / 2 : ℝ) * u.lam ^ (-(1 / 2 : ℝ)) * Real.exp (-(u.ξ * u.lam)) *
          (u.ξ ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ξ))) := rfl

/-- Dimension-only normalizing constant relating `exactJointPosteriorKernel` to
`repairedUnnormalizedPosteriorDisplay` on the positive support. -/
def posteriorPriorNormConst (n : ℕ) : ℝ :=
  (2 / Real.sqrt (2 * Real.pi)) * (1 / Real.Gamma (1 / 2)) *
    ((2 / Real.sqrt (2 * Real.pi)) * (1 / Real.Gamma (1 / 2)) *
      (1 / Real.Gamma (1 / 2))) ^ (n - 1) *
    ((1 / Real.Gamma (1 / 2)) * (1 / Real.Gamma (1 / 2)))

theorem posteriorPriorNormConst_def (n : ℕ) :
    posteriorPriorNormConst n =
      (2 / Real.sqrt (2 * Real.pi)) * (1 / Real.Gamma (1 / 2)) *
        ((2 / Real.sqrt (2 * Real.pi)) * (1 / Real.Gamma (1 / 2)) *
          (1 / Real.Gamma (1 / 2))) ^ (n - 1) *
        ((1 / Real.Gamma (1 / 2)) * (1 / Real.Gamma (1 / 2))) := rfl

/-- `posteriorPriorNormConst n` is strictly positive for every `n : ℕ`. -/
theorem posteriorPriorNormConst_pos (n : ℕ) : 0 < posteriorPriorNormConst n := by
  rw [posteriorPriorNormConst_def]
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

/-- On the valid parameter domain ($\log \gamma^2 \le \eta_0$, $\eta_j \ge 0$ for $j > 0$, and
`u.IsPos`), `exactJointPosteriorKernel γSq r η u` equals the positive dimension-only constant
`posteriorPriorNormConst n` times `repairedUnnormalizedPosteriorDisplay γSq r η u`. -/
theorem exactJointPosteriorKernel_eq_const_mul_repairedDisplay {n : ℕ} [NeZero n]
    {γSq : ℝ} {η : Fin n → ℝ} {u : ShrinkageLatent n} (r : Fin n → ℝ)
    (hη0 : Real.log γSq ≤ η 0) (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos) :
    exactJointPosteriorKernel γSq r η u =
      posteriorPriorNormConst n * repairedUnnormalizedPosteriorDisplay γSq r η u := by
  obtain ⟨hν, hτ, hξ, hlam⟩ := hu
  have hstep0 : shrinkageStepPriorPDFReal γSq η u 0 =
      ((2 / Real.sqrt (2 * Real.pi)) * (1 / Real.Gamma (1 / 2))) *
        ((u.τ 0) ^ (-(1 / 2 : ℝ)) * Real.exp (-(η 0 - Real.log γSq) ^ 2 / (2 * u.τ 0)) *
          (u.ν 0 * Real.exp (-(u.ν 0 * u.τ 0))) *
          ((u.ν 0) ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ν 0))) := by
    have hv0 : (u.τ 0).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hτ 0)).ne'
    have hsqrt0 : (Real.sqrt (2 * Real.pi * u.τ 0))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * (u.τ 0) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), mul_inv, Real.rpow_neg (hτ 0).le, ← Real.sqrt_eq_rpow]
    rw [shrinkageStepPriorPDFReal_zero, truncatedNormalPDFReal_Ici_self _ hv0, ite_eq_left hη0,
      gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal _ (hτ 0).le, hsqrt0,
      TauCeti.Probability.gammaPDFReal_of_nonneg (hτ 0).le,
      TauCeti.Probability.gammaPDFReal_of_nonneg (hν 0).le,
      Real.rpow_one, Real.Gamma_one, sub_self, Real.rpow_zero, Real.one_rpow,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, one_mul]
    ring
  let cStep : ℝ := (2 / Real.sqrt (2 * Real.pi)) * (1 / Real.Gamma (1 / 2)) *
    (1 / Real.Gamma (1 / 2))
  have hstepPos : ∀ j ∈ posFinIndexSet n,
      shrinkageStepPriorPDFReal γSq η u j =
        cStep * (u.lam ^ (-(1 / 2 : ℝ)) * (u.τ j) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(η j) ^ 2 / (2 * (u.lam * u.τ j))) *
          ((u.ν j) ^ (1 / 2 : ℝ) * (u.τ j) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u.ν j * u.τ j))) *
          ((u.ν j) ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ν j))) := by
    intro j hj
    have hj_pos : 0 < (j : ℕ) := mem_posFinIndexSet.mp hj
    have hlamτ : 0 < u.lam * u.τ j := mul_pos hlam (hτ j)
    have hvj : (u.lam * u.τ j).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hlamτ).ne'
    have hsqrtj : (Real.sqrt (2 * Real.pi * (u.lam * u.τ j)))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * u.lam ^ (-(1 / 2 : ℝ)) * (u.τ j) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hlam.le, mul_inv, mul_inv,
        Real.rpow_neg hlam.le, Real.rpow_neg (hτ j).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring
    rw [shrinkageStepPriorPDFReal_of_pos γSq η u hj_pos, truncatedNormalPDFReal_Ici_self _ hvj,
      ite_eq_left (hη j hj_pos), gaussianPDFReal_def]
    dsimp only
    rw [sub_zero, Real.coe_toNNReal _ hlamτ.le,
      hsqrtj, TauCeti.Probability.gammaPDFReal_of_nonneg (hτ j).le,
      TauCeti.Probability.gammaPDFReal_of_nonneg (hν j).le, Real.one_rpow,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, one_mul]
    dsimp only [cStep]
    ring
  have hprod_pos : (∏ j ∈ posFinIndexSet n, shrinkageStepPriorPDFReal γSq η u j) =
      cStep ^ (n - 1) * ∏ j ∈ posFinIndexSet n,
        (u.lam ^ (-(1 / 2 : ℝ)) * (u.τ j) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(η j) ^ 2 / (2 * (u.lam * u.τ j))) *
          ((u.ν j) ^ (1 / 2 : ℝ) * (u.τ j) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u.ν j * u.τ j))) *
          ((u.ν j) ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ν j))) := by
    rw [Finset.prod_congr rfl hstepPos, Finset.prod_mul_distrib, Finset.prod_const,
      card_posFinIndexSet]
  have hglob : gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ =
      ((1 / Real.Gamma (1 / 2)) * (1 / Real.Gamma (1 / 2))) *
        (u.ξ ^ (1 / 2 : ℝ) * u.lam ^ (-(1 / 2 : ℝ)) * Real.exp (-(u.ξ * u.lam)) *
          (u.ξ ^ (-(1 / 2 : ℝ)) * Real.exp (-u.ξ))) := by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hξ.le, Real.one_rpow,
      show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, one_mul]
    ring
  rw [exactJointPosteriorKernel_def, univariateResidualLikelihood_eq_prod,
    shrinkagePriorPDFReal_def,
    prod_fin_eq_zero_mul_posFinIndexSet (fun j ↦ shrinkageStepPriorPDFReal γSq η u j),
    hstep0, hprod_pos, hglob, posteriorPriorNormConst_def, repairedUnnormalizedPosteriorDisplay_def]
  dsimp only [cStep]
  ring

/-- Literal printed pre-exponential factor $(2\pi \sigma_i)^{-1/2} \exp(-r_i^2 / (2\sigma_i^2))$
from line 370 of `arXiv:2411.08338v1`, where $\sigma_i$ (rather than $\sigma_i^2$) appears inside
the square root. -/
def displayedSqrtSigmaFactor (σ_i r_i : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ_i))⁻¹ * Real.exp (-r_i ^ 2 / (2 * σ_i ^ 2))

theorem displayedSqrtSigmaFactor_def (σ_i r_i : ℝ) :
    displayedSqrtSigmaFactor σ_i r_i =
      (Real.sqrt (2 * Real.pi * σ_i))⁻¹ * Real.exp (-r_i ^ 2 / (2 * σ_i ^ 2)) := rfl

@[simp, grind =]
theorem displayedSqrtSigmaFactor_apply (σ_i r_i : ℝ) :
    displayedSqrtSigmaFactor σ_i r_i =
      (Real.sqrt (2 * Real.pi * σ_i))⁻¹ * Real.exp (-r_i ^ 2 / (2 * σ_i ^ 2)) := rfl

/-- Counterexample on genuine monotone-cone parameters ($n = 1$, $\gamma^2 = 1 > 0$, $\sigma_1 = 2$
so $\sigma_1^2 = 4 \ge \gamma^2$, and $\sigma_1' = 1$ so $(\sigma_1')^2 = 1 \ge \gamma^2$, with
residual $r_1 = 0$): the literal factor `displayedSqrtSigmaFactor` neither equals the true
centered Gaussian density `gaussianPDFReal 0 (σ_1 ^ 2).toNNReal 0` nor maintains a constant
proportionality ratio across $\sigma_1 \in \{1, 2\}$. -/
theorem displayedSqrtSigmaLikelihood_ne_gaussianPDFReal :
    let γSq : ℝ := 1
    let σ₁ : ℝ := 2
    let σ₁' : ℝ := 1
    0 < γSq ∧
      0 < σ₁ ∧ γSq ≤ σ₁ ^ 2 ∧
      0 < σ₁' ∧ γSq ≤ σ₁' ^ 2 ∧
      displayedSqrtSigmaFactor σ₁ 0 ≠ gaussianPDFReal 0 (σ₁ ^ 2).toNNReal 0 ∧
      displayedSqrtSigmaFactor σ₁ 0 / gaussianPDFReal 0 (σ₁ ^ 2).toNNReal 0 ≠
        displayedSqrtSigmaFactor σ₁' 0 / gaussianPDFReal 0 (σ₁' ^ 2).toNNReal 0 := by
  intro γSq σ₁ σ₁'
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [displayedSqrtSigmaFactor_def, gaussianPDFReal_def]
    simp only [σ₁, sub_zero, neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
    have hcoe : ((2 ^ 2 : ℝ).toNNReal : ℝ) = 4 := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    rw [hcoe]
    intro heq
    have hsq := inv_injective heq
    have harg : 2 * Real.pi * 2 = 2 * Real.pi * 4 := by
      calc 2 * Real.pi * 2 = Real.sqrt (2 * Real.pi * 2) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ = Real.sqrt (2 * Real.pi * 4) ^ 2 := by rw [hsq]
        _ = 2 * Real.pi * 4 := Real.sq_sqrt (by positivity)
    linarith [Real.pi_pos]
  · have hratio : ∀ s : ℝ, 0 < s →
        displayedSqrtSigmaFactor s 0 / gaussianPDFReal 0 (s ^ 2).toNNReal 0 = Real.sqrt s := by
      intro s hs
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
      have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hs_sqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
      rw [displayedSqrtSigmaFactor_def, gaussianPDFReal_def]
      simp only [sub_zero, neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one,
        Real.coe_toNNReal _ hs2.le]
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hs.le]
      field_simp [h2pi.ne', hs_sqrt.ne', hs.ne']
      exact (Real.sq_sqrt hs.le).symm
    rw [hratio 2 two_pos, hratio 1 one_pos, Real.sqrt_one]
    intro hsqrt
    have h2 : (2 : ℝ) = 1 := by
      calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
        _ = 1 ^ 2 := by rw [hsqrt]
        _ = 1 := one_pow 2
    norm_num at h2

end JointPosteriorAndErratum2

/-! ### 4. All six full conditional posteriors for $\Upsilon = (\nu, \tau, \xi, \lambda)$ -/

section FullConditionalPosteriors

/-- Single-coordinate update of `u.ν` at index `i` with candidate value `x`. -/
def ShrinkageLatent.withNu {n : ℕ} (u : ShrinkageLatent n) (i : Fin n) (x : ℝ) :
    ShrinkageLatent n :=
  { u with ν := Function.update u.ν i x }

/-- Single-coordinate update of `u.τ` at index `i` with candidate value `x`. -/
def ShrinkageLatent.withTau {n : ℕ} (u : ShrinkageLatent n) (i : Fin n) (x : ℝ) :
    ShrinkageLatent n :=
  { u with τ := Function.update u.τ i x }

/-- Update of the global latent rate `u.ξ` with candidate value `x`. -/
def ShrinkageLatent.withXi {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) : ShrinkageLatent n :=
  { u with ξ := x }

/-- Update of the global shrinkage scale `u.lam` with candidate value `x`. -/
def ShrinkageLatent.withLam {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) : ShrinkageLatent n :=
  { u with lam := x }

@[simp, grind =] theorem ShrinkageLatent.withNu_ν {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withNu i x).ν = Function.update u.ν i x := rfl
@[simp, grind =] theorem ShrinkageLatent.withNu_τ {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withNu i x).τ = u.τ := rfl
@[simp, grind =] theorem ShrinkageLatent.withNu_ξ {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withNu i x).ξ = u.ξ := rfl
@[simp, grind =] theorem ShrinkageLatent.withNu_lam {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withNu i x).lam = u.lam := rfl
@[simp, grind =] theorem ShrinkageLatent.withTau_ν {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withTau i x).ν = u.ν := rfl
@[simp, grind =] theorem ShrinkageLatent.withTau_τ {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withTau i x).τ = Function.update u.τ i x := rfl
@[simp, grind =] theorem ShrinkageLatent.withTau_ξ {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withTau i x).ξ = u.ξ := rfl
@[simp, grind =] theorem ShrinkageLatent.withTau_lam {n : ℕ} (u : ShrinkageLatent n) (i : Fin n)
    (x : ℝ) : (u.withTau i x).lam = u.lam := rfl
@[simp, grind =] theorem ShrinkageLatent.withXi_ν {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withXi x).ν = u.ν := rfl
@[simp, grind =] theorem ShrinkageLatent.withXi_τ {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withXi x).τ = u.τ := rfl
@[simp, grind =] theorem ShrinkageLatent.withXi_ξ {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withXi x).ξ = x := rfl
@[simp, grind =] theorem ShrinkageLatent.withXi_lam {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withXi x).lam = u.lam := rfl
@[simp, grind =] theorem ShrinkageLatent.withLam_ν {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withLam x).ν = u.ν := rfl
@[simp, grind =] theorem ShrinkageLatent.withLam_τ {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withLam x).τ = u.τ := rfl
@[simp, grind =] theorem ShrinkageLatent.withLam_ξ {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withLam x).ξ = u.ξ := rfl
@[simp, grind =] theorem ShrinkageLatent.withLam_lam {n : ℕ} (u : ShrinkageLatent n) (x : ℝ) :
    (u.withLam x).lam = x := rfl

private lemma gammaPDFReal_pos_of_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    0 < gammaPDFReal a r x := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos ha))
    (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

private lemma truncatedNormalPDFReal_Ici_self_pos {μ vReal x : ℝ}
    (hv : 0 < vReal) (hx : μ ≤ x) :
    0 < TauCeti.Probability.truncatedNormalPDFReal μ vReal.toNNReal (Set.Ici μ) x := by
  have hv_ne : vReal.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  rw [truncatedNormalPDFReal_Ici_self _ hv_ne, ite_eq_left hx]
  exact mul_pos two_pos (gaussianPDFReal_pos _ _ _ hv_ne)

private lemma const_mul_div_integral_const_mul {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} {x : ℝ} :
    (c * g x) / (∫ y, c * g y) = g x / ∫ y, g y := by
  rw [integral_const_mul, mul_div_mul_left _ _ hc]

private lemma shrinkageStepPriorPDFReal_pos_of_valid {n : ℕ} [NeZero n] {γSq : ℝ} {η : Fin n → ℝ}
    {u : ShrinkageLatent n} (hη0 : Real.log γSq ≤ η 0)
    (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos) (k : Fin n) :
    0 < shrinkageStepPriorPDFReal γSq η u k := by
  obtain ⟨hν, hτ, _, hlam⟩ := hu
  rw [shrinkageStepPriorPDFReal_def]
  split_ifs with hk
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    exact mul_pos (mul_pos (truncatedNormalPDFReal_Ici_self_pos (hτ 0) hη0)
      (gammaPDFReal_pos_of_pos one_pos (hν 0) (hτ 0)))
      (gammaPDFReal_pos_of_pos (by norm_num) one_pos (hν 0))
  · have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk
    exact mul_pos (mul_pos (truncatedNormalPDFReal_Ici_self_pos (mul_pos hlam (hτ k)) (hη k hk_pos))
      (gammaPDFReal_pos_of_pos (by norm_num) (hν k) (hτ k)))
      (gammaPDFReal_pos_of_pos (by norm_num) one_pos (hν k))

private lemma univariateResidualLikelihood_pos {n : ℕ} (η : Fin n → ℝ) (r : Fin n → ℝ) :
    0 < univariateResidualLikelihood η r :=
  Finset.prod_pos fun i _ ↦
    gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr (etaToVariance_pos η i)).ne'

private lemma globalPriorFactor_pos {n : ℕ} {u : ShrinkageLatent n} (hu : u.IsPos) :
    0 < gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ :=
  mul_pos (gammaPDFReal_pos_of_pos (by norm_num) hu.2.2.1 hu.2.2.2)
    (gammaPDFReal_pos_of_pos (by norm_num) one_pos hu.2.2.1)

private lemma prod_erase_withNu {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ) (u : ShrinkageLatent n)
    (i : Fin n) (x : ℝ) :
    (∏ k ∈ Finset.univ.erase i, shrinkageStepPriorPDFReal γSq η (u.withNu i x) k) =
      ∏ k ∈ Finset.univ.erase i, shrinkageStepPriorPDFReal γSq η u k :=
  Finset.prod_congr rfl fun _ hk ↦ by
    simp [shrinkageStepPriorPDFReal_def, Finset.ne_of_mem_erase hk]

private lemma prod_erase_withTau {n : ℕ} (γSq : ℝ) (η : Fin n → ℝ) (u : ShrinkageLatent n)
    (i : Fin n) (x : ℝ) :
    (∏ k ∈ Finset.univ.erase i, shrinkageStepPriorPDFReal γSq η (u.withTau i x) k) =
      ∏ k ∈ Finset.univ.erase i, shrinkageStepPriorPDFReal γSq η u k :=
  Finset.prod_congr rfl fun _ hk ↦ by
    simp [shrinkageStepPriorPDFReal_def, Finset.ne_of_mem_erase hk]

/-- **Full conditional 1 ($\nu_1 \mid \tau_1 \sim \mathrm{Ga}(\tfrac{3}{2}, 1 + \tau_1)$)**:
normalizing `exactJointPosteriorKernel` in $\nu_0$ on valid positive states yields
`gammaPDFReal (3 / 2) (1 + u.τ 0) ν` for every $\nu > 0$. -/
theorem conditionalPosterior_nu_zero {n : ℕ} [NeZero n] {γSq : ℝ} {r η : Fin n → ℝ}
    {u : ShrinkageLatent n} (hη0 : Real.log γSq ≤ η 0)
    (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos) {ν : ℝ} (hν : 0 < ν) :
    exactJointPosteriorKernel γSq r η (u.withNu 0 ν) /
        (∫ y, exactJointPosteriorKernel γSq r η (u.withNu 0 y)) =
      gammaPDFReal (3 / 2) (1 + u.τ 0) ν := by
  let C : ℝ := univariateResidualLikelihood η r *
    (∏ k ∈ Finset.univ.erase (0 : Fin n), shrinkageStepPriorPDFReal γSq η u k) *
    (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) *
    TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (u.τ 0).toNNReal
      (Set.Ici (Real.log γSq)) (η 0)
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (univariateResidualLikelihood_pos η r)
    (Finset.prod_pos fun k _ ↦ shrinkageStepPriorPDFReal_pos_of_valid hη0 hη hu k))
    (globalPriorFactor_pos hu)) (truncatedNormalPDFReal_Ici_self_pos (hu.2.1 0) hη0)
  have hfac : ∀ y : ℝ, exactJointPosteriorKernel γSq r η (u.withNu 0 y) =
      C * (gammaPDFReal (1 / 2) 1 y * gammaPDFReal 1 y (u.τ 0)) := fun y ↦ by
    rw [exactJointPosteriorKernel_def, shrinkagePriorPDFReal_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
      prod_erase_withNu, shrinkageStepPriorPDFReal_zero]
    simp only [ShrinkageLatent.withNu_ν, ShrinkageLatent.withNu_τ, ShrinkageLatent.withNu_ξ,
      ShrinkageLatent.withNu_lam, Function.update_self, C]
    ring
  simp_rw [hfac]
  exact (const_mul_div_integral_const_mul hC_pos.ne'
    (g := fun y ↦ gammaPDFReal (1 / 2) 1 y * gammaPDFReal 1 y (u.τ 0))).trans
    (gammaPDFReal_half_mul_gammaPDFReal_one_div_integral (hu.2.1 0) hν)

/-- **Full conditional 2 ($\tau_1 \mid \eta_1, \nu_1 \sim
\mathrm{GIG}(2\nu_1, (\eta_1 - \log \gamma^2)^2, \tfrac{1}{2})$)**: for $\log \gamma^2 < \eta_0$,
normalizing `exactJointPosteriorKernel` in $\tau_0$ yields
`gigPDFReal (1 / 2) (2 * u.ν 0) ((η 0 - Real.log γSq) ^ 2) τ` for every $\tau \in \mathbb{R}$. -/
theorem conditionalPosterior_tau_zero {n : ℕ} [NeZero n] {γSq : ℝ} {r η : Fin n → ℝ}
    {u : ShrinkageLatent n} (hη0 : Real.log γSq < η 0)
    (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos) (τ : ℝ) :
    exactJointPosteriorKernel γSq r η (u.withTau 0 τ) /
        (∫ y, exactJointPosteriorKernel γSq r η (u.withTau 0 y)) =
      gigPDFReal (1 / 2) (2 * u.ν 0) ((η 0 - Real.log γSq) ^ 2) τ := by
  let C : ℝ := univariateResidualLikelihood η r *
    (∏ k ∈ Finset.univ.erase (0 : Fin n), shrinkageStepPriorPDFReal γSq η u k) *
    (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) *
    gammaPDFReal (1 / 2) 1 (u.ν 0)
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (univariateResidualLikelihood_pos η r)
    (Finset.prod_pos fun k _ ↦ shrinkageStepPriorPDFReal_pos_of_valid hη0.le hη hu k))
    (globalPriorFactor_pos hu)) (gammaPDFReal_pos_of_pos (by norm_num) one_pos (hu.1 0))
  have hfac : ∀ y : ℝ, exactJointPosteriorKernel γSq r η (u.withTau 0 y) =
      C * (TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (1 * y).toNNReal
        (Set.Ici (Real.log γSq)) (η 0) * gammaPDFReal 1 (u.ν 0) y) := fun y ↦ by
    rw [exactJointPosteriorKernel_def, shrinkagePriorPDFReal_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
      prod_erase_withTau, shrinkageStepPriorPDFReal_zero]
    simp only [ShrinkageLatent.withTau_ν, ShrinkageLatent.withTau_τ, ShrinkageLatent.withTau_ξ,
      ShrinkageLatent.withTau_lam, Function.update_self, one_mul, C]
    ring
  simp_rw [hfac]
  refine (const_mul_div_integral_const_mul hC_pos.ne'
    (g := fun y ↦ TauCeti.Probability.truncatedNormalPDFReal (Real.log γSq) (1 * y).toNNReal
      (Set.Ici (Real.log γSq)) (η 0) * gammaPDFReal 1 (u.ν 0) y)).trans ?_
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_one] using
    truncatedNormalPDFReal_mul_gammaPDFReal_div_integral
      one_pos (hu.1 0) one_pos hη0 τ

/-- **Full conditional 3 ($\nu_j \mid \tau_j \sim \mathrm{Ga}(1, 1 + \tau_j)$ for $j \ge 2$)**:
normalizing `exactJointPosteriorKernel` in $\nu_j$ (`0 < (j : ℕ)`) yields
`gammaPDFReal 1 (1 + u.τ j) ν` for every $\nu > 0$. -/
theorem conditionalPosterior_nu_pos {n : ℕ} [NeZero n] {γSq : ℝ} {r η : Fin n → ℝ}
    {u : ShrinkageLatent n} {j : Fin n} (hj : 0 < (j : ℕ)) (hη0 : Real.log γSq ≤ η 0)
    (hη : ∀ k : Fin n, 0 < (k : ℕ) → 0 ≤ η k) (hu : u.IsPos) {ν : ℝ} (hν : 0 < ν) :
    exactJointPosteriorKernel γSq r η (u.withNu j ν) /
        (∫ y, exactJointPosteriorKernel γSq r η (u.withNu j y)) =
      gammaPDFReal 1 (1 + u.τ j) ν := by
  let C : ℝ := univariateResidualLikelihood η r *
    (∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq η u k) *
    (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) *
    TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * u.τ j).toNNReal (Set.Ici 0) (η j)
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (univariateResidualLikelihood_pos η r)
    (Finset.prod_pos fun k _ ↦ shrinkageStepPriorPDFReal_pos_of_valid hη0 hη hu k))
    (globalPriorFactor_pos hu))
    (truncatedNormalPDFReal_Ici_self_pos (mul_pos hu.2.2.2 (hu.2.1 j)) (hη j hj))
  have hfac : ∀ y : ℝ, exactJointPosteriorKernel γSq r η (u.withNu j y) =
      C * (gammaPDFReal (1 / 2) 1 y * gammaPDFReal (1 / 2) y (u.τ j)) := fun y ↦ by
    rw [exactJointPosteriorKernel_def, shrinkagePriorPDFReal_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      prod_erase_withNu, shrinkageStepPriorPDFReal_of_pos _ _ _ hj]
    simp only [ShrinkageLatent.withNu_ν, ShrinkageLatent.withNu_τ, ShrinkageLatent.withNu_ξ,
      ShrinkageLatent.withNu_lam, Function.update_self, C]
    ring
  simp_rw [hfac]
  exact (const_mul_div_integral_const_mul hC_pos.ne'
    (g := fun y ↦ gammaPDFReal (1 / 2) 1 y * gammaPDFReal (1 / 2) y (u.τ j))).trans
    (gammaPDFReal_half_mul_gammaPDFReal_half_div_integral (hu.2.1 j) hν)

/-- **Full conditional 4 ($\tau_j \mid \eta_j, \nu_j, \lambda \sim
\mathrm{GIG}(2\nu_j, \eta_j^2 / \lambda, 0)$ for $j \ge 2$)**: for $0 < \eta_j$, normalizing
`exactJointPosteriorKernel` in $\tau_j$ (`0 < (j : ℕ)`) yields
`gigPDFReal 0 (2 * u.ν j) ((η j) ^ 2 / u.lam) τ` for every $\tau \in \mathbb{R}$. -/
theorem conditionalPosterior_tau_pos {n : ℕ} [NeZero n] {γSq : ℝ} {r η : Fin n → ℝ}
    {u : ShrinkageLatent n} {j : Fin n} (hj : 0 < (j : ℕ)) (hη0 : Real.log γSq ≤ η 0)
    (hη : ∀ k : Fin n, 0 < (k : ℕ) → 0 ≤ η k) (hηj : 0 < η j) (hu : u.IsPos) (τ : ℝ) :
    exactJointPosteriorKernel γSq r η (u.withTau j τ) /
        (∫ y, exactJointPosteriorKernel γSq r η (u.withTau j y)) =
      gigPDFReal 0 (2 * u.ν j) ((η j) ^ 2 / u.lam) τ := by
  let C : ℝ := univariateResidualLikelihood η r *
    (∏ k ∈ Finset.univ.erase j, shrinkageStepPriorPDFReal γSq η u k) *
    (gammaPDFReal (1 / 2) u.ξ u.lam * gammaPDFReal (1 / 2) 1 u.ξ) *
    gammaPDFReal (1 / 2) 1 (u.ν j)
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (univariateResidualLikelihood_pos η r)
    (Finset.prod_pos fun k _ ↦ shrinkageStepPriorPDFReal_pos_of_valid hη0 hη hu k))
    (globalPriorFactor_pos hu)) (gammaPDFReal_pos_of_pos (by norm_num) one_pos (hu.1 j))
  have hfac : ∀ y : ℝ, exactJointPosteriorKernel γSq r η (u.withTau j y) =
      C * (TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * y).toNNReal (Set.Ici 0) (η j) *
        gammaPDFReal (1 / 2) (u.ν j) y) := fun y ↦ by
    rw [exactJointPosteriorKernel_def, shrinkagePriorPDFReal_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      prod_erase_withTau, shrinkageStepPriorPDFReal_of_pos _ _ _ hj]
    simp only [ShrinkageLatent.withTau_ν, ShrinkageLatent.withTau_τ, ShrinkageLatent.withTau_ξ,
      ShrinkageLatent.withTau_lam, Function.update_self, C]
    ring
  simp_rw [hfac]
  refine (const_mul_div_integral_const_mul hC_pos.ne'
    (g := fun y ↦ TauCeti.Probability.truncatedNormalPDFReal 0 (u.lam * y).toNNReal
      (Set.Ici 0) (η j) * gammaPDFReal (1 / 2) (u.ν j) y)).trans ?_
  simpa only [sub_self, sub_zero] using
    truncatedNormalPDFReal_mul_gammaPDFReal_div_integral
      (a := 1 / 2) (by norm_num) (hu.1 j) hu.2.2.2 hηj τ

/-- **Full conditional 5 ($\xi \mid \lambda \sim \mathrm{Ga}(1, 1 + \lambda)$)**: normalizing
`exactJointPosteriorKernel` in $\xi$ yields `gammaPDFReal 1 (1 + u.lam) ξ` for every $\xi > 0$. -/
theorem conditionalPosterior_xi {n : ℕ} [NeZero n] {γSq : ℝ} {r η : Fin n → ℝ}
    {u : ShrinkageLatent n} (hη0 : Real.log γSq ≤ η 0)
    (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos) {ξ : ℝ} (hξ : 0 < ξ) :
    exactJointPosteriorKernel γSq r η (u.withXi ξ) /
        (∫ y, exactJointPosteriorKernel γSq r η (u.withXi y)) =
      gammaPDFReal 1 (1 + u.lam) ξ := by
  let C : ℝ := univariateResidualLikelihood η r * ∏ k : Fin n, shrinkageStepPriorPDFReal γSq η u k
  have hC_pos : 0 < C := mul_pos (univariateResidualLikelihood_pos η r)
    (Finset.prod_pos fun k _ ↦ shrinkageStepPriorPDFReal_pos_of_valid hη0 hη hu k)
  have hstep_eq : ∀ y : ℝ, (∏ k : Fin n, shrinkageStepPriorPDFReal γSq η (u.withXi y) k) =
      ∏ k : Fin n, shrinkageStepPriorPDFReal γSq η u k :=
    fun y ↦ Finset.prod_congr rfl fun _ _ ↦ by simp [shrinkageStepPriorPDFReal_def]
  have hfac : ∀ y : ℝ, exactJointPosteriorKernel γSq r η (u.withXi y) =
      C * (gammaPDFReal (1 / 2) 1 y * gammaPDFReal (1 / 2) y u.lam) := fun y ↦ by
    rw [exactJointPosteriorKernel_def, shrinkagePriorPDFReal_def, hstep_eq]
    simp only [ShrinkageLatent.withXi_ξ, ShrinkageLatent.withXi_lam, C]
    ring
  simp_rw [hfac]
  exact (const_mul_div_integral_const_mul hC_pos.ne'
    (g := fun y ↦ gammaPDFReal (1 / 2) 1 y * gammaPDFReal (1 / 2) y u.lam)).trans
    (gammaPDFReal_half_mul_gammaPDFReal_half_div_integral hu.2.2.2 hξ)

/-- **Full conditional 6 ($\lambda \mid \eta, \tau, \xi \sim
\mathrm{GIG}\bigl(2\xi, \sum_{j=2}^n \eta_j^2 / \tau_j, \frac{-n + 2}{2}\bigr)$)**: when
$\sum_{j > 0} \eta_j^2 / \tau_j > 0$, normalizing `exactJointPosteriorKernel` in $\lambda$ yields
`gigPDFReal ((-(n : ℝ) + 2) / 2) (2 * u.ξ) (∑ j ∈ posFinIndexSet n, (η j) ^ 2 / u.τ j) lam` for
every `lam : ℝ`. -/
theorem conditionalPosterior_lam {n : ℕ} [NeZero n] {γSq : ℝ} {r η : Fin n → ℝ}
    {u : ShrinkageLatent n} (hη0 : Real.log γSq ≤ η 0)
    (hη : ∀ j : Fin n, 0 < (j : ℕ) → 0 ≤ η j) (hu : u.IsPos)
    (hsum : 0 < ∑ j ∈ posFinIndexSet n, (η j) ^ 2 / u.τ j) (lam : ℝ) :
    exactJointPosteriorKernel γSq r η (u.withLam lam) /
        (∫ y, exactJointPosteriorKernel γSq r η (u.withLam y)) =
      gigPDFReal ((-(n : ℝ) + 2) / 2) (2 * u.ξ)
        (∑ j ∈ posFinIndexSet n, (η j) ^ 2 / u.τ j) lam := by
  have hlocal_pos : ∀ j ∈ posFinIndexSet n,
      0 < gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j) :=
    fun j _ ↦ mul_pos (gammaPDFReal_pos_of_pos (by norm_num) (hu.1 j) (hu.2.1 j))
      (gammaPDFReal_pos_of_pos (by norm_num) one_pos (hu.1 j))
  let C : ℝ := univariateResidualLikelihood η r * shrinkageStepPriorPDFReal γSq η u 0 *
    (∏ j ∈ posFinIndexSet n,
      (gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j))) *
    gammaPDFReal (1 / 2) 1 u.ξ
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (univariateResidualLikelihood_pos η r)
    (shrinkageStepPriorPDFReal_pos_of_valid hη0 hη hu 0))
    (Finset.prod_pos hlocal_pos)) (gammaPDFReal_pos_of_pos (by norm_num) one_pos hu.2.2.1)
  have hfac : ∀ y : ℝ, exactJointPosteriorKernel γSq r η (u.withLam y) =
      C * truncatedNormalProdGammaKernel (posFinIndexSet n) u.τ η (1 / 2) u.ξ y := fun y ↦ by
    have h0_eq : shrinkageStepPriorPDFReal γSq η (u.withLam y) 0 =
        shrinkageStepPriorPDFReal γSq η u 0 := by simp [shrinkageStepPriorPDFReal_zero]
    have hpos_prod : (∏ j ∈ posFinIndexSet n, shrinkageStepPriorPDFReal γSq η (u.withLam y) j) =
        (∏ j ∈ posFinIndexSet n, TauCeti.Probability.truncatedNormalPDFReal 0
          (y * u.τ j).toNNReal (Set.Ici 0) (η j)) *
        (∏ j ∈ posFinIndexSet n,
          (gammaPDFReal (1 / 2) (u.ν j) (u.τ j) * gammaPDFReal (1 / 2) 1 (u.ν j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [shrinkageStepPriorPDFReal_of_pos _ _ _ (mem_posFinIndexSet.mp hj)]
      simp only [ShrinkageLatent.withLam_ν, ShrinkageLatent.withLam_τ, ShrinkageLatent.withLam_lam]
      ring
    rw [exactJointPosteriorKernel_def, shrinkagePriorPDFReal_def,
      prod_fin_eq_zero_mul_posFinIndexSet, h0_eq, hpos_prod, truncatedNormalProdGammaKernel]
    simp only [ShrinkageLatent.withLam_ξ, ShrinkageLatent.withLam_lam, C]
    ring
  simp_rw [hfac]
  refine (const_mul_div_integral_const_mul hC_pos.ne').trans ?_
  have hconj := truncatedNormalProdGammaKernel_div_integral
    (s := posFinIndexSet n) (τ := u.τ) (η := η) (a := 1 / 2) (ξ := u.ξ)
    (fun j _ ↦ hu.2.1 j) (fun j hj ↦ hη j (mem_posFinIndexSet.mp hj)) hsum
    (by norm_num) hu.2.2.1 lam
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hindex : (1 / 2 : ℝ) - ((posFinIndexSet n).card : ℝ) / 2 = (-(n : ℝ) + 2) / 2 := by
    rw [card_posFinIndexSet, Nat.cast_sub hn_pos, Nat.cast_one]
    ring
  rwa [hindex] at hconj

/-- Exact agreement between `gigPDFReal p a b x` and the source paper's displayed GIG density
formula $(a / b)^{p / 2} / (2 K_p(\sqrt{ab})) \cdot x^{p - 1} \exp(-(a x + b / x)/2)$ for
$a > 0$, $b > 0$, and $x > 0$. -/
theorem gigPDFReal_eq_paperFormula (p : ℝ) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    gigPDFReal p a b x =
      (a / b) ^ (p / 2) / (2 * Real.besselK p (Real.sqrt (a * b))) *
        x ^ (p - 1) * Real.exp (-(a * x + b / x) / 2) := by
  have hK : Real.besselK p (Real.sqrt (a * b)) ≠ 0 :=
    (Real.besselK_pos p (Real.sqrt_pos.mpr (mul_pos ha hb))).ne'
  have hab : 0 < a / b := div_pos ha hb
  have hpow : (b / a) ^ (p / 2) = ((a / b) ^ (p / 2))⁻¹ := by
    rw [← inv_div, Real.inv_rpow hab.le]
  rw [gigPDFReal_of_pos p ha hb hx, gigNormConst_def, hpow]
  field_simp [hK, (Real.rpow_pos_of_pos hab (p / 2)).ne']

end FullConditionalPosteriors

/-! ### 5. Small-`b` GIG limit, Erratum 3 counterexample, and Footnote 2 independent MH -/

section SmallBLimitAndIndepMH

/-- Pointwise small-$b$ Gamma limit of the GIG density: for $0 < p$, $0 < a$, and $0 < x$,
`gigPDFReal p a b x` converges as $b \to 0^+$ to `gammaPDFReal p (a / 2) x`. -/
theorem tendsto_gigPDFReal_small_b_gammaPDFReal {p a x : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hx : 0 < x) :
    Filter.Tendsto (fun b ↦ gigPDFReal p a b x) (𝓝[>] 0) (𝓝 (gammaPDFReal p (a / 2) x)) :=
  tendsto_gigPDFReal_nhdsGT_zero hp ha hx

/-- $L^1(\mathbb{R})$ small-$b$ Gamma limit of the GIG density: for $0 < p$ and $0 < a$,
`∫ x, |gigPDFReal p a b x - gammaPDFReal p (a / 2) x| → 0` as $b \to 0^+$. -/
theorem tendsto_L1_gigPDFReal_small_b_gammaPDFReal {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    Filter.Tendsto (fun b ↦ ∫ x, |gigPDFReal p a b x - gammaPDFReal p (a / 2) x|)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_abs_gigPDFReal_sub_gammaPDFReal hp ha

/-- Counterexample at genuine positive parameters $p = \tfrac{1}{2}$, $a = 2$, $x = 1$: as
$b \to 0^+$, `gigPDFReal (1 / 2) 2 b 1` converges to `gammaPDFReal (1 / 2) 1 1` (since
$a / 2 = 1$), whereas both `gammaPDFReal 2 (1 / 2) 1` (printed in Remark 4, line 408) and
`gammaPDFReal (1 / 2) 2 1` (printed in Footnote 2, line 409) are strictly unequal to the limit. -/
theorem gig_small_b_limit_ne_displayed_gamma :
    Filter.Tendsto (fun b ↦ gigPDFReal (1 / 2) 2 b 1) (𝓝[>] 0)
        (𝓝 (gammaPDFReal (1 / 2) 1 1)) ∧
      gammaPDFReal (1 / 2) 1 1 ≠ gammaPDFReal 2 (1 / 2) 1 ∧
      gammaPDFReal (1 / 2) 1 1 ≠ gammaPDFReal (1 / 2) 2 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    simpa only [h22] using
      tendsto_gigPDFReal_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2) two_pos one_pos
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one,
      TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one]
    simp only [Real.one_rpow, mul_one, Real.Gamma_one_half_eq,
      show Real.Gamma 2 = 1 by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one], div_one]
    intro heq
    have h4 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
    rw [h4] at heq
    have hexp : Real.exp (-1 : ℝ) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add]; norm_num
    rw [hexp] at heq
    have hcancel := mul_right_cancel₀ (Real.exp_ne_zero (-(1 / 2 : ℝ))) (by
      calc 1 / Real.sqrt Real.pi * Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ))
          = 1 / Real.sqrt Real.pi * (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ))) := by ring
        _ = 1 / 4 * Real.exp (-(1 / 2 : ℝ)) := heq)
    have hsqrt_lt : Real.sqrt Real.pi < 2 := by
      calc Real.sqrt Real.pi < Real.sqrt 4 := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hinv_gt : 1 / 2 < 1 / Real.sqrt Real.pi :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr Real.pi_pos) hsqrt_lt
    have hexp_gt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (x := -(1 / 2 : ℝ)) (by norm_num)]
    have hprod_gt : (1 / 4 : ℝ) < 1 / Real.sqrt Real.pi * Real.exp (-(1 / 2 : ℝ)) := by
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
    linarith
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one,
      TauCeti.Probability.gammaPDFReal_of_nonneg zero_le_one]
    simp only [Real.one_rpow, mul_one]
    intro heq
    have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hexp2] at heq
    have h1 : (1 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-1) := by
      have hc : (1 / Real.Gamma (1 / 2) * Real.exp (-1 : ℝ)) ≠ 0 := by positivity
      apply mul_left_cancel₀ hc
      calc (1 / Real.Gamma (1 / 2) * Real.exp (-1 : ℝ)) * 1
          = 1 / Real.Gamma (1 / 2) * Real.exp (-1 : ℝ) := mul_one _
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
              (Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ)) := heq
        _ = (1 / Real.Gamma (1 / 2) * Real.exp (-1 : ℝ)) *
              ((2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-1)) := by ring
    rw [← Real.sqrt_eq_rpow] at h1
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
    have hmul : Real.sqrt 2 = Real.exp 1 := by
      calc Real.sqrt 2 = Real.sqrt 2 * (Real.exp (-1) * Real.exp 1) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = (Real.sqrt 2 * Real.exp (-1)) * Real.exp 1 := by ring
        _ = 1 * Real.exp 1 := by rw [← h1]
        _ = Real.exp 1 := one_mul _
    linarith

/-- State-independent proposal transition density $q(x^{\mathrm{old}}, x^{\mathrm{new}}) =
\mathrm{Ga}(x^{\mathrm{new}} \mid p, a)$ used in Footnote 2's independent Metropolis–Hastings step
for $\mathrm{GIG}(a, b, p)$. -/
def gigIndepMHProposal (p a : ℝ) (_xOld xNew : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaPDFReal p a xNew)

theorem gigIndepMHProposal_def (p a xOld xNew : ℝ) :
    gigIndepMHProposal p a xOld xNew = ENNReal.ofReal (gammaPDFReal p a xNew) := rfl

@[simp, grind =]
theorem gigIndepMHProposal_apply (p a xOld xNew : ℝ) :
    gigIndepMHProposal p a xOld xNew = ENNReal.ofReal (gammaPDFReal p a xNew) := rfl

private lemma measurable_uncurry_gigIndepMHProposal (p a : ℝ) :
    Measurable (Function.uncurry (gigIndepMHProposal p a)) :=
  ((measurable_gammaPDFReal p a).comp measurable_snd).ennreal_ofReal

/-- Independent Metropolis–Hastings Markov transition kernel on `ℝ` targeting `gigMeasure p a b`
with independent `Gamma(p, a)` proposal density (`Bayes_v1.tex`, Footnote 2, lines 409–413). -/
def gigIndepMHKernel (p a b : ℝ) : Kernel ℝ ℝ :=
  mhKernel volume (gigPDF p a b) (gigIndepMHProposal p a)

theorem gigIndepMHKernel_def (p a b : ℝ) :
    gigIndepMHKernel p a b = mhKernel volume (gigPDF p a b) (gigIndepMHProposal p a) := rfl

/-- Exact Footnote 2 acceptance-probability identity (`Bayes_v1.tex`, line 411): for $p > 0$,
$a > 0$, $b > 0$, and positive states $x^{\mathrm{old}}, x^{\mathrm{new}} > 0$, the
Metropolis–Hastings acceptance probability from $x^{\mathrm{old}}$ to $x^{\mathrm{new}}$ equals
$\min\{1, (\mathrm{GIG}(x^{\mathrm{new}} \mid a, b, p)\,\mathrm{Ga}(x^{\mathrm{old}} \mid p, a)) /
(\mathrm{GIG}(x^{\mathrm{old}} \mid a, b, p)\,\mathrm{Ga}(x^{\mathrm{new}} \mid p, a))\}$. -/
theorem mhAcceptProb_gigIndepMH_eq_ofReal_min {p a b xOld xNew : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hxOld : 0 < xOld) (hxNew : 0 < xNew) :
    mhAcceptProb (gigPDF p a b) (gigIndepMHProposal p a) xOld xNew =
      ENNReal.ofReal (min 1
        ((gigPDFReal p a b xNew * gammaPDFReal p a xOld) /
          (gigPDFReal p a b xOld * gammaPDFReal p a xNew))) := by
  have hgOld : 0 < gigPDFReal p a b xOld := gigPDFReal_pos p ha hb hxOld
  have hgNew : 0 < gigPDFReal p a b xNew := gigPDFReal_pos p ha hb hxNew
  have hgamOld : 0 < gammaPDFReal p a xOld := gammaPDFReal_pos_of_pos hp ha hxOld
  have hgamNew : 0 < gammaPDFReal p a xNew := gammaPDFReal_pos_of_pos hp ha hxNew
  have hden_pos : 0 < gigPDFReal p a b xOld * gammaPDFReal p a xNew := mul_pos hgOld hgamNew
  have htoReal := mhAcceptProb_ofReal_toReal (q := fun _ y ↦ gammaPDFReal p a y)
    hgOld.le hgNew.le hgamNew.le hgamOld.le
  split_ifs at htoReal with h0
  · exact False.elim (hden_pos.ne' h0)
  · have hne_top : mhAcceptProb (gigPDF p a b) (gigIndepMHProposal p a) xOld xNew ≠ ⊤ :=
      mhAcceptProb_ne_top _ _ _ _
    rw [← ENNReal.ofReal_toReal hne_top]
    exact congrArg ENNReal.ofReal htoReal

/-- For $0 < p$ and $0 < a$, `gigIndepMHKernel p a b` is a Markov transition kernel on `ℝ`. -/
theorem isMarkovKernel_gigIndepMHKernel {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) :
    IsMarkovKernel (gigIndepMHKernel p a b) := by
  rw [gigIndepMHKernel_def]
  refine isMarkovKernel_mhKernel volume (measurable_gigPDF p a b)
    (measurable_uncurry_gigIndepMHProposal p a) fun _ ↦ ?_
  simpa only [gigIndepMHProposal_apply, gammaPDF] using lintegral_gammaPDF_eq_one hp ha

/-- Detailed balance (`Kernel.IsReversible`) of Footnote 2's independent Metropolis–Hastings kernel
`gigIndepMHKernel p a b` with respect to `gigMeasure p a b`. -/
theorem isReversible_gigIndepMHKernel (p a b : ℝ) :
    (gigIndepMHKernel p a b).IsReversible (gigMeasure p a b) := by
  rw [gigIndepMHKernel_def, gigMeasure_eq_withDensity]
  exact isReversible_mhKernel volume (measurable_gigPDF p a b)
    (measurable_uncurry_gigIndepMHProposal p a)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`Kernel.Invariant`) of `gigMeasure p a b` under Footnote 2's independent
Metropolis–Hastings kernel `gigIndepMHKernel p a b` for all $0 < p$ and $0 < a$ (including all
$0 < b$). -/
theorem invariant_gigIndepMHKernel {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (b : ℝ) :
    (gigIndepMHKernel p a b).Invariant (gigMeasure p a b) := by
  rw [gigIndepMHKernel_def, gigMeasure_eq_withDensity]
  refine invariant_mhKernel volume (measurable_gigPDF p a b)
    (measurable_uncurry_gigIndepMHProposal p a)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top) fun _ ↦ ?_
  simpa only [gigIndepMHProposal_apply, gammaPDF] using lintegral_gammaPDF_eq_one hp ha

/-- Joint intended-domain non-vacuity witness on $n = 3$ strictly increasing residual variances:
instantiates `ShrinkageLatent 3` on positive non-constant parameters (`u.IsPos`), verifies the
strictly increasing variance trajectory $\gamma^2 < \sigma_0^2 < \sigma_1^2 < \sigma_2^2$, positive
Jacobian determinant, strict positivity of `exactJointPosteriorKernel`, and all six normalized
Gamma and GIG full conditional posterior densities simultaneously. -/
theorem exists_shrinkagePrior_gibbs_witness :
    ∃ (γSq : ℝ) (r η : Fin 3 → ℝ) (u : ShrinkageLatent 3),
      0 < γSq ∧
      Real.log γSq < η 0 ∧
      (∀ j : Fin 3, 0 < (j : ℕ) → 0 < η j) ∧
      StrictMono (etaToVariance η) ∧
      (∀ i : Fin 3, γSq < etaToVariance η i) ∧
      u.IsPos ∧
      0 < (etaToVarianceJacobianMatrix η).det ∧
      0 < exactJointPosteriorKernel γSq r η u ∧
      exactJointPosteriorKernel γSq r η (u.withNu 0 1) /
          (∫ y, exactJointPosteriorKernel γSq r η (u.withNu 0 y)) =
        gammaPDFReal (3 / 2) (1 + u.τ 0) 1 ∧
      exactJointPosteriorKernel γSq r η (u.withTau 0 1) /
          (∫ y, exactJointPosteriorKernel γSq r η (u.withTau 0 y)) =
        gigPDFReal (1 / 2) (2 * u.ν 0) ((η 0 - Real.log γSq) ^ 2) 1 ∧
      exactJointPosteriorKernel γSq r η (u.withNu 1 1) /
          (∫ y, exactJointPosteriorKernel γSq r η (u.withNu 1 y)) =
        gammaPDFReal 1 (1 + u.τ 1) 1 ∧
      exactJointPosteriorKernel γSq r η (u.withTau 1 1) /
          (∫ y, exactJointPosteriorKernel γSq r η (u.withTau 1 y)) =
        gigPDFReal 0 (2 * u.ν 1) ((η 1) ^ 2 / u.lam) 1 ∧
      exactJointPosteriorKernel γSq r η (u.withXi 1) /
          (∫ y, exactJointPosteriorKernel γSq r η (u.withXi y)) =
        gammaPDFReal 1 (1 + u.lam) 1 ∧
      exactJointPosteriorKernel γSq r η (u.withLam 1) /
          (∫ y, exactJointPosteriorKernel γSq r η (u.withLam y)) =
        gigPDFReal (-1 / 2) (2 * u.ξ) (∑ j ∈ posFinIndexSet 3, (η j) ^ 2 / u.τ j) 1 := by
  let γSq : ℝ := 1
  let r : Fin 3 → ℝ := ![1 / 2, -1, 3 / 2]
  let η : Fin 3 → ℝ := ![1, 1 / 2, 1]
  let u : ShrinkageLatent 3 :=
    { ν := ![1, 2, 3]
      τ := ![1 / 2, 1, 2]
      ξ := 1
      lam := 2 }
  have hγ : 0 < γSq := one_pos
  have hη0_lt : Real.log γSq < η 0 := by simp [γSq, η]
  have hη_pos : ∀ j : Fin 3, 0 < (j : ℕ) → 0 < η j := fun j hj ↦ by
    fin_cases j
    · simp at hj
    · norm_num [η]
    · norm_num [η]
  have hη_nonneg : ∀ j : Fin 3, 0 < (j : ℕ) → 0 ≤ η j := fun j hj ↦ (hη_pos j hj).le
  have hstep : ∀ i : Fin 3, (hi : i.val + 1 < 3) →
      etaToVariance η i < etaToVariance η ⟨i.val + 1, hi⟩ := by
    intro i hi
    let iSucc : Fin 3 := ⟨i.val + 1, hi⟩
    change etaToVariance η i < etaToVariance η iSucc
    have hne : (iSucc : ℕ) ≠ 0 := Nat.succ_ne_zero i.val
    have hprev : (⟨(iSucc : ℕ) - 1, by omega⟩ : Fin 3) = i := by ext; simp [iSucc]
    rw [etaToVariance_apply, etaToVariance_apply, Real.exp_lt_exp,
      sum_Iic_split_pred η iSucc hne, hprev]
    linarith [hη_pos iSucc (Nat.succ_pos i.val)]
  have hstrict : StrictMono (etaToVariance η) := by
    have h01 : etaToVariance η 0 < etaToVariance η 1 := hstep 0 (by omega)
    have h12 : etaToVariance η 1 < etaToVariance η 2 := hstep 1 (by omega)
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact h01
    · exact h01.trans h12
    · exact h12
  have hu : u.IsPos := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, by norm_num [u], by norm_num [u]⟩
    · fin_cases i <;> norm_num [u]
    · fin_cases i <;> norm_num [u]
  have hγ_lt : ∀ i : Fin 3, γSq < etaToVariance η i := fun i ↦ by
    have h0 : γSq < etaToVariance η 0 := by
      rw [etaToVariance_zero]
      simp [γSq, η]
    rcases eq_or_ne i 0 with rfl | hne
    · exact h0
    · exact h0.trans (hstrict (Fin.pos_iff_ne_zero.mpr hne))
  have hdet_pos : 0 < (etaToVarianceJacobianMatrix η).det := by
    rw [det_etaToVarianceJacobianMatrix]
    exact Finset.prod_pos fun i _ ↦ etaToVariance_pos η i
  have hker_pos : 0 < exactJointPosteriorKernel γSq r η u :=
    mul_pos (univariateResidualLikelihood_pos η r)
      (mul_pos (Finset.prod_pos fun k _ ↦
        shrinkageStepPriorPDFReal_pos_of_valid hη0_lt.le hη_nonneg hu k)
        (globalPriorFactor_pos hu))
  have hsum_pos : 0 < ∑ j ∈ posFinIndexSet 3, (η j) ^ 2 / u.τ j :=
    Finset.sum_pos (fun j hj ↦ div_pos (sq_pos_of_pos (hη_pos j (mem_posFinIndexSet.mp hj)))
      (hu.2.1 j)) ⟨1, by simp⟩
  have hlam_cond := conditionalPosterior_lam (r := r) hη0_lt.le hη_nonneg hu hsum_pos 1
  have hidx : (-(3 : ℕ) + (2 : ℝ)) / 2 = -1 / 2 := by norm_num
  rw [hidx] at hlam_cond
  exact ⟨γSq, r, η, u, hγ, hη0_lt, hη_pos, hstrict, hγ_lt, hu, hdet_pos, hker_pos,
    conditionalPosterior_nu_zero hη0_lt.le hη_nonneg hu one_pos,
    conditionalPosterior_tau_zero hη0_lt hη_nonneg hu 1,
    conditionalPosterior_nu_pos (j := 1) (by decide) hη0_lt.le hη_nonneg hu one_pos,
    conditionalPosterior_tau_pos (j := 1) (by decide) hη0_lt.le hη_nonneg
      (hη_pos 1 (by decide)) hu 1,
    conditionalPosterior_xi hη0_lt.le hη_nonneg hu one_pos,
    hlam_cond⟩

end SmallBLimitAndIndepMH

end Papers.arxiv_2411_08338

end
