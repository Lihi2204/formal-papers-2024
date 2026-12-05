module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, Hillary Fairbanks,
   "Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models",
   arXiv:2405.11179 (v1), https://arxiv.org/abs/2405.11179. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multilevel MCMC Expectations, Integrated Autocorrelation Time, and Effective Sample Allocation

This module formalizes the multilevel expectation decomposition, coupled two-level difference
estimators, empirical autocorrelation and integrated autocorrelation time (IACT), effective
subsampling costs, and the Lagrangian KKT and global constrained optimality theory for effective
sample allocation in `arXiv:2405.11179v1` under standard Lean axioms:

1. **Multilevel posterior expectations and two-level coupled estimators**:
   telescoping of posterior expectations across distinct level posterior measures $\pi_\ell$ on
   level state spaces $Z_\ell$, factorization and non-adjacent-level perturbation invariance of
   the two-level difference $Y_\ell(\zeta_\ell, \zeta_{\ell-1}) = Q_\ell(\zeta_\ell) -
   Q_{\ell-1}(\zeta_{\ell-1})$, unbiasedness and variance reduction under arbitrary joint
   couplings $\mu_{\mathrm{joint}}$ of $(\pi_\ell, \pi_{\ell-1})$, and bridges to
   `ProbabilityTheory.mcSampleMean`, `ProbabilityTheory.mlmcLevelDiff`, and
   `ProbabilityTheory.randomMLMCEstimator`.
2. **Empirical normalized autocorrelation and integrated autocorrelation time**:
   the lag-$\tau$ normalized autocorrelation estimator $\widehat{\rho}_Q(\tau)$ with lag-$0$
   unit normalization, translation invariance, and homogeneous scale invariance, together with
   the integrated autocorrelation time estimator $\widehat{\tau} = 1 + 2\sum_{\tau=1}^M
   \widehat{\rho}_Q(\tau)$, baseline identities, monotonicity, and lower bound $\widehat{\tau} \ge
   1$ under nonnegative autocorrelations.
3. **Effective sample cost and Lagrangian sample-size optimization**:
   the coarse-level subsampling rate $T_i = \prod_{j=0}^i \lceil \tau_j \rceil_+$, the effective
   per-sample cost $\overline{C}_\ell = \lceil \tau_\ell \rceil_+(C_\ell + \sum_{i=1}^{\ell-1}
   T_i C_i)$, the constrained variance-minimization Lagrangian $\mathbb{L}$, exact partial
   derivatives with respect to $N_\ell$ and $\lambda$, the stationarity equivalence
   $N_\ell = \sqrt{\lambda \sigma_\ell^2 / \overline{C}_\ell}$, the binding primal-feasibility
   multiplier formula $\sqrt{\lambda} = \frac{2}{\varepsilon^2}\sum_{k=0}^L
   \sqrt{\sigma_k^2 \overline{C}_k}$, uniqueness of the positive KKT stationary point, bridge to
   `ProbabilityTheory.mlmcOptimalSampleReal`, global cost optimality, sample-size decay under
   variance-to-cost decay, and a concrete four-level hierarchy instantiation.

## Main declarations

- `Papers.arxiv_2405_11179.coupledLevelDiff`,
  `Papers.arxiv_2405_11179.levelDiffEstimator`,
  `Papers.arxiv_2405_11179.mlmc_posterior_expectation_telescoping`,
  `Papers.arxiv_2405_11179.mlmcLevelDiff_tower_eq_coupledLevelDiff`,
  `Papers.arxiv_2405_11179.mlmcLevelDiff_tower_update_other_eq`,
  `Papers.arxiv_2405_11179.integral_coupledLevelDiff_of_isCoupling`,
  `Papers.arxiv_2405_11179.variance_coupledLevelDiff_of_isCoupling`,
  `Papers.arxiv_2405_11179.integral_levelDiffEstimator_of_isCoupling`,
  `Papers.arxiv_2405_11179.variance_levelDiffEstimator_of_isCoupling`,
  `Papers.arxiv_2405_11179.integral_randomMLMCEstimator_posterior_eq`
- `Papers.arxiv_2405_11179.empiricalAutocorrelation`,
  `Papers.arxiv_2405_11179.empiricalAutocorrelation_zero_full_eq_one`,
  `Papers.arxiv_2405_11179.empiricalAutocorrelation_add_const`,
  `Papers.arxiv_2405_11179.empiricalAutocorrelation_const_mul`,
  `Papers.arxiv_2405_11179.empiricalIACT`,
  `Papers.arxiv_2405_11179.one_le_empiricalIACT`
- `Papers.arxiv_2405_11179.effectiveSubsamplingRate`,
  `Papers.arxiv_2405_11179.effectiveLevelCost`,
  `Papers.arxiv_2405_11179.neffLagrangian`,
  `Papers.arxiv_2405_11179.hasDerivAt_neffLagrangian_update`,
  `Papers.arxiv_2405_11179.neff_stationarity_iff`,
  `Papers.arxiv_2405_11179.neff_primalFeasibility_sqrt_lam_iff`,
  `Papers.arxiv_2405_11179.effectiveSampleSizeReal`,
  `Papers.arxiv_2405_11179.effectiveSampleSizeCount`,
  `Papers.arxiv_2405_11179.optimalNeffMultiplier`,
  `Papers.arxiv_2405_11179.effectiveSampleSizeReal_eq_mlmcOptimalSampleReal`,
  `Papers.arxiv_2405_11179.neff_kkt_stationary_iff`,
  `Papers.arxiv_2405_11179.sum_div_effectiveSampleSizeReal_eq`,
  `Papers.arxiv_2405_11179.sum_cost_effectiveSampleSizeReal_le`,
  `Papers.arxiv_2405_11179.effectiveSampleSizeReal_lt_of_variance_decay`,
  `Papers.arxiv_2405_11179.fourLevel_hierarchy_nonvacuity`

## Source correspondence

- `main.tex` (`arXiv:2405.11179v1`), `\label{subsec:MCMC:ML}`
  (Section 2.2, lines 623–646):
  - Posterior mean and MC sample average (`ProbabilityTheory.mcSampleMean`).
  - `\label{ML:Expectation}` (eq. 10, line 633):
    `mlmc_posterior_expectation_telescoping`, `sum_mlmcLevelDiff_succ_eq`,
    `integral_mlmcLevelDiff_succ_eq`.
  - `\label{ML:Y}` (eq. 11, lines 637–641):
    `coupledLevelDiff`, `levelDiffEstimator`, `integral_coupledLevelDiff_of_isCoupling`,
    `variance_coupledLevelDiff_of_isCoupling`, `integral_levelDiffEstimator_of_isCoupling`,
    `variance_levelDiffEstimator_of_isCoupling`, `integral_randomMLMCEstimator_posterior_eq`,
    `variance_randomMLMCEstimator_posterior_eq`.
  - `\label{EffectiveSampleSize}` (eq. 12, lines 643–645):
    `effectiveSampleSizeReal`, `effectiveSampleSizeCount`,
    `effectiveSampleSizeReal_eq_mlmcOptimalSampleReal`,
    `effectiveSampleSizeReal_lt_of_ratio_lt`, `effectiveSampleSizeReal_lt_of_variance_decay`.
- Remark 4 (lines 923–925):
  `mlmcLevelDiff_tower_eq_coupledLevelDiff`, `mlmcLevelDiff_tower_congr_adjacent`,
  `mlmcLevelDiff_tower_update_other_eq`.
- Appendix A.1 (lines 949–961):
  - `\label{IACT}` (eq. 23, line 954): `empiricalIACT`, `empiricalIACT_zero`,
    `empiricalIACT_zero_autocorr`, `empiricalIACT_mono`, `one_le_empiricalIACT`.
  - `\label{NormAutoCorr}` (eq. 24, line 958): `empiricalAutocorrelation`,
    `empiricalAutocorrelation_zero_full_eq_one`, `empiricalAutocorrelation_add_const`,
    `empiricalAutocorrelation_const_mul`.
- `\label{Appen:NEffective}` (Appendix A.2, lines 964–997) &
  Section 4:
  - `\label{EffecCost}` (eq. 25, lines 969–971): `effectiveSubsamplingRate`, `effectiveLevelCost`,
    `effectiveLevelCost_zero`, `effectiveLevelCost_one`, `effectiveLevelCost_pos`.
  - `\label{Neff:OptimProbl}` & Lagrangian $\mathbb{L}$ (eq. 26 & line 982):
    `neffLagrangian`, `neffLagrangian_eq_mlmc`, `sum_div_effectiveSampleSizeReal_eq`,
    `sum_cost_effectiveSampleSizeReal_eq`, `sum_cost_effectiveSampleSizeReal_le`.
  - `\label{Neff:Stationarity}` (eq. 27, line 986):
    `hasDerivAt_neffLagrangian_update`, `deriv_neffLagrangian_update`, `neff_stationarity_iff`.
  - `\label{Neff:PrimalFeasibility}` & multiplier derivation (eq. 28 & lines 994–996):
    `hasDerivAt_neffLagrangian_lam`, `sigma_div_stationary_eq_sqrt`,
    `neff_primalFeasibility_sqrt_lam_iff`, `optimalNeffMultiplier`, `neff_kkt_stationary_iff`,
    `fourLevel_hierarchy_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11179

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Multilevel Posterior Expectations and Two-Level Coupled Difference Estimators -/

section MultilevelExpectations

/-- The coupled two-level quantity-of-interest difference
$Y(\zeta_{\mathrm{fine}}, \zeta_{\mathrm{coarse}}) =
Q_{\mathrm{fine}}(\zeta_{\mathrm{fine}}) - Q_{\mathrm{coarse}}(\zeta_{\mathrm{coarse}})$
on a product of fine and coarse level state spaces. -/
def coupledLevelDiff {Z₁ Z₀ : Type*} (Q₁ : Z₁ → ℝ) (Q₀ : Z₀ → ℝ) : Z₁ × Z₀ → ℝ :=
  fun p ↦ Q₁ p.1 - Q₀ p.2

lemma coupledLevelDiff_def {Z₁ Z₀ : Type*} (Q₁ : Z₁ → ℝ) (Q₀ : Z₀ → ℝ) :
    coupledLevelDiff Q₁ Q₀ = fun p ↦ Q₁ p.1 - Q₀ p.2 := by rfl

@[simp, grind =]
lemma coupledLevelDiff_apply {Z₁ Z₀ : Type*} (Q₁ : Z₁ → ℝ) (Q₀ : Z₀ → ℝ) (p : Z₁ × Z₀) :
    coupledLevelDiff Q₁ Q₀ p = Q₁ p.1 - Q₀ p.2 := by rfl

/-- The $N_\ell$-sample empirical level-difference estimator
$\widehat{Y}_\ell^{N_\ell} = N_\ell^{-1} \sum_{i=0}^{N_\ell - 1}
(Q_{\mathrm{fine}}(\zeta_{\mathrm{fine}}^{(i)}) -
Q_{\mathrm{coarse}}(\zeta_{\mathrm{coarse}}^{(i)}))$. -/
noncomputable def levelDiffEstimator {Z₁ Z₀ : Type*}
    (N_ℓ : ℕ) (Q₁ : Z₁ → ℝ) (Q₀ : Z₀ → ℝ) (ζ₁ : ℕ → Z₁) (ζ₀ : ℕ → Z₀) : ℝ :=
  mcSampleMean N_ℓ (fun i ↦ coupledLevelDiff Q₁ Q₀ (ζ₁ i, ζ₀ i))

lemma levelDiffEstimator_def {Z₁ Z₀ : Type*}
    (N_ℓ : ℕ) (Q₁ : Z₁ → ℝ) (Q₀ : Z₀ → ℝ) (ζ₁ : ℕ → Z₁) (ζ₀ : ℕ → Z₀) :
    levelDiffEstimator N_ℓ Q₁ Q₀ ζ₁ ζ₀ =
      mcSampleMean N_ℓ (fun i ↦ coupledLevelDiff Q₁ Q₀ (ζ₁ i, ζ₀ i)) := by rfl

@[simp, grind =]
lemma levelDiffEstimator_apply {Z₁ Z₀ : Type*}
    (N_ℓ : ℕ) (Q₁ : Z₁ → ℝ) (Q₀ : Z₀ → ℝ) (ζ₁ : ℕ → Z₁) (ζ₀ : ℕ → Z₀) :
    levelDiffEstimator N_ℓ Q₁ Q₀ ζ₁ ζ₀ =
      (N_ℓ : ℝ)⁻¹ * ∑ i ∈ range N_ℓ, (Q₁ (ζ₁ i) - Q₀ (ζ₀ i)) := by rfl

/-- The empirical level-difference estimator equals the difference of the fine and coarse
Monte Carlo sample averages. -/
theorem levelDiffEstimator_eq_sub_mcSampleMean {Z₁ Z₀ : Type*}
    (N_ℓ : ℕ) (Q₁ : Z₁ → ℝ) (Q₀ : Z₀ → ℝ) (ζ₁ : ℕ → Z₁) (ζ₀ : ℕ → Z₀) :
    levelDiffEstimator N_ℓ Q₁ Q₀ ζ₁ ζ₀ =
      mcSampleMean N_ℓ (fun i ↦ Q₁ (ζ₁ i)) - mcSampleMean N_ℓ (fun i ↦ Q₀ (ζ₀ i)) := by
  rw [levelDiffEstimator_def]
  simpa only [coupledLevelDiff_apply] using
    mcSampleMean_sub N_ℓ (fun i ↦ Q₁ (ζ₁ i)) (fun i ↦ Q₀ (ζ₀ i))

/-- Multilevel posterior expectation telescoping across distinct level state spaces $Z_\ell$ and
level posterior measures $\pi_\ell$: for every finest level index $L \in \mathbb{N}$,
$\mathbb{E}_{\pi_L}[Q_L] = \mathbb{E}_{\pi_0}[Q_0] +
\sum_{\ell=1}^L (\mathbb{E}_{\pi_\ell}[Q_\ell] - \mathbb{E}_{\pi_{\ell-1}}[Q_{\ell-1}])$. -/
theorem mlmc_posterior_expectation_telescoping {Z : ℕ → Type*}
    [∀ ℓ, MeasurableSpace (Z ℓ)] (π : ∀ ℓ, Measure (Z ℓ)) (Q : ∀ ℓ, Z ℓ → ℝ) (L : ℕ) :
    ∫ ζ, Q L ζ ∂(π L) =
      (∫ ζ, Q 0 ζ ∂(π 0)) +
        ∑ ℓ ∈ Icc 1 L, ((∫ ζ, Q ℓ ζ ∂(π ℓ)) - ∫ ζ, Q (ℓ - 1) ζ ∂(π (ℓ - 1))) := by
  induction L with
  | zero => simp
  | succ m ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, sum_insert hnotmem, Nat.add_sub_cancel]
    linarith [ih]

/-- Pointwise $(L + 1)$-level telescoping bridge to `ProbabilityTheory.mlmcLevelDiff` over
levels $\{0, \dots, L\}$. -/
theorem sum_mlmcLevelDiff_succ_eq {Ω : Type*} (qHat : ℕ → Ω → ℝ) (L : ℕ) (ω : Ω) :
    ∑ ℓ ∈ range (L + 1), mlmcLevelDiff qHat ℓ ω = qHat L ω := by
  simpa using sum_mlmcLevelDiff_eq qHat (L := L + 1) (by omega) ω

/-- Measure-theoretic $(L + 1)$-level Bochner expectation telescoping on a common space
$(\Omega, \mu)$ bridging `ProbabilityTheory.integral_sum_mlmcLevelDiff_eq` to
$\{1, \dots, L\}$. -/
theorem integral_mlmcLevelDiff_succ_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {qHat : ℕ → Ω → ℝ} {L : ℕ} (hint : ∀ ℓ ≤ L, Integrable (qHat ℓ) μ) :
    ∫ ω, qHat L ω ∂μ =
      (∫ ω, qHat 0 ω ∂μ) + ∑ ℓ ∈ Icc 1 L, ∫ ω, (qHat ℓ ω - qHat (ℓ - 1) ω) ∂μ := by
  have hint' : ∀ ℓ < L + 1, Integrable (qHat ℓ) μ := fun ℓ hℓ ↦ hint ℓ (by omega)
  have h := integral_mlmcLevelDiff_telescoping (L := L + 1) (by omega) hint'
  have hIco : Ico 1 (L + 1) = Icc 1 L := rfl
  simpa [hIco] using h

/-- For any positive level $\ell \ge 1$ and full-hierarchy tower state $z \in \prod_k Z_k$, the
multilevel difference `ProbabilityTheory.mlmcLevelDiff` of the tower observables
$k \mapsto Q_k(z_k)$ factors strictly through the adjacent-level pair $(z_\ell, z_{\ell-1})$ via
`coupledLevelDiff`. -/
theorem mlmcLevelDiff_tower_eq_coupledLevelDiff {Z : ℕ → Type*} (Q : ∀ k, Z k → ℝ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (z : ∀ k, Z k) :
    mlmcLevelDiff (fun k (w : ∀ j, Z j) ↦ Q k (w k)) ℓ z =
      coupledLevelDiff (Q ℓ) (Q (ℓ - 1)) (z ℓ, z (ℓ - 1)) := by
  rw [mlmcLevelDiff_of_pos _ hℓ, coupledLevelDiff_apply]

/-- Two-level locality of multilevel differences on a full-hierarchy state space $\prod_k Z_k$:
whenever two tower states $z, z'$ agree at levels $\ell$ and $\ell - 1$, their level-$\ell$
difference coincides regardless of values on all other coarser or finer levels. -/
theorem mlmcLevelDiff_tower_congr_adjacent {Z : ℕ → Type*} (Q : ∀ k, Z k → ℝ)
    (ℓ : ℕ) {z z' : ∀ k, Z k} (h_curr : z ℓ = z' ℓ) (h_prev : z (ℓ - 1) = z' (ℓ - 1)) :
    mlmcLevelDiff (fun k (w : ∀ j, Z j) ↦ Q k (w k)) ℓ z =
      mlmcLevelDiff (fun k (w : ∀ j, Z j) ↦ Q k (w k)) ℓ z' := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp [h_curr]
  · have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
    rw [mlmcLevelDiff_of_pos _ hℓ, mlmcLevelDiff_of_pos _ hℓ, h_curr, h_prev]

/-- Perturbation invariance of the level-$\ell$ difference on a full-hierarchy tower
$\prod_k Z_k$: modifying a tower state $z$ at any level $k \notin \{\ell, \ell - 1\}$ leaves the
level-$\ell$ difference completely unchanged. -/
theorem mlmcLevelDiff_tower_update_other_eq {Z : ℕ → Type*} (Q : ∀ k, Z k → ℝ)
    (ℓ k : ℕ) (z : ∀ j, Z j) (v : Z k) (hk_curr : k ≠ ℓ) (hk_prev : k ≠ ℓ - 1) :
    mlmcLevelDiff (fun j (w : ∀ i, Z i) ↦ Q j (w j)) ℓ (Function.update z k v) =
      mlmcLevelDiff (fun j (w : ∀ i, Z i) ↦ Q j (w j)) ℓ z :=
  mlmcLevelDiff_tower_congr_adjacent Q ℓ
    (Function.update_of_ne hk_curr.symm v z)
    (Function.update_of_ne hk_prev.symm v z)

/-- Bochner integrability of `coupledLevelDiff` under any joint coupling $\mu_{\mathrm{joint}}$ of
marginal measures $(\pi_1, \pi_0)$. -/
theorem integrable_coupledLevelDiff_of_isCoupling {Z₁ Z₀ : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₀]
    {μ_joint : Measure (Z₁ × Z₀)} {π₁ : Measure Z₁} {π₀ : Measure Z₀}
    (hcoup : TauCeti.IsCoupling μ_joint π₁ π₀)
    {Q₁ : Z₁ → ℝ} {Q₀ : Z₀ → ℝ}
    (hQ₁ : Integrable Q₁ π₁) (hQ₀ : Integrable Q₀ π₀) :
    Integrable (coupledLevelDiff Q₁ Q₀) μ_joint := by
  rw [coupledLevelDiff_def]
  exact (hcoup.integrable_comp_fst hQ₁).sub (hcoup.integrable_comp_snd hQ₀)

/-- $L^p$ closure of `coupledLevelDiff` under any joint coupling $\mu_{\mathrm{joint}}$ of
$(\pi_1, \pi_0)$. -/
theorem memLp_coupledLevelDiff_of_isCoupling {Z₁ Z₀ : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₀]
    {μ_joint : Measure (Z₁ × Z₀)} {π₁ : Measure Z₁} {π₀ : Measure Z₀}
    (hcoup : TauCeti.IsCoupling μ_joint π₁ π₀)
    {Q₁ : Z₁ → ℝ} {Q₀ : Z₀ → ℝ} {p : ℝ≥0∞}
    (hQ₁ : MemLp Q₁ p π₁) (hQ₀ : MemLp Q₀ p π₀) :
    MemLp (coupledLevelDiff Q₁ Q₀) p μ_joint := by
  rw [coupledLevelDiff_def]
  exact (hQ₁.comp_measurePreserving hcoup.measurePreserving_fst).sub
    (hQ₀.comp_measurePreserving hcoup.measurePreserving_snd)

/-- Joint-coupling expectation identity: for any coupling $\mu_{\mathrm{joint}}$ of
$(\pi_1, \pi_0)$ and integrable observables $Q_1 \in L^1(\pi_1)$, $Q_0 \in L^1(\pi_0)$,
$\int (Q_1(\zeta_1) - Q_0(\zeta_0))\,\mathrm{d}\mu_{\mathrm{joint}} =
\int Q_1\,\mathrm{d}\pi_1 - \int Q_0\,\mathrm{d}\pi_0$. -/
theorem integral_coupledLevelDiff_of_isCoupling {Z₁ Z₀ : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₀]
    {μ_joint : Measure (Z₁ × Z₀)} {π₁ : Measure Z₁} {π₀ : Measure Z₀}
    (hcoup : TauCeti.IsCoupling μ_joint π₁ π₀)
    {Q₁ : Z₁ → ℝ} {Q₀ : Z₀ → ℝ}
    (hQ₁ : Integrable Q₁ π₁) (hQ₀ : Integrable Q₀ π₀) :
    ∫ p, coupledLevelDiff Q₁ Q₀ p ∂μ_joint = (∫ ζ, Q₁ ζ ∂π₁) - ∫ ζ, Q₀ ζ ∂π₀ := by
  simp_rw [coupledLevelDiff_apply]
  rw [integral_sub (hcoup.integrable_comp_fst hQ₁) (hcoup.integrable_comp_snd hQ₀),
    hcoup.integral_comp_fst hQ₁.aestronglyMeasurable,
    hcoup.integral_comp_snd hQ₀.aestronglyMeasurable]

/-- Joint-coupling variance-reduction decomposition: for any probability coupling
$\mu_{\mathrm{joint}}$ of $(\pi_1, \pi_0)$ and square-integrable observables $Q_1 \in L^2(\pi_1)$,
$Q_0 \in L^2(\pi_0)$,
$\mathrm{Var}_{\mu_{\mathrm{joint}}}(Q_1 - Q_0) =
\mathrm{Var}_{\pi_1}(Q_1) + \mathrm{Var}_{\pi_0}(Q_0) -
2\,\mathrm{Cov}_{\mu_{\mathrm{joint}}}(Q_1 \circ \mathrm{fst}, Q_0 \circ \mathrm{snd})$. -/
theorem variance_coupledLevelDiff_of_isCoupling {Z₁ Z₀ : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₀]
    {μ_joint : Measure (Z₁ × Z₀)} {π₁ : Measure Z₁} {π₀ : Measure Z₀}
    [IsProbabilityMeasure π₁]
    (hcoup : TauCeti.IsCoupling μ_joint π₁ π₀)
    {Q₁ : Z₁ → ℝ} {Q₀ : Z₀ → ℝ}
    (hQ₁ : MemLp Q₁ 2 π₁) (hQ₀ : MemLp Q₀ 2 π₀) :
    variance (coupledLevelDiff Q₁ Q₀) μ_joint =
      variance Q₁ π₁ + variance Q₀ π₀ -
        2 * cov[fun p : Z₁ × Z₀ ↦ Q₁ p.1, fun p : Z₁ × Z₀ ↦ Q₀ p.2; μ_joint] := by
  have _ : IsProbabilityMeasure μ_joint := hcoup.isProbabilityMeasure
  have _ : IsProbabilityMeasure π₀ := hcoup.isProbabilityMeasure_right
  have hL₁ : MemLp (fun p : Z₁ × Z₀ ↦ Q₁ p.1) 2 μ_joint :=
    hQ₁.comp_measurePreserving hcoup.measurePreserving_fst
  have hL₀ : MemLp (fun p : Z₁ × Z₀ ↦ Q₀ p.2) 2 μ_joint :=
    hQ₀.comp_measurePreserving hcoup.measurePreserving_snd
  have hm₁ : AEMeasurable Q₁ (μ_joint.map Prod.fst) := by
    rw [hcoup.measurePreserving_fst.map_eq]
    exact hQ₁.aemeasurable
  have hm₀ : AEMeasurable Q₀ (μ_joint.map Prod.snd) := by
    rw [hcoup.measurePreserving_snd.map_eq]
    exact hQ₀.aemeasurable
  have hvar₁ : variance (fun p : Z₁ × Z₀ ↦ Q₁ p.1) μ_joint = variance Q₁ π₁ := by
    rw [← hcoup.measurePreserving_fst.map_eq, variance_map hm₁ measurable_fst.aemeasurable]
    rfl
  have hvar₀ : variance (fun p : Z₁ × Z₀ ↦ Q₀ p.2) μ_joint = variance Q₀ π₀ := by
    rw [← hcoup.measurePreserving_snd.map_eq, variance_map hm₀ measurable_snd.aemeasurable]
    rfl
  have hsub : coupledLevelDiff Q₁ Q₀ =
      (fun p : Z₁ × Z₀ ↦ Q₁ p.1) - (fun p : Z₁ × Z₀ ↦ Q₀ p.2) := by
    ext p
    simp [coupledLevelDiff_apply]
  rw [hsub, variance_sub hL₁ hL₀, hvar₁, hvar₀]
  ring

/-- Unbiasedness of the empirical coupled level-difference estimator `levelDiffEstimator` when
each sample pair $(\zeta_1^{(i)}, \zeta_0^{(i)})$ has joint distribution $\mu_{\mathrm{joint}}$
coupling $(\pi_1, \pi_0)$ and $N_\ell \ge 1$. -/
theorem integral_levelDiffEstimator_of_isCoupling {Ω Z₁ Z₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z₁] [MeasurableSpace Z₀]
    {P : Measure Ω} {μ_joint : Measure (Z₁ × Z₀)} {π₁ : Measure Z₁} {π₀ : Measure Z₀}
    (hcoup : TauCeti.IsCoupling μ_joint π₁ π₀)
    {N_ℓ : ℕ} (hN : 1 ≤ N_ℓ) {Q₁ : Z₁ → ℝ} {Q₀ : Z₀ → ℝ}
    (hQ₁ : Integrable Q₁ π₁) (hQ₀ : Integrable Q₀ π₀)
    {ζ₁ : ℕ → Ω → Z₁} {ζ₀ : ℕ → Ω → Z₀}
    (hdraw : ∀ i < N_ℓ, MeasurePreserving (fun ω ↦ (ζ₁ i ω, ζ₀ i ω)) P μ_joint) :
    ∫ ω, levelDiffEstimator N_ℓ Q₁ Q₀ (fun i ↦ ζ₁ i ω) (fun i ↦ ζ₀ i ω) ∂P =
      (∫ ζ, Q₁ ζ ∂π₁) - ∫ ζ, Q₀ ζ ∂π₀ := by
  have hint_joint : Integrable (coupledLevelDiff Q₁ Q₀) μ_joint :=
    integrable_coupledLevelDiff_of_isCoupling hcoup hQ₁ hQ₀
  simp_rw [levelDiffEstimator_def]
  rw [← integral_coupledLevelDiff_of_isCoupling hcoup hQ₁ hQ₀]
  refine integral_mcSampleMean_eq hN (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · exact (hdraw i hi).integrable_comp_of_integrable hint_joint
  · have hm : AEStronglyMeasurable (coupledLevelDiff Q₁ Q₀)
        (P.map fun ω ↦ (ζ₁ i ω, ζ₀ i ω)) := by
      rw [(hdraw i hi).map_eq]
      exact hint_joint.aestronglyMeasurable
    rw [← (hdraw i hi).map_eq, integral_map (hdraw i hi).measurable.aemeasurable hm]

/-- Exact variance $\mathrm{Var}_{\mu_{\mathrm{joint}}}(Y_\ell) / N_\ell$ of `levelDiffEstimator`
under pairwise uncorrelated (in particular, pairwise independent) coupled draws on a probability
space $(\Omega, P)$. -/
theorem variance_levelDiffEstimator_of_isCoupling {Ω Z₁ Z₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z₁] [MeasurableSpace Z₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_joint : Measure (Z₁ × Z₀)} {π₁ : Measure Z₁} {π₀ : Measure Z₀}
    (hcoup : TauCeti.IsCoupling μ_joint π₁ π₀)
    {N_ℓ : ℕ} (hN : 1 ≤ N_ℓ) {Q₁ : Z₁ → ℝ} {Q₀ : Z₀ → ℝ}
    (hQ₁ : MemLp Q₁ 2 π₁) (hQ₀ : MemLp Q₀ 2 π₀)
    {ζ₁ : ℕ → Ω → Z₁} {ζ₀ : ℕ → Ω → Z₀}
    (hdraw : ∀ i < N_ℓ, MeasurePreserving (fun ω ↦ (ζ₁ i ω, ζ₀ i ω)) P μ_joint)
    (hcov : ∀ i < N_ℓ, ∀ j < N_ℓ, i ≠ j →
      cov[fun ω ↦ coupledLevelDiff Q₁ Q₀ (ζ₁ i ω, ζ₀ i ω),
          fun ω ↦ coupledLevelDiff Q₁ Q₀ (ζ₁ j ω, ζ₀ j ω); P] = 0) :
    variance (fun ω ↦ levelDiffEstimator N_ℓ Q₁ Q₀ (fun i ↦ ζ₁ i ω) (fun i ↦ ζ₀ i ω)) P =
      variance (coupledLevelDiff Q₁ Q₀) μ_joint / (N_ℓ : ℝ) := by
  have hL2_joint : MemLp (coupledLevelDiff Q₁ Q₀) 2 μ_joint :=
    memLp_coupledLevelDiff_of_isCoupling hcoup hQ₁ hQ₀
  simp_rw [levelDiffEstimator_def]
  refine variance_mcSampleMean_of_cov_eq_zero hN (fun i hi ↦ ?_) (fun i hi ↦ ?_) hcov
  · exact hL2_joint.comp_measurePreserving (hdraw i hi)
  · have hm : AEMeasurable (coupledLevelDiff Q₁ Q₀)
        (P.map fun ω ↦ (ζ₁ i ω, ζ₀ i ω)) := by
      rw [(hdraw i hi).map_eq]
      exact hL2_joint.aemeasurable
    rw [← (hdraw i hi).map_eq, variance_map hm (hdraw i hi).measurable.aemeasurable]
    rfl

/-- Full $(L + 1)$-level unbiasedness of `ProbabilityTheory.randomMLMCEstimator` for a hierarchy
of distinct level posterior measures $\{\pi_\ell\}_{\ell=0}^L$: if level-$0$ samples have mean
$\mathbb{E}_{\pi_0}[Q_0]$ and level-$\ell$ samples ($1 \le \ell \le L$) have mean
$\mathbb{E}_{\pi_\ell}[Q_\ell] - \mathbb{E}_{\pi_{\ell-1}}[Q_{\ell-1}]$, then the multilevel
estimator has expectation $\mathbb{E}_{\pi_L}[Q_L]$. -/
theorem integral_randomMLMCEstimator_posterior_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Type*} [∀ ℓ, MeasurableSpace (Z ℓ)]
    (π : ∀ ℓ, Measure (Z ℓ)) (Q : ∀ ℓ, Z ℓ → ℝ)
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hintY : ∀ ℓ ≤ L, ∀ n < N ℓ, Integrable (Y ℓ n) P)
    (hmean₀ : ∀ n < N 0, ∫ ω, Y 0 n ω ∂P = ∫ ζ, Q 0 ζ ∂(π 0))
    (hmean_pos : ∀ ℓ ∈ Icc 1 L, ∀ n < N ℓ,
      ∫ ω, Y ℓ n ω ∂P = (∫ ζ, Q ℓ ζ ∂(π ℓ)) - ∫ ζ, Q (ℓ - 1) ζ ∂(π (ℓ - 1))) :
    ∫ ω, randomMLMCEstimator (L + 1) N Y ω ∂P = ∫ ζ, Q L ζ ∂(π L) := by
  simp only [randomMLMCEstimator_apply]
  rw [integral_finsetSum, mlmc_posterior_expectation_telescoping π Q L]
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < L + 1)]
    have hIco : Ico 1 (L + 1) = Icc 1 L := rfl
    rw [hIco]
    congr 1
    · have hN0 : (N 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN 0 (Nat.zero_le L)).ne'
      rw [integral_const_mul, integral_finsetSum _ fun n hn ↦
        hintY 0 (Nat.zero_le L) n (mem_range.mp hn)]
      rw [sum_congr rfl fun n hn ↦ hmean₀ n (mem_range.mp hn),
        sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hN0]
    · refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ_le : ℓ ≤ L := (mem_Icc.mp hℓ).2
      have hNℓ : (N ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN ℓ hℓ_le).ne'
      rw [integral_const_mul, integral_finsetSum _ fun n hn ↦
        hintY ℓ hℓ_le n (mem_range.mp hn)]
      rw [sum_congr rfl fun n hn ↦ hmean_pos ℓ hℓ n (mem_range.mp hn),
        sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hNℓ]
  · intro ℓ hℓ
    have hℓ_le : ℓ ≤ L := by simp only [mem_range] at hℓ; omega
    exact (integrable_finsetSum _ fun n hn ↦ hintY ℓ hℓ_le n (mem_range.mp hn)).const_mul _

/-- Total variance of the $(L + 1)$-level `ProbabilityTheory.randomMLMCEstimator` over levels
$\{0, \dots, L\}$ under pairwise independent $L^2(P)$ level-difference draws with variances
$\sigma_\ell^2$. -/
theorem variance_randomMLMCEstimator_posterior_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {σ_sq : ℕ → ℝ}
    (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hmem : ∀ ℓ ≤ L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 P)
    (hindep : (↑((range (L + 1)).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) P))
    (hvar : ∀ ℓ ≤ L, ∀ n < N ℓ, variance (Y ℓ n) P = σ_sq ℓ) :
    variance (randomMLMCEstimator (L + 1) N Y) P =
      mlmcTotalVariance (L + 1) (fun ℓ ↦ (N ℓ : ℝ)) σ_sq :=
  variance_randomMLMCEstimator_eq_mlmcTotalVariance
    (fun ℓ hℓ ↦ hN ℓ (by omega))
    (fun ℓ hℓ ↦ hmem ℓ (by omega))
    hindep
    (fun ℓ hℓ ↦ hvar ℓ (by omega))

end MultilevelExpectations

/-! ### 2. Empirical Normalized Autocorrelation and Integrated Autocorrelation Time -/

section IntegratedAutocorrelationTime

/-- The empirical normalized autocorrelation estimator at lag $\tau$ for a chain
$Q : \mathbb{N} \to \mathbb{R}$ of length $N$, summation window $M$, empirical mean
$\widehat{\mu}_Q$, and empirical variance $\widehat{\sigma}_Q^2$:
$\widehat{\rho}_Q(\tau) = (N - \tau)^{-1} \sum_{i=0}^{M-1}
(Q_i - \widehat{\mu}_Q)(Q_{i+\tau} - \widehat{\mu}_Q) / \widehat{\sigma}_Q^2$. -/
noncomputable def empiricalAutocorrelation
    (N M : ℕ) (μ_hat σ_sq : ℝ) (Q : ℕ → ℝ) (τ : ℕ) : ℝ :=
  ((N : ℝ) - (τ : ℝ))⁻¹ * ∑ i ∈ range M, ((Q i - μ_hat) * (Q (i + τ) - μ_hat)) / σ_sq

lemma empiricalAutocorrelation_def (N M : ℕ) (μ_hat σ_sq : ℝ) (Q : ℕ → ℝ) :
    empiricalAutocorrelation N M μ_hat σ_sq Q =
      fun τ : ℕ ↦ ((N : ℝ) - (τ : ℝ))⁻¹ *
        ∑ i ∈ range M, ((Q i - μ_hat) * (Q (i + τ) - μ_hat)) / σ_sq := by rfl

@[simp, grind =]
lemma empiricalAutocorrelation_apply (N M : ℕ) (μ_hat σ_sq : ℝ) (Q : ℕ → ℝ) (τ : ℕ) :
    empiricalAutocorrelation N M μ_hat σ_sq Q τ =
      ((N : ℝ) - (τ : ℝ))⁻¹ * ∑ i ∈ range M, ((Q i - μ_hat) * (Q (i + τ) - μ_hat)) / σ_sq := by
  rfl

/-- Factored numerator-over-variance form of `empiricalAutocorrelation`. -/
theorem empiricalAutocorrelation_eq_div (N M : ℕ) (μ_hat σ_sq : ℝ) (Q : ℕ → ℝ) (τ : ℕ) :
    empiricalAutocorrelation N M μ_hat σ_sq Q τ =
      ((N : ℝ) - (τ : ℝ))⁻¹ * (∑ i ∈ range M, (Q i - μ_hat) * (Q (i + τ) - μ_hat)) / σ_sq := by
  rw [empiricalAutocorrelation_apply, ← sum_div, mul_div_assoc]

/-- Strict positivity of the lag-normalization prefactor $(N - \tau)^{-1}$ whenever $\tau < N$. -/
theorem empiricalAutocorrelation_prefactor_pos {N τ : ℕ} (hτ : τ < N) :
    0 < ((N : ℝ) - (τ : ℝ))⁻¹ := by
  have hlt : (τ : ℝ) < (N : ℝ) := by exact_mod_cast hτ
  exact inv_pos.mpr (sub_pos.mpr hlt)

/-- Full-window ($M = N$) lag-$0$ normalization: when $\widehat{\sigma}_Q^2 > 0$ and
$\widehat{\sigma}_Q^2 = N^{-1} \sum_{i=0}^{N-1} (Q_i - \widehat{\mu}_Q)^2$, the empirical
autocorrelation at lag $\tau = 0$ equals $1$. -/
theorem empiricalAutocorrelation_zero_full_eq_one {N : ℕ} {μ_hat σ_sq : ℝ} {Q : ℕ → ℝ}
    (hσ : 0 < σ_sq)
    (hvar : σ_sq = (N : ℝ)⁻¹ * ∑ i ∈ range N, (Q i - μ_hat) ^ 2) :
    empiricalAutocorrelation N N μ_hat σ_sq Q 0 = 1 := by
  rw [empiricalAutocorrelation_eq_div]
  simp only [Nat.cast_zero, sub_zero, add_zero, ← sq]
  rw [← hvar, div_self hσ.ne']

/-- Translation invariance of `empiricalAutocorrelation`: shifting every chain state $Q_i$ and the
mean estimate $\widehat{\mu}_Q$ by a constant $c \in \mathbb{R}$ leaves $\widehat{\rho}_Q(\tau)$
unchanged. -/
theorem empiricalAutocorrelation_add_const (N M : ℕ) (μ_hat σ_sq : ℝ) (Q : ℕ → ℝ)
    (c : ℝ) (τ : ℕ) :
    empiricalAutocorrelation N M (μ_hat + c) σ_sq (fun i ↦ Q i + c) τ =
      empiricalAutocorrelation N M μ_hat σ_sq Q τ := by
  simp only [empiricalAutocorrelation_apply, add_sub_add_right_eq_sub]

/-- Nonzero scale invariance of `empiricalAutocorrelation`: scaling every chain state $Q_i$ and
$\widehat{\mu}_Q$ by $a \ne 0$ while scaling $\widehat{\sigma}_Q^2$ by $a^2$ leaves
$\widehat{\rho}_Q(\tau)$ unchanged. -/
theorem empiricalAutocorrelation_const_mul (N M : ℕ) (μ_hat σ_sq : ℝ) (Q : ℕ → ℝ)
    {a : ℝ} (ha : a ≠ 0) (τ : ℕ) :
    empiricalAutocorrelation N M (a * μ_hat) (a ^ 2 * σ_sq) (fun i ↦ a * Q i) τ =
      empiricalAutocorrelation N M μ_hat σ_sq Q τ := by
  simp only [empiricalAutocorrelation_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have hnum : (a * Q i - a * μ_hat) * (a * Q (i + τ) - a * μ_hat) =
      a ^ 2 * ((Q i - μ_hat) * (Q (i + τ) - μ_hat)) := by ring
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- The empirical Integrated Autocorrelation Time (IACT) estimator truncated at lag $M$:
$\widehat{\tau} = 1 + 2 \sum_{\tau=1}^M \widehat{\rho}_Q(\tau)$. -/
noncomputable def empiricalIACT (M : ℕ) (ρ_hat : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑ τ ∈ Icc 1 M, ρ_hat τ

lemma empiricalIACT_def (M : ℕ) :
    empiricalIACT M = fun ρ_hat : ℕ → ℝ ↦ 1 + 2 * ∑ τ ∈ Icc 1 M, ρ_hat τ := by rfl

@[simp, grind =]
lemma empiricalIACT_apply (M : ℕ) (ρ_hat : ℕ → ℝ) :
    empiricalIACT M ρ_hat = 1 + 2 * ∑ τ ∈ Icc 1 M, ρ_hat τ := by rfl

/-- At truncation window $M = 0$, the empirical IACT equals $1$. -/
theorem empiricalIACT_zero (ρ_hat : ℕ → ℝ) : empiricalIACT 0 ρ_hat = 1 := by
  simp [empiricalIACT_apply]

/-- For an uncorrelated sequence with vanishing positive-lag autocorrelations, the empirical IACT
equals the independent-sampling baseline $1$. -/
theorem empiricalIACT_zero_autocorr (M : ℕ) : empiricalIACT M (fun _ ↦ 0) = 1 := by
  simp [empiricalIACT_apply]

/-- One-step lag-window recurrence for `empiricalIACT`. -/
theorem empiricalIACT_succ (M : ℕ) (ρ_hat : ℕ → ℝ) :
    empiricalIACT (M + 1) ρ_hat = empiricalIACT M ρ_hat + 2 * ρ_hat (M + 1) := by
  simp only [empiricalIACT_apply]
  have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
    ext τ
    simp only [mem_Icc, mem_insert]
    omega
  have hnotmem : M + 1 ∉ Icc 1 M := by simp
  rw [hIcc, sum_insert hnotmem]
  ring

/-- Pointwise monotonicity of `empiricalIACT` in the autocorrelation sequence on
$\{1, \dots, M\}$. -/
theorem empiricalIACT_mono {M : ℕ} {ρ₁ ρ₂ : ℕ → ℝ}
    (hρ : ∀ τ ∈ Icc 1 M, ρ₁ τ ≤ ρ₂ τ) :
    empiricalIACT M ρ₁ ≤ empiricalIACT M ρ₂ := by
  simp only [empiricalIACT_apply]
  have hsum : ∑ τ ∈ Icc 1 M, ρ₁ τ ≤ ∑ τ ∈ Icc 1 M, ρ₂ τ := sum_le_sum hρ
  linarith

/-- Whenever all retained positive-lag autocorrelations $\widehat{\rho}(\tau)$
($1 \le \tau \le M$) are nonnegative, the empirical IACT satisfies $\widehat{\tau} \ge 1$. -/
theorem one_le_empiricalIACT {M : ℕ} {ρ_hat : ℕ → ℝ}
    (hρ : ∀ τ ∈ Icc 1 M, 0 ≤ ρ_hat τ) :
    1 ≤ empiricalIACT M ρ_hat := by
  rw [← empiricalIACT_zero_autocorr M]
  exact empiricalIACT_mono hρ

end IntegratedAutocorrelationTime

/-! ### 3. Effective Sample Cost, Lagrangian Stationarity, and Optimal Effective Sample Size -/

section EffectiveSampleOptimization

/-- The effective coarse-level subsampling rate $T_i = \prod_{j=0}^i \lceil \tau_j \rceil_+$
accumulating ceiling IACT factors across levels $0, \dots, i$. -/
noncomputable def effectiveSubsamplingRate (τ : ℕ → ℝ) (i : ℕ) : ℕ :=
  ∏ j ∈ range (i + 1), ⌈τ j⌉₊

lemma effectiveSubsamplingRate_def (τ : ℕ → ℝ) :
    effectiveSubsamplingRate τ = fun i ↦ ∏ j ∈ range (i + 1), ⌈τ j⌉₊ := by rfl

@[simp, grind =]
lemma effectiveSubsamplingRate_apply (τ : ℕ → ℝ) (i : ℕ) :
    effectiveSubsamplingRate τ i = ∏ j ∈ range (i + 1), ⌈τ j⌉₊ := by rfl

/-- At the coarsest level $i = 0$, the effective subsampling rate equals
$\lceil \tau_0 \rceil_+$. -/
theorem effectiveSubsamplingRate_zero (τ : ℕ → ℝ) :
    effectiveSubsamplingRate τ 0 = ⌈τ 0⌉₊ := by
  simp [effectiveSubsamplingRate_apply]

/-- Multiplicative recurrence $T_{i+1} = T_i \lceil \tau_{i+1} \rceil_+$ for
`effectiveSubsamplingRate`. -/
theorem effectiveSubsamplingRate_succ (τ : ℕ → ℝ) (i : ℕ) :
    effectiveSubsamplingRate τ (i + 1) = effectiveSubsamplingRate τ i * ⌈τ (i + 1)⌉₊ := by
  rw [effectiveSubsamplingRate_apply, prod_range_succ, effectiveSubsamplingRate_apply]

/-- Strict positivity $T_i \ge 1$ whenever all IACTs $\tau_j$ ($0 \le j \le i$) are strictly
positive. -/
theorem one_le_effectiveSubsamplingRate {τ : ℕ → ℝ} {i : ℕ} (hτ : ∀ j ≤ i, 0 < τ j) :
    1 ≤ effectiveSubsamplingRate τ i := by
  rw [effectiveSubsamplingRate_apply]
  refine Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun j hj ↦ ?_)
  rw [mem_range] at hj
  exact (Nat.ceil_pos.mpr (hτ j (by omega))).ne'

/-- The effective computational cost per independent coupled sample on level $\ell$:
$\overline{C}_\ell = \lceil \tau_\ell \rceil_+
\bigl(C_\ell + \sum_{i=1}^{\ell-1} T_i C_i\bigr)$. -/
noncomputable def effectiveLevelCost (τ C : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (⌈τ ℓ⌉₊ : ℝ) * (C ℓ + ∑ i ∈ Ico 1 ℓ, (effectiveSubsamplingRate τ i : ℝ) * C i)

lemma effectiveLevelCost_def (τ C : ℕ → ℝ) :
    effectiveLevelCost τ C =
      fun ℓ ↦ (⌈τ ℓ⌉₊ : ℝ) *
        (C ℓ + ∑ i ∈ Ico 1 ℓ, (effectiveSubsamplingRate τ i : ℝ) * C i) := by rfl

@[simp, grind =]
lemma effectiveLevelCost_apply (τ C : ℕ → ℝ) (ℓ : ℕ) :
    effectiveLevelCost τ C ℓ =
      (⌈τ ℓ⌉₊ : ℝ) * (C ℓ + ∑ i ∈ Ico 1 ℓ, (effectiveSubsamplingRate τ i : ℝ) * C i) := by rfl

/-- At base level $\ell = 0$, no coarser levels exist and
$\overline{C}_0 = \lceil \tau_0 \rceil_+ C_0$. -/
theorem effectiveLevelCost_zero (τ C : ℕ → ℝ) :
    effectiveLevelCost τ C 0 = (⌈τ 0⌉₊ : ℝ) * C 0 := by
  simp [effectiveLevelCost_apply]

/-- At level $\ell = 1$, the sum $\sum_{i=1}^0 T_i C_i$ is empty and
$\overline{C}_1 = \lceil \tau_1 \rceil_+ C_1$. -/
theorem effectiveLevelCost_one (τ C : ℕ → ℝ) :
    effectiveLevelCost τ C 1 = (⌈τ 1⌉₊ : ℝ) * C 1 := by
  simp [effectiveLevelCost_apply]

/-- Closed-interval form $\sum_{i=1}^{\ell-1} T_i C_i$ of `effectiveLevelCost` for
$\ell \ge 1$. -/
theorem effectiveLevelCost_eq_sum_Icc (τ C : ℕ → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    effectiveLevelCost τ C ℓ =
      (⌈τ ℓ⌉₊ : ℝ) *
        (C ℓ + ∑ i ∈ Icc 1 (ℓ - 1), (effectiveSubsamplingRate τ i : ℝ) * C i) := by
  rw [effectiveLevelCost_apply]
  have hIco : Ico 1 ℓ = Icc 1 (ℓ - 1) := by
    ext i
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hIco]

/-- Nonnegativity of `effectiveLevelCost` when $C_\ell \ge 0$ and $C_i \ge 0$ for
$1 \le i < \ell$. -/
theorem effectiveLevelCost_nonneg (τ : ℕ → ℝ) {C : ℕ → ℝ} {ℓ : ℕ}
    (hCℓ : 0 ≤ C ℓ) (hCi : ∀ i ∈ Ico 1 ℓ, 0 ≤ C i) :
    0 ≤ effectiveLevelCost τ C ℓ := by
  rw [effectiveLevelCost_apply]
  refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg hCℓ (sum_nonneg fun i hi ↦ ?_))
  exact mul_nonneg (Nat.cast_nonneg _) (hCi i hi)

/-- Strict positivity of `effectiveLevelCost` when $\tau_\ell > 0$, $C_\ell > 0$, and $C_i \ge 0$
for $1 \le i < \ell$. -/
theorem effectiveLevelCost_pos {τ C : ℕ → ℝ} {ℓ : ℕ}
    (hτℓ : 0 < τ ℓ) (hCℓ : 0 < C ℓ) (hCi : ∀ i ∈ Ico 1 ℓ, 0 ≤ C i) :
    0 < effectiveLevelCost τ C ℓ := by
  rw [effectiveLevelCost_apply]
  have hceil : (0 : ℝ) < (⌈τ ℓ⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hτℓ
  have hsum : 0 ≤ ∑ i ∈ Ico 1 ℓ, (effectiveSubsamplingRate τ i : ℝ) * C i :=
    sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _) (hCi i hi)
  exact mul_pos hceil (add_pos_of_pos_of_nonneg hCℓ hsum)

/-- The Lagrangian functional
$\mathbb{L}(N, \lambda) = \sum_{\ell=0}^L C_\ell N_\ell +
\lambda \bigl(\sum_{\ell=0}^L \sigma_\ell^2 / N_\ell - \varepsilon^2 / 2\bigr)$
for minimizing total sample cost subject to the multilevel variance bound
$\sum_{\ell=0}^L \sigma_\ell^2 / N_\ell \le \varepsilon^2 / 2$. -/
noncomputable def neffLagrangian
    (L : ℕ) (C σ_sq : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℝ) (lam : ℝ) : ℝ :=
  (∑ ℓ ∈ range (L + 1), C ℓ * N ℓ) +
    lam * ((∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ) - ε ^ 2 / 2)

lemma neffLagrangian_def (L : ℕ) (C σ_sq : ℕ → ℝ) (ε : ℝ) :
    neffLagrangian L C σ_sq ε =
      fun N lam ↦ (∑ ℓ ∈ range (L + 1), C ℓ * N ℓ) +
        lam * ((∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ) - ε ^ 2 / 2) := by rfl

@[simp, grind =]
lemma neffLagrangian_apply (L : ℕ) (C σ_sq : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℝ) (lam : ℝ) :
    neffLagrangian L C σ_sq ε N lam =
      (∑ ℓ ∈ range (L + 1), C ℓ * N ℓ) +
        lam * ((∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ) - ε ^ 2 / 2) := by rfl

/-- Bridge expressing `neffLagrangian` in terms of `ProbabilityTheory.mlmcTotalCost` and
`ProbabilityTheory.mlmcTotalVariance` on $L + 1$ levels. -/
theorem neffLagrangian_eq_mlmc (L : ℕ) (C σ_sq : ℕ → ℝ) (ε : ℝ) (N : ℕ → ℝ) (lam : ℝ) :
    neffLagrangian L C σ_sq ε N lam =
      mlmcTotalCost (L + 1) N C + lam * (mlmcTotalVariance (L + 1) N σ_sq - ε ^ 2 / 2) := by
  rw [neffLagrangian_apply, mlmcTotalCost_apply, mlmcTotalVariance_apply]
  congr 1
  exact sum_congr rfl fun ℓ _ ↦ mul_comm (C ℓ) (N ℓ)

/-- Exact partial derivative of the Lagrangian $\mathbb{L}$ with respect to $N_\ell$ at any
nonzero $N_\ell \ne 0$ for $0 \le \ell \le L$:
$\frac{\partial \mathbb{L}}{\partial N_\ell} =
C_\ell - \lambda \frac{\sigma_\ell^2}{N_\ell^2}$. -/
theorem hasDerivAt_neffLagrangian_update (L : ℕ) (C σ_sq : ℕ → ℝ) (ε : ℝ)
    (N : ℕ → ℝ) (lam : ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ L) (hNℓ : N ℓ ≠ 0) :
    HasDerivAt (fun t ↦ neffLagrangian L C σ_sq ε (Function.update N ℓ t) lam)
      (C ℓ - lam * (σ_sq ℓ / N ℓ ^ 2)) (N ℓ) := by
  have hmem : ℓ ∈ range (L + 1) := mem_range.mpr (by omega)
  have hfun : (fun t ↦ neffLagrangian L C σ_sq ε (Function.update N ℓ t) lam) =
      fun t ↦ (C ℓ * t + ∑ k ∈ (range (L + 1)).erase ℓ, C k * N k) +
        lam * ((σ_sq ℓ * t⁻¹ + ∑ k ∈ (range (L + 1)).erase ℓ, σ_sq k / N k) - ε ^ 2 / 2) := by
    ext t
    simp only [neffLagrangian_apply]
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
    simp only [Function.update_self, div_eq_mul_inv]
    have h1 : ∑ k ∈ (range (L + 1)).erase ℓ, C k * Function.update N ℓ t k =
        ∑ k ∈ (range (L + 1)).erase ℓ, C k * N k := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    have h2 : ∑ k ∈ (range (L + 1)).erase ℓ, σ_sq k * (Function.update N ℓ t k)⁻¹ =
        ∑ k ∈ (range (L + 1)).erase ℓ, σ_sq k * (N k)⁻¹ := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [h1, h2]
  rw [hfun]
  have hd_cost : HasDerivAt
      (fun t ↦ C ℓ * t + ∑ k ∈ (range (L + 1)).erase ℓ, C k * N k)
      (C ℓ * 1 + 0) (N ℓ) :=
    HasDerivAt.add
      (HasDerivAt.const_mul (C ℓ) (hasDerivAt_id' (x := N ℓ)))
      (hasDerivAt_const (N ℓ) (∑ k ∈ (range (L + 1)).erase ℓ, C k * N k))
  have hd_var : HasDerivAt
      (fun t ↦ lam * ((σ_sq ℓ * t⁻¹ +
        ∑ k ∈ (range (L + 1)).erase ℓ, σ_sq k / N k) - ε ^ 2 / 2))
      (lam * ((σ_sq ℓ * -(N ℓ ^ 2)⁻¹ + 0) - 0)) (N ℓ) :=
    HasDerivAt.const_mul lam
      (HasDerivAt.sub
        (HasDerivAt.add
          (HasDerivAt.const_mul (σ_sq ℓ) (hasDerivAt_inv hNℓ))
          (hasDerivAt_const (N ℓ) (∑ k ∈ (range (L + 1)).erase ℓ, σ_sq k / N k)))
        (hasDerivAt_const (N ℓ) (ε ^ 2 / 2)))
  have hd_sum := HasDerivAt.add hd_cost hd_var
  convert hd_sum using 1
  ring

/-- Scalar `deriv` form of the partial derivative $\partial \mathbb{L} / \partial N_\ell$. -/
theorem deriv_neffLagrangian_update (L : ℕ) (C σ_sq : ℕ → ℝ) (ε : ℝ)
    (N : ℕ → ℝ) (lam : ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ L) (hNℓ : N ℓ ≠ 0) :
    deriv (fun t ↦ neffLagrangian L C σ_sq ε (Function.update N ℓ t) lam) (N ℓ) =
      C ℓ - lam * (σ_sq ℓ / N ℓ ^ 2) :=
  (hasDerivAt_neffLagrangian_update L C σ_sq ε N lam hℓ hNℓ).deriv

/-- Exact partial derivative of the Lagrangian $\mathbb{L}$ with respect to the multiplier
$\lambda$, recovering the variance constraint residual. -/
theorem hasDerivAt_neffLagrangian_lam (L : ℕ) (C σ_sq : ℕ → ℝ) (ε : ℝ)
    (N : ℕ → ℝ) (lam : ℝ) :
    HasDerivAt (fun m ↦ neffLagrangian L C σ_sq ε N m)
      ((∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ) - ε ^ 2 / 2) lam := by
  simp only [neffLagrangian_apply]
  simpa [one_mul] using
    HasDerivAt.const_add (∑ ℓ ∈ range (L + 1), C ℓ * N ℓ)
      (HasDerivAt.mul_const (hasDerivAt_id' (x := lam))
        ((∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ) - ε ^ 2 / 2))

/-- Lagrangian stationarity characterization on level $\ell$: for $C_\ell > 0$,
$\sigma_\ell^2 > 0$, $\lambda > 0$, and $N_\ell > 0$,
$C_\ell - \lambda \frac{\sigma_\ell^2}{N_\ell^2} = 0 \iff
N_\ell = \sqrt{\frac{\lambda \sigma_\ell^2}{C_\ell}}$. -/
theorem neff_stationarity_iff {C σ_sq N : ℕ → ℝ} {lam : ℝ} {ℓ : ℕ}
    (hC : 0 < C ℓ) (hσ : 0 < σ_sq ℓ) (hlam : 0 < lam) (hN : 0 < N ℓ) :
    C ℓ - lam * (σ_sq ℓ / N ℓ ^ 2) = 0 ↔ N ℓ = Real.sqrt (lam * σ_sq ℓ / C ℓ) := by
  have harg_nonneg : 0 ≤ lam * σ_sq ℓ / C ℓ :=
    div_nonneg (mul_nonneg hlam.le hσ.le) hC.le
  have hsq_iff : N ℓ = Real.sqrt (lam * σ_sq ℓ / C ℓ) ↔ N ℓ ^ 2 = lam * σ_sq ℓ / C ℓ := by
    rw [← sq_eq_sq₀ hN.le (Real.sqrt_nonneg _), Real.sq_sqrt harg_nonneg]
  rw [hsq_iff]
  have hC_ne : C ℓ ≠ 0 := hC.ne'
  have hN2_ne : N ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hN.ne'
  constructor
  · intro h0
    have hmul : C ℓ * N ℓ ^ 2 = lam * σ_sq ℓ := by
      field_simp [hN2_ne] at h0
      linarith
    rw [eq_div_iff hC_ne]
    linarith
  · intro hN2
    have hmul : C ℓ * N ℓ ^ 2 = lam * σ_sq ℓ := by
      rw [eq_div_iff hC_ne] at hN2
      linarith
    field_simp [hN2_ne]
    linarith

/-- Substituting the stationary sample formula $N_\ell = \sqrt{\lambda \sigma_\ell^2 / C_\ell}$
into the level-$\ell$ variance term yields
$\sigma_\ell^2 / N_\ell = \sqrt{\sigma_\ell^2 C_\ell / \lambda}$. -/
theorem sigma_div_stationary_eq_sqrt {C σ_sq N : ℕ → ℝ} {lam : ℝ} {ℓ : ℕ}
    (hC : 0 < C ℓ) (hσ : 0 < σ_sq ℓ) (hlam : 0 < lam)
    (hN : N ℓ = Real.sqrt (lam * σ_sq ℓ / C ℓ)) :
    σ_sq ℓ / N ℓ = Real.sqrt (σ_sq ℓ * C ℓ / lam) := by
  rw [hN]
  have hden_pos : 0 < Real.sqrt (lam * σ_sq ℓ / C ℓ) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hlam hσ) hC)
  rw [div_eq_iff hden_pos.ne']
  have hnonneg : 0 ≤ σ_sq ℓ * C ℓ / lam := div_nonneg (mul_nonneg hσ.le hC.le) hlam.le
  rw [← Real.sqrt_mul hnonneg]
  have hprod : σ_sq ℓ * C ℓ / lam * (lam * σ_sq ℓ / C ℓ) = σ_sq ℓ ^ 2 := by
    field_simp [hlam.ne', hC.ne']
  rw [hprod, Real.sqrt_sq hσ.le]

private lemma sum_sqrt_sigma_cost_pos {L : ℕ} {C σ_sq : ℕ → ℝ}
    (hC : ∀ ℓ ≤ L, 0 < C ℓ) (hσ : ∀ ℓ ≤ L, 0 < σ_sq ℓ) :
    0 < ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k) := by
  refine sum_pos (fun k hk ↦ ?_) (nonempty_range_iff.mpr (by omega))
  rw [mem_range] at hk
  exact Real.sqrt_pos.mpr (mul_pos (hσ k (by omega)) (hC k (by omega)))

/-- Binding primal-feasibility multiplier characterization: when $\varepsilon > 0$, $C_\ell > 0$,
$\sigma_\ell^2 > 0$, $\lambda > 0$, and $N_\ell = \sqrt{\lambda \sigma_\ell^2 / C_\ell}$ for all
$0 \le \ell \le L$, the equality constraint
$\sum_{\ell=0}^L \sigma_\ell^2 / N_\ell - \varepsilon^2 / 2 = 0$ holds if and only if
$\sqrt{\lambda} = \frac{2}{\varepsilon^2} \sum_{k=0}^L \sqrt{\sigma_k^2 C_k}$. -/
theorem neff_primalFeasibility_sqrt_lam_iff {L : ℕ} {C σ_sq N : ℕ → ℝ} {ε lam : ℝ}
    (hε : 0 < ε) (hC : ∀ ℓ ≤ L, 0 < C ℓ) (hσ : ∀ ℓ ≤ L, 0 < σ_sq ℓ) (hlam : 0 < lam)
    (hN : ∀ ℓ ≤ L, N ℓ = Real.sqrt (lam * σ_sq ℓ / C ℓ)) :
    (∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ) - ε ^ 2 / 2 = 0 ↔
      Real.sqrt lam = (2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k) := by
  have hsum_eq : ∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ =
      (∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) / Real.sqrt lam := by
    rw [sum_div]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ L := by simp only [mem_range] at hℓ; omega
    rw [sigma_div_stationary_eq_sqrt (hC ℓ hℓ_le) (hσ ℓ hℓ_le) hlam (hN ℓ hℓ_le),
      Real.sqrt_div (mul_nonneg (hσ ℓ hℓ_le).le (hC ℓ hℓ_le).le)]
  rw [hsum_eq]
  set S := ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)
  have hsqrt_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  constructor
  · intro h0
    have hdiv : S / Real.sqrt lam = ε ^ 2 / 2 := sub_eq_zero.mp h0
    have hmul : S * 2 = ε ^ 2 * Real.sqrt lam := by
      field_simp [hsqrt_ne] at hdiv
      linarith
    field_simp [hε2_ne]
    linarith
  · intro hsqrt
    rw [hsqrt]
    have hS_ne : S ≠ 0 := (sum_sqrt_sigma_cost_pos hC hσ).ne'
    field_simp [hε2_ne, hS_ne]
    ring

/-- The continuous optimal effective sample size on level $\ell$ for tolerance $\varepsilon^2$
over levels $\{0, \dots, L\}$:
$N_\ell^* = \frac{2}{\varepsilon^2} \bigl(\sum_{k=0}^L \sqrt{\sigma_k^2 C_k}\bigr)
\sqrt{\sigma_\ell^2 / C_\ell}$. -/
noncomputable def effectiveSampleSizeReal
    (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (2 / ε ^ 2) * (∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) * Real.sqrt (σ_sq ℓ / C ℓ)

lemma effectiveSampleSizeReal_def (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) :
    effectiveSampleSizeReal L ε σ_sq C =
      fun ℓ ↦ (2 / ε ^ 2) * (∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) *
        Real.sqrt (σ_sq ℓ / C ℓ) := by rfl

@[simp, grind =]
lemma effectiveSampleSizeReal_apply (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) (ℓ : ℕ) :
    effectiveSampleSizeReal L ε σ_sq C ℓ =
      (2 / ε ^ 2) * (∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) *
        Real.sqrt (σ_sq ℓ / C ℓ) := by rfl

/-- The discrete integer ceiling optimal effective sample count
$\lceil N_\ell^* \rceil_+$ on level $\ell$. -/
noncomputable def effectiveSampleSizeCount
    (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) (ℓ : ℕ) : ℕ :=
  ⌈effectiveSampleSizeReal L ε σ_sq C ℓ⌉₊

lemma effectiveSampleSizeCount_def (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) :
    effectiveSampleSizeCount L ε σ_sq C =
      fun ℓ ↦ ⌈effectiveSampleSizeReal L ε σ_sq C ℓ⌉₊ := by rfl

@[simp, grind =]
lemma effectiveSampleSizeCount_apply (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) (ℓ : ℕ) :
    effectiveSampleSizeCount L ε σ_sq C ℓ = ⌈effectiveSampleSizeReal L ε σ_sq C ℓ⌉₊ := by rfl

/-- The optimal Lagrange multiplier
$\lambda^* = \bigl(\frac{2}{\varepsilon^2} \sum_{k=0}^L \sqrt{\sigma_k^2 C_k}\bigr)^2$
associated with the binding variance constraint. -/
noncomputable def optimalNeffMultiplier (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) : ℝ :=
  ((2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) ^ 2

lemma optimalNeffMultiplier_def (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) :
    optimalNeffMultiplier L ε σ_sq C =
      ((2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) ^ 2 := by rfl

@[simp, grind =]
lemma optimalNeffMultiplier_apply (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) :
    optimalNeffMultiplier L ε σ_sq C =
      ((2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) ^ 2 := by rfl

/-- Exact bridge from `effectiveSampleSizeReal` over $\{0, \dots, L\}$ to
`ProbabilityTheory.mlmcOptimalSampleReal` at $L + 1$ levels and MSE tolerance $\varepsilon^2$. -/
theorem effectiveSampleSizeReal_eq_mlmcOptimalSampleReal
    (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) (ℓ : ℕ) :
    effectiveSampleSizeReal L ε σ_sq C ℓ =
      mlmcOptimalSampleReal (L + 1) (ε ^ 2) σ_sq C ℓ := by
  simp only [effectiveSampleSizeReal_apply, mlmcOptimalSampleReal_apply]
  ring

/-- Exact bridge from `effectiveSampleSizeCount` to `ProbabilityTheory.mlmcOptimalSampleCount`. -/
theorem effectiveSampleSizeCount_eq_mlmcOptimalSampleCount
    (L : ℕ) (ε : ℝ) (σ_sq C : ℕ → ℝ) (ℓ : ℕ) :
    effectiveSampleSizeCount L ε σ_sq C ℓ =
      mlmcOptimalSampleCount (L + 1) (ε ^ 2) σ_sq C ℓ := by
  rw [effectiveSampleSizeCount_apply, mlmcOptimalSampleCount_apply,
    effectiveSampleSizeReal_eq_mlmcOptimalSampleReal]

/-- Strict positivity of `effectiveSampleSizeReal` for $0 \le \ell \le L$ when $\varepsilon > 0$
and all level variances and costs are strictly positive. -/
theorem effectiveSampleSizeReal_pos {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {σ_sq C : ℕ → ℝ} (hσ : ∀ k ≤ L, 0 < σ_sq k) (hC : ∀ k ≤ L, 0 < C k)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    0 < effectiveSampleSizeReal L ε σ_sq C ℓ := by
  rw [effectiveSampleSizeReal_eq_mlmcOptimalSampleReal]
  exact mlmcOptimalSampleReal_pos (by omega) (sq_pos_of_pos hε)
    (fun k hk ↦ hσ k (by omega)) (fun k hk ↦ hC k (by omega)) (by omega)

/-- Strict positivity of `optimalNeffMultiplier` when $\varepsilon > 0$ and all level variances
and costs are strictly positive. -/
theorem optimalNeffMultiplier_pos {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {σ_sq C : ℕ → ℝ} (hσ : ∀ k ≤ L, 0 < σ_sq k) (hC : ∀ k ≤ L, 0 < C k) :
    0 < optimalNeffMultiplier L ε σ_sq C := by
  rw [optimalNeffMultiplier_apply]
  exact sq_pos_of_pos (mul_pos (div_pos zero_lt_two (sq_pos_of_pos hε))
    (sum_sqrt_sigma_cost_pos hC hσ))

/-- Back-substitution identity: substituting $\sqrt{\lambda} = \frac{2}{\varepsilon^2}
\sum_{k=0}^L \sqrt{\sigma_k^2 C_k}$ into $\sqrt{\lambda \sigma_\ell^2 / C_\ell}$ recovers
`effectiveSampleSizeReal`. -/
theorem stationary_sample_eq_effectiveSampleSizeReal {L : ℕ} {ε lam : ℝ} {σ_sq C : ℕ → ℝ}
    (hlam : 0 ≤ lam) {ℓ : ℕ}
    (hsqrt : Real.sqrt lam = (2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) :
    Real.sqrt (lam * σ_sq ℓ / C ℓ) = effectiveSampleSizeReal L ε σ_sq C ℓ := by
  rw [mul_div_assoc, Real.sqrt_mul hlam, hsqrt, effectiveSampleSizeReal_apply]

/-- Unique KKT stationary point theorem: for $\varepsilon > 0$, $C_\ell > 0$, and
$\sigma_\ell^2 > 0$ ($0 \le \ell \le L$), a positive primal-dual pair $(N, \lambda)$
($\lambda > 0$ and $N_\ell > 0$ for all $0 \le \ell \le L$) satisfies Lagrangian stationarity on
every level $0 \le \ell \le L$ and binding primal feasibility if and only if $N_\ell = N_\ell^*$
for all $0 \le \ell \le L$ and $\lambda = \lambda^*$. -/
theorem neff_kkt_stationary_iff {L : ℕ} {C σ_sq N : ℕ → ℝ} {ε lam : ℝ}
    (hε : 0 < ε) (hC : ∀ ℓ ≤ L, 0 < C ℓ) (hσ : ∀ ℓ ≤ L, 0 < σ_sq ℓ)
    (hlam : 0 < lam) (hN : ∀ ℓ ≤ L, 0 < N ℓ) :
    ((∀ ℓ ≤ L, C ℓ - lam * (σ_sq ℓ / N ℓ ^ 2) = 0) ∧
      (∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ) - ε ^ 2 / 2 = 0) ↔
      (∀ ℓ ≤ L, N ℓ = effectiveSampleSizeReal L ε σ_sq C ℓ) ∧
        lam = ((2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k)) ^ 2 := by
  constructor
  · rintro ⟨hstat, hprim⟩
    have hN_sqrt : ∀ ℓ ≤ L, N ℓ = Real.sqrt (lam * σ_sq ℓ / C ℓ) :=
      fun ℓ hℓ ↦ (neff_stationarity_iff (hC ℓ hℓ) (hσ ℓ hℓ) hlam (hN ℓ hℓ)).mp (hstat ℓ hℓ)
    have hsqrt_lam : Real.sqrt lam =
        (2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k) :=
      (neff_primalFeasibility_sqrt_lam_iff hε hC hσ hlam hN_sqrt).mp hprim
    refine ⟨fun ℓ hℓ ↦ ?_, ?_⟩
    · rw [hN_sqrt ℓ hℓ, stationary_sample_eq_effectiveSampleSizeReal hlam.le hsqrt_lam]
    · rw [← Real.sq_sqrt hlam.le, hsqrt_lam]
  · rintro ⟨hN_eq, hlam_eq⟩
    have hnonneg : 0 ≤ (2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k) :=
      mul_nonneg (div_nonneg zero_le_two (sq_nonneg ε)) (sum_sqrt_sigma_cost_pos hC hσ).le
    have hsqrt_lam : Real.sqrt lam =
        (2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k) := by
      rw [hlam_eq, Real.sqrt_sq hnonneg]
    have hN_sqrt : ∀ ℓ ≤ L, N ℓ = Real.sqrt (lam * σ_sq ℓ / C ℓ) := by
      intro ℓ hℓ
      rw [hN_eq ℓ hℓ, ← stationary_sample_eq_effectiveSampleSizeReal hlam.le hsqrt_lam]
    refine ⟨fun ℓ hℓ ↦ ?_, ?_⟩
    · exact (neff_stationarity_iff (hC ℓ hℓ) (hσ ℓ hℓ) hlam (hN ℓ hℓ)).mpr (hN_sqrt ℓ hℓ)
    · exact (neff_primalFeasibility_sqrt_lam_iff hε hC hσ hlam hN_sqrt).mpr hsqrt_lam

/-- Exact variance constraint attainment of `effectiveSampleSizeReal`:
$\sum_{\ell=0}^L \sigma_\ell^2 / N_\ell^* = \varepsilon^2 / 2$. -/
theorem sum_div_effectiveSampleSizeReal_eq {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {σ_sq C : ℕ → ℝ} (hσ : ∀ ℓ ≤ L, 0 < σ_sq ℓ) (hC : ∀ ℓ ≤ L, 0 < C ℓ) :
    ∑ ℓ ∈ range (L + 1), σ_sq ℓ / effectiveSampleSizeReal L ε σ_sq C ℓ = ε ^ 2 / 2 := by
  have hconv : ∑ ℓ ∈ range (L + 1), σ_sq ℓ / effectiveSampleSizeReal L ε σ_sq C ℓ =
      mlmcTotalVariance (L + 1) (mlmcOptimalSampleReal (L + 1) (ε ^ 2) σ_sq C) σ_sq := by
    rw [mlmcTotalVariance_apply]
    exact sum_congr rfl fun ℓ _ ↦ by rw [effectiveSampleSizeReal_eq_mlmcOptimalSampleReal]
  rw [hconv]
  exact mlmcTotalVariance_mlmcOptimalSampleReal_eq (by omega) (sq_pos_of_pos hε)
    (fun ℓ hℓ ↦ hσ ℓ (by omega)) (fun ℓ hℓ ↦ hC ℓ (by omega))

/-- Closed-form optimal total computational cost for `effectiveSampleSizeReal`: for `ε > 0`,
$\sum_{\ell=0}^L C_\ell N_\ell^* =
\frac{2}{\varepsilon^2}\bigl(\sum_{\ell=0}^L \sqrt{\sigma_\ell^2 C_\ell}\bigr)^2$. -/
theorem sum_cost_effectiveSampleSizeReal_eq {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {σ_sq C : ℕ → ℝ} (hσ : ∀ ℓ ≤ L, 0 ≤ σ_sq ℓ) (hC : ∀ ℓ ≤ L, 0 ≤ C ℓ) :
    ∑ ℓ ∈ range (L + 1), C ℓ * effectiveSampleSizeReal L ε σ_sq C ℓ =
      (2 / ε ^ 2) * (∑ ℓ ∈ range (L + 1), Real.sqrt (σ_sq ℓ * C ℓ)) ^ 2 := by
  have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  have hconv : ∑ ℓ ∈ range (L + 1), C ℓ * effectiveSampleSizeReal L ε σ_sq C ℓ =
      mlmcTotalCost (L + 1) (mlmcOptimalSampleReal (L + 1) (ε ^ 2) σ_sq C) C := by
    rw [mlmcTotalCost_apply]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [effectiveSampleSizeReal_eq_mlmcOptimalSampleReal, mul_comm]
  rw [hconv, mlmcTotalCost_mlmcOptimalSampleReal_eq (ε ^ 2)
    (fun ℓ hℓ ↦ hσ ℓ (by omega)) (fun ℓ hℓ ↦ hC ℓ (by omega)),
    ← mul_div_cancel_right₀ (2 / ε ^ 2) hε2, div_mul_cancel₀ _ hε2]

/-- Global constrained cost optimality of `effectiveSampleSizeReal`: for every positive sample
allocation $N$ ($N_\ell > 0$ for $0 \le \ell \le L$) satisfying the variance bound
$\sum_{\ell=0}^L \sigma_\ell^2 / N_\ell \le \varepsilon^2 / 2$, the total cost of $N^*$ is no
greater than the total cost of $N$. -/
theorem sum_cost_effectiveSampleSizeReal_le {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {N σ_sq C : ℕ → ℝ} (hσ : ∀ ℓ ≤ L, 0 ≤ σ_sq ℓ) (hC : ∀ ℓ ≤ L, 0 ≤ C ℓ)
    (hN : ∀ ℓ ≤ L, 0 < N ℓ)
    (hvar : ∑ ℓ ∈ range (L + 1), σ_sq ℓ / N ℓ ≤ ε ^ 2 / 2) :
    ∑ ℓ ∈ range (L + 1), C ℓ * effectiveSampleSizeReal L ε σ_sq C ℓ ≤
      ∑ ℓ ∈ range (L + 1), C ℓ * N ℓ := by
  have hlhs : ∑ ℓ ∈ range (L + 1), C ℓ * effectiveSampleSizeReal L ε σ_sq C ℓ =
      mlmcTotalCost (L + 1) (mlmcOptimalSampleReal (L + 1) (ε ^ 2) σ_sq C) C := by
    rw [mlmcTotalCost_apply]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [effectiveSampleSizeReal_eq_mlmcOptimalSampleReal, mul_comm]
  have hrhs : ∑ ℓ ∈ range (L + 1), C ℓ * N ℓ = mlmcTotalCost (L + 1) N C := by
    rw [mlmcTotalCost_apply]
    exact sum_congr rfl fun ℓ _ ↦ mul_comm (C ℓ) (N ℓ)
  rw [hlhs, hrhs]
  exact mlmcTotalCost_mlmcOptimalSampleReal_le (sq_pos_of_pos hε)
    (fun ℓ hℓ ↦ hσ ℓ (by omega))
    (fun ℓ hℓ ↦ hC ℓ (by omega))
    (fun ℓ hℓ ↦ hN ℓ (by omega))
    (by rwa [mlmcTotalVariance_apply])

/-- Discrete integer ceiling variance feasibility: rounding `effectiveSampleSizeReal` up to
`effectiveSampleSizeCount` preserves the variance bound
$\sum_{\ell=0}^L \sigma_\ell^2 / \lceil N_\ell^* \rceil_+ \le \varepsilon^2 / 2$. -/
theorem sum_div_effectiveSampleSizeCount_le {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {σ_sq C : ℕ → ℝ} (hσ : ∀ ℓ ≤ L, 0 < σ_sq ℓ) (hC : ∀ ℓ ≤ L, 0 < C ℓ) :
    ∑ ℓ ∈ range (L + 1), σ_sq ℓ / (effectiveSampleSizeCount L ε σ_sq C ℓ : ℝ) ≤ ε ^ 2 / 2 := by
  have hconv : ∑ ℓ ∈ range (L + 1), σ_sq ℓ / (effectiveSampleSizeCount L ε σ_sq C ℓ : ℝ) =
      mlmcTotalVariance (L + 1)
        (fun ℓ ↦ (mlmcOptimalSampleCount (L + 1) (ε ^ 2) σ_sq C ℓ : ℝ)) σ_sq := by
    rw [mlmcTotalVariance_apply]
    exact sum_congr rfl fun ℓ _ ↦ by rw [effectiveSampleSizeCount_eq_mlmcOptimalSampleCount]
  rw [hconv]
  exact mlmcTotalVariance_mlmcOptimalSampleCount_le (by omega) (sq_pos_of_pos hε)
    (fun ℓ hℓ ↦ hσ ℓ (by omega)) (fun ℓ hℓ ↦ hC ℓ (by omega))

/-- Sample-size reduction across adjacent levels under variance-to-cost ratio decay: if
$\sigma_{\ell+1}^2 / C_{\ell+1} < \sigma_\ell^2 / C_\ell$ and
$\sigma_{\ell+1}^2 / C_{\ell+1} \ge 0$, then fewer samples are needed on finer level $\ell + 1$
than on level $\ell$. -/
theorem effectiveSampleSizeReal_lt_of_ratio_lt {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {σ_sq C : ℕ → ℝ} (hσ : ∀ k ≤ L, 0 < σ_sq k) (hC : ∀ k ≤ L, 0 < C k)
    {ℓ : ℕ} (hnonneg : 0 ≤ σ_sq (ℓ + 1) / C (ℓ + 1))
    (hratio : σ_sq (ℓ + 1) / C (ℓ + 1) < σ_sq ℓ / C ℓ) :
    effectiveSampleSizeReal L ε σ_sq C (ℓ + 1) < effectiveSampleSizeReal L ε σ_sq C ℓ := by
  simp only [effectiveSampleSizeReal_apply]
  have hpref : 0 < (2 / ε ^ 2) * ∑ k ∈ range (L + 1), Real.sqrt (σ_sq k * C k) :=
    mul_pos (div_pos zero_lt_two (sq_pos_of_pos hε)) (sum_sqrt_sigma_cost_pos hC hσ)
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hnonneg hratio) hpref

/-- Sample-size reduction under variance decay and nondecreasing level costs: if
$0 \le \sigma_{\ell+1}^2 < \sigma_\ell^2$ and $0 < C_\ell \le C_{\ell+1}$, then
$N_{\ell+1}^* < N_\ell^*$. -/
theorem effectiveSampleSizeReal_lt_of_variance_decay {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {σ_sq C : ℕ → ℝ} (hσ : ∀ k ≤ L, 0 < σ_sq k) (hC : ∀ k ≤ L, 0 < C k)
    {ℓ : ℕ} (hσ_nonneg : 0 ≤ σ_sq (ℓ + 1)) (hσ_lt : σ_sq (ℓ + 1) < σ_sq ℓ)
    (hCℓ_pos : 0 < C ℓ) (hC_mono : C ℓ ≤ C (ℓ + 1)) :
    effectiveSampleSizeReal L ε σ_sq C (ℓ + 1) < effectiveSampleSizeReal L ε σ_sq C ℓ := by
  have hC_succ_pos : 0 < C (ℓ + 1) := lt_of_lt_of_le hCℓ_pos hC_mono
  have hnonneg : 0 ≤ σ_sq (ℓ + 1) / C (ℓ + 1) := div_nonneg hσ_nonneg hC_succ_pos.le
  have hratio : σ_sq (ℓ + 1) / C (ℓ + 1) < σ_sq ℓ / C ℓ := by
    calc σ_sq (ℓ + 1) / C (ℓ + 1)
        ≤ σ_sq (ℓ + 1) / C ℓ :=
          div_le_div_of_nonneg_left hσ_nonneg hCℓ_pos hC_mono
      _ < σ_sq ℓ / C ℓ := div_lt_div_of_pos_right hσ_lt hCℓ_pos
  exact effectiveSampleSizeReal_lt_of_ratio_lt hε hσ hC hnonneg hratio

/-! ### 4. Four-Level MLMCMC Hierarchy Instantiation -/

/-- Concrete four-level ($L = 3$) IACT profile matching the filtered hierarchy regime
($\tau_0 = 39$, $\tau_1 = 5.4$, $\tau_2 = 3.4$, $\tau_3 = 3.1$). -/
noncomputable def fourLevelIACT : ℕ → ℝ
  | 0 => 39
  | 1 => 54 / 10
  | 2 => 34 / 10
  | _ => 31 / 10

lemma fourLevelIACT_def :
    fourLevelIACT = fun ℓ ↦ match ℓ with
      | 0 => 39
      | 1 => 54 / 10
      | 2 => 34 / 10
      | _ => 31 / 10 := by rfl

@[simp, grind =]
lemma fourLevelIACT_zero : fourLevelIACT 0 = 39 := by rfl

@[simp, grind =]
lemma fourLevelIACT_one : fourLevelIACT 1 = 54 / 10 := by rfl

@[simp, grind =]
lemma fourLevelIACT_two : fourLevelIACT 2 = 34 / 10 := by rfl

@[simp, grind =]
lemma fourLevelIACT_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : fourLevelIACT ℓ = 31 / 10 := by
  match ℓ with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

/-- Concrete four-level ($L = 3$) single-solve model evaluation costs with $8\times$
three-dimensional mesh-refinement scaling on finer levels. -/
noncomputable def fourLevelEvalCost : ℕ → ℝ
  | 0 => 1 / 40
  | 1 => 1 / 10
  | 2 => 1
  | _ => 8

lemma fourLevelEvalCost_def :
    fourLevelEvalCost = fun ℓ ↦ match ℓ with
      | 0 => 1 / 40
      | 1 => 1 / 10
      | 2 => 1
      | _ => 8 := by rfl

@[simp, grind =]
lemma fourLevelEvalCost_zero : fourLevelEvalCost 0 = 1 / 40 := by rfl

@[simp, grind =]
lemma fourLevelEvalCost_one : fourLevelEvalCost 1 = 1 / 10 := by rfl

@[simp, grind =]
lemma fourLevelEvalCost_two : fourLevelEvalCost 2 = 1 := by rfl

@[simp, grind =]
lemma fourLevelEvalCost_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : fourLevelEvalCost ℓ = 8 := by
  match ℓ with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

/-- Concrete four-level ($L = 3$) geometric variance-decay profile $\sigma_\ell^2 = 16^{-\ell}$
for $\ell \in \{0, 1, 2, 3\}$. -/
noncomputable def fourLevelVariance : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 16
  | 2 => 1 / 256
  | _ => 1 / 4096

lemma fourLevelVariance_def :
    fourLevelVariance = fun ℓ ↦ match ℓ with
      | 0 => 1
      | 1 => 1 / 16
      | 2 => 1 / 256
      | _ => 1 / 4096 := by rfl

@[simp, grind =]
lemma fourLevelVariance_zero : fourLevelVariance 0 = 1 := by rfl

@[simp, grind =]
lemma fourLevelVariance_one : fourLevelVariance 1 = 1 / 16 := by rfl

@[simp, grind =]
lemma fourLevelVariance_two : fourLevelVariance 2 = 1 / 256 := by rfl

@[simp, grind =]
lemma fourLevelVariance_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : fourLevelVariance ℓ = 1 / 4096 := by
  match ℓ with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

private lemma ceil_fourLevelIACT_zero : ⌈fourLevelIACT 0⌉₊ = 39 := by
  rw [fourLevelIACT_zero]
  norm_num

private lemma ceil_fourLevelIACT_one : ⌈fourLevelIACT 1⌉₊ = 6 := by
  rw [fourLevelIACT_one]
  refine (Nat.ceil_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩

private lemma ceil_fourLevelIACT_two : ⌈fourLevelIACT 2⌉₊ = 4 := by
  rw [fourLevelIACT_two]
  refine (Nat.ceil_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩

private lemma ceil_fourLevelIACT_three : ⌈fourLevelIACT 3⌉₊ = 4 := by
  rw [fourLevelIACT_of_three_le le_rfl]
  refine (Nat.ceil_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩

private lemma effectiveLevelCost_fourLevel_values :
    effectiveLevelCost fourLevelIACT fourLevelEvalCost 0 = 39 / 40 ∧
    effectiveLevelCost fourLevelIACT fourLevelEvalCost 1 = 3 / 5 ∧
    effectiveLevelCost fourLevelIACT fourLevelEvalCost 2 = 488 / 5 ∧
    effectiveLevelCost fourLevelIACT fourLevelEvalCost 3 = 19348 / 5 := by
  have hT1 : effectiveSubsamplingRate fourLevelIACT 1 = 234 := by
    rw [effectiveSubsamplingRate_succ, effectiveSubsamplingRate_zero,
      ceil_fourLevelIACT_zero, ceil_fourLevelIACT_one]
  have hT2 : effectiveSubsamplingRate fourLevelIACT 2 = 936 := by
    rw [effectiveSubsamplingRate_succ, hT1, ceil_fourLevelIACT_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [effectiveLevelCost_zero, ceil_fourLevelIACT_zero, fourLevelEvalCost_zero]
    norm_num
  · rw [effectiveLevelCost_one, ceil_fourLevelIACT_one, fourLevelEvalCost_one]
    norm_num
  · have hIco2 : Ico 1 2 = {1} := rfl
    rw [effectiveLevelCost_apply, hIco2, sum_singleton, ceil_fourLevelIACT_two,
      fourLevelEvalCost_two, hT1, fourLevelEvalCost_one]
    norm_num
  · have hIco3 : Ico 1 3 = insert 1 {2} := rfl
    rw [effectiveLevelCost_apply, hIco3, sum_insert (by simp), sum_singleton,
      ceil_fourLevelIACT_three, fourLevelEvalCost_of_three_le le_rfl,
      hT1, fourLevelEvalCost_one, hT2, fourLevelEvalCost_two]
    norm_num

/-- Non-vacuity and end-to-end verification on a concrete four-level ($L = 3$) MLMCMC hierarchy at
tolerance $\varepsilon = 1 / 10$ ($\varepsilon^2 = 0.01$): effective level costs and optimal
sample sizes are strictly positive across all four levels, the optimal allocation and multiplier
satisfy Lagrangian stationarity (`HasDerivAt ... 0`) and exact variance attainment
$\sum_{\ell=0}^3 \sigma_\ell^2 / N_\ell^* = 1 / 200$, optimal sample counts strictly decrease
from coarse to fine levels ($N_3^* < N_2^* < N_1^* < N_0^*$), and total computational cost is
globally minimal among all feasible positive allocations. -/
theorem fourLevel_hierarchy_nonvacuity :
    let C_bar := effectiveLevelCost fourLevelIACT fourLevelEvalCost
    let N_opt := effectiveSampleSizeReal 3 (1 / 10) fourLevelVariance C_bar
    let lam_opt := optimalNeffMultiplier 3 (1 / 10) fourLevelVariance C_bar
    (∀ ℓ ≤ 3, 0 < C_bar ℓ) ∧
    (∀ ℓ ≤ 3, 0 < N_opt ℓ) ∧
    0 < lam_opt ∧
    (∀ ℓ ≤ 3, HasDerivAt
      (fun t ↦ neffLagrangian 3 C_bar fourLevelVariance (1 / 10)
        (Function.update N_opt ℓ t) lam_opt) 0 (N_opt ℓ)) ∧
    ∑ ℓ ∈ range 4, fourLevelVariance ℓ / N_opt ℓ = 1 / 200 ∧
    (N_opt 3 < N_opt 2 ∧ N_opt 2 < N_opt 1 ∧ N_opt 1 < N_opt 0) ∧
    (∀ N : ℕ → ℝ, (∀ ℓ ≤ 3, 0 < N ℓ) →
      ∑ ℓ ∈ range 4, fourLevelVariance ℓ / N ℓ ≤ 1 / 200 →
      ∑ ℓ ∈ range 4, C_bar ℓ * N_opt ℓ ≤ ∑ ℓ ∈ range 4, C_bar ℓ * N ℓ) := by
  intro C_bar N_opt lam_opt
  rcases effectiveLevelCost_fourLevel_values with ⟨hC0, hC1, hC2, hC3⟩
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hC_pos : ∀ ℓ ≤ 3, 0 < C_bar ℓ := by
    intro ℓ hℓ
    interval_cases ℓ
    · change 0 < effectiveLevelCost fourLevelIACT fourLevelEvalCost 0; rw [hC0]; norm_num
    · change 0 < effectiveLevelCost fourLevelIACT fourLevelEvalCost 1; rw [hC1]; norm_num
    · change 0 < effectiveLevelCost fourLevelIACT fourLevelEvalCost 2; rw [hC2]; norm_num
    · change 0 < effectiveLevelCost fourLevelIACT fourLevelEvalCost 3; rw [hC3]; norm_num
  have hσ_pos : ∀ ℓ ≤ 3, 0 < fourLevelVariance ℓ := by
    intro ℓ hℓ
    interval_cases ℓ
    · rw [fourLevelVariance_zero]; norm_num
    · rw [fourLevelVariance_one]; norm_num
    · rw [fourLevelVariance_two]; norm_num
    · rw [fourLevelVariance_of_three_le le_rfl]; norm_num
  have hN_pos : ∀ ℓ ≤ 3, 0 < N_opt ℓ :=
    fun ℓ hℓ ↦ effectiveSampleSizeReal_pos hε hσ_pos hC_pos hℓ
  have hlam_pos : 0 < lam_opt := optimalNeffMultiplier_pos hε hσ_pos hC_pos
  have hkkt := (neff_kkt_stationary_iff hε hC_pos hσ_pos hlam_pos hN_pos).mpr
    ⟨fun _ _ ↦ rfl, rfl⟩
  have hhalf : ((1 / 10 : ℝ) ^ 2) / 2 = 1 / 200 := by norm_num
  refine ⟨hC_pos, hN_pos, hlam_pos, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    have hd := hasDerivAt_neffLagrangian_update 3 C_bar fourLevelVariance (1 / 10)
      N_opt lam_opt hℓ (hN_pos ℓ hℓ).ne'
    rwa [hkkt.1 ℓ hℓ] at hd
  · rw [← hhalf]
    exact sum_div_effectiveSampleSizeReal_eq hε hσ_pos hC_pos
  · refine ⟨?_, ?_, ?_⟩
    · refine effectiveSampleSizeReal_lt_of_ratio_lt hε hσ_pos hC_pos ?_ ?_
      · change 0 ≤ fourLevelVariance 3 / C_bar 3
        rw [fourLevelVariance_of_three_le le_rfl, show C_bar 3 = 19348 / 5 from hC3]; norm_num
      · change fourLevelVariance 3 / C_bar 3 < fourLevelVariance 2 / C_bar 2
        rw [fourLevelVariance_of_three_le le_rfl, fourLevelVariance_two,
          show C_bar 3 = 19348 / 5 from hC3, show C_bar 2 = 488 / 5 from hC2]; norm_num
    · refine effectiveSampleSizeReal_lt_of_ratio_lt hε hσ_pos hC_pos ?_ ?_
      · change 0 ≤ fourLevelVariance 2 / C_bar 2
        rw [fourLevelVariance_two, show C_bar 2 = 488 / 5 from hC2]; norm_num
      · change fourLevelVariance 2 / C_bar 2 < fourLevelVariance 1 / C_bar 1
        rw [fourLevelVariance_two, fourLevelVariance_one,
          show C_bar 2 = 488 / 5 from hC2, show C_bar 1 = 3 / 5 from hC1]; norm_num
    · refine effectiveSampleSizeReal_lt_of_ratio_lt hε hσ_pos hC_pos ?_ ?_
      · change 0 ≤ fourLevelVariance 1 / C_bar 1
        rw [fourLevelVariance_one, show C_bar 1 = 3 / 5 from hC1]; norm_num
      · change fourLevelVariance 1 / C_bar 1 < fourLevelVariance 0 / C_bar 0
        rw [fourLevelVariance_one, fourLevelVariance_zero,
          show C_bar 1 = 3 / 5 from hC1, show C_bar 0 = 39 / 40 from hC0]; norm_num
  · intro N hN hvar
    rw [← hhalf] at hvar
    exact sum_cost_effectiveSampleSizeReal_le hε
      (fun ℓ hℓ ↦ (hσ_pos ℓ hℓ).le) (fun ℓ hℓ ↦ (hC_pos ℓ hℓ).le) hN hvar

end EffectiveSampleOptimization

end Papers.arxiv_2405_11179
