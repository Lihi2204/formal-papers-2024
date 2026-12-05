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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2406_14327.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2406_14327.ExtendedModels
import Papers.arxiv_2406_14327.NonlinearHaldane
import Papers.arxiv_2406_14327.SelfCorrelatingCFES

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Compiling counterexamples on canonical carriers and sharp repairs for the mathematical statement
discrepancies in Projesh Kumar Roy, *Application of Haldane's statistical correlation theory in
classical systems* (`arXiv:2406.14327v1`, `CFES_part2.tex`):

1. **Deviation functional $\sigma_m$ vs statistical central moment (`eqn:std_dev`, lines 94–99)**:
   `centralMoment` ($\frac{1}{g}\sum_k n_{jk}^m - (\frac{1}{g}\sum_k n_{jk})^m$) agrees with the
   variance at $m = 2$ but differs from the statistical $m$-th central moment
   $\mathbb{E}[(X - \mathbb{E}[X])^m]$ (`ProbabilityTheory.centralMoment`) for $m \ge 3$.
2. **Integer-$m$ necessity claim (`sect:zero_moment_theorem` line 108, `sect:self_corr` line 175)**:
   the equal-a-priori power-sum identity $\sum_k n_{jk}^m = n_j^m / g_j^{m - 1}$
   (`eqn:std_dev_summand`) holds for arbitrary real exponents $r \in \mathbb{R}$ when $n_j > 0$,
   not solely integers.
3. **Maximal correlation at $m = 1$ (`sect:zero_moment_theorem`, line 115)**:
   $\tilde{g}_i(m = 1) \le \tilde{g}_i(m)$ requires physical occupancy $0 \le n_j \le g_j$ and
   repulsive coupling $\gamma_{ij} \ge 0$, failing when $n_j > g_j$ or $\gamma_{ij} < 0$.
4. **Off-diagonal cross-derivative omission in `eqn:maxent` (lines 134–138)**: differentiating
   `stirlingLogModifiedMB` with respect to $\nu_i$ produces a sum over all levels $k$ coupled to
   $i$ via $\gamma_{ki}$; `eqn:maxent` retains only the diagonal $k = i$ term.
5. **Divergence sign at $m = -1$ as $n_i \to 0^+$ (`sect:self_corr`, line 175)**: in the
   $\gamma > 0$ regime, $\tilde{g}_i = g_i - \gamma g_i^2 / n_i \to -\infty$ (not $+\infty$) as
   $n_i \to 0^+$; divergence to $+\infty$ occurs in the attractive regime $\gamma < 0$.
6. **Coupling normalization for FD/BE at $m = 1$ (`sect:self_corr`, line 175)**: substituting
   $m = 1, \gamma = \pm 1$ into `eqn:CFES` yields $1 \mp 2(n_i / g_i)$, whereas the dilute
   Fermi-Dirac and Bose-Einstein factors $1 \mp n_i / g_i$ correspond to $\gamma = \pm 1/2$.
7. **Free-index collision in `eqn:power_series_corr` and `eqn:power_series_corr_modified`
   (lines 186 and 193)**: writing $\tilde{g}_j = g_j - \sum_j \dots \gamma_{ij} \dots$ collides
   the free level index $i$ with the summation index $j$.
8. **Negative-exponent $k$-summand elimination (`sect:extended`, line 198)** and **coefficient
   decay $b_l \to 0$ (`sect:extended`, line 212)**: equal-a-priori elimination holds algebraically
   for $l < 0$ whenever $n_j > 0$ (failing instead by pole divergence as $n_j \to 0^+$), and
   `eqn:max_occupancy_power_series` allows $b_l \not\to 0$ when $0 < n_c < 1$ (e.g. $b_l = 1$,
   $n_c = 1/2$, $\gamma = 1/4$).

## Main declarations

- `Papers.arxiv_2406_14327.erratum_centralMoment_vs_probCentralMoment` and
  `Papers.arxiv_2406_14327.erratum_centralMoment_two_eq_probCentralMoment`: counterexample at
  $m = 3$ (`3 ≠ 0`) and agreement at $m = 2$ against `ProbabilityTheory.centralMoment`.
- `Papers.arxiv_2406_14327.erratum_noninteger_exponent_satisfies_summand`: non-integer exponent
  $r = 1/2$ witness satisfying `eqn:std_dev_summand`.
- `Papers.arxiv_2406_14327.erratum_linear_not_maximal_overpopulated` and
  `Papers.arxiv_2406_14327.erratum_linear_not_maximal_attractive`: counterexamples to
  unrestricted maximal linear correlation when $n_j > g_j$ or $\gamma_{ij} < 0$.
- `Papers.arxiv_2406_14327.claimedMaxEntLogDeriv`,
  `Papers.arxiv_2406_14327.trueMaxEntLogDeriv`,
  `Papers.arxiv_2406_14327.hasDerivAt_stirlingLogModifiedMB_eq_true`,
  `Papers.arxiv_2406_14327.erratum_maxent_counterexample`,
  `Papers.arxiv_2406_14327.erratum_maxent_repair`, and
  `Papers.arxiv_2406_14327.erratum_maxent_repair_diagCoupling`: exact derivative of
  `stirlingLogModifiedMB`, concrete two-level counterexample, and diagonal repair (`eqn:maxent`).
- `Papers.arxiv_2406_14327.erratum_m_neg_one_formula`,
  `Papers.arxiv_2406_14327.erratum_m_neg_one_neg_witness`,
  `Papers.arxiv_2406_14327.erratum_m_neg_one_tendsto_atBot`,
  `Papers.arxiv_2406_14327.erratum_m_neg_one_attractive_tendsto_atTop`, and
  `Papers.arxiv_2406_14327.erratum_fd_be_factor_of_two`: $m = -1$ divergence sign and $m = 1$
  FD/BE factor-of-2 witnesses (`sect:self_corr`, line 175).
- `Papers.arxiv_2406_14327.literalPowerSeriesDegeneracy`,
  `Papers.arxiv_2406_14327.erratum_powerSeries_index_distinction`,
  `Papers.arxiv_2406_14327.erratum_powerSeries_index_repair`,
  `Papers.arxiv_2406_14327.erratum_neg_exponent_eliminates_when_pos`, and
  `Papers.arxiv_2406_14327.erratum_coeff_not_tendsto_zero_lt_one`: Section 4 counterexamples
  and sharp repairs (`sect:extended`, lines 186, 193, 198, 212).
-/

public section

namespace Papers.arxiv_2406_14327

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory

section SectionTwoDiscrepancies

/-- Counterexample showing that `centralMoment` (`eqn:std_dev`, line 97) differs from the
statistical $m$-th central moment `ProbabilityTheory.centralMoment` for $m = 3$: under the uniform
probability measure on `Fin 2` with state occupations `nState = ![0, 2]`, the statistical third
central moment $\mathbb{E}[(X - \mathbb{E}[X])^3]$ vanishes by symmetry whereas
`centralMoment nState 3 = 3`. -/
theorem erratum_centralMoment_vs_probCentralMoment :
    let nState : Fin 2 → ℝ := ![0, 2]
    let μ : Measure (Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    IsProbabilityMeasure μ ∧
      ProbabilityTheory.centralMoment nState 3 μ = 0 ∧
      centralMoment nState 3 = 3 ∧
      centralMoment nState 3 ≠ ProbabilityTheory.centralMoment nState 3 μ := by
  intro nState μ
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
  have hmean : ∫ k : Fin 2, nState k ∂μ = 1 := by
    have hs0 : Integrable nState ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    have hs1 : Integrable nState ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    rw [integral_add_measure hs0 hs1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [nState]
  have hprob3 : ProbabilityTheory.centralMoment nState 3 μ = 0 := by
    unfold ProbabilityTheory.centralMoment
    simp only [Pi.pow_apply, Pi.sub_apply, hmean]
    have hs0 : Integrable (fun x : Fin 2 ↦ (nState x - 1) ^ 3)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    have hs1 : Integrable (fun x : Fin 2 ↦ (nState x - 1) ^ 3)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    rw [integral_add_measure hs0 hs1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [nState]
    norm_num
  have hpaper3 : centralMoment nState 3 = 3 := by
    simp only [centralMoment_apply, Fin.sum_univ_two, nState, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  exact ⟨hprob, hprob3, hpaper3, by linarith⟩

/-- Sharp $m = 2$ agreement for `eqn:std_dev` (line 97): on the two-state uniform probability
space `Fin 2`, `centralMoment nState 2` coincides identically with the statistical variance
`ProbabilityTheory.centralMoment nState 2 μ` for every state occupation vector `nState`. -/
theorem erratum_centralMoment_two_eq_probCentralMoment (nState : Fin 2 → ℝ) :
    let μ : Measure (Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    centralMoment nState 2 = ProbabilityTheory.centralMoment nState 2 μ := by
  intro μ
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hmean : ∫ k : Fin 2, nState k ∂μ = (nState 0 + nState 1) / 2 := by
    have hs0 : Integrable nState ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    have hs1 : Integrable nState ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
      (integrable_dirac (by simp)).smul_measure hhalf
    rw [integral_add_measure hs0 hs1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  unfold ProbabilityTheory.centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply, hmean]
  have hs0 : Integrable (fun x : Fin 2 ↦ (nState x - (nState 0 + nState 1) / 2) ^ 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
    (integrable_dirac (by simp)).smul_measure hhalf
  have hs1 : Integrable (fun x : Fin 2 ↦ (nState x - (nState 0 + nState 1) / 2) ^ 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
    (integrable_dirac (by simp)).smul_measure hhalf
  rw [integral_add_measure hs0 hs1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, centralMoment_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- Counterexample to the claim that $m$ must be an integer to satisfy `eqn:std_dev_summand`
(`CFES_part2.tex`, lines 108 and 175): for non-integer exponent $r = 1/2$ on a level with
$g_0 = 4$ degenerate states and total population $n_0 = 9$ under equal-a-priori occupation
$n_{0k} = 9/4$, both $\sum_k n_{0k}^{1/2}$ and $n_0^{1/2} / g_0^{1/2 - 1}$ evaluate to $6$. -/
theorem erratum_noninteger_exponent_satisfies_summand :
    let gDeg : Unit → ℕ := fun _ ↦ 4
    let n : Unit → ℝ := fun _ ↦ 9
    let nState : ∀ j : Unit, Fin (gDeg j) → ℝ := fun _ _ ↦ 9 / 4
    let r : ℝ := 1 / 2
    IsEqualAPriori gDeg n nState ∧
      (∀ m : ℤ, (m : ℝ) ≠ r) ∧
      (∑ k : Fin (gDeg ()), nState () k ^ r) = n () ^ r / (gDeg () : ℝ) ^ (r - 1) ∧
      (∑ k : Fin (gDeg ()), nState () k ^ r) = 6 := by
  intro gDeg n nState r
  have hEq : IsEqualAPriori gDeg n nState := by
    rw [isEqualAPriori_iff]
    intro j k
    simp [gDeg, n, nState]
  have hnot_int : ∀ m : ℤ, (m : ℝ) ≠ r := by
    intro m hm
    have h2 : (2 * m : ℤ) = (1 : ℤ) := by
      have hreal : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by
        push_cast
        dsimp [r] at hm
        linarith
      exact_mod_cast hreal
    omega
  have hsum := equalAPriori_sum_rpow_eq hEq (j := ()) (by decide) (by norm_num) r
    (Or.inl (by norm_num))
  have hval : (∑ k : Fin (gDeg ()), nState () k ^ r) = 6 := by
    simp only [gDeg, nState, r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h94 : ((9 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [h94]
    norm_num
  exact ⟨hEq, hnot_int, hsum, hval⟩

/-- Overpopulated counterexample to unrestricted maximal linear correlation (`CFES_part2.tex`,
line 115): when $g = 2, n = 4 > g$, and $\gamma = 1 > 0$, quadratic correlation ($m = 2$,
$\tilde{g} = -6$) reduces the degeneracy strictly more than linear correlation ($m = 1$,
$\tilde{g} = -2$). -/
theorem erratum_linear_not_maximal_overpopulated :
    let g : Unit → ℝ := fun _ ↦ 2
    let γ : Unit → Unit → ℝ := fun _ _ ↦ 1
    let n : Unit → ℝ := fun _ ↦ 4
    0 < g () ∧ 0 < n () ∧ 0 < γ () () ∧
      nonlinearHaldaneDegeneracy g γ n 2 () < linearHaldaneDegeneracy g γ n () := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [nonlinearHaldaneDegeneracy_apply, linearHaldaneDegeneracy_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton]
  norm_num

/-- Attractive-coupling counterexample to unrestricted maximal linear correlation (`CFES_part2.tex`,
line 115): even in the dilute regime $0 < n = 1 \le g = 4$, attractive coupling $\gamma = -1 < 0$
yields $\tilde{g}(m = 2) = 17/4 < 5 = \tilde{g}(m = 1)$. -/
theorem erratum_linear_not_maximal_attractive :
    let g : Unit → ℝ := fun _ ↦ 4
    let γ : Unit → Unit → ℝ := fun _ _ ↦ -1
    let n : Unit → ℝ := fun _ ↦ 1
    0 < g () ∧ 0 < n () ∧ n () ≤ g () ∧ γ () () < 0 ∧
      nonlinearHaldaneDegeneracy g γ n 2 () < linearHaldaneDegeneracy g γ n () := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [nonlinearHaldaneDegeneracy_apply, linearHaldaneDegeneracy_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton]
  norm_num

end SectionTwoDiscrepancies

section MaxEntCrossDerivative

variable {ι : Type*} [Fintype ι]

/-- Partial derivative $\partial \ln W_{\mathrm{MB}} / \partial \nu_i$ written in `eqn:maxent`
(`CFES_part2.tex`, lines 134–136) using the Stirling ideal derivative $\ln(g_i / \nu_i)$,
retaining only the diagonal $k = i$ derivative term. -/
@[expose] noncomputable def claimedMaxEntLogDeriv (g : ι → ℝ) (γ : ι → ι → ℝ)
    (m : ℕ) (ν : ι → ℝ) (i : ι) : ℝ :=
  Real.log (g i / ν i) +
    Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
    ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
      nonlinearHaldaneDegeneracy g γ ν m i

/-- Untagged definitional unfolding for `claimedMaxEntLogDeriv`. -/
theorem claimedMaxEntLogDeriv_def (g : ι → ℝ) (γ : ι → ι → ℝ) (m : ℕ) (ν : ι → ℝ) :
    claimedMaxEntLogDeriv g γ m ν = fun i ↦
      Real.log (g i / ν i) +
        Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
          nonlinearHaldaneDegeneracy g γ ν m i := rfl

/-- Evaluation lemma for `claimedMaxEntLogDeriv`. -/
@[simp]
theorem claimedMaxEntLogDeriv_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (m : ℕ) (ν : ι → ℝ) (i : ι) :
    claimedMaxEntLogDeriv g γ m ν i =
      Real.log (g i / ν i) +
        Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
          nonlinearHaldaneDegeneracy g γ ν m i := rfl

/-- Exact partial derivative $\partial \ln W_{\mathrm{MB}} / \partial \nu_i$ of
`stirlingLogModifiedMB` (`eqn:microstates_modified` / `eqn:maxent`), summing over all levels $k$
coupled to $i$ via $\gamma_{ki}$. -/
@[expose] noncomputable def trueMaxEntLogDeriv (g : ι → ℝ) (γ : ι → ι → ℝ)
    (m : ℕ) (ν : ι → ℝ) (i : ι) : ℝ :=
  Real.log (g i / ν i) +
    Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
    ∑ k : ι,
      ν k * (((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
        nonlinearHaldaneDegeneracy g γ ν m k)

/-- Untagged definitional unfolding for `trueMaxEntLogDeriv`. -/
theorem trueMaxEntLogDeriv_def (g : ι → ℝ) (γ : ι → ι → ℝ) (m : ℕ) (ν : ι → ℝ) :
    trueMaxEntLogDeriv g γ m ν = fun i ↦
      Real.log (g i / ν i) +
        Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ∑ k : ι,
          ν k * (((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m k) := rfl

/-- Evaluation lemma for `trueMaxEntLogDeriv`. -/
@[simp]
theorem trueMaxEntLogDeriv_apply (g : ι → ℝ) (γ : ι → ι → ℝ) (m : ℕ) (ν : ι → ℝ) (i : ι) :
    trueMaxEntLogDeriv g γ m ν i =
      Real.log (g i / ν i) +
        Real.log (1 - (1 / g i) * ∑ j : ι, γ i j * (ν j ^ m / g j ^ ((m : ℤ) - 1))) -
        ∑ k : ι,
          ν k * (((m : ℝ) * γ k i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m k) := rfl

/-- Exact coordinate derivative identification: the partial derivative of `stirlingLogModifiedMB`
with respect to $\nu_i$ equals `trueMaxEntLogDeriv` (`eqn:maxent`, lines 134–138). -/
theorem hasDerivAt_stirlingLogModifiedMB_eq_true [DecidableEq ι]
    (g : ι → ℝ) (γ : ι → ι → ℝ) (ν : ι → ℝ) (m : ℕ) (i : ι)
    (hg : ∀ k, 0 < g k) (hν : 0 < ν i)
    (hdeg : ∀ k, 0 < nonlinearHaldaneDegeneracy g γ ν m k) :
    HasDerivAt (fun x ↦ stirlingLogModifiedMB g γ m (Function.update ν i x))
      (trueMaxEntLogDeriv g γ m ν i) (ν i) := by
  simpa only [trueMaxEntLogDeriv_apply] using
    hasDerivAt_stirlingLogModifiedMB_general g γ ν m i hg hν hdeg

/-- Concrete dilute two-level counterexample to `eqn:maxent` (`CFES_part2.tex`, lines 134–138):
with $g_0 = g_1 = 10$, $\nu_0 = \nu_1 = 1$ ($\nu_k / g_k = 1/10$), $m = 1$, and off-diagonal
coupling $\gamma_{10} = 1$ ($\gamma_{00} = \gamma_{01} = \gamma_{11} = 0$), all bare and effective
degeneracies are strictly positive, yet the exact partial derivative of `stirlingLogModifiedMB` at
$i = 0$ differs from `claimedMaxEntLogDeriv` by $-1/9 \ne 0$. -/
theorem erratum_maxent_counterexample :
    let g : Fin 2 → ℝ := fun _ ↦ 10
    let ν : Fin 2 → ℝ := fun _ ↦ 1
    let γ : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0
    (∀ k : Fin 2, 0 < g k) ∧
      (∀ k : Fin 2, 0 < ν k) ∧
      (∀ k : Fin 2, 0 < nonlinearHaldaneDegeneracy g γ ν 1 k) ∧
      deriv (fun x ↦ stirlingLogModifiedMB g γ 1 (Function.update ν 0 x)) (ν 0) =
        claimedMaxEntLogDeriv g γ 1 ν 0 - 1 / 9 ∧
      deriv (fun x ↦ stirlingLogModifiedMB g γ 1 (Function.update ν 0 x)) (ν 0) ≠
        claimedMaxEntLogDeriv g γ 1 ν 0 := by
  intro g ν γ
  have hg : ∀ k : Fin 2, 0 < g k := fun _ ↦ by norm_num [g]
  have hν : ∀ k : Fin 2, 0 < ν k := fun _ ↦ by norm_num [ν]
  have hdeg : ∀ k : Fin 2, 0 < nonlinearHaldaneDegeneracy g γ ν 1 k := by
    intro k
    fin_cases k <;> simp [nonlinearHaldaneDegeneracy_apply, g, ν, γ]
  have hd := (hasDerivAt_stirlingLogModifiedMB_eq_true g γ ν 1 0 hg (hν 0) hdeg).deriv
  have hdiff : trueMaxEntLogDeriv g γ 1 ν 0 = claimedMaxEntLogDeriv g γ 1 ν 0 - 1 / 9 := by
    simp only [trueMaxEntLogDeriv_apply, claimedMaxEntLogDeriv_apply,
      nonlinearHaldaneDegeneracy_apply, Fin.sum_univ_two, g, ν, γ]
    norm_num
  rw [hd]
  exact ⟨hg, hν, hdeg, hdiff, by linarith⟩

/-- Sharp repair for `eqn:maxent` (`CFES_part2.tex`, lines 134–138): when $m \ge 1$ and no
distinct level $k \ne i$ couples to level $i$ ($\gamma_{ki} = 0$ for $k \ne i$), the exact
partial derivative `trueMaxEntLogDeriv` coincides identically with `claimedMaxEntLogDeriv`. -/
theorem erratum_maxent_repair (g : ι → ℝ) (γ : ι → ι → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (ν : ι → ℝ) {i : ι} (hγ : ∀ k : ι, k ≠ i → γ k i = 0) :
    trueMaxEntLogDeriv g γ m ν i = claimedMaxEntLogDeriv g γ m ν i := by
  rw [trueMaxEntLogDeriv_apply, claimedMaxEntLogDeriv_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · have hpow : ν i * ν i ^ (m - 1) = ν i ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    calc
      ν i * (((m : ℝ) * γ i i * ν i ^ (m - 1) / g i ^ ((m : ℤ) - 1)) /
          nonlinearHaldaneDegeneracy g γ ν m i)
        = ((m : ℝ) * γ i i * (ν i * ν i ^ (m - 1)) / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m i := by ring
      _ = ((m : ℝ) * γ i i * ν i ^ m / g i ^ ((m : ℤ) - 1)) /
            nonlinearHaldaneDegeneracy g γ ν m i := by rw [hpow]
  · intro _ _ hki
    simp [hγ _ hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Diagonal-coupling specialization of `erratum_maxent_repair`: for self-correlating systems
$\gamma = \mathrm{diagCoupling}(\gamma_0)$ (`sect:self_corr`, line 154) and $m \ge 1$,
`eqn:maxent` agrees identically with the exact partial derivative. -/
theorem erratum_maxent_repair_diagCoupling [DecidableEq ι] (g : ι → ℝ)
    (γ₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) (ν : ι → ℝ) (i : ι) :
    trueMaxEntLogDeriv g (diagCoupling γ₀) m ν i =
      claimedMaxEntLogDeriv g (diagCoupling γ₀) m ν i :=
  erratum_maxent_repair g (diagCoupling γ₀) hm ν fun _ ↦ diagCoupling_of_ne γ₀

end MaxEntCrossDerivative

section SectionThreeExponentAndNormalization

/-- Closed-form evaluation of `nonlinearHaldaneDegeneracyZpow` at $m = -1$ for a single level
with $g = 1$, $\gamma = 1$, and nonzero occupancy $n () \ne 0$: $\tilde{g} = 1 - 1 / n$
(`sect:self_corr`, line 175). -/
theorem erratum_m_neg_one_formula (n : Unit → ℝ) (_hn : n () ≠ 0) :
    nonlinearHaldaneDegeneracyZpow (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ 1) n (-1) () =
      1 - 1 / n () := by
  simp [nonlinearHaldaneDegeneracyZpow_apply, one_div]

/-- Explicit negative-degeneracy witness at $m = -1$ for $\gamma = 1 > 0$: for any
$0 < x < 1 / 101$, $\tilde{g} < -100$ (`sect:self_corr`, line 175). -/
theorem erratum_m_neg_one_neg_witness {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 101) :
    nonlinearHaldaneDegeneracyZpow (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ 1)
      (fun _ : Unit ↦ x) (-1) () < -100 := by
  rw [erratum_m_neg_one_formula _ hx0.ne']
  have h101 : (101 : ℝ) < 1 / x := by
    rw [lt_div_iff₀ hx0]
    linarith
  linarith

/-- Divergence counterexample for `sect:self_corr` (line 175) in the standing $\gamma > 0$ regime:
at $m = -1$, $\tilde{g}(x) = 1 - 1 / x \to -\infty$ (`Filter.atBot`) rather than $+\infty$ as
$x \to 0^+$. -/
theorem erratum_m_neg_one_tendsto_atBot :
    Tendsto
      (fun x : ℝ ↦
        nonlinearHaldaneDegeneracyZpow (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ 1)
          (fun _ : Unit ↦ x) (-1) ())
      (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have heq :
      (fun x : ℝ ↦
        nonlinearHaldaneDegeneracyZpow (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ 1)
          (fun _ : Unit ↦ x) (-1) ()) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun x : ℝ ↦ 1 + -x⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [erratum_m_neg_one_formula _ hx.ne', one_div, sub_eq_add_neg]
  exact (tendsto_const_nhds.add_atBot
    (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)).congr' heq.symm

/-- Sharp sign repair for `sect:self_corr` (line 175): at $m = -1$, divergence
$\tilde{g}(x) \to +\infty$ (`Filter.atTop`) as $x \to 0^+$ holds in the attractive regime
$\gamma_0 < 0$. -/
theorem erratum_m_neg_one_attractive_tendsto_atTop {γ₀ : ℝ} (hγ : γ₀ < 0) :
    Tendsto
      (fun x : ℝ ↦
        nonlinearHaldaneDegeneracyZpow (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ γ₀)
          (fun _ : Unit ↦ x) (-1) ())
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have heq :
      (fun x : ℝ ↦
        nonlinearHaldaneDegeneracyZpow (fun _ : Unit ↦ 1) (fun _ _ : Unit ↦ γ₀)
          (fun _ : Unit ↦ x) (-1) ()) = fun x : ℝ ↦ 1 + (-γ₀) * x⁻¹ := by
    ext x
    simp only [nonlinearHaldaneDegeneracyZpow_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, zpow_neg_one, one_zpow, div_one]
    ring
  rw [heq]
  exact tendsto_const_nhds.add_atTop
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (neg_pos.mpr hγ))

/-- Factor-of-2 discrepancy for FD/BE couplings at $m = 1$ (`CFES_part2.tex`, line 175):
at $m = 1, \gamma = 1$, `maxOccupancy 1 1 = 1/2` (rather than the Pauli exclusion bound $n_c = 1$,
which occurs at $\gamma = 1/2$), and for any positive state ($g_0 = 10, n_0 = 1$), the $\gamma = 1$
and $\gamma = 1/2$ prefactors of `eqn:CFES` are distinct ($4/5 \ne 9/10$). -/
theorem erratum_fd_be_factor_of_two :
    maxOccupancy 1 1 = 1 / 2 ∧
      maxOccupancy (1 / 2) 1 = 1 ∧
      (1 - ((1 : ℝ) + 1) * 1 * ((1 : ℝ) ^ 1 / (10 : ℝ) ^ 1)) ≠
        (1 - (1 : ℝ) / (10 : ℝ)) ∧
      (1 - ((1 : ℝ) + 1) * (1 / 2 : ℝ) * ((1 : ℝ) ^ 1 / (10 : ℝ) ^ 1)) =
        (1 - (1 : ℝ) / (10 : ℝ)) := by
  simp only [maxOccupancy_apply, Nat.cast_one, div_one, Real.rpow_one]
  norm_num

end SectionThreeExponentAndNormalization

section SectionFourDiscrepancies

variable {ι : Type*} [Fintype ι]

/-- Literal right-hand side of `eqn:power_series_corr_modified` (`CFES_part2.tex`, line 193)
when the leading degeneracy $g_j$ is evaluated at a free index $j$ distinct from the coupling
row index $i$. -/
@[expose] noncomputable def literalPowerSeriesDegeneracy (g : ι → ℝ) (γ : ι → ι → ℝ)
    (b : ℕ → ℝ) (n : ι → ℝ) (i j : ι) : ℝ :=
  g j - ∑ j' : ι, γ i j' * (∑' l : ℕ, b l * (n j' ^ l / g j' ^ ((l : ℤ) - 1)))

/-- Untagged definitional unfolding for `literalPowerSeriesDegeneracy`. -/
theorem literalPowerSeriesDegeneracy_def (g : ι → ℝ) (γ : ι → ι → ℝ)
    (b : ℕ → ℝ) (n : ι → ℝ) :
    literalPowerSeriesDegeneracy g γ b n = fun i j ↦
      g j - ∑ j' : ι, γ i j' * (∑' l : ℕ, b l * (n j' ^ l / g j' ^ ((l : ℤ) - 1))) := rfl

/-- Evaluation lemma for `literalPowerSeriesDegeneracy`. -/
@[simp]
theorem literalPowerSeriesDegeneracy_apply (g : ι → ℝ) (γ : ι → ι → ℝ)
    (b : ℕ → ℝ) (n : ι → ℝ) (i j : ι) :
    literalPowerSeriesDegeneracy g γ b n i j =
      g j - ∑ j' : ι, γ i j' * (∑' l : ℕ, b l * (n j' ^ l / g j' ^ ((l : ℤ) - 1))) := rfl

/-- Separation witness for the free-index collision in `eqn:power_series_corr_modified`
(`CFES_part2.tex`, line 193): on a two-level system with $g_0 = 1$, $g_1 = 2$,
$\gamma = \mathrm{diagCoupling}(1)$, $b_1 = 1$ ($b_l = 0$ for $l \ne 1$), $n_0 = 0$, and
$n_1 = 1$, the corrected index-$i$ degeneracy at $i = 0$ equals $1$ whereas the literal
index-$j$ right-hand side with $j = 1$ equals $2$. -/
theorem erratum_powerSeries_index_distinction :
    let g : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let γ : Fin 2 → Fin 2 → ℝ := diagCoupling 1
    let b : ℕ → ℝ := fun l ↦ if l = 1 then 1 else 0
    let n : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    powerSeriesDegeneracy g γ b n 0 = 1 ∧
      literalPowerSeriesDegeneracy g γ b n 0 1 = 2 ∧
      powerSeriesDegeneracy g γ b n 0 ≠ literalPowerSeriesDegeneracy g γ b n 0 1 := by
  dsimp only
  have htsum0 :
      (∑' l : ℕ,
        (if l = 1 then (1 : ℝ) else 0) * ((0 : ℝ) ^ l / (1 : ℝ) ^ ((l : ℤ) - 1))) = 0 := by
    rw [tsum_eq_single 1]
    · simp
    · intro l hl
      simp [hl]
  have htsum1 :
      (∑' l : ℕ,
        (if l = 1 then (1 : ℝ) else 0) * ((1 : ℝ) ^ l / (2 : ℝ) ^ ((l : ℤ) - 1))) = 1 := by
    rw [tsum_eq_single 1]
    · simp
    · intro l hl
      simp [hl]
  have h1 :
      powerSeriesDegeneracy (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)
        (diagCoupling 1) (fun l : ℕ ↦ if l = 1 then (1 : ℝ) else 0)
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 0 = 1 := by
    simp only [powerSeriesDegeneracy_apply, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
      one_ne_zero, diagCoupling_self, ne_eq, zero_ne_one, not_false_eq_true, diagCoupling_of_ne]
    rw [htsum0, htsum1]
    norm_num
  have h2 :
      literalPowerSeriesDegeneracy (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2)
        (diagCoupling 1) (fun l : ℕ ↦ if l = 1 then (1 : ℝ) else 0)
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 0 1 = 2 := by
    simp only [literalPowerSeriesDegeneracy_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero,
      ↓reduceIte, diagCoupling_self, ne_eq, zero_ne_one, not_false_eq_true, diagCoupling_of_ne]
    rw [htsum0, htsum1]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- Free-index repair for `eqn:power_series_corr_modified` (`CFES_part2.tex`, line 193):
identifying the leading degeneracy index $j$ with the free coupling row index $i$ recovers
`powerSeriesDegeneracy g γ b n i`. -/
theorem erratum_powerSeries_index_repair (g : ι → ℝ) (γ : ι → ι → ℝ) (b : ℕ → ℝ)
    (n : ι → ℝ) (i : ι) :
    literalPowerSeriesDegeneracy g γ b n i i = powerSeriesDegeneracy g γ b n i := rfl

/-- Witness for `CFES_part2.tex`, line 198: for strictly positive level populations
($g_0 = 2, n_0 = 4, n_{0k} = 2$), equal-a-priori $k$-summand elimination holds exactly for the
negative-exponent $l = -1$ series (`powerSeriesNegStateDegeneracy = powerSeriesNegDegeneracy = 1`),
whereas the physical breakdown occurs in the zero-occupancy limit $n_0 \to 0^+$
(`powerSeriesNegDegeneracy_singular_at_zero`). -/
theorem erratum_neg_exponent_eliminates_when_pos :
    let gDeg : Unit → ℕ := fun _ ↦ 2
    let γ : Unit → Unit → ℝ := fun _ _ ↦ 1
    let cNeg : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    let n : Unit → ℝ := fun _ ↦ 4
    let nState : ∀ j : Unit, Fin (gDeg j) → ℝ := fun _ _ ↦ 2
    IsEqualAPriori gDeg n nState ∧
      powerSeriesNegStateDegeneracy gDeg γ cNeg nState () =
        powerSeriesNegDegeneracy (fun j ↦ (gDeg j : ℝ)) γ cNeg n () ∧
      powerSeriesNegStateDegeneracy gDeg γ cNeg nState () = 1 := by
  intro gDeg γ cNeg n nState
  have hEq : IsEqualAPriori gDeg n nState := by
    rw [isEqualAPriori_iff]
    intro j k
    simp [gDeg, n, nState]
    norm_num
  have hred := powerSeriesNegStateDegeneracy_eq_modified gDeg γ cNeg n nState hEq
    (fun _ ↦ by decide) (fun _ ↦ by norm_num [n]) ()
  have hval : powerSeriesNegStateDegeneracy gDeg γ cNeg nState () = 1 := by
    simp only [powerSeriesNegStateDegeneracy_apply, gDeg, γ, nState, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_mul]
    have htsum : (∑' p : ℕ, cNeg (p + 1) * (2 : ℝ) ^ (-(p + 1 : ℤ))) = 1 / 2 := by
      rw [tsum_eq_single 0]
      · simp only [cNeg, ↓reduceIte, Nat.cast_zero, zero_add, zpow_neg_one]
        norm_num
      · intro p hp
        have hp1 : p + 1 ≠ 1 := by omega
        simp only [cNeg, hp1, ↓reduceIte, zero_mul]
    rw [htsum]
    norm_num
  exact ⟨hEq, hred, hval⟩

/-- Counterexample to `CFES_part2.tex`, line 212 ($b_l \to 0$ as $l \to \infty$ for $\gamma > 0$)
when $0 < n_c < 1$: taking constant coefficients $b_l = 1$, $n_c = 1/2$, and $\gamma = 1/4 > 0$,
the series $\sum_{l=0}^\infty (l + 1) b_l n_c^l$ converges to $4 = 1 / \gamma$ (satisfying
`eqn:max_occupancy_power_series` with equality), yet $b_l = 1 \not\to 0$. Compare the sharp repair
`powerSeries_coeff_tendsto_zero` under $n_c \ge 1$. -/
theorem erratum_coeff_not_tendsto_zero_lt_one :
    let b : ℕ → ℝ := fun _ ↦ 1
    let n_c : ℝ := 1 / 2
    let γ : ℝ := 1 / 4
    0 < γ ∧ 0 < n_c ∧
      Summable (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * n_c ^ l) ∧
      0 ≤ (∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l) ∧
      (∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l) ≤ 1 / γ ∧
      (∑' l : ℕ, ((l : ℝ) + 1) * b l * n_c ^ l) = 4 ∧
      ¬Tendsto b atTop (nhds 0) := by
  intro b n_c γ
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hhs1 : HasSum (fun l : ℕ ↦ (l : ℝ) * (1 / 2 : ℝ) ^ l)
      ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hhs2 : HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l) ((1 - (1 / 2 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hhs : HasSum (fun l : ℕ ↦ ((l : ℝ) + 1) * b l * n_c ^ l) 4 := by
    have hcomb := hhs1.add hhs2
    have hval : (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2 + (1 - (1 / 2 : ℝ))⁻¹ = 4 := by norm_num
    rw [hval] at hcomb
    refine hcomb.congr_fun fun l ↦ ?_
    simp only [b, n_c]
    ring
  have hnot : ¬Tendsto b atTop (nhds 0) := by
    intro hlim
    have h1 : Tendsto b atTop (nhds 1) := tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim h1
    norm_num at h01
  exact ⟨by norm_num, by norm_num, hhs.summable, by rw [hhs.tsum_eq]; norm_num,
    by rw [hhs.tsum_eq]; norm_num [γ], hhs.tsum_eq, hnot⟩

end SectionFourDiscrepancies

end Papers.arxiv_2406_14327
