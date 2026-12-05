module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim and Dae San Kim, "Generalization of Spivey's
recurrence relation", arXiv:2404.02413v1 (2024-04-02),
https://arxiv.org/abs/2404.02413v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.02413/README.md. -/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.RStirling
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Probabilistic $r$-Stirling Numbers and Probabilistic $r$-Bell Polynomials

This module formalizes the probabilistic $r$-Stirling numbers of the second kind
$\genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,Y}$ and the probabilistic $r$-Bell polynomials
$\phi_{n,r}^{Y}(x)$ associated with a real-valued random variable $Y$ whose moment-generating
function exists in a neighborhood of the origin, together with their analytic and formal
exponential generating functions, alternating partial-sum moment formulas, incomplete and complete
Bell polynomial expansions, constant-$1$ classical specializations, and binomial recurrence
relations.

## Main declarations

- **Partial sums of random variables**:
  `Papers.arxiv_2404_02413.partialSum`, `Papers.arxiv_2404_02413.partialSum_def`,
  `Papers.arxiv_2404_02413.partialSum_zero`, `Papers.arxiv_2404_02413.partialSum_succ`,
  `Papers.arxiv_2404_02413.partialSum_eq_sum_fin`,
  `Papers.arxiv_2404_02413.integrableExpSet_add_const`,
  `Papers.arxiv_2404_02413.mem_interior_integrableExpSet_partialSum`,
  `Papers.arxiv_2404_02413.mem_interior_integrableExpSet_partialSum_add_const`,
  `Papers.arxiv_2404_02413.mgf_partialSum`, `Papers.arxiv_2404_02413.eventually_mgf_partialSum`.
- **Moment-generating function Taylor expansions**:
  `Papers.arxiv_2404_02413.hasSum_moment_div_factorial_mgf`,
  `Papers.arxiv_2404_02413.exists_pos_hasSum_moment_div_factorial_mgf`,
  `Papers.arxiv_2404_02413.taylorSeries_mgf_sub_one_zero`.
- **Probabilistic $r$-Stirling numbers of the second kind**:
  `Papers.arxiv_2404_02413.probRStirlingSecond`, `Papers.arxiv_2404_02413.probStirlingSecond`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_def`,
  `Papers.arxiv_2404_02413.probStirlingSecond_def`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_zero_left`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_zero_zero`,
  `Papers.arxiv_2404_02413.probStirlingSecond_zero_zero`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_zero_right`,
  `Papers.arxiv_2404_02413.taylorSeries_probRStirling_egf_zero`,
  `Papers.arxiv_2404_02413.taylorSeries_probRStirling_egf_zero_eq_mul_rescale`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_eq_sum_incompleteBellPoly`,
  `Papers.arxiv_2404_02413.probStirlingSecond_eq_incompleteBellPoly`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_eq_zero_of_lt`,
  `Papers.arxiv_2404_02413.probStirlingSecond_eq_zero_of_lt`,
  `Papers.arxiv_2404_02413.hasSum_probRStirlingSecond_div_factorial_of_subset`,
  `Papers.arxiv_2404_02413.hasSum_probRStirlingSecond_add_div_factorial_of_subset`,
  `Papers.arxiv_2404_02413.exists_pos_hasSum_probRStirlingSecond_div_factorial`,
  `Papers.arxiv_2404_02413.exists_pos_hasSum_probRStirlingSecond_add_div_factorial`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_const_one`,
  `Papers.arxiv_2404_02413.probStirlingSecond_const_one`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_eq_alternating_sum`,
  `Papers.arxiv_2404_02413.probStirlingSecond_eq_alternating_sum`.
- **Probabilistic $r$-Bell polynomials and numbers**:
  `Papers.arxiv_2404_02413.probRBellPoly`, `Papers.arxiv_2404_02413.probRBell`,
  `Papers.arxiv_2404_02413.probBellPoly`, `Papers.arxiv_2404_02413.probBell`,
  `Papers.arxiv_2404_02413.probRBellPoly_def`, `Papers.arxiv_2404_02413.probRBell_def`,
  `Papers.arxiv_2404_02413.probBellPoly_def`, `Papers.arxiv_2404_02413.probBell_def`,
  `Papers.arxiv_2404_02413.probRBellPoly_zero_left`,
  `Papers.arxiv_2404_02413.probRBell_zero_left`,
  `Papers.arxiv_2404_02413.probRBellPoly_one`, `Papers.arxiv_2404_02413.probBellPoly_one`,
  `Papers.arxiv_2404_02413.probRBellPoly_zero_right`, `Papers.arxiv_2404_02413.probBellPoly_zero`,
  `Papers.arxiv_2404_02413.probRBell_zero_right`, `Papers.arxiv_2404_02413.probBell_zero`,
  `Papers.arxiv_2404_02413.probRBellPoly_const_one`,
  `Papers.arxiv_2404_02413.probBellPoly_const_one`,
  `Papers.arxiv_2404_02413.probRBellPoly_eq_sum_incompleteBellPoly`,
  `Papers.arxiv_2404_02413.probRBellPoly_eq_sum_completeBellPoly`,
  `Papers.arxiv_2404_02413.probBellPoly_eq_completeBellPoly`,
  `Papers.arxiv_2404_02413.taylorSeries_exp_mgf_mul_exp_zero`,
  `Papers.arxiv_2404_02413.iteratedDeriv_exp_mgf_mul_exp_zero`,
  `Papers.arxiv_2404_02413.hasSum_probRBellPoly_div_factorial_of_subset`,
  `Papers.arxiv_2404_02413.exists_pos_hasSum_probRBellPoly_div_factorial`,
  `Papers.arxiv_2404_02413.hasSum_probBellPoly_div_factorial_of_subset`,
  `Papers.arxiv_2404_02413.exists_pos_hasSum_probBellPoly_div_factorial`,
  `Papers.arxiv_2404_02413.hasSum_probBell_div_factorial_of_subset`,
  `Papers.arxiv_2404_02413.exists_pos_hasSum_probBell_div_factorial`,
  `Papers.arxiv_2404_02413.probRBellPoly_succ`, `Papers.arxiv_2404_02413.probBellPoly_succ`,
  `Papers.arxiv_2404_02413.exists_probRBellPoly_nonconstant_witness`.

## Source correspondence

In `main.tex` (`arXiv:2404.02413v1`):
- Section 1 (lines 66, 151–167, `\eqref{16}`, `\eqref{17}`, `\eqref{18}`):
  `partialSum`, `hasSum_moment_div_factorial_mgf`, `exists_pos_hasSum_moment_div_factorial_mgf`,
  `probStirlingSecond`, `probStirlingSecond_eq_alternating_sum`, `probBellPoly`, `probBell`,
  `probBellPoly_succ`.
- Section 2 (lines 171–242, `\eqref{19}`–`\eqref{26}`, `\eqref{30}`, Theorems 2.1–2.4):
  `probRStirlingSecond`, `hasSum_probRStirlingSecond_add_div_factorial_of_subset`,
  `exists_pos_hasSum_probRStirlingSecond_add_div_factorial`, `probRStirlingSecond_const_one`,
  `probRStirlingSecond_eq_alternating_sum` (Theorem 2.1), `probRBellPoly`, `probRBell`,
  `probRBellPoly_const_one`, `hasSum_probRBellPoly_div_factorial_of_subset` and
  `exists_pos_hasSum_probRBellPoly_div_factorial` (Theorem 2.2 / `\eqref{23}`),
  `probRBellPoly_eq_sum_incompleteBellPoly` (Theorem 2.3), `probRBellPoly_succ` (Theorem 2.4),
  `hasSum_probBell_div_factorial_of_subset` and `exists_pos_hasSum_probBell_div_factorial`
  (`\eqref{26}`), `hasSum_probBellPoly_div_factorial_of_subset` and
  `exists_pos_hasSum_probBellPoly_div_factorial` (`\eqref{30}`).
-/

@[expose] public section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2404_02413

/-! ### 1. Partial sums of sequences of random variables -/

/-- Partial sum $S_k(\omega) = \sum_{i=0}^{k-1} Y_i(\omega)$ of the first $k$ terms of a sequence
of real-valued random variables $Y_{\mathrm{seq}}$. -/
def partialSum {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, Y_seq i ω

/-- Definitional unfolding of `Papers.arxiv_2404_02413.partialSum`. -/
theorem partialSum_def {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum Y_seq k ω = ∑ i ∈ Finset.range k, Y_seq i ω :=
  rfl

@[simp, grind =]
theorem partialSum_zero {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (ω : Ω) :
    partialSum Y_seq 0 ω = 0 := by
  simp [partialSum_def]

/-- Step recurrence $S_{k+1}(\omega) = S_k(\omega) + Y_k(\omega)$ for `partialSum`. -/
@[simp, grind =]
theorem partialSum_succ {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum Y_seq (k + 1) ω = partialSum Y_seq k ω + Y_seq k ω := by
  rw [partialSum_def, partialSum_def, Finset.sum_range_succ]

/-- Reindexing `partialSum Y_seq k ω` as a finite sum over `Fin k`. -/
theorem partialSum_eq_sum_fin {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialSum Y_seq k ω = ∑ i : Fin k, Y_seq i.1 ω := by
  rw [partialSum_def, Fin.sum_univ_eq_sum_range (fun i ↦ Y_seq i ω)]

private lemma partialSum_eq_sum_range {Ω : Type*} (Y_seq : ℕ → Ω → ℝ) (k : ℕ) :
    partialSum Y_seq k = ∑ i ∈ Finset.range k, Y_seq i := by
  ext ω
  rw [partialSum_def, Finset.sum_apply]

/-- Shifting a random variable by a deterministic constant preserves `integrableExpSet`. -/
@[simp]
theorem integrableExpSet_add_const {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (c : ℝ) :
    integrableExpSet (fun ω ↦ X ω + c) μ = integrableExpSet X μ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hmul := h.mul_const (Real.exp (-(t * c)))
    refine hmul.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [mul_add, Real.exp_add, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · intro h
    have hmul := h.mul_const (Real.exp (t * c))
    refine hmul.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [mul_add, Real.exp_add]

private lemma integrableExpSet_subset_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (h_indep : iIndepFun Y_seq μ) (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (j : ℕ) :
    integrableExpSet Y μ ⊆ integrableExpSet (partialSum Y_seq j) μ := by
  have h_meas : ∀ i, AEMeasurable (Y_seq i) μ := fun i ↦ (h_ident i).aemeasurable_fst
  induction j with
  | zero =>
    intro t _
    change Integrable (fun ω ↦ Real.exp (t * partialSum Y_seq 0 ω)) μ
    simp only [partialSum_zero, mul_zero, Real.exp_zero]
    exact integrable_const 1
  | succ j ih =>
    intro t ht
    have ht_j : Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ Finset.range j, Y_seq i) ω)) μ := by
      rw [← partialSum_eq_sum_range]
      exact ih ht
    have ht_Yj : Integrable (fun ω ↦ Real.exp (t * Y_seq j ω)) μ := by
      have heq := integrableExpSet_eq_of_mgf (mgf_congr_identDistrib (h_ident j)).symm
      have hmem : t ∈ integrableExpSet (Y_seq j) μ := heq ▸ ht
      exact hmem
    have hind : IndepFun (∑ i ∈ Finset.range j, Y_seq i) (Y_seq j) μ :=
      h_indep.indepFun_finsetSum_of_notMem₀ h_meas Finset.notMem_range_self
    have hsum := hind.integrable_exp_mul_add ht_j ht_Yj
    change Integrable (fun ω ↦ Real.exp (t * partialSum Y_seq (j + 1) ω)) μ
    refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Pi.add_apply, ← partialSum_eq_sum_range, partialSum_succ]

/-- For an independent sequence `Y_seq` of copies of `Y` whose moment-generating function exists in
a neighborhood of `0`, the moment-generating function of every partial sum `partialSum Y_seq j`
also exists in a neighborhood of `0`. -/
theorem mem_interior_integrableExpSet_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (j : ℕ) :
    0 ∈ interior (integrableExpSet (partialSum Y_seq j) μ) :=
  interior_mono (integrableExpSet_subset_partialSum h_indep h_ident j) hY

/-- For an independent sequence `Y_seq` of copies of `Y` whose moment-generating function exists in
a neighborhood of `0`, `0` belongs to the interior of `integrableExpSet` for every shifted partial
sum `ω ↦ partialSum Y_seq j ω + c`. -/
theorem mem_interior_integrableExpSet_partialSum_add_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (j : ℕ) (c : ℝ) :
    0 ∈ interior (integrableExpSet (fun ω ↦ partialSum Y_seq j ω + c) μ) := by
  rw [integrableExpSet_add_const]
  exact mem_interior_integrableExpSet_partialSum hY h_indep h_ident j

/-- Moment-generating function of the $j$-th partial sum of independent copies of $Y$:
$\mathrm{mgf}_{S_j}(t) = (\mathrm{mgf}_Y(t))^j$. -/
theorem mgf_partialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {Y_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (j : ℕ) (t : ℝ) :
    mgf (partialSum Y_seq j) μ t = (mgf Y μ t) ^ j := by
  have h_meas : ∀ i, AEMeasurable (Y_seq i) μ := fun i ↦ (h_ident i).aemeasurable_fst
  rw [partialSum_eq_sum_range, h_indep.mgf_sum₀ h_meas (Finset.range j)]
  calc
    ∏ i ∈ Finset.range j, mgf (Y_seq i) μ t
      = ∏ _i ∈ Finset.range j, mgf Y μ t :=
        Finset.prod_congr rfl fun i _ ↦ mgf_congr_of_identDistrib _ _ (h_ident i) t
    _ = (mgf Y μ t) ^ j := by rw [Finset.prod_const, Finset.card_range]

/-- Germ form of `mgf_partialSum` on `nhds 0`. -/
theorem eventually_mgf_partialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {Y_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (j : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), mgf (partialSum Y_seq j) μ t = (mgf Y μ t) ^ j :=
  Eventually.of_forall (mgf_partialSum h_indep h_ident j)

/-! ### 2. Analytic and formal Taylor expansions of the moment-generating function -/

private lemma taylorSeries_eq_mk_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) :
    TauCeti.taylorSeries f 0 = PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial : 𝕜) := by
  ext n
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_mk]

private lemma taylorSeries_rexp_const_mul_zero (c : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ Real.exp (c * t)) 0 =
      PowerSeries.rescale c (PowerSeries.exp ℝ) := by
  have h_ana : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (c * t)) 0 :=
    (analyticAt_const.mul analyticAt_id).rexp
  rw [taylorSeries_eq_mk_iteratedDeriv h_ana]
  ext n
  rw [PowerSeries.coeff_mk, congrFun (iteratedDeriv_exp_const_mul n c) 0, mul_zero, Real.exp_zero,
    mul_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast]
  push_cast
  ring

private lemma hasSum_iteratedDeriv_of_complex_ball {ρ : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ρ))
    (h_eq : ∀ u : ℝ, |u| < ρ → (F u).re = f u) {t : ℝ} (ht : |t| < ρ) :
    HasSum (fun n : ℕ ↦ iteratedDeriv n f 0 * t ^ n / (n.factorial : ℝ)) (f t) := by
  have hρ : 0 < ρ := (abs_nonneg t).trans_lt ht
  have hF_ana : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) ρ) :=
    hF.analyticOnNhd Metric.isOpen_ball
  have hderiv : ∀ n : ℕ, ∀ u : ℝ, |u| < ρ → (iteratedDeriv n F u).re = iteratedDeriv n f u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simpa using h_eq u hu
    | succ n ih =>
      intro u hu
      have hu_ball : (u : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hu
      have h_nhds : Set.Ioo (-ρ) ρ ∈ 𝓝 u := isOpen_Ioo.mem_nhds (abs_lt.mp hu)
      have hev : (fun v : ℝ ↦ (iteratedDeriv n F v).re) =ᶠ[𝓝 u] iteratedDeriv n f := by
        filter_upwards [h_nhds] with v hv using ih v (abs_lt.mpr hv)
      have hdF : HasDerivAt (iteratedDeriv n F) (deriv (iteratedDeriv n F) u) u := by
        rw [iteratedDeriv_eq_iterate]
        exact ((hF_ana.iterated_deriv n) u hu_ball).differentiableAt.hasDerivAt
      have hdf : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n F) u).re u :=
        (EventuallyEq.hasDerivAt_iff hev).mp hdF.real_of_complex
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hdf.deriv]
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hC := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hF ht_ball)
  rw [← h_eq t ht]
  refine hC.congr_fun fun n ↦ ?_
  have hterm : ((n.factorial : ℂ)⁻¹ • ((t : ℂ) - 0) ^ n • iteratedDeriv n F 0) =
      (((t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * iteratedDeriv n F 0) := by
    rw [sub_zero, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h0_lt : |(0 : ℝ)| < ρ := by simpa using hρ
  have h0_re : (iteratedDeriv n F 0).re = iteratedDeriv n f 0 := by
    simpa using hderiv n 0 h0_lt
  rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h0_re]
  ring

private lemma differentiableOn_complexMGF_ball {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {ρ : ℝ} (hY : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ) :
    DifferentiableOn ℂ (complexMGF Y μ) (Metric.ball (0 : ℂ) ρ) := by
  have hint : Set.Ioo (-ρ) ρ ⊆ interior (integrableExpSet Y μ) :=
    isOpen_Ioo.subset_interior_iff.mpr hY
  refine differentiableOn_complexMGF.mono fun z hz ↦ hint ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)

/-- Power series expansion of the moment-generating function $\mathrm{mgf}_Y(t) =
\sum_{n=0}^{\infty} \mathbb{E}[Y^n] \frac{t^n}{n!}$ on $(- \rho, \rho)$ whenever
$(-\rho, \rho) \subseteq \mathrm{integrableExpSet}(Y, \mu)$. -/
theorem hasSum_moment_div_factorial_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hY : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ)
    {t : ℝ} (ht : |t| < ρ) :
    HasSum (fun n : ℕ ↦ μ[Y ^ n] * t ^ n / (n.factorial : ℝ)) (mgf Y μ t) := by
  have h0 : 0 ∈ interior (integrableExpSet Y μ) :=
    isOpen_Ioo.subset_interior_iff.mpr hY ⟨by linarith, hρ⟩
  have hsum := hasSum_iteratedDeriv_of_complex_ball (differentiableOn_complexMGF_ball hY)
    (fun u _ ↦ re_complexMGF_ofReal u) ht
  exact hsum.congr_fun fun n ↦ by rw [iteratedDeriv_mgf_zero h0 n]

/-- Existence of a positive radius $\rho > 0$ on which $\mathrm{mgf}_Y(t) =
\sum_{n=0}^{\infty} \mathbb{E}[Y^n] \frac{t^n}{n!}$ converges for all $|t| < \rho$, assuming $0$
lies in the interior of `integrableExpSet Y μ`. -/
theorem exists_pos_hasSum_moment_div_factorial_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    ∃ ρ > 0, ∀ t : ℝ, |t| < ρ →
      HasSum (fun n : ℕ ↦ μ[Y ^ n] * t ^ n / (n.factorial : ℝ)) (mgf Y μ t) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hY)
  have hsub : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ := by
    intro u hu
    exact hball (by simpa [Metric.mem_ball, dist_zero_right, abs_lt] using hu)
  exact ⟨ρ, hρ, fun t ht ↦ hasSum_moment_div_factorial_mgf hρ hsub ht⟩

/-- Formal Taylor series of $t \mapsto \mathrm{mgf}_Y(t) - 1$ at $0$ equals the formal exponential
generating series $\sum_{m=1}^{\infty} \frac{\mathbb{E}[Y^m]}{m!} X^m$. -/
theorem taylorSeries_mgf_sub_one_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    TauCeti.taylorSeries (fun t : ℝ ↦ mgf Y μ t - 1) 0 =
      PowerSeries.expGenSeries (fun m ↦ μ[Y ^ m]) := by
  have h_ana : AnalyticAt ℝ (fun t : ℝ ↦ mgf Y μ t - 1) 0 :=
    (analyticAt_mgf hY).sub analyticAt_const
  rw [taylorSeries_eq_mk_iteratedDeriv h_ana]
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_expGenSeries_zero, iteratedDeriv_zero, mgf_zero,
      sub_self, zero_div]
  | succ m =>
    have hfun : (fun t : ℝ ↦ mgf Y μ t - 1) = mgf Y μ + fun _ ↦ (-1 : ℝ) := by
      ext t
      exact sub_eq_add_neg _ _
    have hd : iteratedDeriv (m + 1) (fun t : ℝ ↦ mgf Y μ t - 1) 0 = μ[Y ^ (m + 1)] := by
      rw [hfun, iteratedDeriv_add (analyticAt_mgf hY).contDiffAt contDiffAt_const,
        iteratedDeriv_mgf_zero hY (m + 1), iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m),
        add_zero]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_expGenSeries_succ, hd, eq_ratCast]
    push_cast
    ring

/-! ### 3. Probabilistic $r$-Stirling numbers of the second kind -/

/-- Probabilistic $r$-Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,Y}$
associated with a real-valued random variable $Y$ on $(\Omega, \mu)$, defined as the $n$-th
iterated derivative at $0$ of $t \mapsto \frac{1}{k!} (\mathrm{mgf}_Y(t) - 1)^k e^{r t}$. -/
noncomputable def probRStirlingSecond {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) (n k : ℕ) : ℝ :=
  iteratedDeriv n
    (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) 0

/-- Probabilistic Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$ associated
with a real-valued random variable $Y$ on $(\Omega, \mu)$, defined as the $r = 0$ case of
`probRStirlingSecond`. -/
noncomputable def probStirlingSecond {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ)
    (μ : Measure Ω) (n k : ℕ) : ℝ :=
  probRStirlingSecond 0 Y μ n k

/-- Definitional unfolding of `Papers.arxiv_2404_02413.probRStirlingSecond`. -/
theorem probRStirlingSecond_def {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) (n k : ℕ) :
    probRStirlingSecond r Y μ n k =
      iteratedDeriv n
        (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) 0 :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2404_02413.probStirlingSecond`. -/
theorem probStirlingSecond_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n k : ℕ) :
    probStirlingSecond Y μ n k = probRStirlingSecond 0 Y μ n k :=
  rfl

@[simp, grind =]
theorem probRStirlingSecond_zero_left {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n k : ℕ) :
    probRStirlingSecond 0 Y μ n k = probStirlingSecond Y μ n k :=
  rfl

@[simp, grind =]
theorem probRStirlingSecond_zero_right {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) (n : ℕ) :
    probRStirlingSecond r Y μ n 0 = (r : ℝ) ^ n := by
  rw [probRStirlingSecond_def]
  have hfun : (fun t : ℝ ↦ ((Nat.factorial 0 : ℝ)⁻¹) * (mgf Y μ t - 1) ^ 0 *
      Real.exp ((r : ℝ) * t)) = fun t : ℝ ↦ Real.exp ((r : ℝ) * t) := by
    ext t
    simp
  rw [hfun, congrFun (iteratedDeriv_exp_const_mul n (r : ℝ)) 0, mul_zero, Real.exp_zero, mul_one]

/-- Base evaluation `probRStirlingSecond r Y μ 0 0 = 1`. -/
@[grind =]
theorem probRStirlingSecond_zero_zero {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    probRStirlingSecond r Y μ 0 0 = 1 := by
  rw [probRStirlingSecond_zero_right, pow_zero]

@[simp, grind =]
theorem probStirlingSecond_zero_zero {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) :
    probStirlingSecond Y μ 0 0 = 1 := by
  rw [probStirlingSecond_def, probRStirlingSecond_zero_zero]

/-- Formal Taylor series of $t \mapsto \frac{1}{k!} (\mathrm{mgf}_Y(t) - 1)^k e^{r t}$ at $0$ has
coefficients `probRStirlingSecond r Y μ n k / n!`. -/
theorem taylorSeries_probRStirling_egf_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ)) (r k : ℕ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) 0 =
      PowerSeries.mk fun n ↦ probRStirlingSecond r Y μ n k / (n.factorial : ℝ) := by
  have h_ana : AnalyticAt ℝ
      (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) 0 :=
    ((analyticAt_const.mul (((analyticAt_mgf hY).sub analyticAt_const).pow k)).mul
      (analyticAt_const.mul analyticAt_id).rexp)
  rw [taylorSeries_eq_mk_iteratedDeriv h_ana]
  rfl

/-- Factorization of the formal Taylor series of the probabilistic $r$-Stirling generating function
at $0$ as $\frac{1}{k!} E_{\mathbb{E}[Y^\bullet]}(X)^k \cdot \exp(r X)$. -/
theorem taylorSeries_probRStirling_egf_zero_eq_mul_rescale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r k : ℕ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) 0 =
      ((k.factorial : ℝ)⁻¹ • (PowerSeries.expGenSeries (fun m ↦ μ[Y ^ m])) ^ k) *
        PowerSeries.rescale (r : ℝ) (PowerSeries.exp ℝ) := by
  have h_sub : AnalyticAt ℝ (fun t : ℝ ↦ mgf Y μ t - 1) 0 :=
    (analyticAt_mgf hY).sub analyticAt_const
  have h_exp : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) 0 :=
    (analyticAt_const.mul analyticAt_id).rexp
  have hfun :
      (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) =
        (((k.factorial : ℝ)⁻¹ • ((fun t : ℝ ↦ mgf Y μ t - 1) ^ k)) *
          fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) := by
    ext t
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun, TauCeti.taylorSeries_mul ((h_sub.pow k).const_smul (c := (k.factorial : ℝ)⁻¹)) h_exp,
    TauCeti.taylorSeries_smul, TauCeti.taylorSeries_pow h_sub k, taylorSeries_mgf_sub_one_zero hY,
    taylorSeries_rexp_const_mul_zero]

private lemma choose_eq_factorial_mul_inv (n l : ℕ) (hl : l ≤ n) :
    (n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹ = (n.choose l : ℝ) := by
  have hnat : (n.choose l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  field_simp
  linarith

/-- Expansion of the probabilistic $r$-Stirling number of the second kind in terms of incomplete
exponential Bell polynomials of the moments of $Y$:
$$\genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,Y} =
  \sum_{l=0}^{n} \binom{n}{l} B_{l,k}\bigl(\mathbb{E}[Y], \mathbb{E}[Y^2], \dots\bigr)
  r^{n-l}.$$ -/
theorem probRStirlingSecond_eq_sum_incompleteBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (r n k : ℕ) :
    probRStirlingSecond r Y μ n k =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * Combinatorics.incompleteBellPoly l k (fun m ↦ μ[Y ^ m]) *
          (r : ℝ) ^ (n - l) := by
  have hts :
      PowerSeries.mk (fun m ↦ probRStirlingSecond r Y μ m k / (m.factorial : ℝ)) =
        ((k.factorial : ℝ)⁻¹ • (PowerSeries.expGenSeries (fun m ↦ μ[Y ^ m])) ^ k) *
          PowerSeries.rescale (r : ℝ) (PowerSeries.exp ℝ) := by
    rw [← taylorSeries_probRStirling_egf_zero hY r k,
      taylorSeries_probRStirling_egf_zero_eq_mul_rescale hY r k]
  have hcoeff := congrArg (PowerSeries.coeff n) hts
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (fun a : ℝ ↦ (n.factorial : ℝ) * a) hcoeff
  dsimp only at hmul
  rw [mul_div_cancel₀ _ hn0, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hk_rat : ((k.factorial : ℝ)⁻¹) = algebraMap ℚ ℝ ((k.factorial : ℚ)⁻¹) := by simp
  rw [hk_rat, PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, eq_ratCast, eq_ratCast]
  push_cast
  calc
    (n.factorial : ℝ) *
        (((l.factorial : ℝ)⁻¹ * Combinatorics.incompleteBellPoly l k (fun m ↦ μ[Y ^ m])) *
          ((r : ℝ) ^ (n - l) * (1 / ((n - l).factorial : ℝ))))
      = ((n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹) *
          Combinatorics.incompleteBellPoly l k (fun m ↦ μ[Y ^ m]) * (r : ℝ) ^ (n - l) := by
          ring
    _ = (n.choose l : ℝ) * Combinatorics.incompleteBellPoly l k (fun m ↦ μ[Y ^ m]) *
          (r : ℝ) ^ (n - l) := by
          rw [choose_eq_factorial_mul_inv n l hln]

/-- Incomplete Bell polynomial expression for `probStirlingSecond` ($r = 0$):
$\genfrac{\{}{\}}{0pt}{}{n}{k}_Y = B_{n,k}(\mathbb{E}[Y], \mathbb{E}[Y^2], \dots)$. -/
theorem probStirlingSecond_eq_incompleteBellPoly {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (n k : ℕ) :
    probStirlingSecond Y μ n k = Combinatorics.incompleteBellPoly n k (fun m ↦ μ[Y ^ m]) := by
  rw [probStirlingSecond_def, probRStirlingSecond_eq_sum_incompleteBellPoly hY 0 n k,
    Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro l hl
    have hlt : l < n := Finset.mem_range.mp hl
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]

/-- Vanishing above the diagonal: `probRStirlingSecond r Y μ n k = 0` whenever `n < k`. -/
theorem probRStirlingSecond_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    {r n k : ℕ} (h : n < k) :
    probRStirlingSecond r Y μ n k = 0 := by
  rw [probRStirlingSecond_eq_sum_incompleteBellPoly hY r n k]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hlk : l < k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans_lt h
  rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hlk, mul_zero, zero_mul]

/-- Vanishing above the diagonal for `probStirlingSecond`: `probStirlingSecond Y μ n k = 0`
whenever `n < k`. -/
theorem probStirlingSecond_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    {n k : ℕ} (h : n < k) :
    probStirlingSecond Y μ n k = 0 :=
  probRStirlingSecond_eq_zero_of_lt hY h

/-- Convergent exponential generating series (summed from $n = 0$) for `probRStirlingSecond` on
$(-\rho, \rho)$ whenever $(-\rho, \rho) \subseteq \mathrm{integrableExpSet}(Y, \mu)$:
$$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,Y} \frac{t^n}{n!} =
  \frac{1}{k!} \bigl(\mathrm{mgf}_Y(t) - 1\bigr)^k e^{r t}.$$ -/
theorem hasSum_probRStirlingSecond_div_factorial_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {ρ : ℝ} (hY : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ)
    (r k : ℕ) {t : ℝ} (ht : |t| < ρ) :
    HasSum (fun n : ℕ ↦ probRStirlingSecond r Y μ n k * t ^ n / (n.factorial : ℝ))
      (((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) := by
  let F : ℂ → ℂ := fun z ↦
    ((k.factorial : ℂ)⁻¹) * (complexMGF Y μ z - 1) ^ k * Complex.exp ((r : ℂ) * z)
  have hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ρ) :=
    (((differentiableOn_complexMGF_ball hY).sub (differentiableOn_const 1)).pow k
      |>.const_mul _).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (r : ℂ))).differentiableOn
  have h_eq : ∀ u : ℝ, |u| < ρ →
      (F u).re = ((k.factorial : ℝ)⁻¹) * (mgf Y μ u - 1) ^ k * Real.exp ((r : ℝ) * u) := by
    intro u _
    have hFu : F u =
        ((((k.factorial : ℝ)⁻¹) * (mgf Y μ u - 1) ^ k * Real.exp ((r : ℝ) * u) : ℝ) : ℂ) := by
      simp only [F, complexMGF_ofReal]
      rw [← Complex.ofReal_natCast r, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hFu, Complex.ofReal_re]
  exact hasSum_iteratedDeriv_of_complex_ball hF h_eq ht

/-- Convergent exponential generating series (summed from $n = k$) for `probRStirlingSecond` on
$(-\rho, \rho)$ whenever $(-\rho, \rho) \subseteq \mathrm{integrableExpSet}(Y, \mu)$:
$$\sum_{m=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{m+k+r}{k+r}_{r,Y} \frac{t^{m+k}}{(m+k)!} =
  \frac{1}{k!} \bigl(\mathrm{mgf}_Y(t) - 1\bigr)^k e^{r t}.$$ -/
theorem hasSum_probRStirlingSecond_add_div_factorial_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hY : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ) (r k : ℕ) {t : ℝ} (ht : |t| < ρ) :
    HasSum
      (fun m : ℕ ↦ probRStirlingSecond r Y μ (m + k) k * t ^ (m + k) / ((m + k).factorial : ℝ))
      (((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) := by
  have h0 : 0 ∈ interior (integrableExpSet Y μ) :=
    isOpen_Ioo.subset_interior_iff.mpr hY ⟨by linarith, hρ⟩
  refine ((add_left_injective k).hasSum_iff ?_).mpr
    (hasSum_probRStirlingSecond_div_factorial_of_subset hY r k ht)
  intro n hn
  have hlt : n < k := not_le.mp fun hkn ↦ hn ⟨n - k, Nat.sub_add_cancel hkn⟩
  rw [probRStirlingSecond_eq_zero_of_lt h0 hlt, zero_mul, zero_div]

/-- Neighborhood-of-the-origin exponential generating series (summed from $n = 0$) for
`probRStirlingSecond`. -/
theorem exists_pos_hasSum_probRStirlingSecond_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    ∃ ρ > 0, ∀ (r k : ℕ) {t : ℝ}, |t| < ρ →
      HasSum (fun n : ℕ ↦ probRStirlingSecond r Y μ n k * t ^ n / (n.factorial : ℝ))
        (((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hY)
  have hsub : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ := fun u hu ↦
    hball (by simpa [Metric.mem_ball, dist_zero_right, abs_lt] using hu)
  exact ⟨ρ, hρ, fun r k {t} ht ↦ hasSum_probRStirlingSecond_div_factorial_of_subset hsub r k ht⟩

/-- Neighborhood-of-the-origin exponential generating series (summed from $n = k$) for
`probRStirlingSecond`. -/
theorem exists_pos_hasSum_probRStirlingSecond_add_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    ∃ ρ > 0, ∀ (r k : ℕ) {t : ℝ}, |t| < ρ →
      HasSum
        (fun m : ℕ ↦ probRStirlingSecond r Y μ (m + k) k * t ^ (m + k) / ((m + k).factorial : ℝ))
        (((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hY)
  have hsub : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ := fun u hu ↦
    hball (by simpa [Metric.mem_ball, dist_zero_right, abs_lt] using hu)
  exact ⟨ρ, hρ, fun r k {t} ht ↦
    hasSum_probRStirlingSecond_add_div_factorial_of_subset hρ hsub r k ht⟩

/-- Constant-$1$ specialization: when $Y \equiv 1$ on a probability space, the probabilistic
$r$-Stirling number coincides with the classical $r$-Stirling number
$\genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_r$. -/
theorem probRStirlingSecond_const_one {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) :
    probRStirlingSecond r (fun _ : Ω ↦ (1 : ℝ)) μ n k =
      (Nat.rStirlingSecond r (n + r) (k + r) : ℝ) := by
  rw [probRStirlingSecond_def]
  have hfun :
      (fun t : ℝ ↦
          ((k.factorial : ℝ)⁻¹) * (mgf (fun _ : Ω ↦ (1 : ℝ)) μ t - 1) ^ k *
            Real.exp ((r : ℝ) * t)) =
        fun t : ℝ ↦
          ((k.factorial : ℝ)⁻¹) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * Real.exp (((j + r : ℕ) : ℝ) * t) := by
    ext t
    rw [mgf_const, mul_one, sub_eq_add_neg, add_pow, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [add_mul, Real.exp_add]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  have hcd : ∀ j ∈ Finset.range (k + 1),
      ContDiffAt ℝ n (fun t : ℝ ↦
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * Real.exp (((j + r : ℕ) : ℝ) * t)) 0 := by
    intro j _
    exact contDiffAt_const.mul
      (Real.contDiff_exp.contDiffAt.comp 0 (contDiffAt_const.mul contDiffAt_id))
  rw [iteratedDeriv_fun_sum hcd]
  have hsum :
      ∑ j ∈ Finset.range (k + 1),
          iteratedDeriv n (fun t : ℝ ↦
            (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * Real.exp (((j + r : ℕ) : ℝ) * t)) 0 =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * ((j + r : ℕ) : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_exp_const_mul n ((j + r : ℕ) : ℝ)) 0,
      mul_zero, Real.exp_zero, mul_one]
  rw [hsum]
  push_cast
  have halt := congrArg (Int.cast (R := ℝ))
    (Nat.factorial_mul_rStirlingSecond_eq_alternating_sum r n k)
  push_cast at halt
  rw [← halt, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Constant-$1$ specialization of `probStirlingSecond`: when $Y \equiv 1$ on a probability space,
`probStirlingSecond (fun _ ↦ 1) μ n k = (Nat.stirlingSecond n k : ℝ)`. -/
theorem probStirlingSecond_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) :
    probStirlingSecond (fun _ : Ω ↦ (1 : ℝ)) μ n k = (Nat.stirlingSecond n k : ℝ) := by
  rw [probStirlingSecond_def, probRStirlingSecond_const_one, add_zero, add_zero,
    Nat.rStirlingSecond_zero_left]

/-- Explicit alternating binomial sum for the probabilistic $r$-Stirling numbers of the second kind
in terms of the $n$-th moments of shifted partial sums $S_j + r$ of independent copies of $Y$:
$$\genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,Y} =
  \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k-j} \mathbb{E}\bigl[(S_j + r)^n\bigr].$$ -/
theorem probRStirlingSecond_eq_alternating_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (r n k : ℕ) :
    probRStirlingSecond r Y μ n k =
      ((k.factorial : ℝ)⁻¹) * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          μ[fun ω ↦ (partialSum Y_seq j ω + (r : ℝ)) ^ n] := by
  rw [probRStirlingSecond_def]
  have hfun :
      (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * (mgf Y μ t - 1) ^ k * Real.exp ((r : ℝ) * t)) =
        fun t : ℝ ↦
          ((k.factorial : ℝ)⁻¹) *
            ∑ j ∈ Finset.range (k + 1),
              ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
                mgf (fun ω ↦ partialSum Y_seq j ω + (r : ℝ)) μ t := by
    ext t
    rw [sub_eq_add_neg, add_pow, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mgf_partialSum h_indep h_ident j t, mgf_add_const, mul_comm (t : ℝ) (r : ℝ)]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  have h0j : ∀ j : ℕ, 0 ∈ interior (integrableExpSet (fun ω ↦ partialSum Y_seq j ω + (r : ℝ)) μ) :=
    fun j ↦ mem_interior_integrableExpSet_partialSum_add_const hY h_indep h_ident j (r : ℝ)
  have hcd : ∀ j ∈ Finset.range (k + 1),
      ContDiffAt ℝ n (fun t : ℝ ↦
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          mgf (fun ω ↦ partialSum Y_seq j ω + (r : ℝ)) μ t) 0 := by
    intro j _
    exact contDiffAt_const.mul (analyticAt_mgf (h0j j)).contDiffAt
  rw [iteratedDeriv_fun_sum hcd]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_mgf_zero (h0j j) n]
  rfl

/-- Alternating binomial sum for the probabilistic Stirling numbers of the second kind ($r = 0$) in
terms of the $n$-th moments of partial sums $S_j$:
$$\genfrac{\{}{\}}{0pt}{}{n}{k}_{Y} =
  \frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k-j} \mathbb{E}[S_j^n].$$ -/
theorem probStirlingSecond_eq_alternating_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {Y_seq : ℕ → Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (h_indep : iIndepFun Y_seq μ)
    (h_ident : ∀ i, IdentDistrib (Y_seq i) Y μ μ) (n k : ℕ) :
    probStirlingSecond Y μ n k =
      ((k.factorial : ℝ)⁻¹) * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * μ[fun ω ↦ (partialSum Y_seq j ω) ^ n] := by
  rw [probStirlingSecond_def, probRStirlingSecond_eq_alternating_sum hY h_indep h_ident 0 n k]
  simp only [Nat.cast_zero, add_zero]

/-! ### 4. Probabilistic $r$-Bell polynomials and numbers -/

/-- Probabilistic $r$-Bell polynomial $\phi_{n,r}^{Y}(x) =
\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_{r,Y} x^k$ associated with $Y$. -/
noncomputable def probRBellPoly {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probRStirlingSecond r Y μ n k * x ^ k

/-- Probabilistic $r$-Bell number $\phi_{n,r}^{Y} = \phi_{n,r}^{Y}(1)$ associated with $Y$. -/
noncomputable def probRBell {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) (n : ℕ) : ℝ :=
  probRBellPoly r Y μ n 1

/-- Probabilistic Bell polynomial $\phi_{n}^{Y}(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_Y
x^k$ associated with $Y$. -/
noncomputable def probBellPoly {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), probStirlingSecond Y μ n k * x ^ k

/-- Probabilistic Bell number $\phi_{n}^{Y} = \phi_{n}^{Y}(1)$ associated with $Y$. -/
noncomputable def probBell {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) : ℝ :=
  probBellPoly Y μ n 1

/-- Definitional unfolding of `Papers.arxiv_2404_02413.probRBellPoly`. -/
theorem probRBellPoly_def {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probRBellPoly r Y μ n x =
      ∑ k ∈ Finset.range (n + 1), probRStirlingSecond r Y μ n k * x ^ k :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2404_02413.probRBell`. -/
theorem probRBell_def {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) :
    probRBell r Y μ n = probRBellPoly r Y μ n 1 :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2404_02413.probBellPoly`. -/
theorem probBellPoly_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probBellPoly Y μ n x = ∑ k ∈ Finset.range (n + 1), probStirlingSecond Y μ n k * x ^ k :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2404_02413.probBell`. -/
theorem probBell_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probBell Y μ n = probBellPoly Y μ n 1 :=
  rfl

@[simp, grind =]
theorem probRBellPoly_zero_left {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probRBellPoly 0 Y μ n x = probBellPoly Y μ n x :=
  rfl

@[simp, grind =]
theorem probRBell_zero_left {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) :
    probRBell 0 Y μ n = probBell Y μ n :=
  rfl

@[simp, grind =]
theorem probRBellPoly_one {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) :
    probRBellPoly r Y μ n 1 = probRBell r Y μ n :=
  rfl

@[simp, grind =]
theorem probBellPoly_one {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probBellPoly Y μ n 1 = probBell Y μ n :=
  rfl

@[simp, grind =]
theorem probRBellPoly_zero_right {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) (x : ℝ) :
    probRBellPoly r Y μ 0 x = 1 := by
  simp [probRBellPoly_def]

@[simp, grind =]
theorem probBellPoly_zero {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probBellPoly Y μ 0 x = 1 := by
  simp [probBellPoly_def]

@[simp, grind =]
theorem probRBell_zero_right {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    probRBell r Y μ 0 = 1 := by
  rw [probRBell_def, probRBellPoly_zero_right]

@[simp, grind =]
theorem probBell_zero {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω) :
    probBell Y μ 0 = 1 := by
  rw [probBell_def, probBellPoly_zero]

/-- Constant-$1$ specialization of `probRBellPoly`: when $Y \equiv 1$ on a probability space,
$\phi_{n,r}^{1}(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n+r}{k+r}_r x^k$. -/
theorem probRBellPoly_const_one {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probRBellPoly r (fun _ : Ω ↦ (1 : ℝ)) μ n x =
      ∑ k ∈ Finset.range (n + 1), (Nat.rStirlingSecond r (n + r) (k + r) : ℝ) * x ^ k := by
  rw [probRBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [probRStirlingSecond_const_one]

/-- Constant-$1$ specialization of `probBellPoly`: when $Y \equiv 1$ on a probability space,
$\phi_{n}^{1}(x)$ equals the classical Touchard (Bell) polynomial $T_n(x)$. -/
theorem probBellPoly_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probBellPoly (fun _ : Ω ↦ (1 : ℝ)) μ n x = Combinatorics.touchardBellPoly n x := by
  rw [probBellPoly_def, Combinatorics.touchardBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [probStirlingSecond_const_one]

/-- Expansion of the probabilistic $r$-Bell polynomial in terms of incomplete exponential Bell
polynomials:
$$\phi_{n,r}^{Y}(x) =
  \sum_{l=0}^{n} \binom{n}{l}
  \left(\sum_{k=0}^{l} B_{l,k}\bigl(x \mathbb{E}[Y], x \mathbb{E}[Y^2], \dots\bigr)\right)
  r^{n-l}.$$ -/
theorem probRBellPoly_eq_sum_incompleteBellPoly {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (r n : ℕ) (x : ℝ) :
    probRBellPoly r Y μ n x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) *
        (∑ k ∈ Finset.range (l + 1),
          Combinatorics.incompleteBellPoly l k (fun m ↦ x * μ[Y ^ m])) *
        (r : ℝ) ^ (n - l) := by
  rw [probRBellPoly_def]
  calc
    ∑ k ∈ Finset.range (n + 1), probRStirlingSecond r Y μ n k * x ^ k
      = ∑ k ∈ Finset.range (n + 1),
          (∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * Combinatorics.incompleteBellPoly l k (fun m ↦ μ[Y ^ m]) *
              (r : ℝ) ^ (n - l)) * x ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [probRStirlingSecond_eq_sum_incompleteBellPoly hY r n k]
    _ = ∑ l ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (n.choose l : ℝ) *
              (x ^ k * Combinatorics.incompleteBellPoly l k (fun m ↦ μ[Y ^ m])) *
              (r : ℝ) ^ (n - l) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) *
          (∑ k ∈ Finset.range (l + 1),
            Combinatorics.incompleteBellPoly l k (fun m ↦ x * μ[Y ^ m])) *
          (r : ℝ) ^ (n - l) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        simp_rw [← Combinatorics.incompleteBellPoly_smul l _ x (fun m ↦ μ[Y ^ m])]
        have htrunc :
            ∑ k ∈ Finset.range (n + 1),
                Combinatorics.incompleteBellPoly l k (fun m ↦ x * μ[Y ^ m]) =
              ∑ k ∈ Finset.range (l + 1),
                Combinatorics.incompleteBellPoly l k (fun m ↦ x * μ[Y ^ m]) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hln)) fun k _ hknot ↦ ?_
          rw [Finset.mem_range] at hknot
          exact Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega : l < k) _
        rw [← htrunc, Finset.mul_sum, Finset.sum_mul]

/-- Complete Bell polynomial expansion of `probRBellPoly`:
$\phi_{n,r}^{Y}(x) = \sum_{l=0}^{n} \binom{n}{l} B_l(x \mathbb{E}[Y^\bullet]) r^{n-l}$. -/
theorem probRBellPoly_eq_sum_completeBellPoly {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (r n : ℕ) (x : ℝ) :
    probRBellPoly r Y μ n x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * Combinatorics.completeBellPoly l (fun m ↦ x * μ[Y ^ m]) *
          (r : ℝ) ^ (n - l) := by
  rw [probRBellPoly_eq_sum_incompleteBellPoly hY r n x]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Combinatorics.completeBellPoly_def]

/-- Complete Bell polynomial identity for `probBellPoly` ($r = 0$):
$\phi_{n}^{Y}(x) = B_n(x \mathbb{E}[Y], x \mathbb{E}[Y^2], \dots)$. -/
theorem probBellPoly_eq_completeBellPoly {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (n : ℕ) (x : ℝ) :
    probBellPoly Y μ n x = Combinatorics.completeBellPoly n (fun m ↦ x * μ[Y ^ m]) := by
  rw [← probRBellPoly_zero_left, probRBellPoly_eq_sum_completeBellPoly hY 0 n x,
    Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro l hl
    have hlt : l < n := Finset.mem_range.mp hl
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]

private lemma taylorSeries_rexp_comp_eq_subst {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0) :
    TauCeti.taylorSeries (Real.exp ∘ g) 0 =
      (PowerSeries.exp ℝ).subst (TauCeti.taylorSeries g 0) := by
  let G : PowerSeries ℝ := TauCeti.taylorSeries g 0
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    exact hg0
  have hG_sub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
  let P : PowerSeries ℝ := TauCeti.taylorSeries (Real.exp ∘ g) 0
  let Q : PowerSeries ℝ := (PowerSeries.exp ℝ).subst G
  have hdQ : PowerSeries.derivative Q = Q * PowerSeries.derivative G := by
    dsimp only [Q]
    rw [PowerSeries.derivative_subst hG_sub, PowerSeries.derivative_exp]
  have hdP : PowerSeries.derivative P = P * PowerSeries.derivative G := by
    have hderiv_ev :
        deriv (Real.exp ∘ g) =ᶠ[𝓝 0] (Real.exp ∘ g) * deriv g := by
      filter_upwards [hg.eventually_analyticAt] with t ht
      exact (ht.differentiableAt.hasDerivAt.exp).deriv
    dsimp only [P, G]
    rw [hg.rexp.derivative_taylorSeries, TauCeti.taylorSeries_congr hderiv_ev,
      TauCeti.taylorSeries_mul hg.rexp hg.deriv, hg.derivative_taylorSeries]
  have hc0 : PowerSeries.coeff 0 P = PowerSeries.coeff 0 Q := by
    have hP0 : PowerSeries.coeff 0 P = 1 := by
      simp [P, hg0]
    have hQ0 : PowerSeries.coeff 0 Q = 1 := by
      dsimp only [Q]
      rw [PowerSeries.coeff_subst_eq_sum_range _ hG0 0, Finset.sum_range_one]
      simp
    rw [hP0, hQ0]
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n P = PowerSeries.coeff n Q := by
    intro n
    refine Nat.strong_induction_on n fun m ih ↦ ?_
    cases m with
    | zero => exact hc0
    | succ m =>
      have hmP := congrArg (PowerSeries.coeff m) hdP
      have hmQ := congrArg (PowerSeries.coeff m) hdQ
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hmP hmQ
      have hsum_eq :
          (∑ p ∈ Finset.antidiagonal m,
              PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 (PowerSeries.derivative G)) =
            ∑ p ∈ Finset.antidiagonal m,
              PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 (PowerSeries.derivative G) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_eq : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
        have hlt : p.1 < m + 1 := by omega
        rw [ih p.1 hlt]
      have hmul_eq :
          PowerSeries.coeff (m + 1) P * ((m : ℝ) + 1) =
            PowerSeries.coeff (m + 1) Q * ((m : ℝ) + 1) :=
        hmP.trans (hsum_eq.trans hmQ.symm)
      have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hm_ne hmul_eq
  ext n
  exact hcoeff n

/-- Formal Taylor series of $t \mapsto \exp(x(\mathrm{mgf}_Y(t) - 1)) e^{r t}$ at $0$ equals
$\sum_{n=0}^{\infty} \frac{\phi_{n,r}^{Y}(x)}{n!} X^n$. -/
theorem taylorSeries_exp_mgf_mul_exp_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (r : ℕ) (x : ℝ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ Real.exp (x * (mgf Y μ t - 1)) * Real.exp ((r : ℝ) * t)) 0 =
      PowerSeries.mk fun n ↦ probRBellPoly r Y μ n x / (n.factorial : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ x * (mgf Y μ t - 1)
  have hg_ana : AnalyticAt ℝ g 0 :=
    analyticAt_const.mul ((analyticAt_mgf hY).sub analyticAt_const)
  have hg0 : g 0 = 0 := by simp [g]
  have hts_g : TauCeti.taylorSeries g 0 = PowerSeries.expGenSeries (fun m ↦ x * μ[Y ^ m]) := by
    have hg_smul : g = x • fun t : ℝ ↦ mgf Y μ t - 1 := by
      ext t
      simp [g]
    rw [hg_smul, TauCeti.taylorSeries_smul, taylorSeries_mgf_sub_one_zero hY]
    ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_expGenSeries_succ,
        PowerSeries.coeff_expGenSeries_succ, smul_eq_mul]
      ring
  have hexp_r : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp ((r : ℝ) * t)) 0 :=
    (analyticAt_const.mul analyticAt_id).rexp
  have hprod :
      (fun t : ℝ ↦ Real.exp (x * (mgf Y μ t - 1)) * Real.exp ((r : ℝ) * t)) =
        (Real.exp ∘ g) * fun t : ℝ ↦ Real.exp ((r : ℝ) * t) := rfl
  rw [hprod, TauCeti.taylorSeries_mul hg_ana.rexp hexp_r,
    taylorSeries_rexp_comp_eq_subst hg_ana hg0, hts_g,
    PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries, taylorSeries_rexp_const_mul_zero]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, probRBellPoly_eq_sum_completeBellPoly hY r n x, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [PowerSeries.coeff_completeBellSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    eq_ratCast, eq_ratCast]
  push_cast
  have hch := choose_eq_factorial_mul_inv n l hln
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    (l.factorial : ℝ)⁻¹ * Combinatorics.completeBellPoly l (fun m ↦ x * μ[Y ^ m]) *
        ((r : ℝ) ^ (n - l) * (1 / ((n - l).factorial : ℝ)))
      = (((n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹) *
          Combinatorics.completeBellPoly l (fun m ↦ x * μ[Y ^ m]) * (r : ℝ) ^ (n - l)) /
          (n.factorial : ℝ) := by
        field_simp
    _ = (n.choose l : ℝ) * Combinatorics.completeBellPoly l (fun m ↦ x * μ[Y ^ m]) *
          (r : ℝ) ^ (n - l) / (n.factorial : ℝ) := by
        rw [hch]

/-- The $n$-th iterated derivative at $0$ of $t \mapsto \exp(x(\mathrm{mgf}_Y(t) - 1)) e^{r t}$
recovers `probRBellPoly r Y μ n x`. -/
theorem iteratedDeriv_exp_mgf_mul_exp_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (r n : ℕ) (x : ℝ) :
    iteratedDeriv n
        (fun t : ℝ ↦ Real.exp (x * (mgf Y μ t - 1)) * Real.exp ((r : ℝ) * t)) 0 =
      probRBellPoly r Y μ n x := by
  have h_ana : AnalyticAt ℝ
      (fun t : ℝ ↦ Real.exp (x * (mgf Y μ t - 1)) * Real.exp ((r : ℝ) * t)) 0 :=
    ((analyticAt_const.mul ((analyticAt_mgf hY).sub analyticAt_const)).rexp).mul
      (analyticAt_const.mul analyticAt_id).rexp
  have hts := taylorSeries_exp_mgf_mul_exp_zero hY r x
  rw [taylorSeries_eq_mk_iteratedDeriv h_ana] at hts
  have hcoeff := congrArg (PowerSeries.coeff n) hts
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_left_inj₀ hn0).mp hcoeff

/-- Convergent exponential generating function of `probRBellPoly` on $(-\rho, \rho)$ whenever
$(-\rho, \rho) \subseteq \mathrm{integrableExpSet}(Y, \mu)$:
$$\sum_{n=0}^{\infty} \phi_{n,r}^{Y}(x) \frac{t^n}{n!} =
  \exp\!\bigl(x (\mathrm{mgf}_Y(t) - 1)\bigr) e^{r t}.$$ -/
theorem hasSum_probRBellPoly_div_factorial_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hY : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ) (r : ℕ) (x : ℝ) {t : ℝ} (ht : |t| < ρ) :
    HasSum (fun n : ℕ ↦ probRBellPoly r Y μ n x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (mgf Y μ t - 1)) * Real.exp ((r : ℝ) * t)) := by
  have h0 : 0 ∈ interior (integrableExpSet Y μ) :=
    isOpen_Ioo.subset_interior_iff.mpr hY ⟨by linarith, hρ⟩
  let F : ℂ → ℂ := fun z ↦
    Complex.exp ((x : ℂ) * (complexMGF Y μ z - 1)) * Complex.exp ((r : ℂ) * z)
  have hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ρ) :=
    (Complex.differentiable_exp.comp_differentiableOn
      (((differentiableOn_complexMGF_ball hY).sub (differentiableOn_const 1)).const_mul
        (x : ℂ))).mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (r : ℂ))).differentiableOn
  have h_eq : ∀ u : ℝ, |u| < ρ →
      (F u).re = Real.exp (x * (mgf Y μ u - 1)) * Real.exp ((r : ℝ) * u) := by
    intro u _
    have hFu : F u =
        ((Real.exp (x * (mgf Y μ u - 1)) * Real.exp ((r : ℝ) * u) : ℝ) : ℂ) := by
      simp only [F, complexMGF_ofReal]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul x,
        ← Complex.ofReal_exp, ← Complex.ofReal_natCast r, ← Complex.ofReal_mul (r : ℝ),
        ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [hFu, Complex.ofReal_re]
  have hsum := hasSum_iteratedDeriv_of_complex_ball hF h_eq ht
  exact hsum.congr_fun fun n ↦ by rw [iteratedDeriv_exp_mgf_mul_exp_zero h0 r n x]

/-- Neighborhood-of-the-origin exponential generating function of `probRBellPoly`: when $0$ lies in
the interior of `integrableExpSet Y μ`, there exists $\rho > 0$ such that
$\sum_{n=0}^{\infty} \phi_{n,r}^{Y}(x) \frac{t^n}{n!} = \exp(x(\mathrm{mgf}_Y(t) - 1)) e^{r t}$ for
all $|t| < \rho$. -/
theorem exists_pos_hasSum_probRBellPoly_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    ∃ ρ > 0, ∀ (r : ℕ) (x : ℝ) {t : ℝ}, |t| < ρ →
      HasSum (fun n : ℕ ↦ probRBellPoly r Y μ n x * t ^ n / (n.factorial : ℝ))
        (Real.exp (x * (mgf Y μ t - 1)) * Real.exp ((r : ℝ) * t)) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hY)
  have hsub : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ := fun u hu ↦
    hball (by simpa [Metric.mem_ball, dist_zero_right, abs_lt] using hu)
  exact ⟨ρ, hρ, fun r x {t} ht ↦
    hasSum_probRBellPoly_div_factorial_of_subset hρ hsub r x ht⟩

/-- Convergent exponential generating function of `probBellPoly` ($r = 0$) on $(-\rho, \rho)$:
$\sum_{n=0}^{\infty} \phi_{n}^{Y}(x) \frac{t^n}{n!} = \exp(x(\mathrm{mgf}_Y(t) - 1))$. -/
theorem hasSum_probBellPoly_div_factorial_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hY : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ) (x : ℝ) {t : ℝ} (ht : |t| < ρ) :
    HasSum (fun n : ℕ ↦ probBellPoly Y μ n x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (mgf Y μ t - 1))) := by
  simpa using hasSum_probRBellPoly_div_factorial_of_subset hρ hY 0 x ht

/-- Neighborhood-of-the-origin exponential generating function of `probBellPoly` ($r = 0$). -/
theorem exists_pos_hasSum_probBellPoly_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    ∃ ρ > 0, ∀ (x : ℝ) {t : ℝ}, |t| < ρ →
      HasSum (fun n : ℕ ↦ probBellPoly Y μ n x * t ^ n / (n.factorial : ℝ))
        (Real.exp (x * (mgf Y μ t - 1))) := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_hasSum_probRBellPoly_div_factorial hY
  exact ⟨ρ, hρ, fun x {t} ht ↦ by simpa using h 0 x ht⟩

/-- Convergent exponential generating function of the probabilistic Bell numbers `probBell`
($r = 0, x = 1$) on $(-\rho, \rho)$:
$\sum_{n=0}^{\infty} \phi_{n}^{Y} \frac{t^n}{n!} = \exp(\mathrm{mgf}_Y(t) - 1)$. -/
theorem hasSum_probBell_div_factorial_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hY : Set.Ioo (-ρ) ρ ⊆ integrableExpSet Y μ) {t : ℝ} (ht : |t| < ρ) :
    HasSum (fun n : ℕ ↦ probBell Y μ n * t ^ n / (n.factorial : ℝ))
      (Real.exp (mgf Y μ t - 1)) := by
  simpa using hasSum_probBellPoly_div_factorial_of_subset hρ hY 1 ht

/-- Neighborhood-of-the-origin exponential generating function of the probabilistic Bell numbers
`probBell` ($r = 0, x = 1$). -/
theorem exists_pos_hasSum_probBell_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    ∃ ρ > 0, ∀ {t : ℝ}, |t| < ρ →
      HasSum (fun n : ℕ ↦ probBell Y μ n * t ^ n / (n.factorial : ℝ))
        (Real.exp (mgf Y μ t - 1)) := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_hasSum_probBellPoly_div_factorial hY
  exact ⟨ρ, hρ, fun {t} ht ↦ by simpa using h 1 ht⟩

/-- Binomial recurrence relation for the probabilistic $r$-Bell polynomials:
$$\phi_{n+1,r}^{Y}(x) =
  x \sum_{k=0}^{n} \binom{n}{k} \mathbb{E}[Y^{k+1}] \phi_{n-k,r}^{Y}(x) +
  r \phi_{n,r}^{Y}(x).$$ -/
theorem probRBellPoly_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (r n : ℕ) (x : ℝ) :
    probRBellPoly r Y μ (n + 1) x =
      x * (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * μ[Y ^ (k + 1)] * probRBellPoly r Y μ (n - k) x) +
        (r : ℝ) * probRBellPoly r Y μ n x := by
  let B : ℕ → ℝ := fun l ↦ Combinatorics.completeBellPoly l (fun m ↦ x * μ[Y ^ m])
  have hB : ∀ m : ℕ, probRBellPoly r Y μ m x =
      ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * B l * (r : ℝ) ^ (m - l) :=
    fun m ↦ probRBellPoly_eq_sum_completeBellPoly hY r m x
  rw [hB (n + 1), Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have hpascal :
      ∑ l ∈ Finset.range (n + 1), ((n + 1).choose (l + 1) : ℝ) * B (l + 1) * (r : ℝ) ^ (n - l) =
        (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * B (l + 1) * (r : ℝ) ^ (n - l)) +
          ∑ l ∈ Finset.range (n + 1), (n.choose (l + 1) : ℝ) * B (l + 1) * (r : ℝ) ^ (n - l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hpascal]
  have hr_term :
      B 0 * (r : ℝ) ^ (n + 1) +
          ∑ l ∈ Finset.range (n + 1), (n.choose (l + 1) : ℝ) * B (l + 1) * (r : ℝ) ^ (n - l) =
        (r : ℝ) * probRBellPoly r Y μ n x := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero,
      hB n, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_succ']
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlt : l < n := Finset.mem_range.mp hl
      rw [show n - l = (n - (l + 1)) + 1 by omega, pow_succ']
      ring
    · ring
  have hx_term :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * B (l + 1) * (r : ℝ) ^ (n - l) =
        x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * μ[Y ^ (k + 1)] * probRBellPoly r Y μ (n - k) x := by
    have hconv :
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * B (l + 1) * (r : ℝ) ^ (n - l) =
          ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1),
            x * ((n.choose l : ℝ) * (l.choose k : ℝ) * μ[Y ^ (k + 1)] * B (l - k) *
              (r : ℝ) ^ (n - l)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [B]
      rw [Combinatorics.completeBellPoly_succ_eq_sum_choose, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hconv, Finset.sum_sigma']
    symm
    rw [Finset.mul_sum]
    have hrhs :
        ∑ k ∈ Finset.range (n + 1),
            x * ((n.choose k : ℝ) * μ[Y ^ (k + 1)] * probRBellPoly r Y μ (n - k) x) =
          ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
            x * ((n.choose k : ℝ) * ((n - k).choose j : ℝ) * μ[Y ^ (k + 1)] * B j *
              (r : ℝ) ^ (n - k - j)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hB (n - k), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 - q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨i, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · rintro ⟨i, j⟩ _
      exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left i j))
    · rintro ⟨i, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hkp : i ≤ i + j := Nat.le_add_right i j
      have hch_mul : n.choose (i + j) * (i + j).choose i =
          n.choose i * (n - i).choose j := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n) (k := i + j) (s := i) hkp
      have hch_cast : (n.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) =
          (n.choose i : ℝ) * ((n - i).choose j : ℝ) := by
        exact_mod_cast hch_mul
      dsimp only
      rw [Nat.add_sub_cancel_left, show n - (i + j) = n - i - j by omega, ← hch_cast]
  linarith

/-- Binomial recurrence relation for the probabilistic Bell polynomials ($r = 0$):
$$\phi_{n+1}^{Y}(x) =
  x \sum_{k=0}^{n} \binom{n}{k} \mathbb{E}[Y^{k+1}] \phi_{n-k}^{Y}(x).$$ -/
theorem probBellPoly_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y μ))
    (n : ℕ) (x : ℝ) :
    probBellPoly Y μ (n + 1) x =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * μ[Y ^ (k + 1)] * probBellPoly Y μ (n - k) x := by
  simpa using probRBellPoly_succ hY 0 n x

/-! ### 5. Non-constant probabilistic non-vacuity and separation witness -/

/-- Concrete intended-domain witness: constructs a probability space $(\Omega, P)$ carrying a
mutually independent sequence `Y_seq` of non-constant $\{0, 2\}$-valued random variables with
$\mathbb{E}[Y] = 1$ and $\mathbb{E}[Y^2] = 2 \ne 1$, satisfying
`0 ∈ interior (integrableExpSet Y P)` and separating `probStirlingSecond Y P 2 1 = 2` and
`probRBell 1 Y P 2 = 6` from their classical constant-$1$ counterparts `1` and `5`. -/
theorem exists_probRBellPoly_nonconstant_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ) (Y_seq : ℕ → Ω → ℝ),
      0 ∈ interior (integrableExpSet Y P) ∧
      iIndepFun Y_seq P ∧
      (∀ i, IdentDistrib (Y_seq i) Y P P) ∧
      P[Y] = 1 ∧
      P[Y ^ 2] = 2 ∧
      probStirlingSecond Y P 2 1 = 2 ∧
      probStirlingSecond Y P 2 1 ≠ (Nat.stirlingSecond 2 1 : ℝ) ∧
      probRBell 1 Y P 2 = 6 ∧
      probRBell 1 (fun _ : Ω ↦ (1 : ℝ)) P 2 = 5 := by
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  obtain ⟨Ω, mΩ, P, Y_seq, hmeas, hlaw, hindep, hP⟩ := exists_iid ℕ ν
  let Y : Ω → ℝ := Y_seq 0
  have hident : ∀ i, IdentDistrib (Y_seq i) Y P P := fun i ↦
    (hlaw i).identDistrib (hlaw 0)
  have hY_Icc : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 2 := by
    have hmap : P.map Y = ν := (hlaw 0).map_eq
    have hcompl : P {ω | Y ω ∉ Set.Icc (0 : ℝ) 2} = 0 := by
      have hm : MeasurableSet (Set.Icc (0 : ℝ) 2)ᶜ := isClosed_Icc.measurableSet.compl
      calc
        P (Y ⁻¹' (Set.Icc (0 : ℝ) 2)ᶜ) = (P.map Y) (Set.Icc (0 : ℝ) 2)ᶜ :=
          (Measure.map_apply (hmeas 0) hm).symm
        _ = ν (Set.Icc (0 : ℝ) 2)ᶜ := by rw [hmap]
        _ = 0 := by
          simp [ν, Measure.dirac_apply' _ hm, Set.mem_Icc]
    exact eventually_iff_exists_mem.mpr ⟨{ω | Y ω ∈ Set.Icc (0 : ℝ) 2},
      mem_ae_iff.mpr hcompl, fun _ h ↦ h⟩
  have hY_univ : integrableExpSet Y P = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact integrable_exp_mul_of_mem_Icc (hmeas 0).aemeasurable hY_Icc
  have hY_int : 0 ∈ interior (integrableExpSet Y P) := by
    rw [hY_univ, interior_univ]
    trivial
  have hint_pow : ∀ k : ℕ, P[Y ^ k] = ((0 : ℝ) ^ k + (2 : ℝ) ^ k) / 2 := by
    intro k
    have hf : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) (P.map Y) :=
      (continuous_pow k).aestronglyMeasurable
    calc
      P[Y ^ k] = ∫ ω, (Y ω) ^ k ∂P := rfl
      _ = ∫ x, x ^ k ∂(P.map Y) := (integral_map (hmeas 0).aemeasurable hf).symm
      _ = ∫ x, x ^ k ∂ν := by rw [(hlaw 0).map_eq]
      _ = ((0 : ℝ) ^ k + (2 : ℝ) ^ k) / 2 := by
        have hd0 : Integrable (fun x : ℝ ↦ x ^ k) (Measure.dirac 0) :=
          integrable_dirac (by simp)
        have hd2 : Integrable (fun x : ℝ ↦ x ^ k) (Measure.dirac 2) :=
          integrable_dirac (by simp)
        simp only [ν]
        rw [integral_add_measure (hd0.smul_measure (by norm_num)) (hd2.smul_measure (by norm_num)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        norm_num
        ring
  have hEY1 : P[Y] = 1 := by
    simpa using hint_pow 1
  have hEY2 : P[Y ^ 2] = 2 := by
    rw [hint_pow 2]
    norm_num
  have hS21 : probStirlingSecond Y P 2 1 = 2 := by
    rw [probStirlingSecond_eq_incompleteBellPoly hY_int 2 1,
      Combinatorics.incompleteBellPoly_two_one, hEY2]
  have hs21_nat : Nat.stirlingSecond 2 1 = 1 := by decide
  have hS21_ne : probStirlingSecond Y P 2 1 ≠ (Nat.stirlingSecond 2 1 : ℝ) := by
    rw [hS21, hs21_nat]
    norm_num
  have hB_Y : probRBell 1 Y P 2 = 6 := by
    rw [probRBell_def, probRBellPoly_eq_sum_completeBellPoly hY_int 1 2 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul,
      Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
      Combinatorics.completeBellPoly_two, pow_one, hEY1, hEY2]
    norm_num
  have hB_1 : probRBell 1 (fun _ : Ω ↦ (1 : ℝ)) P 2 = 5 := by
    rw [probRBell_def, probRBellPoly_const_one]
    have hr0 : Nat.rStirlingSecond 1 3 1 = 1 := by decide
    have hr1 : Nat.rStirlingSecond 1 3 2 = 3 := by decide
    have hr2 : Nat.rStirlingSecond 1 3 3 = 1 := by decide
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow, mul_one]
    rw [hr0, hr1, hr2]
    norm_num
  exact ⟨Ω, mΩ, P, hP, Y, Y_seq, hY_int, hindep, hident, hEY1, hEY2, hS21, hS21_ne, hB_Y, hB_1⟩

end Papers.arxiv_2404_02413
