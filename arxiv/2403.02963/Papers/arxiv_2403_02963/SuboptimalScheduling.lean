module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_02963.GaussianIntegrals
public import Papers.arxiv_2403_02963.SignalModel
public import Papers.arxiv_2403_02963.SystemModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Relations

/-!
# Suboptimal Opportunistic User Scheduling (SS Scheme) and Multi-Antenna Extension

This module formalizes Section III of `arXiv:2403.02963v1` (*"Opportunistic User Scheduling for
Secure RIS-aided Wireless Communications"*), covering Theorem 1 (closed-form secrecy outage
probability of the suboptimal scheduling scheme without eavesdropper CSI) and Corollary 1
(extension to best source-antenna and user pair selection).

## Main declarations

- **Scheduled user SNR distribution (`suboptUserSnrMeasure`)**:
  - `Papers.«arxiv-2403.02963».suboptUserSnrMeasure`,
    `Papers.«arxiv-2403.02963».suboptUserSnrCdf`,
    `Papers.«arxiv-2403.02963».cdf_suboptUserSnrMeasure_eq`,
    `Papers.«arxiv-2403.02963».suboptUserSnrCdf_eq_altSum`: exact order-statistic CDF
    $F_{\Gamma_{\text{U}}^{(m^*)}}(x) = (F_{\Gamma_{\text{U}}^{(m)}}(x))^M$ and its binomial
    alternating-sum expansion (`\eqref{eq_SS_cdf}`).
  - `Papers.«arxiv-2403.02963».suboptSopIntegral`,
    `Papers.«arxiv-2403.02963».subopt_sop_eq_integral`,
    `Papers.«arxiv-2403.02963».suboptSopIntegral_eq_altSum`: exact product-measure SOP and
    alternating-sum integral decomposition (`\eqref{eq_SS_SOP2}`–`\eqref{eq_SS_Q}`).
- **Closed-form Theorem 1 (`theorem_subopt_sop_closed_form`)**:
  - `Papers.«arxiv-2403.02963».suboptJPlusTerm`, `Papers.«arxiv-2403.02963».suboptIPlusTerm`,
    `Papers.«arxiv-2403.02963».suboptJPlus`, `Papers.«arxiv-2403.02963».suboptIPlus`,
    `Papers.«arxiv-2403.02963».suboptIMinus`, `Papers.«arxiv-2403.02963».suboptClosedFormSop`:
    closed-form terms matching Eqs. (10a)–(15) (`\eqref{eq_sop_suboptimal_final1}`–
    `\eqref{eq_SS_I_new}`).
  - `Papers.«arxiv-2403.02963».theorem_subopt_sop_closed_form`: proves that substituting the
    3-exponential $Q$-approximation `qApprox3` (`\eqref{eq_Q_func_sum_3exp1}`–
    `\eqref{eq_Q_func_sum_3exp2}`) into the alternating-sum SOP integral yields
    `suboptClosedFormSop` identically across both SNR regimes
    $\bar{\Gamma}_{\text{U}} \le (\rho - 1)/\mu_{\text{U}}^2$ and
    $\bar{\Gamma}_{\text{U}} > (\rho - 1)/\mu_{\text{U}}^2$.
- **Corollary 1: Best source-antenna and user pair selection**:
  - `Papers.«arxiv-2403.02963».instMultiAntUserSnr`,
    `Papers.«arxiv-2403.02963».alignedMultiAntUserSnr`,
    `Papers.«arxiv-2403.02963».instMultiAntUserSnr_le_alignedMultiAntUserSnr`,
    `Papers.«arxiv-2403.02963».instMultiAntUserSnr_aligned_eq`: phase alignment across $K$
    transmit antennas and $M$ users (repairing the missing $\eta$ factor in Eq. (27),
    `\eqref{eq_SNR_mul_ant}`).
  - `Papers.«arxiv-2403.02963».multiAntUserSnrMeasure`,
    `Papers.«arxiv-2403.02963».cdf_multiAntUserSnrMeasure_eq`,
    `Papers.«arxiv-2403.02963».corollary_multiAnt_sop_eq_subopt`,
    `Papers.«arxiv-2403.02963».corollary_multiAnt_approx_eq_suboptClosedForm`: proves that best
    $(k^*, m^*)$ selection reduces to Theorem 1 with $K M$ in place of $M$
    (`\eqref{eq_SS_cdf_mul_ant}`).
- **Source discrepancy counterexamples**:
  - `Papers.«arxiv-2403.02963».paperUnrepairedSuboptIPlusIntegral_ne_suboptIPlusTerm`:
    `\eqref{eq_SS_I1_appendix2}` missing $\frac{1}{2}$ factor.
  - `Papers.«arxiv-2403.02963».paperUnrepairedMultiAntSnr_ne_instMultiAntUserSnr` and
    `Papers.«arxiv-2403.02963».paperUnrepairedMultiAntSnr_exceeds_alignedMultiAntUserSnr`:
    `\eqref{eq_SNR_mul_ant}` missing $\eta^2$ scaling and imaginary unit $j$.

## Source correspondence

- `\eqref{eq_SS_cdf}`: `Papers.«arxiv-2403.02963».suboptUserSnrCdf_eq_altSum`,
  `Papers.«arxiv-2403.02963».cdf_suboptUserSnrMeasure_eq`.
- `\eqref{eq_SS_SOP2}`–`\eqref{eq_SS_Q}`:
  `Papers.«arxiv-2403.02963».suboptSopIntegral_eq_altSum`.
- Theorem 1 (`\eqref{eq_sop_suboptimal_final1}`–`\eqref{eq_SS_I_new}`):
  `Papers.«arxiv-2403.02963».suboptClosedFormSop`,
  `Papers.«arxiv-2403.02963».theorem_subopt_sop_closed_form`.
- Corollary 1 (`\eqref{eq_SNR_mul_ant}`–`\eqref{eq_SS_cdf_mul_ant}`):
  `Papers.«arxiv-2403.02963».instMultiAntUserSnr_aligned_eq`,
  `Papers.«arxiv-2403.02963».cdf_multiAntUserSnrMeasure_eq`,
  `Papers.«arxiv-2403.02963».corollary_multiAnt_sop_eq_subopt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat

namespace Papers.arxiv_2403_02963

/-! ### 1. Scheduled User Maximum SNR Distribution and Exact SS SOP Integral -/

/-- Probability measure of the scheduled user SNR
$\Gamma_{\text{U}}^{(m^*)} = \max_{m \in \mathcal{M}} \Gamma_{\text{U}}^{(m)}$ for $M \ge 1$
i.i.d. users in the suboptimal scheduling (SS) scheme. -/
def suboptUserSnrMeasure (eta snrBarU : ℝ) (M N : ℕ) : Measure ℝ :=
  if hM : 1 ≤ M then
    have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (Measure.pi fun _ : Fin M ↦ userSnrMeasure eta snrBarU N).map
      fun u ↦ Finset.univ.sup' Finset.univ_nonempty u
  else 0

/-- Definitional expansion of `suboptUserSnrMeasure`. -/
theorem suboptUserSnrMeasure_def (eta snrBarU : ℝ) (M N : ℕ) :
    suboptUserSnrMeasure eta snrBarU M N =
      if hM : 1 ≤ M then
        have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        (Measure.pi fun _ : Fin M ↦ userSnrMeasure eta snrBarU N).map
          fun u ↦ Finset.univ.sup' Finset.univ_nonempty u
      else 0 := rfl

/-- `suboptUserSnrMeasure` is a probability measure whenever $\eta > 0$, $M \ge 1$, and $N \ge 1$.
-/
theorem isProbabilityMeasure_suboptUserSnrMeasure {eta : ℝ} (heta : 0 < eta)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (snrBarU : ℝ) :
    IsProbabilityMeasure (suboptUserSnrMeasure eta snrBarU M N) := by
  rw [suboptUserSnrMeasure, dite_eq_left hM]
  have _ : IsProbabilityMeasure (userSnrMeasure eta snrBarU N) :=
    isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  exact inferInstance

/-- Closed-form CDF $F_{\Gamma_{\text{U}}^{(m^*)}}(x) = (F_{\Gamma_{\text{U}}^{(m)}}(x))^M$
of the scheduled user SNR in the SS scheme. -/
def suboptUserSnrCdf (eta snrBarU : ℝ) (M N : ℕ) (x : ℝ) : ℝ :=
  userSnrCdf eta snrBarU N x ^ M

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptUserSnrCdf`. -/
theorem suboptUserSnrCdf_def (eta snrBarU : ℝ) (M N : ℕ) (x : ℝ) :
    suboptUserSnrCdf eta snrBarU M N x = userSnrCdf eta snrBarU N x ^ M := rfl

/-- Evaluation of `suboptUserSnrCdf` on $[0, \infty)$. -/
theorem suboptUserSnrCdf_of_nonneg (eta snrBarU : ℝ) (M N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    suboptUserSnrCdf eta snrBarU M N x =
      (1 - risXi eta N *
        gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N)) ^ M := by
  rw [suboptUserSnrCdf_def, userSnrCdf_of_nonneg eta snrBarU N hx]

/-- Binomial alternating-sum expansion (`\eqref{eq_SS_cdf}`) of `suboptUserSnrCdf` on $[0, \infty)$:
$(1 - \xi Q(z))^M = 1 - \sum_{m=1}^M (-1)^{m+1} \binom{M}{m} \xi^m Q(z)^m$. -/
theorem suboptUserSnrCdf_eq_altSum (eta snrBarU : ℝ) (M N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    suboptUserSnrCdf eta snrBarU M N x =
      1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (risXi eta N) ^ m *
        gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m := by
  rw [suboptUserSnrCdf_of_nonneg eta snrBarU M N hx]
  set q : ℝ := gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N)
  have hico : Finset.Ico 1 M.succ = Finset.Icc 1 M := by
    ext k
    simp
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M), hico]
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
  have hsign : -((-1 : ℝ) ^ m) = (-1 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    ring
  linear_combination (M.choose m : ℝ) * (risXi eta N) ^ m * q ^ m * hsign

/-- Exact CDF theorem: `cdf (suboptUserSnrMeasure eta snrBarU M N) x =
suboptUserSnrCdf eta snrBarU M N x` everywhere on $\mathbb{R}$. -/
theorem cdf_suboptUserSnrMeasure_eq {eta snrBarU : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarU)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (x : ℝ) :
    cdf (suboptUserSnrMeasure eta snrBarU M N) x = suboptUserSnrCdf eta snrBarU M N x := by
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [suboptUserSnrMeasure, dite_eq_left hM]
  have hcoord : ∀ i : Fin M,
      HasLaw (fun u : Fin M → ℝ ↦ u i) (userSnrMeasure eta snrBarU N)
        (Measure.pi fun _ : Fin M ↦ userSnrMeasure eta snrBarU N) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin M ↦ userSnrMeasure eta snrBarU N) i).map_eq⟩
  have hindep : iIndepFun (fun (i : Fin M) (u : Fin M → ℝ) ↦ u i)
      (Measure.pi fun _ : Fin M ↦ userSnrMeasure eta snrBarU N) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcdf := TauCeti.Probability.cdf_max_iid (ι := Fin M) hindep hcoord x
  simp only [Fintype.card_fin] at hcdf
  rw [hcdf, cdf_userSnrMeasure_eq heta hsnr hN x, suboptUserSnrCdf_def]

/-- Continuity of `suboptUserSnrCdf` on $\mathbb{R}$. -/
theorem continuous_suboptUserSnrCdf (eta snrBarU : ℝ) (M N : ℕ) :
    Continuous (suboptUserSnrCdf eta snrBarU M N) :=
  (continuous_userSnrCdf eta snrBarU N).pow M

private lemma nullSingletonClass_of_continuous_cdf' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩

/-- `suboptUserSnrMeasure` has `NullSingletonClass` for $\eta > 0$, $\bar{\Gamma}_{\text{U}} > 0$,
$M \ge 1$, and $N \ge 1$. -/
theorem nullSingletonClass_suboptUserSnrMeasure {eta snrBarU : ℝ} (heta : 0 < eta)
    (hsnr : 0 < snrBarU) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    NullSingletonClass (suboptUserSnrMeasure eta snrBarU M N) := by
  have _ := isProbabilityMeasure_suboptUserSnrMeasure heta hM hN snrBarU
  refine nullSingletonClass_of_continuous_cdf' _ ?_
  rw [show cdf (suboptUserSnrMeasure eta snrBarU M N) = suboptUserSnrCdf eta snrBarU M N from
    funext (cdf_suboptUserSnrMeasure_eq heta hsnr hM hN)]
  exact continuous_suboptUserSnrCdf eta snrBarU M N

/-- Nonnegativity of `suboptUserSnrCdf`. -/
theorem suboptUserSnrCdf_nonneg {eta : ℝ} (heta : 0 < eta) {M N : ℕ} (hN : 1 ≤ N)
    (snrBarU x : ℝ) : 0 ≤ suboptUserSnrCdf eta snrBarU M N x :=
  pow_nonneg (userSnrCdf_nonneg heta hN snrBarU x) M

/-- Unit upper bound `suboptUserSnrCdf ≤ 1`. -/
theorem suboptUserSnrCdf_le_one {eta : ℝ} (heta : 0 < eta) {M N : ℕ} (hN : 1 ≤ N)
    (snrBarU x : ℝ) : suboptUserSnrCdf eta snrBarU M N x ≤ 1 :=
  pow_le_one₀ (userSnrCdf_nonneg heta hN snrBarU x) (userSnrCdf_le_one eta snrBarU N x)

/-- Exact integral representation of the SS secrecy outage probability
$\mathcal{P}_{\text{out}}^{\text{SS}} = \int_0^{\infty} F_{\Gamma_{\text{U}}^{(m^*)}}(\rho x +
\rho - 1) f_{\Gamma_{\text{E}}^{(m^*)}}(x)\,dx$. -/
def suboptSopIntegral (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    suboptUserSnrCdf eta snrBarU M N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptSopIntegral`. -/
theorem suboptSopIntegral_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    suboptSopIntegral eta snrBarU snrBarE ρ M N L =
      ∫ x in Set.Ioi (0 : ℝ),
        suboptUserSnrCdf eta snrBarU M N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x := rfl

/-- Exact equality between the product-measure outage probability of the SS scheme and
`suboptSopIntegral`. -/
theorem subopt_sop_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ((suboptUserSnrMeasure eta snrBarU M N).prod (maxEveMeasure eta N L snrBarE)).real
        {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ} =
      suboptSopIntegral eta snrBarU snrBarE ρ M N L := by
  have _ := isProbabilityMeasure_suboptUserSnrMeasure heta hM hN snrBarU
  have _ := nullSingletonClass_suboptUserSnrMeasure heta hU hM hN
  rw [sop_prod_eq_integral heta hE hN hL, suboptSopIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [cdf_suboptUserSnrMeasure_eq heta hU hM hN]

/-- Individual alternating-sum integral term $\mathcal{P}_{\text{out}}^{(m,l)}$
(`\eqref{eq_SS_Q}`). -/
def suboptExactTermIntegral (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    gaussianQ ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
      ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptExactTermIntegral`. -/
theorem suboptExactTermIntegral_def (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) :
    suboptExactTermIntegral eta snrBarU snrBarE ρ N m l =
      ∫ x in Set.Ioi (0 : ℝ),
        gaussianQ ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := rfl

private lemma integrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact alternating-sum decomposition (`\eqref{eq_SS_SOP2}`–`\eqref{eq_SS_Q}`) of
`suboptSopIntegral` for $\rho \ge 1$. -/
theorem suboptSopIntegral_eq_altSum {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    suboptSopIntegral eta snrBarU snrBarE ρ M N L =
      1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
        (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) * (risXi eta N) ^ m *
          suboptExactTermIntegral eta snrBarU snrBarE ρ N m l := by
  rw [suboptSopIntegral_def]
  let qf : ℝ → ℝ := fun x ↦
    gaussianQ ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N)
  have hqf_meas : Measurable qf := by fun_prop
  let termFn : ℕ → ℝ → ℝ := fun m x ↦
    (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (risXi eta N) ^ m * qf x ^ m
  have hint_term : ∀ m ∈ Finset.Icc 1 M,
      IntegrableOn (fun x ↦ termFn m x * maxEvePdf eta N L snrBarE x)
        (Set.Ioi 0) volume := by
    intro m _
    have hconst : IntegrableOn
        (fun x ↦ (M.choose m : ℝ) * (risXi eta N) ^ m * maxEvePdf eta N L snrBarE x)
        (Set.Ioi 0) volume :=
      (integrableOn_Ioi_maxEvePdf heta hE hN L).const_mul _
    refine hconst.mono' ((by fun_prop : Measurable (termFn m)).mul
      (measurable_maxEvePdf eta N L snrBarE)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hpdf_nn : 0 ≤ maxEvePdf eta N L snrBarE x :=
      maxEvePdf_nonneg heta hE hN L (Set.mem_Ioi.mp hx).le
    have hq_nn : 0 ≤ qf x := gaussianQ_nonneg _
    have hq_le : qf x ≤ 1 := (gaussianQ_lt_one _).le
    have hxi_nn : 0 ≤ risXi eta N := (risXi_pos eta N).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg hxi_nn m),
      abs_of_nonneg (pow_nonneg hq_nn m), abs_of_nonneg hpdf_nn]
    calc (M.choose m : ℝ) * (risXi eta N) ^ m * qf x ^ m * maxEvePdf eta N L snrBarE x
        ≤ (M.choose m : ℝ) * (risXi eta N) ^ m * 1 * maxEvePdf eta N L snrBarE x := by
          gcongr
          exact pow_le_one₀ hq_nn hq_le
      _ = (M.choose m : ℝ) * (risXi eta N) ^ m * maxEvePdf eta N L snrBarE x := by ring
  have hint_sum :
      IntegrableOn (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * maxEvePdf eta N L snrBarE x)
        (Set.Ioi 0) volume := by
    rw [show (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * maxEvePdf eta N L snrBarE x) =
        fun x ↦ ∑ m ∈ Finset.Icc 1 M, termFn m x * maxEvePdf eta N L snrBarE x from
      funext fun x ↦ Finset.sum_mul _ _ _]
    exact integrable_finset_sum _ hint_term
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
        suboptUserSnrCdf eta snrBarU M N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x) =
      ∫ x in Set.Ioi (0 : ℝ),
        maxEvePdf eta N L snrBarE x -
          (∑ m ∈ Finset.Icc 1 M, termFn m x) * maxEvePdf eta N L snrBarE x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    have harg_nn : 0 ≤ ρ * x + ρ - 1 := by nlinarith
    rw [suboptUserSnrCdf_eq_altSum eta snrBarU M N harg_nn,
      show ρ * x + ρ - 1 = ρ - 1 + ρ * x by ring]
    dsimp only [termFn, qf]
    ring
  rw [hcongr, integral_sub (integrableOn_Ioi_maxEvePdf heta hE hN L) hint_sum,
    integral_Ioi_maxEvePdf heta hE hN hL]
  congr 1
  rw [show (fun x ↦ (∑ m ∈ Finset.Icc 1 M, termFn m x) * maxEvePdf eta N L snrBarE x) =
      fun x ↦ ∑ m ∈ Finset.Icc 1 M, termFn m x * maxEvePdf eta N L snrBarE x from
    funext fun x ↦ Finset.sum_mul _ _ _, integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner :
      (∫ x in Set.Ioi (0 : ℝ), termFn m x * maxEvePdf eta N L snrBarE x) =
        ∫ x in Set.Ioi (0 : ℝ),
          qf x ^ m * maxEvePdf eta N L snrBarE x *
            ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (risXi eta N) ^ m) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [termFn]
    ring
  rw [hinner, integral_mul_const]
  have hbdd : ∀ x ∈ Set.Ioi (0 : ℝ), ‖qf x ^ m‖ ≤ (1 : ℝ) := fun x _ ↦ by
    have hq_nn : 0 ≤ qf x := gaussianQ_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq_nn m)]
    exact pow_le_one₀ hq_nn (gaussianQ_lt_one _).le
  rw [integral_Ioi_mul_maxEvePdf heta hE hN L (hqf_meas.pow_const m) hbdd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [suboptExactTermIntegral_def]
  have hsign : (-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + l) := by
    calc (-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (m + 1)
        = (-1 : ℝ) ^ (l + m + 2) := by rw [← pow_add]; congr 1; omega
      _ = (-1 : ℝ) ^ (m + l) * (-1 : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
      _ = (-1 : ℝ) ^ (m + l) := by norm_num
  linear_combination (L.choose l : ℝ) * (M.choose m : ℝ) * (risXi eta N) ^ m *
    suboptExactTermIntegral eta snrBarU snrBarE ρ N m l * hsign

/-! ### 2. Closed-Form Theorem 1 via 3-Exponential $Q$-Approximation -/

/-- Term integral $\mathcal{P}_{\text{out}}^{(m,l)}$ evaluated with the 3-exponential $Q$-function
approximation `qApprox3` (`\eqref{eq_Q_func_sum_3exp1}`–`\eqref{eq_Q_func_sum_3exp2}`). -/
def suboptApproxTermIntegral (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    qApprox3 ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
      ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptApproxTermIntegral`. -/
theorem suboptApproxTermIntegral_def (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) :
    suboptApproxTermIntegral eta snrBarU snrBarE ρ N m l =
      ∫ x in Set.Ioi (0 : ℝ),
        qApprox3 ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := rfl

/-- Approximate SOP integral using `qApprox3` in `\eqref{eq_SS_SOP2}`–`\eqref{eq_SS_Q}`. -/
def suboptApproxSop (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
    (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) * (risXi eta N) ^ m *
      suboptApproxTermIntegral eta snrBarU snrBarE ρ N m l

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptApproxSop`. -/
theorem suboptApproxSop_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    suboptApproxSop eta snrBarU snrBarE ρ M N L =
      1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
        (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) * (risXi eta N) ^ m *
          suboptApproxTermIntegral eta snrBarU snrBarE ρ N m l := rfl

/-- Multi-index scaled standard deviation $\sigma_{\text{U}}^{(\boldsymbol{k})} =
\frac{\sigma_{\text{U}}}{\sqrt{\sum_{i=1}^3 k_i p_i}}$. -/
def suboptSigmaK (eta : ℝ) (N : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  risSigmaU eta N / Real.sqrt (simplexWeightedRate k)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptSigmaK`. -/
theorem suboptSigmaK_def (eta : ℝ) (N : ℕ) (k : Fin 3 → ℕ) :
    suboptSigmaK eta N k = risSigmaU eta N / Real.sqrt (simplexWeightedRate k) := rfl

/-- Auxiliary rate parameter $\Upsilon^{(\boldsymbol{k},l)} =
\frac{1}{2 (\sigma_{\text{U}}^{(\boldsymbol{k})})^2} +
\frac{\bar{\Gamma}_{\text{U}}}{\rho \lambda_{\text{E}}^{(l)}}$. -/
def suboptUpsilon (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  1 / (2 * (suboptSigmaK eta N k) ^ 2) + snrBarU / (ρ * risLambdaEL eta N l snrBarE)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptUpsilon`. -/
theorem suboptUpsilon_def (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) :
    suboptUpsilon eta snrBarU snrBarE ρ N l k =
      1 / (2 * (suboptSigmaK eta N k) ^ 2) + snrBarU / (ρ * risLambdaEL eta N l snrBarE) := rfl

/-- Strict positivity of `suboptSigmaK` when `0 < eta`, `1 ≤ N`, `1 ≤ m`,
`k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m`. -/
theorem suboptSigmaK_pos {eta : ℝ} (heta : 0 < eta) {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    0 < suboptSigmaK eta N k := by
  rw [suboptSigmaK_def]
  exact div_pos (risSigmaU_pos heta hN) (Real.sqrt_pos.mpr (simplexWeightedRate_pos hm hk))

/-- Closed-form term $\mathcal{J}_+^{(\boldsymbol{k},l)}((\sigma_{\text{U}}^{(\boldsymbol{k})})^2)$
in Eq. (14) (`\eqref{eq_ss_j_new_theorem}`). -/
def suboptJPlusTerm (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  let v := (suboptSigmaK eta N k) ^ 2
  let ups := suboptUpsilon eta snrBarU snrBarE ρ N l k
  let lam := risLambdaEL eta N l snrBarE
  let mu := risMuU eta N
  (snrBarU / (2 * ρ * lam * ups)) *
    (Real.exp (-((Real.sqrt ((ρ - 1) / snrBarU) - mu) ^ 2) / (2 * v)) +
      (2 * mu * Real.sqrt Real.pi / (2 * v * Real.sqrt ups)) *
        Real.exp ((ρ - 1) / (ρ * lam) - mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
        gaussianQ (Real.sqrt (2 * ups) * (Real.sqrt ((ρ - 1) / snrBarU) - mu / (2 * v * ups))))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptJPlusTerm`. -/
theorem suboptJPlusTerm_def (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) :
    suboptJPlusTerm eta snrBarU snrBarE ρ N l k =
      let v := (suboptSigmaK eta N k) ^ 2
      let ups := suboptUpsilon eta snrBarU snrBarE ρ N l k
      let lam := risLambdaEL eta N l snrBarE
      let mu := risMuU eta N
      (snrBarU / (2 * ρ * lam * ups)) *
        (Real.exp (-((Real.sqrt ((ρ - 1) / snrBarU) - mu) ^ 2) / (2 * v)) +
          (2 * mu * Real.sqrt Real.pi / (2 * v * Real.sqrt ups)) *
            Real.exp ((ρ - 1) / (ρ * lam) - mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
            gaussianQ
              (Real.sqrt (2 * ups) * (Real.sqrt ((ρ - 1) / snrBarU) - mu / (2 * v * ups)))) := rfl

/-- Closed-form term $\mathcal{I}_+^{(\boldsymbol{k},l)}((\sigma_{\text{U}}^{(\boldsymbol{k})})^2)$
in Eq. (15) (`\eqref{eq_SS_I_new}`). -/
def suboptIPlusTerm (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) : ℝ :=
  let v := (suboptSigmaK eta N k) ^ 2
  let ups := suboptUpsilon eta snrBarU snrBarE ρ N l k
  let lam := risLambdaEL eta N l snrBarE
  let mu := risMuU eta N
  (snrBarU / (2 * ρ * lam * ups)) *
    (Real.exp (-(mu ^ 2 * snrBarU - (ρ - 1)) / (ρ * lam)) +
      (2 * mu * Real.sqrt Real.pi / (2 * v * Real.sqrt ups)) *
        Real.exp ((ρ - 1) / (ρ * lam) - mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
        gaussianQ (Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups)))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptIPlusTerm`. -/
theorem suboptIPlusTerm_def (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (k : Fin 3 → ℕ) :
    suboptIPlusTerm eta snrBarU snrBarE ρ N l k =
      let v := (suboptSigmaK eta N k) ^ 2
      let ups := suboptUpsilon eta snrBarU snrBarE ρ N l k
      let lam := risLambdaEL eta N l snrBarE
      let mu := risMuU eta N
      (snrBarU / (2 * ρ * lam * ups)) *
        (Real.exp (-(mu ^ 2 * snrBarU - (ρ - 1)) / (ρ * lam)) +
          (2 * mu * Real.sqrt Real.pi / (2 * v * Real.sqrt ups)) *
            Real.exp ((ρ - 1) / (ρ * lam) - mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
            gaussianQ (Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups))) := rfl

/-- Closed-form sum $J_+^{(m,l)}$ in Eq. (11) (`\eqref{eq_SS_J1}`), summed over
`Finset.piAntidiag Finset.univ m`. -/
def suboptJPlus (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
    simplexCoeff k * suboptJPlusTerm eta snrBarU snrBarE ρ N l k

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptJPlus`. -/
theorem suboptJPlus_def (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) :
    suboptJPlus eta snrBarU snrBarE ρ N m l =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k * suboptJPlusTerm eta snrBarU snrBarE ρ N l k := rfl

/-- Closed-form sum $I_+^{(m,l)}$ in Eq. (12) (`\eqref{eq_SS_I1}`), summed over
`Finset.piAntidiag Finset.univ m`. -/
def suboptIPlus (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) : ℝ :=
  ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
    simplexCoeff k * suboptIPlusTerm eta snrBarU snrBarE ρ N l k

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptIPlus`. -/
theorem suboptIPlus_def (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) :
    suboptIPlus eta snrBarU snrBarE ρ N m l =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k * suboptIPlusTerm eta snrBarU snrBarE ρ N l k := rfl

/-- Closed-form expression $I_-^{(m,l)}$ in Eq. (13) (`\eqref{eq_ss_I_minus_new_theorem}`). -/
def suboptIMinus (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) : ℝ :=
  1 - Real.exp ((-risMuU eta N ^ 2 * snrBarU + (ρ - 1)) / (ρ * risLambdaEL eta N l snrBarE)) +
    ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
      (suboptJPlus eta snrBarU snrBarE ρ N j l - suboptIPlus eta snrBarU snrBarE ρ N j l)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptIMinus`. -/
theorem suboptIMinus_def (eta snrBarU snrBarE ρ : ℝ) (N m l : ℕ) :
    suboptIMinus eta snrBarU snrBarE ρ N m l =
      1 - Real.exp ((-risMuU eta N ^ 2 * snrBarU + (ρ - 1)) / (ρ * risLambdaEL eta N l snrBarE)) +
        ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) *
          (suboptJPlus eta snrBarU snrBarE ρ N j l - suboptIPlus eta snrBarU snrBarE ρ N j l) := rfl

/-- Theorem 1 piecewise closed-form SOP expression (`\eqref{eq_sop_suboptimal_final1}`–
`\eqref{eq_sop_suboptimal_final2}`). -/
def suboptClosedFormSop (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  if snrBarU ≤ (ρ - 1) / risMuU eta N ^ 2 then
    1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
      (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) * (risXi eta N) ^ m *
        suboptJPlus eta snrBarU snrBarE ρ N m l
  else
    1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
      (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) * (risXi eta N) ^ m *
        (suboptIMinus eta snrBarU snrBarE ρ N m l + suboptIPlus eta snrBarU snrBarE ρ N m l)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».suboptClosedFormSop`. -/
theorem suboptClosedFormSop_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    suboptClosedFormSop eta snrBarU snrBarE ρ M N L =
      if snrBarU ≤ (ρ - 1) / risMuU eta N ^ 2 then
        1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) * (risXi eta N) ^ m *
            suboptJPlus eta snrBarU snrBarE ρ N m l
      else
        1 - ∑ m ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 L,
          (-1 : ℝ) ^ (m + l) * (M.choose m : ℝ) * (L.choose l : ℝ) * (risXi eta N) ^ m *
            (suboptIMinus eta snrBarU snrBarE ρ N m l +
              suboptIPlus eta snrBarU snrBarE ρ N m l) := rfl

private lemma suboptJPlusTerm_eq_risTailIntegral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    suboptJPlusTerm eta snrBarU snrBarE ρ N l k =
      risTailIntegral (ρ / snrBarU) ((suboptSigmaK eta N k) ^ 2)
        (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) 0 := by
  have hv : 0 < (suboptSigmaK eta N k) ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hpf := risTailIntegral_eq_paper_form (c := (ρ - 1) / snrBarU) (μ := risMuU eta N)
    (x₀ := 0) hU hρ hv hlam
  dsimp only at hpf
  rw [hpf, suboptJPlusTerm_def, suboptUpsilon_def]
  simp only [mul_zero, add_zero, sub_zero, zero_div]
  have h1 : ((ρ - 1) / snrBarU * snrBarU) / (ρ * risLambdaEL eta N l snrBarE) =
      (ρ - 1) / (ρ * risLambdaEL eta N l snrBarE) := by
    field_simp
  rw [h1]

private lemma suboptIPlusTerm_eq_risTailIntegral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    let x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
    suboptIPlusTerm eta snrBarU snrBarE ρ N l k =
      risTailIntegral (ρ / snrBarU) ((suboptSigmaK eta N k) ^ 2)
        (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) x₀ := by
  dsimp only
  set x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
  have hv : 0 < (suboptSigmaK eta N k) ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hmu : 0 < risMuU eta N := risMuU_pos heta hN
  have hpf := risTailIntegral_eq_paper_form (c := (ρ - 1) / snrBarU) (μ := risMuU eta N)
    (x₀ := x₀) hU hρ hv hlam
  dsimp only at hpf
  rw [hpf, suboptIPlusTerm_def, suboptUpsilon_def]
  set v := (suboptSigmaK eta N k) ^ 2
  set lam := risLambdaEL eta N l snrBarE
  set mu := risMuU eta N
  set ups := 1 / (2 * v) + snrBarU / (ρ * lam)
  have hups : 0 < ups := by positivity
  have hs0_arg : (ρ - 1) / snrBarU + (ρ / snrBarU) * x₀ = mu ^ 2 := by
    dsimp only [x₀]
    field_simp
    ring
  have hs0 : Real.sqrt ((ρ - 1) / snrBarU + (ρ / snrBarU) * x₀) = mu := by
    rw [hs0_arg, Real.sqrt_sq hmu.le]
  have hexp1 : -((mu - mu) ^ 2) / (2 * v) - x₀ / lam =
      -(mu ^ 2 * snrBarU - (ρ - 1)) / (ρ * lam) := by
    dsimp only [x₀]
    field_simp
    ring
  have hexp2 : ((ρ - 1) / snrBarU) * snrBarU / (ρ * lam) = (ρ - 1) / (ρ * lam) := by
    field_simp
  have hqarg : Real.sqrt (2 * ups) * (mu - mu / (2 * v * ups)) =
      Real.sqrt 2 * mu * snrBarU / (ρ * lam * Real.sqrt ups) := by
    have h1 : mu - mu / (2 * v * ups) = mu * snrBarU / (ρ * lam * ups) := by
      dsimp only [ups]
      field_simp
      ring
    have hsqrt_ups : Real.sqrt (2 * ups) = Real.sqrt 2 * Real.sqrt ups :=
      Real.sqrt_mul zero_le_two ups
    have hsups_ne : Real.sqrt ups ≠ 0 := (Real.sqrt_pos.mpr hups).ne'
    rw [h1, hsqrt_ups]
    field_simp
    rw [Real.sq_sqrt hups.le]
  rw [hs0, hexp1, hexp2, hqarg]

private lemma qApproxSum_pow_eq_simplexSum {eta snrBarU snrBarE ρ : ℝ}
    {N m l : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
        ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k *
          risTailIntegrand (ρ / snrBarU) ((suboptSigmaK eta N k) ^ 2)
            (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) x := by
  rw [pow_qApproxSum_eq hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [risTailIntegrand_def]
  have hk_pos : 0 < simplexWeightedRate k := simplexWeightedRate_pos hm hk
  have hexp_eq :
      -simplexWeightedRate k *
          ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ 2 / 2 =
        -(Real.sqrt ((ρ - 1) / snrBarU + (ρ / snrBarU) * x) - risMuU eta N) ^ 2 /
          (2 * (suboptSigmaK eta N k) ^ 2) := by
    rw [suboptSigmaK_def, div_pow, div_pow, Real.sq_sqrt hk_pos.le,
      show (ρ - 1 + ρ * x) / snrBarU = (ρ - 1) / snrBarU + (ρ / snrBarU) * x by ring]
    field_simp
  rw [hexp_eq]
  ring

private lemma integrableOn_qApproxSum_pow {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {x₀ : ℝ} (hx₀ : 0 ≤ (ρ - 1) / snrBarU + (ρ / snrBarU) * x₀) :
    IntegrableOn
      (fun x ↦ qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) /
        risSigmaU eta N) ^ m *
        ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)))
      (Set.Ioi x₀) volume := by
  rw [show (fun x ↦ qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) /
      risSigmaU eta N) ^ m *
      ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
    fun x ↦ ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m, simplexCoeff k *
      risTailIntegrand (ρ / snrBarU) ((suboptSigmaK eta N k) ^ 2)
        (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) x from
    funext (qApproxSum_pow_eq_simplexSum hm)]
  refine integrable_finset_sum _ fun k hk ↦ ?_
  have hv : 0 < (suboptSigmaK eta N k) ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  exact (integrableOn_risTailIntegrand (div_pos hρ hU) hv hlam hx₀).const_mul (simplexCoeff k)

private lemma integral_Ioi_qApproxSum_pow {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {x₀ : ℝ} (hx₀ : 0 ≤ (ρ - 1) / snrBarU + (ρ / snrBarU) * x₀) :
    (∫ x in Set.Ioi x₀,
      qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
        ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
        simplexCoeff k * risTailIntegral (ρ / snrBarU) ((suboptSigmaK eta N k) ^ 2)
          (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) x₀ := by
  have hint : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m,
      IntegrableOn (fun x ↦ simplexCoeff k *
        risTailIntegrand (ρ / snrBarU) ((suboptSigmaK eta N k) ^ 2)
          (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) x)
        (Set.Ioi x₀) volume := fun k hk ↦
    (integrableOn_risTailIntegrand (div_pos hρ hU)
      (sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk))
      (risLambdaEL_pos heta hE hN hl) hx₀).const_mul _
  rw [show (fun x ↦ qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) /
      risSigmaU eta N) ^ m *
      ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
    fun x ↦ ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m, simplexCoeff k *
      risTailIntegrand (ρ / snrBarU) ((suboptSigmaK eta N k) ^ 2)
        (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) x from
    funext (qApproxSum_pow_eq_simplexSum hm), integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hv : 0 < (suboptSigmaK eta N k) ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  rw [integral_const_mul, integral_Ioi_risTailIntegrand (div_pos hρ hU) hv hlam hx₀]

/-- Closed-form evaluation of $J_+^{(m,l)}$ (`\eqref{eq_SS_J1}` = `\eqref{eq_J1_subopt}`) as an
improper integral over $(0, \infty)$ for $\rho \ge 1$. -/
theorem suboptJPlus_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    suboptJPlus eta snrBarU snrBarE ρ N m l =
      ∫ x in Set.Ioi (0 : ℝ),
        qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := by
  have hx0 : 0 ≤ (ρ - 1) / snrBarU + (ρ / snrBarU) * 0 := by
    rw [mul_zero, add_zero]
    exact div_nonneg (sub_nonneg.mpr hρ) hU.le
  rw [integral_Ioi_qApproxSum_pow heta hU hE (by linarith) hN hm hl hx0, suboptJPlus_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [suboptJPlusTerm_eq_risTailIntegral heta hU hE (by linarith) hN hm hl hk]

/-- Closed-form evaluation of $I_+^{(m,l)}$ (`\eqref{eq_SS_I1}` = `\eqref{eq_I1_subopt}`) as an
improper integral over $(x_0, \infty)$ with $x_0 = \frac{\mu_{\text{U}}^2 \bar{\Gamma}_{\text{U}} -
(\rho - 1)}{\rho}$. -/
theorem suboptIPlus_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    let x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
    suboptIPlus eta snrBarU snrBarE ρ N m l =
      ∫ x in Set.Ioi x₀,
        qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ m *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := by
  dsimp only
  set x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
  have hx0 : 0 ≤ (ρ - 1) / snrBarU + (ρ / snrBarU) * x₀ := by
    have heq : (ρ - 1) / snrBarU + (ρ / snrBarU) * x₀ = risMuU eta N ^ 2 := by
      dsimp only [x₀]
      field_simp
      ring
    rw [heq]
    exact sq_nonneg _
  rw [integral_Ioi_qApproxSum_pow heta hU hE hρ hN hm hl hx0, suboptIPlus_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact congrArg (simplexCoeff k * ·)
    (suboptIPlusTerm_eq_risTailIntegral heta hU hE hρ hN hm hl hk)

/-- Closed-form evaluation of $I_-^{(m,l)}$ (`\eqref{eq_ss_I_minus_new_theorem}` =
`\eqref{eq_I2_subopt}`) as an integral over $(0, x_0]$ when $x_0 =
\frac{\mu_{\text{U}}^2 \bar{\Gamma}_{\text{U}} - (\rho - 1)}{\rho} > 0$. -/
theorem suboptIMinus_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l)
    (hgt : (ρ - 1) / risMuU eta N ^ 2 < snrBarU) :
    let x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
    suboptIMinus eta snrBarU snrBarE ρ N m l =
      ∫ x in Set.Ioc (0 : ℝ) x₀,
        (1 - qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) /
          risSigmaU eta N)) ^ m *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := by
  dsimp only
  set x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
  have hrho_pos : 0 < ρ := by linarith
  have hmu2_pos : 0 < risMuU eta N ^ 2 := sq_pos_of_pos (risMuU_pos heta hN)
  have hx₀_pos : 0 < x₀ := by
    have h1 : ρ - 1 < risMuU eta N ^ 2 * snrBarU := (div_lt_iff₀' hmu2_pos).mp hgt
    exact div_pos (sub_pos.mpr h1) hrho_pos
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  let g : ℕ → ℝ → ℝ := fun j x ↦
    qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N) ^ j *
      ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))
  have hint_g : ∀ j ∈ Finset.Icc 1 m, IntegrableOn (g j) (Set.Ioi 0) volume := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact integrableOn_qApproxSum_pow heta hU hE hrho_pos hN hj.1 hl
      (by rw [mul_zero, add_zero]; exact div_nonneg (sub_nonneg.mpr hρ) hU.le)
  have hint_term : ∀ j ∈ Finset.Icc 1 m,
      IntegrableOn (fun x ↦ (-1 : ℝ) ^ j * (m.choose j : ℝ) * g j x)
        (Set.Ioc 0 x₀) volume := by
    intro j hj
    exact ((hint_g j hj).mono_set Set.Ioc_subset_Ioi_self).const_mul _
  have hdens_ioc : IntegrableOn (expDensity (risLambdaEL eta N l snrBarE))
      (Set.Ioc 0 x₀) volume :=
    (integrableOn_Ioi_expDensity hlam).mono_set Set.Ioc_subset_Ioi_self
  have hsum_ioc :
      IntegrableOn (fun x ↦ ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) * g j x)
        (Set.Ioc 0 x₀) volume :=
    integrable_finset_sum _ hint_term
  have hexpand :
      (fun x : ℝ ↦
        (1 - qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) /
          risSigmaU eta N)) ^ m *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      fun x : ℝ ↦
        expDensity (risLambdaEL eta N l snrBarE) x +
          ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (m.choose j : ℝ) * g j x := by
    funext x
    rw [expDensity_def]
    set s := qApproxSum ((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N)
    have hico : Finset.Ico 1 m.succ = Finset.Icc 1 m := by
      ext k
      simp
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), hico]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g, s]
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hexpand, integral_add hdens_ioc hsum_ioc, integral_Ioc_expDensity hx₀_pos.le,
    integral_finsetSum _ hint_term, suboptIMinus_def]
  have hexp_arg : -x₀ / risLambdaEL eta N l snrBarE =
      (-risMuU eta N ^ 2 * snrBarU + (ρ - 1)) / (ρ * risLambdaEL eta N l snrBarE) := by
    dsimp only [x₀]
    field_simp
    ring
  rw [hexp_arg]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_mem : j ∈ Finset.Icc 1 m := hj
  rw [Finset.mem_Icc] at hj
  rw [integral_const_mul]
  congr 1
  have hunion : Set.Ioc (0 : ℝ) x₀ ∪ Set.Ioi x₀ = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hx₀_pos.le
  have hsplit := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    ((hint_g j hj_mem).mono_set Set.Ioc_subset_Ioi_self)
    ((hint_g j hj_mem).mono_set (Set.Ioi_subset_Ioi hx₀_pos.le))
  rw [hunion] at hsplit
  have hj_ioi : ∫ x in Set.Ioi (0 : ℝ), g j x = suboptJPlus eta snrBarU snrBarE ρ N j l :=
    (suboptJPlus_eq_integral heta hU hE hρ hN hj.1 hl).symm
  have hj_x0 : ∫ x in Set.Ioi x₀, g j x = suboptIPlus eta snrBarU snrBarE ρ N j l :=
    (suboptIPlus_eq_integral heta hU hE hrho_pos hN hj.1 hl).symm
  linarith

private lemma suboptApproxTermIntegral_eq_closed {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    suboptApproxTermIntegral eta snrBarU snrBarE ρ N m l =
      if snrBarU ≤ (ρ - 1) / risMuU eta N ^ 2 then
        suboptJPlus eta snrBarU snrBarE ρ N m l
      else
        suboptIMinus eta snrBarU snrBarE ρ N m l + suboptIPlus eta snrBarU snrBarE ρ N m l := by
  have hsig : 0 < risSigmaU eta N := risSigmaU_pos heta hN
  have hmu : 0 < risMuU eta N := risMuU_pos heta hN
  have hmu2_pos : 0 < risMuU eta N ^ 2 := sq_pos_of_pos hmu
  have hrho_pos : 0 < ρ := by linarith
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  let z : ℝ → ℝ := fun x ↦
    (Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N
  let dens : ℝ → ℝ := expDensity (risLambdaEL eta N l snrBarE)
  have hdens_meas : Measurable dens := by
    rw [show dens = fun x ↦ (1 / risLambdaEL eta N l snrBarE) *
        Real.exp (-x / risLambdaEL eta N l snrBarE) from funext (expDensity_def _)]
    fun_prop
  by_cases hcase : snrBarU ≤ (ρ - 1) / risMuU eta N ^ 2
  · rw [ite_eq_left hcase, suboptApproxTermIntegral_def,
      suboptJPlus_eq_integral heta hU hE hρ hN hm hl]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    have h1 : risMuU eta N ^ 2 * snrBarU ≤ ρ - 1 := (le_div_iff₀' hmu2_pos).mp hcase
    have h2 : risMuU eta N ^ 2 < (ρ - 1 + ρ * x) / snrBarU :=
      (lt_div_iff₀' hU).mpr (by nlinarith)
    have h3 : risMuU eta N ≤ Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) :=
      (Real.lt_sqrt_of_sq_lt h2).le
    have hz_nn : 0 ≤ (Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) / risSigmaU eta N :=
      div_nonneg (sub_nonneg.mpr h3) hsig.le
    rw [qApprox3_of_nonneg hz_nn]
  · rw [ite_eq_right hcase]
    have hgt : (ρ - 1) / risMuU eta N ^ 2 < snrBarU := not_le.mp hcase
    set x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
    have hx₀_pos : 0 < x₀ := div_pos (sub_pos.mpr ((div_lt_iff₀' hmu2_pos).mp hgt)) hrho_pos
    have hint_full : IntegrableOn (fun x ↦ qApprox3 (z x) ^ m * dens x) (Set.Ioi 0) volume := by
      refine (integrableOn_Ioi_expDensity hlam).mono'
        ((measurable_qApprox3.comp (by fun_prop : Measurable z)).pow_const m |>.mul
          hdens_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hq_nn : 0 ≤ qApprox3 (z x) := qApprox3_nonneg _
      have hdens_nn : 0 ≤ dens x := by dsimp only [dens]; rw [expDensity_def]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq_nn m), abs_of_nonneg hdens_nn]
      calc qApprox3 (z x) ^ m * dens x
          ≤ 1 * dens x := by gcongr; exact pow_le_one₀ hq_nn (qApprox3_le_one _)
        _ = expDensity (risLambdaEL eta N l snrBarE) x := by rw [one_mul]
    have hunion : Set.Ioc (0 : ℝ) x₀ ∪ Set.Ioi x₀ = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hx₀_pos.le
    rw [suboptApproxTermIntegral_def]
    change (∫ x in Set.Ioi (0 : ℝ), qApprox3 (z x) ^ m * dens x) = _
    rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi hx₀_pos.le))]
    have hhi : (∫ x in Set.Ioi x₀, qApprox3 (z x) ^ m * dens x) =
        suboptIPlus eta snrBarU snrBarE ρ N m l := by
      rw [suboptIPlus_eq_integral heta hU hE hrho_pos hN hm hl]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_gt : x₀ < x := Set.mem_Ioi.mp hx
      have h1 : risMuU eta N ^ 2 * snrBarU < ρ - 1 + ρ * x := by
        have hmul : risMuU eta N ^ 2 * snrBarU - (ρ - 1) < ρ * x := (div_lt_iff₀' hrho_pos).mp hx_gt
        linarith
      have h2 : risMuU eta N < Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) :=
        Real.lt_sqrt_of_sq_lt ((lt_div_iff₀' hU).mpr (by nlinarith))
      have hz_nn : 0 ≤ z x := div_nonneg (sub_nonneg.mpr h2.le) hsig.le
      rw [qApprox3_of_nonneg hz_nn]; rfl
    have hlo : (∫ x in Set.Ioc (0 : ℝ) x₀, qApprox3 (z x) ^ m * dens x) =
        suboptIMinus eta snrBarU snrBarE ρ N m l := by
      rw [suboptIMinus_eq_integral heta hU hE hρ hN hl hgt]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rcases Set.mem_Ioo.mp hx with ⟨hxpos, hxlt⟩
      have h1 : ρ - 1 + ρ * x < risMuU eta N ^ 2 * snrBarU := by
        have hmul : ρ * x < risMuU eta N ^ 2 * snrBarU - (ρ - 1) := (lt_div_iff₀' hrho_pos).mp hxlt
        linarith
      have h2 : Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) < risMuU eta N := by
        rw [Real.sqrt_lt' hmu]
        exact (div_lt_iff₀ hU).mpr h1
      have hz_neg : z x < 0 := div_neg_of_neg_of_pos (sub_neg.mpr h2) hsig
      rw [qApprox3_of_neg hz_neg]; rfl
    rw [hlo, hhi]

/-- **Theorem 1** (`\eqref{eq_sop_suboptimal_final1}`–`\eqref{eq_sop_suboptimal_final2}`): when the
Gaussian $Q$-function in the alternating-sum SOP integral is approximated by the 3-exponential
tail sum `qApprox3`, the resulting SOP `suboptApproxSop` equals the piecewise closed-form
expression `suboptClosedFormSop` across all valid system parameters and SNR regimes. -/
theorem theorem_subopt_sop_closed_form {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    {M N L : ℕ} (hN : 1 ≤ N) :
    suboptApproxSop eta snrBarU snrBarE ρ M N L =
      suboptClosedFormSop eta snrBarU snrBarE ρ M N L := by
  rw [suboptApproxSop_def, suboptClosedFormSop_def]
  by_cases hcase : snrBarU ≤ (ρ - 1) / risMuU eta N ^ 2
  · rw [ite_eq_left hcase]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hm hl
    rw [suboptApproxTermIntegral_eq_closed heta hU hE hρ hN hm.1 hl.1, ite_eq_left hcase]
  · rw [ite_eq_right hcase]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hm hl
    rw [suboptApproxTermIntegral_eq_closed heta hU hE hρ hN hm.1 hl.1, ite_eq_right hcase]

/-! ### 3. Corollary 1: Best Source-Antenna and User Pair Scheduling -/

/-- Repaired instantaneous received SNR $\Gamma_{\text{U}}^{(k,m)}$ from source antenna $k$ to
user $m$ via the $N$ RIS elements (Corollary 1, Eq. (27) `\eqref{eq_SNR_mul_ant}` with $\eta$
inside the squared sum and imaginary unit $j$ in the phase). -/
def instMultiAntUserSnr (eta snrBarU : ℝ) {K M N : ℕ}
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (psi : Fin M → Fin N → ℝ) (phi theta : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) : ℝ :=
  snrBarU *
    ‖∑ n : Fin N, ((eta * magRU m n * magSR k n : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((psi m n + phi k n + theta k n : ℝ) : ℂ))‖ ^ 2

/-- Definitional expansion of `instMultiAntUserSnr`. -/
theorem instMultiAntUserSnr_def (eta snrBarU : ℝ) {K M N : ℕ}
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (psi : Fin M → Fin N → ℝ) (phi theta : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) :
    instMultiAntUserSnr eta snrBarU magRU magSR psi phi theta k m =
      snrBarU *
        ‖∑ n : Fin N, ((eta * magRU m n * magSR k n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((psi m n + phi k n + theta k n : ℝ) : ℂ))‖ ^ 2 := rfl

/-- Connection between `instMultiAntUserSnr` for pair `(k, m)` and single-link `instUserSnr`. -/
theorem instMultiAntUserSnr_eq_instUserSnr (eta snrBarU : ℝ) {K M N : ℕ}
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (psi : Fin M → Fin N → ℝ) (phi theta : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) :
    instMultiAntUserSnr eta snrBarU magRU magSR psi phi theta k m =
      instUserSnr eta snrBarU (magRU m) (magSR k) (psi m) (phi k) (theta k) := rfl

/-- Literal un-squared $\eta$ and real-exponential expression printed in Eq. (27)
(`\eqref{eq_SNR_mul_ant}`) of `arXiv:2403.02963v1` for source antenna $k$ and user $m$. -/
def paperUnrepairedMultiAntSnr (eta snrBarU : ℝ) {K M N : ℕ}
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (psi : Fin M → Fin N → ℝ) (phi theta : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) : ℝ :=
  eta * snrBarU *
    ‖∑ n : Fin N, ((magRU m n * magSR k n : ℝ) : ℂ) *
      Complex.exp (((psi m n + phi k n + theta k n : ℝ) : ℂ))‖ ^ 2

/-- Definitional expansion of `paperUnrepairedMultiAntSnr`. -/
theorem paperUnrepairedMultiAntSnr_def (eta snrBarU : ℝ) {K M N : ℕ}
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (psi : Fin M → Fin N → ℝ) (phi theta : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) :
    paperUnrepairedMultiAntSnr eta snrBarU magRU magSR psi phi theta k m =
      eta * snrBarU *
        ‖∑ n : Fin N, ((magRU m n * magSR k n : ℝ) : ℂ) *
          Complex.exp (((psi m n + phi k n + theta k n : ℝ) : ℂ))‖ ^ 2 := rfl

/-- Phase-aligned instantaneous SNR $\Gamma_{\text{U}}^{(k,m)} = \bar{\Gamma}_{\text{U}}
\left(\eta \sum_{n=1}^N |h_{\text{RU}}^{(n,m)}| |h_{\text{SR}}^{(k,n)}|\right)^2$ when
$\theta^{(k,n)} = -(\psi^{(n,m)} + \phi^{(k,n)})$. -/
def alignedMultiAntUserSnr (eta snrBarU : ℝ) {K M N : ℕ}
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) : ℝ :=
  snrBarU * (eta * ∑ n : Fin N, magRU m n * magSR k n) ^ 2

/-- Definitional expansion of `alignedMultiAntUserSnr`. -/
theorem alignedMultiAntUserSnr_def (eta snrBarU : ℝ) {K M N : ℕ}
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) :
    alignedMultiAntUserSnr eta snrBarU magRU magSR k m =
      snrBarU * (eta * ∑ n : Fin N, magRU m n * magSR k n) ^ 2 := rfl

/-- Coherent phase combining upper bound `instMultiAntUserSnr ≤ alignedMultiAntUserSnr` for every
antenna-user pair `(k, m)`. -/
theorem instMultiAntUserSnr_le_alignedMultiAntUserSnr {eta snrBarU : ℝ}
    (heta : 0 ≤ eta) (hsnr : 0 ≤ snrBarU) {K M N : ℕ}
    {magRU : Fin M → Fin N → ℝ} {magSR : Fin K → Fin N → ℝ}
    (hRU : ∀ m n, 0 ≤ magRU m n) (hSR : ∀ k n, 0 ≤ magSR k n)
    (psi : Fin M → Fin N → ℝ) (phi theta : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) :
    instMultiAntUserSnr eta snrBarU magRU magSR psi phi theta k m ≤
      alignedMultiAntUserSnr eta snrBarU magRU magSR k m :=
  instUserSnr_le_alignedUserSnr heta hsnr (hRU m) (hSR k) (psi m) (phi k) (theta k)

/-- Setting $\theta^{(k,n)} = -(\psi^{(n,m)} + \phi^{(k,n)})$ achieves `alignedMultiAntUserSnr`
for antenna $k$ and user $m$. -/
theorem instMultiAntUserSnr_aligned_eq {eta snrBarU : ℝ} (heta : 0 ≤ eta)
    {K M N : ℕ} {magRU : Fin M → Fin N → ℝ} {magSR : Fin K → Fin N → ℝ}
    (hRU : ∀ m n, 0 ≤ magRU m n) (hSR : ∀ k n, 0 ≤ magSR k n)
    (psi : Fin M → Fin N → ℝ) (phi : Fin K → Fin N → ℝ)
    (k : Fin K) (m : Fin M) :
    instMultiAntUserSnr eta snrBarU magRU magSR psi phi
        (fun k' n ↦ -(psi m n + phi k' n)) k m =
      alignedMultiAntUserSnr eta snrBarU magRU magSR k m :=
  instUserSnr_aligned_eq heta (hRU m) (hSR k) (psi m) (phi k)

/-- Scheduled best source-antenna and user pair instantaneous SNR (Eq. (26), `RIS.tex:652`):
$\Gamma_{\text{U}}^{(k^*, m^*)} = \max_{(k, m) \in \mathcal{K} \times \mathcal{M}}
\Gamma_{\text{U}}^{(k, m)}$ under per-pair RIS phase configurations
`theta : Fin K → Fin M → Fin N → ℝ`. -/
def bestMultiAntUserSnr (eta snrBarU : ℝ) {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (psi : Fin M → Fin N → ℝ) (phi : Fin K → Fin N → ℝ)
    (theta : Fin K → Fin M → Fin N → ℝ) : ℝ :=
  have _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin K × Fin M ↦
    instMultiAntUserSnr eta snrBarU magRU magSR psi phi (fun k' ↦ theta k' p.2) p.1 p.2

/-- Definitional expansion of `bestMultiAntUserSnr`. -/
theorem bestMultiAntUserSnr_def (eta snrBarU : ℝ) {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ)
    (psi : Fin M → Fin N → ℝ) (phi : Fin K → Fin N → ℝ)
    (theta : Fin K → Fin M → Fin N → ℝ) :
    bestMultiAntUserSnr eta snrBarU hK hM magRU magSR psi phi theta =
      have _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin K × Fin M ↦
        instMultiAntUserSnr eta snrBarU magRU magSR psi phi (fun k' ↦ theta k' p.2) p.1 p.2 := rfl

/-- Phase-aligned best source-antenna and user pair SNR (Eq. (26), `RIS.tex:652, 662`):
$\max_{(k, m) \in \mathcal{K} \times \mathcal{M}} \bar{\Gamma}_{\text{U}}
\left(\eta \sum_{n=1}^N |h_{\text{RU}}^{(n,m)}| |h_{\text{SR}}^{(k,n)}|\right)^2$. -/
def alignedBestMultiAntUserSnr (eta snrBarU : ℝ) {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ) : ℝ :=
  have _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin K × Fin M ↦
    alignedMultiAntUserSnr eta snrBarU magRU magSR p.1 p.2

/-- Definitional expansion of `alignedBestMultiAntUserSnr`. -/
theorem alignedBestMultiAntUserSnr_def (eta snrBarU : ℝ) {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (magRU : Fin M → Fin N → ℝ) (magSR : Fin K → Fin N → ℝ) :
    alignedBestMultiAntUserSnr eta snrBarU hK hM magRU magSR =
      have _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin K × Fin M ↦
        alignedMultiAntUserSnr eta snrBarU magRU magSR p.1 p.2 := rfl

/-- Phase-alignment maximization for Corollary 1 (`RIS.tex:652–662`): for all phase configurations,
`bestMultiAntUserSnr ≤ alignedBestMultiAntUserSnr`, with equality achieved when each candidate pair
`(k, m)` uses $\theta^{(k, m, n)} = -(\psi^{(n, m)} + \phi^{(k, n)})$. -/
theorem bestMultiAntUserSnr_le_alignedBestMultiAntUserSnr {eta snrBarU : ℝ}
    (heta : 0 ≤ eta) (hsnr : 0 ≤ snrBarU) {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {magRU : Fin M → Fin N → ℝ} {magSR : Fin K → Fin N → ℝ}
    (hRU : ∀ m n, 0 ≤ magRU m n) (hSR : ∀ k n, 0 ≤ magSR k n)
    (psi : Fin M → Fin N → ℝ) (phi : Fin K → Fin N → ℝ)
    (theta : Fin K → Fin M → Fin N → ℝ) :
    bestMultiAntUserSnr eta snrBarU hK hM magRU magSR psi phi theta ≤
      alignedBestMultiAntUserSnr eta snrBarU hK hM magRU magSR := by
  let _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
  rw [bestMultiAntUserSnr_def, alignedBestMultiAntUserSnr_def]
  refine Finset.sup'_le _ _ fun p hp ↦ ?_
  exact le_trans
    (instMultiAntUserSnr_le_alignedMultiAntUserSnr heta hsnr hRU hSR psi phi
      (fun k' ↦ theta k' p.2) p.1 p.2)
    (Finset.le_sup' (fun q : Fin K × Fin M ↦
      alignedMultiAntUserSnr eta snrBarU magRU magSR q.1 q.2) hp)

/-- Attainment of `alignedBestMultiAntUserSnr` at
$\theta^{(k, m, n)} = -(\psi^{(n, m)} + \phi^{(k, n)})$. -/
theorem bestMultiAntUserSnr_aligned_eq {eta snrBarU : ℝ} (heta : 0 ≤ eta)
    {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {magRU : Fin M → Fin N → ℝ} {magSR : Fin K → Fin N → ℝ}
    (hRU : ∀ m n, 0 ≤ magRU m n) (hSR : ∀ k n, 0 ≤ magSR k n)
    (psi : Fin M → Fin N → ℝ) (phi : Fin K → Fin N → ℝ) :
    bestMultiAntUserSnr eta snrBarU hK hM magRU magSR psi phi
        (fun k m n ↦ -(psi m n + phi k n)) =
      alignedBestMultiAntUserSnr eta snrBarU hK hM magRU magSR := by
  let _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
  rw [bestMultiAntUserSnr_def, alignedBestMultiAntUserSnr_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun p _ ↦ ?_
  exact instMultiAntUserSnr_aligned_eq heta hRU hSR psi phi p.1 p.2

/-- Probability measure of the maximum SNR $\Gamma_{\text{U}}^{(k^*,m^*)} =
\max_{(k, m) \in \mathcal{K} \times \mathcal{M}} \Gamma_{\text{U}}^{(k,m)}$ across $K$ transmit
antennas and $M$ users (Corollary 1). -/
def multiAntUserSnrMeasure (eta snrBarU : ℝ) (K M N : ℕ) : Measure ℝ :=
  if hKM : 1 ≤ K * M then
    have hK : 0 < K := Nat.pos_of_mul_pos_right hKM
    have hM : 0 < M := Nat.pos_of_mul_pos_left hKM
    have _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
    (Measure.pi fun _ : Fin K × Fin M ↦ userSnrMeasure eta snrBarU N).map
      fun u ↦ Finset.univ.sup' Finset.univ_nonempty u
  else 0

/-- `multiAntUserSnrMeasure` is a probability measure whenever $\eta > 0$, $K \ge 1$, $M \ge 1$, and
$N \ge 1$. -/
theorem isProbabilityMeasure_multiAntUserSnrMeasure {eta : ℝ} (heta : 0 < eta)
    {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) (snrBarU : ℝ) :
    IsProbabilityMeasure (multiAntUserSnrMeasure eta snrBarU K M N) := by
  have hKM : 1 ≤ K * M := by nlinarith
  rw [multiAntUserSnrMeasure, dite_eq_left hKM]
  have _ : IsProbabilityMeasure (userSnrMeasure eta snrBarU N) :=
    isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  exact inferInstance

/-- Exact CDF theorem for best antenna-user pair selection (Eq. (28), `\eqref{eq_SS_cdf_mul_ant}`):
$F_{\Gamma_{\text{U}}^{(k^*, m^*)}}(x) = (F_{\Gamma_{\text{U}}^{(m)}}(x))^{KM} =
\mathrm{suboptUserSnrCdf}\;\eta\;\bar{\Gamma}_{\text{U}}\;(KM)\;N\;x$. -/
theorem cdf_multiAntUserSnrMeasure_eq {eta snrBarU : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarU)
    {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) (x : ℝ) :
    cdf (multiAntUserSnrMeasure eta snrBarU K M N) x =
      suboptUserSnrCdf eta snrBarU (K * M) N x := by
  have hKM : 1 ≤ K * M := by nlinarith
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  let _ : Nonempty (Fin K × Fin M) := ⟨(⟨0, hK⟩, ⟨0, hM⟩)⟩
  rw [multiAntUserSnrMeasure, dite_eq_left hKM]
  have hcoord : ∀ i : Fin K × Fin M,
      HasLaw (fun u : Fin K × Fin M → ℝ ↦ u i) (userSnrMeasure eta snrBarU N)
        (Measure.pi fun _ : Fin K × Fin M ↦ userSnrMeasure eta snrBarU N) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin K × Fin M ↦ userSnrMeasure eta snrBarU N) i).map_eq⟩
  have hindep : iIndepFun (fun (i : Fin K × Fin M) (u : Fin K × Fin M → ℝ) ↦ u i)
      (Measure.pi fun _ : Fin K × Fin M ↦ userSnrMeasure eta snrBarU N) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcdf := TauCeti.Probability.cdf_max_iid (ι := Fin K × Fin M) hindep hcoord x
  simp only [Fintype.card_prod, Fintype.card_fin] at hcdf
  rw [hcdf, cdf_userSnrMeasure_eq heta hsnr hN x, suboptUserSnrCdf_def]

/-- `multiAntUserSnrMeasure` has `NullSingletonClass` for $\eta > 0$, $\bar{\Gamma}_{\text{U}} > 0$,
and $K, M, N \ge 1$. -/
theorem nullSingletonClass_multiAntUserSnrMeasure {eta snrBarU : ℝ} (heta : 0 < eta)
    (hsnr : 0 < snrBarU) {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    NullSingletonClass (multiAntUserSnrMeasure eta snrBarU K M N) := by
  have _ := isProbabilityMeasure_multiAntUserSnrMeasure heta hK hM hN snrBarU
  refine nullSingletonClass_of_continuous_cdf' _ ?_
  rw [show cdf (multiAntUserSnrMeasure eta snrBarU K M N) =
      suboptUserSnrCdf eta snrBarU (K * M) N from
    funext (cdf_multiAntUserSnrMeasure_eq heta hsnr hK hM hN)]
  exact continuous_suboptUserSnrCdf eta snrBarU (K * M) N

/-- **Corollary 1** (exact product-measure SOP): in a system with $K$ transmit antennas and $M$
users, the SOP of best source-antenna and user pair selection equals the SS SOP `suboptSopIntegral`
with $K M$ in place of $M$. -/
theorem corollary_multiAnt_sop_eq_subopt {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {K M N L : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ((multiAntUserSnrMeasure eta snrBarU K M N).prod (maxEveMeasure eta N L snrBarE)).real
        {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ} =
      suboptSopIntegral eta snrBarU snrBarE ρ (K * M) N L := by
  have _ := isProbabilityMeasure_multiAntUserSnrMeasure heta hK hM hN snrBarU
  have _ := nullSingletonClass_multiAntUserSnrMeasure heta hU hK hM hN
  rw [sop_prod_eq_integral heta hE hN hL, suboptSopIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [cdf_multiAntUserSnrMeasure_eq heta hU hK hM hN]

/-- **Corollary 1** (closed-form expression): substituting $K M$ for $M$ in Theorem 1 yields the
closed-form approximate SOP for best source-antenna and user pair selection. -/
theorem corollary_multiAnt_approx_eq_suboptClosedForm {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    (K M : ℕ) {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    suboptApproxSop eta snrBarU snrBarE ρ (K * M) N L =
      suboptClosedFormSop eta snrBarU snrBarE ρ (K * M) N L :=
  theorem_subopt_sop_closed_form heta hU hE hρ hN

/-! ### 4. Counterexamples for Section III Source Discrepancies -/

/-- Strict positivity of `suboptIPlusTerm` for all valid positive parameters. -/
theorem suboptIPlusTerm_pos {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    0 < suboptIPlusTerm eta snrBarU snrBarE ρ N l k := by
  rw [suboptIPlusTerm_def]
  have hv : 0 < suboptSigmaK eta N k ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hmu : 0 < risMuU eta N := risMuU_pos heta hN
  have hups : 0 < suboptUpsilon eta snrBarU snrBarE ρ N l k := by
    rw [suboptUpsilon_def]
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 < gaussianQ (Real.sqrt 2 * risMuU eta N * snrBarU /
      (risLambdaEL eta N l snrBarE *
        Real.sqrt (suboptUpsilon eta snrBarU snrBarE ρ N l k)) / ρ) := gaussianQ_pos _
  have hq' : 0 < gaussianQ (Real.sqrt 2 * risMuU eta N * snrBarU /
      (ρ * risLambdaEL eta N l snrBarE *
        Real.sqrt (suboptUpsilon eta snrBarU snrBarE ρ N l k))) := gaussianQ_pos _
  positivity

/-- **Erratum counterexample (Eq. (24) `\eqref{eq_SS_I1_appendix2}`, `RIS.tex:617–624`)**: the
integrand printed in Eq. (24) omits the factor $\frac{1}{2}$ used in Appendix B
(`\eqref{eq_I1_lemma1_2}`), causing the literal integral to equal `2 * suboptIPlusTerm` and
strictly exceed `suboptIPlusTerm`. -/
theorem paperUnrepairedSuboptIPlusIntegral_ne_suboptIPlusTerm {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N m l : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {k : Fin 3 → ℕ} (hk : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) m) :
    let x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
    suboptIPlusTerm eta snrBarU snrBarE ρ N l k <
      ∫ x in Set.Ioi x₀,
        Real.exp (-((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) ^ 2) /
          (2 * suboptSigmaK eta N k ^ 2)) *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := by
  dsimp only
  set x₀ := (risMuU eta N ^ 2 * snrBarU - (ρ - 1)) / ρ
  have hv : 0 < suboptSigmaK eta N k ^ 2 := sq_pos_of_pos (suboptSigmaK_pos heta hN hm hk)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have hx₀ : 0 ≤ (ρ - 1) / snrBarU + (ρ / snrBarU) * x₀ := by
    have heq : (ρ - 1) / snrBarU + (ρ / snrBarU) * x₀ = risMuU eta N ^ 2 := by
      dsimp only [x₀]; field_simp; ring
    rw [heq]; exact sq_nonneg _
  have hcongr :
      (∫ x in Set.Ioi x₀,
        Real.exp (-((Real.sqrt ((ρ - 1 + ρ * x) / snrBarU) - risMuU eta N) ^ 2) /
          (2 * suboptSigmaK eta N k ^ 2)) *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      ∫ x in Set.Ioi x₀,
        (2 : ℝ) * risTailIntegrand (ρ / snrBarU) (suboptSigmaK eta N k ^ 2)
          (risLambdaEL eta N l snrBarE) ((ρ - 1) / snrBarU) (risMuU eta N) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [risTailIntegrand_def, show (ρ - 1) / snrBarU + (ρ / snrBarU) * x = (ρ - 1 + ρ * x) / snrBarU
      by ring]
    ring
  rw [hcongr, integral_const_mul,
    integral_Ioi_risTailIntegrand (div_pos hρ hU) hv hlam hx₀,
    ← suboptIPlusTerm_eq_risTailIntegral heta hU hE hρ hN hm hl hk]
  linarith [suboptIPlusTerm_pos heta hU hE hρ hN hm hl hk]

/-- **Erratum counterexample (Eq. (27) `\eqref{eq_SNR_mul_ant}`, `RIS.tex:658–659`)**: in a $K = 2$
antenna, $M = 2$ user system with $\eta = 1/2$, `paperUnrepairedMultiAntSnr` scales linearly in
$\eta$ rather than quadratically, disagreeing with `instMultiAntUserSnr`. -/
theorem paperUnrepairedMultiAntSnr_ne_instMultiAntUserSnr :
    paperUnrepairedMultiAntSnr (1 / 2) 1 (K := 2) (M := 2)
        (fun _ ↦ ![1]) (fun _ ↦ ![1]) (fun _ ↦ ![0]) (fun _ ↦ ![0]) (fun _ ↦ ![0]) 0 0 ≠
      instMultiAntUserSnr (1 / 2) 1 (K := 2) (M := 2)
        (fun _ ↦ ![1]) (fun _ ↦ ![1]) (fun _ ↦ ![0]) (fun _ ↦ ![0]) (fun _ ↦ ![0]) 0 0 :=
  paperUnrepairedSnrGeneral_ne_instUserSnr

/-- **Erratum counterexample (Eq. (27) `\eqref{eq_SNR_mul_ant}`, `RIS.tex:658–659`)**: in a $K = 2$
antenna, $M = 2$ user system, omitting the imaginary unit $j$ inside $\exp(\cdot)$ makes
`paperUnrepairedMultiAntSnr` exceed the coherent-combining upper bound `alignedMultiAntUserSnr`. -/
theorem paperUnrepairedMultiAntSnr_exceeds_alignedMultiAntUserSnr :
    alignedMultiAntUserSnr 1 1 (K := 2) (M := 2) (fun _ ↦ ![1]) (fun _ ↦ ![1]) 0 0 <
      paperUnrepairedMultiAntSnr 1 1 (K := 2) (M := 2)
        (fun _ ↦ ![1]) (fun _ ↦ ![1]) (fun _ ↦ ![0]) (fun _ ↦ ![0]) (fun _ ↦ ![1]) 0 0 :=
  paperUnrepairedSnrGeneral_exceeds_alignedUserSnr

end Papers.arxiv_2403_02963
