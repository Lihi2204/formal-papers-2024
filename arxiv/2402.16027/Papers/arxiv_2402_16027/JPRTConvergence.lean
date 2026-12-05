module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuang Chen, Hancheng Lu, Chenwu Zhang,
   Yansha Deng, Arumugam Nallanathan, "Enhancing xURLLC with RSMA-Assisted Massive-MIMO
   Networks: Performance Analysis and Optimization", arXiv:2402.16027 (v1),
   https://arxiv.org/abs/2402.16027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16027.Subproblems

import Mathlib.Topology.Order.MonotoneConvergence
import PaperLib.Probability.GaussianTail.SzarekWerner

/-!
# JPRT Convergence Analysis and Transmit Antenna Selection

This module formalizes the Joint Power Allocation, Rate Splitting, and Transmit Antenna Selection
(`JPRT`) alternating optimization framework (`Algorithm 2`, `Eqs. (55)`–`(58)`) and its convergence
theorem (`Theorem 2`) for Chen, Lu, Zhang, Deng, and Nallanathan, *Enhancing xURLLC with
RSMA-Assisted Massive-MIMO Networks: Performance Analysis and Optimization* (`arXiv:2402.16027v1`).

## Main declarations

- **JPRT alternating trajectory and ETR upper bound (`Eqs. (55)`–`(58)`)**:
  `Papers.arxiv_2402_16027.JPRTAlternateSeq`,
  `Papers.arxiv_2402_16027.JPRTAlternateSeq.obj`,
  `Papers.arxiv_2402_16027.totalETR_le_upperBound`.
- **Convergence and finite-step $\epsilon$-termination (`Theorem 2`)**:
  `Papers.arxiv_2402_16027.theorem2_jprt_etr_monotone`,
  `Papers.arxiv_2402_16027.theorem2_jprt_etr_bddAbove`,
  `Papers.arxiv_2402_16027.theorem2_jprt_etr_converges`,
  `Papers.arxiv_2402_16027.theorem2_jprt_finite_termination`.
- **Concrete alternating update steps and discrete 1D antenna search (`Algorithm 2`)**:
  `Papers.arxiv_2402_16027.jprtRateStep`,
  `Papers.arxiv_2402_16027.jprtPowerStep`,
  `Papers.arxiv_2402_16027.exists_jprtAlternateSeq_of_feasible`,
  `Papers.arxiv_2402_16027.exists_optimal_numTx_on_Icc`.

## Source correspondence

From `arXiv_RSMA_mMIMO_xURLLC.tex` (`arXiv:2402.16027v1`):

- **Section III-F–G (`Eqs. (55)`–`(58)`, `Algorithm 2`, `Theorem 2`)**:
  `JPRTAlternateSeq`, `JPRTAlternateSeq.obj`, `totalETR_le_upperBound`,
  `theorem2_jprt_etr_monotone`, `theorem2_jprt_etr_bddAbove`, `theorem2_jprt_etr_converges`,
  `theorem2_jprt_finite_termination`, `jprtRateStep`, `jprtPowerStep`,
  `exists_jprtAlternateSeq_of_feasible`, `exists_optimal_numTx_on_Icc`.

## Formalization Notes

1. **Section III-F–G, Algorithm 2 and Theorem 2 (`Eqs. (55)`–`(58)`, `arXiv:2402.16027v1`)**:
   - The proof of `Theorem 2` (`Eqs. (55)`–`(58)`) establishes monotone nondecrease and
     convergence of the objective value $\mathcal{T}$ (`theorem2_jprt_etr_monotone`,
     `theorem2_jprt_etr_converges`), rather than primal iterate convergence to a local optimum.
   - In `Algorithm 2` (lines 1044–1049), the 1D search update branches on the inner-loop
     convergence flag rather than comparing objective values at candidate antenna counts, and
     initializes $N_T^{\min} = 0$ instead of $N_T^{\min} = 1$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2402_16027

section JPRTConvergence

/-- Alternating optimization iterate sequence for the inner loop of `Algorithm 2`
(`Eqs. (55)`–`(58)`) at a fixed transmit antenna count $N_T$. -/
structure JPRTAlternateSeq (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (numTx dataCUs : ℕ) where
  /-- Rate-splitting iterate sequence $\boldsymbol{\mathcal{R}}^{[t]}$. -/
  ratesSeq : ℕ → RateSplitVars p.numUsers
  /-- Power-allocation iterate sequence $\boldsymbol{\rho}^{[t]}$. -/
  powerSeq : ℕ → PowerAllocVars p.numUsers
  /-- Every iterate $(\boldsymbol{\mathcal{R}}^{[t]}, \boldsymbol{\rho}^{[t]})$ is feasible
  for $\widetilde{\mathcal{P}}2$. -/
  feasible : ∀ t : ℕ, IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi
    { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx,
      rates := ratesSeq t, power := powerSeq t }
  /-- Rate-splitting step (`Eqs. (55)`, `(57)`): updating $\boldsymbol{\mathcal{R}}^{[t]}
  \mapsto \boldsymbol{\mathcal{R}}^{[t+1]}$ at fixed $\boldsymbol{\rho}^{[t]}$ does not decrease
  total ETR. -/
  rate_step_nondec : ∀ t : ℕ,
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq t))
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq t))
      (ratesSeq t) ≤
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq t))
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq t))
      (ratesSeq (t + 1))
  /-- Power-allocation step (`Eqs. (56)`, `(58)`): updating $\boldsymbol{\rho}^{[t]}
  \mapsto \boldsymbol{\rho}^{[t+1]}$ at fixed $\boldsymbol{\mathcal{R}}^{[t+1]}$ does not
  decrease total ETR. -/
  power_step_nondec : ∀ t : ℕ,
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq t))
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq t))
      (ratesSeq (t + 1)) ≤
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq (t + 1)))
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx (powerSeq (t + 1)))
      (ratesSeq (t + 1))

/-- Evaluated objective sequence $t \mapsto \mathcal{T}(N_T, \boldsymbol{\mathcal{R}}^{[t]},
\boldsymbol{\rho}^{[t]})$ along `JPRTAlternateSeq`. -/
def JPRTAlternateSeq.obj {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (seq : JPRTAlternateSeq p pilotPower hTilde rMin rMax xi numTx dataCUs) (t : ℕ) : ℝ :=
  p2Objective p pilotPower hTilde rMin rMax xi
    { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx,
      rates := seq.ratesSeq t, power := seq.powerSeq t }

/-- Uniform Shannon sum-capacity upper bound on `totalETR` over all feasible solutions of
$\mathcal{P}2$ when $\Psi \ge 0$: every user's common and private rates are bounded by the
single-user Shannon sum capacity at total power $\rho_{\mathrm{tot}}$, and survival
probabilities are at most $1$. -/
theorem totalETR_le_upperBound {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {x : ResourceAllocVars p.numUsers}
    (hp : p.IsValid) (hx : IsFeasibleP2 p pilotPower hTilde rMin rMax xi x)
    (hpsi_nonneg : 0 ≤ p2Psi p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx) :
    p2Objective p pilotPower hTilde rMin rMax xi x ≤
      2 * (p.numRx : ℝ) * ∑ u : Fin p.numUsers,
        Real.logb 2 (1 + p.totalPower * largeScaleFading p u *
          p2Psi p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx) := by
  have hNR : 0 < p.numRx := hp.2.1
  have hNd : 0 < (x.dataCUs : ℝ) := Nat.cast_pos.mpr hx.dataCUs_pos
  have heps0 : 0 < p.epsTh := hp.2.2.2.2.2.2.1
  have heps1 : p.epsTh < 1 / 2 := hp.2.2.2.2.2.2.2.1
  have hpowC0 : 0 ≤ x.power.commonPower := hx.commonPower_nonneg
  have hpowP0 : ∀ u, 0 ≤ x.power.privatePower u := hx.privatePower_nonneg
  have hpow_tot : x.power.commonPower + (∑ u, x.power.privatePower u) ≤ p.totalPower :=
    hx.power_sum_le
  set psi := p2Psi p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx
  rw [p2Objective_def, totalETR_def]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hkappa_pos : 0 < largeScaleFading p u := largeScaleFading_pos hp u
  set capMax := Real.logb 2 (1 + p.totalPower * largeScaleFading p u * psi)
  have hsinrC_le : closedFormCommonSINR x.power.commonPower x.power.privatePower
      (largeScaleFading p u) psi ≤ p.totalPower * largeScaleFading p u * psi := by
    rw [closedFormCommonSINR_def]
    have hsumP : 0 ≤ ∑ k : Fin p.numUsers, x.power.privatePower k :=
      Finset.sum_nonneg fun k _ ↦ hpowP0 k
    have hden_ge : 1 ≤ largeScaleFading p u * psi *
        (∑ k : Fin p.numUsers, x.power.privatePower k) + 1 := by
      have : 0 ≤ largeScaleFading p u * psi *
          (∑ k : Fin p.numUsers, x.power.privatePower k) := by positivity
      linarith
    have hnum_le : x.power.commonPower * largeScaleFading p u * psi ≤
        p.totalPower * largeScaleFading p u * psi :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hkappa_pos.le) hpsi_nonneg
    calc (x.power.commonPower * largeScaleFading p u * psi) /
          (largeScaleFading p u * psi *
            (∑ k : Fin p.numUsers, x.power.privatePower k) + 1)
        ≤ (x.power.commonPower * largeScaleFading p u * psi) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge
      _ = x.power.commonPower * largeScaleFading p u * psi := div_one _
      _ ≤ p.totalPower * largeScaleFading p u * psi := hnum_le
  have hsinrP_le : closedFormPrivateSINR u x.power.privatePower
      (largeScaleFading p u) psi ≤ p.totalPower * largeScaleFading p u * psi := by
    rw [closedFormPrivateSINR_def]
    have hsumE : 0 ≤ ∑ k ∈ Finset.univ.erase u, x.power.privatePower k :=
      Finset.sum_nonneg fun k _ ↦ hpowP0 k
    have hden_ge : 1 ≤ largeScaleFading p u * psi *
        (∑ k ∈ Finset.univ.erase u, x.power.privatePower k) + 1 := by
      have : 0 ≤ largeScaleFading p u * psi *
          (∑ k ∈ Finset.univ.erase u, x.power.privatePower k) := by positivity
      linarith
    have hpu_le : x.power.privatePower u ≤ p.totalPower := by
      have hle_sum : x.power.privatePower u ≤ ∑ k : Fin p.numUsers, x.power.privatePower k :=
        Finset.single_le_sum (fun k _ ↦ hpowP0 k) (Finset.mem_univ u)
      linarith
    have hnum_le : x.power.privatePower u * largeScaleFading p u * psi ≤
        p.totalPower * largeScaleFading p u * psi :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpu_le hkappa_pos.le) hpsi_nonneg
    have hpu0 : 0 ≤ x.power.privatePower u := hpowP0 u
    calc (x.power.privatePower u * largeScaleFading p u * psi) /
          (largeScaleFading p u * psi *
            (∑ k ∈ Finset.univ.erase u, x.power.privatePower k) + 1)
        ≤ (x.power.privatePower u * largeScaleFading p u * psi) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge
      _ = x.power.privatePower u * largeScaleFading p u * psi := div_one _
      _ ≤ p.totalPower * largeScaleFading p u * psi := hnum_le
  have hlog_mono : ∀ g : ℝ, 0 ≤ g → g ≤ p.totalPower * largeScaleFading p u * psi →
      Real.logb 2 (1 + g) ≤ capMax := fun g hg0 hgle ↦
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hq_nonneg : 0 ≤ -((ProbabilityTheory.gaussianReal 0 1).quantile p.epsTh) :=
    neg_nonneg.mpr (ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero ⟨heps0, heps1⟩).le
  have hRc_u_le : x.rates.userCommonRate u ≤ (p.numRx : ℝ) * capMax := by
    have hle_sum : x.rates.userCommonRate u ≤ ∑ k : Fin p.numUsers, x.rates.userCommonRate k :=
      Finset.single_le_sum (fun k _ ↦ hx.userCommonRate_nonneg k) (Finset.mem_univ u)
    have hle_Rc : x.rates.userCommonRate u ≤ x.rates.commonRate :=
      hle_sum.trans hx.sum_userCommonRate_le
    have hle_max : x.rates.commonRate ≤ commonMaxRate (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh :=
      hx.commonRate_le u
    have hmax_le_shannon : commonMaxRate (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh ≤
        ∑ j : Fin p.numRx, Real.logb 2 (1 + p2CommonSINR p pilotPower hTilde rMin rMax xi
          x.pilotCUs x.numTx x.power u j) := by
      rw [commonMaxRate_def, InformationTheory.fblAchievableRate_def, Finset.sum_sub_distrib]
      simp only [mul_div_assoc]
      have hsub_nonneg : 0 ≤ ∑ j : Fin p.numRx,
          Real.sqrt (InformationTheory.channelDispersion
            (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u j) /
            (x.dataCUs : ℝ)) *
            (-((ProbabilityTheory.gaussianReal 0 1).quantile p.epsTh) / Real.log 2) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _)
          (div_nonneg hq_nonneg (Real.log_pos one_lt_two).le)
      linarith
    have hshannon_le : (∑ j : Fin p.numRx, Real.logb 2 (1 + p2CommonSINR p pilotPower hTilde
        rMin rMax xi x.pilotCUs x.numTx x.power u j)) ≤ (p.numRx : ℝ) * capMax := by
      calc (∑ j : Fin p.numRx, Real.logb 2 (1 + p2CommonSINR p pilotPower hTilde
            rMin rMax xi x.pilotCUs x.numTx x.power u j))
          ≤ ∑ _j : Fin p.numRx, capMax := Finset.sum_le_sum fun j _ ↦ by
            rw [p2CommonSINR_def]
            refine hlog_mono _ ?_ hsinrC_le
            rw [closedFormCommonSINR_def]
            have hsumP : 0 ≤ ∑ k : Fin p.numUsers, x.power.privatePower k :=
              Finset.sum_nonneg fun k _ ↦ hpowP0 k
            positivity
        _ = (p.numRx : ℝ) * capMax := by simp
    linarith
  have hRp_u_le : x.rates.privateRate u ≤ (p.numRx : ℝ) * capMax := by
    have hdep_le : privateDEP (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
        (x.rates.privateRate u) ≤ p.epsTh := hx.privateDEP_le u
    have hsinrP_nonneg : 0 ≤ closedFormPrivateSINR u x.power.privatePower
        (largeScaleFading p u) psi := by
      rw [closedFormPrivateSINR_def]
      have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
      have hsumE : 0 ≤ ∑ k ∈ Finset.univ.erase u, x.power.privatePower k :=
        Finset.sum_nonneg fun k _ ↦ hpowP0 k
      have hpu0 : 0 ≤ x.power.privatePower u := hpowP0 u
      positivity
    rcases eq_or_lt_of_le hsinrP_nonneg with hsinr0 | hsinr_pos
    · exfalso
      have harg0 : InformationTheory.fblNormalArg (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          (x.rates.privateRate u) = 0 := by
        rw [InformationTheory.fblNormalArg_def]
        have hzero : p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u =
            fun _ ↦ 0 := funext fun _ ↦ by rw [p2PrivateSINR_def]; exact hsinr0.symm
        rw [hzero]
        simp [InformationTheory.channelDispersion_zero]
      have herr_half : privateDEP (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          (x.rates.privateRate u) = 1 / 2 := by
        rw [privateDEP_def, InformationTheory.fblDecodingError_def, harg0,
          ProbabilityTheory.gaussianQ_zero]
      linarith
    · have hle_ach : x.rates.privateRate u ≤ InformationTheory.fblAchievableRate (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh :=
        (InformationTheory.fblDecodingError_le_iff_le_fblAchievableRate hNR hNd
          (fun _ ↦ hsinr_pos) heps0 (by linarith)).mp hdep_le
      have hmax_le_shannon : InformationTheory.fblAchievableRate (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh ≤
          ∑ j : Fin p.numRx, Real.logb 2 (1 + p2PrivateSINR p pilotPower hTilde rMin rMax xi
            x.pilotCUs x.numTx x.power u j) := by
        rw [InformationTheory.fblAchievableRate_def, Finset.sum_sub_distrib]
        simp only [mul_div_assoc]
        have hsub_nonneg : 0 ≤ ∑ j : Fin p.numRx,
            Real.sqrt (InformationTheory.channelDispersion
              (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u j) /
              (x.dataCUs : ℝ)) *
              (-((ProbabilityTheory.gaussianReal 0 1).quantile p.epsTh) / Real.log 2) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _)
            (div_nonneg hq_nonneg (Real.log_pos one_lt_two).le)
        linarith
      have hshannon_le : (∑ j : Fin p.numRx, Real.logb 2 (1 + p2PrivateSINR p pilotPower hTilde
          rMin rMax xi x.pilotCUs x.numTx x.power u j)) ≤ (p.numRx : ℝ) * capMax := by
        calc (∑ j : Fin p.numRx, Real.logb 2 (1 + p2PrivateSINR p pilotPower hTilde
              rMin rMax xi x.pilotCUs x.numTx x.power u j))
            ≤ ∑ _j : Fin p.numRx, capMax := Finset.sum_le_sum fun j _ ↦ by
              rw [p2PrivateSINR_def]
              exact hlog_mono _ hsinr_pos.le hsinrP_le
          _ = (p.numRx : ℝ) * capMax := by simp
      linarith
  have hc_etr_le : commonETR (x.dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
      x.rates.commonRate (x.rates.userCommonRate u) ≤ (p.numRx : ℝ) * capMax := by
    rw [commonETR_def]
    have hsurv : 1 - commonDEP (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
        x.rates.commonRate ≤ 1 := by
      have hnonneg : 0 ≤ commonDEP (x.dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          x.rates.commonRate := (InformationTheory.fblDecodingError_pos _ _ _).le
      linarith
    calc x.rates.userCommonRate u * (1 - commonDEP (x.dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          x.rates.commonRate)
        ≤ x.rates.userCommonRate u * 1 :=
          mul_le_mul_of_nonneg_left hsurv (hx.userCommonRate_nonneg u)
      _ = x.rates.userCommonRate u := mul_one _
      _ ≤ (p.numRx : ℝ) * capMax := hRc_u_le
  have hp_etr_le : privateETR (x.dataCUs : ℝ)
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
      (x.rates.privateRate u) ≤ (p.numRx : ℝ) * capMax := by
    rw [privateETR_def, InformationTheory.fblEffectiveRate_def, ← privateDEP_def]
    have hsurv : 1 - privateDEP (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
        (x.rates.privateRate u) ≤ 1 := by
      have hnonneg : 0 ≤ privateDEP (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          (x.rates.privateRate u) := (InformationTheory.fblDecodingError_pos _ _ _).le
      linarith
    calc x.rates.privateRate u * (1 - privateDEP (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          (x.rates.privateRate u))
        ≤ x.rates.privateRate u * 1 :=
          mul_le_mul_of_nonneg_left hsurv (hx.privateRate_nonneg u)
      _ = x.rates.privateRate u := mul_one _
      _ ≤ (p.numRx : ℝ) * capMax := hRp_u_le
  linarith

/-- **Theorem 2 (monotone ETR improvement, `Eqs. (55)`–`(58)`)**: Along any alternating
JPRT sequence, the total effective transmission rate is monotonically nondecreasing:
$\mathcal{T}^{[t]} \le \mathcal{T}^{[t+1]}$ for all $t \in \mathbb{N}$. -/
theorem theorem2_jprt_etr_monotone {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (seq : JPRTAlternateSeq p pilotPower hTilde rMin rMax xi numTx dataCUs) :
    Monotone seq.obj :=
  monotone_nat_of_le_succ fun t ↦ (seq.rate_step_nondec t).trans (seq.power_step_nondec t)

/-- **Theorem 2 (uniform boundedness)**: Under valid network parameters and $\Psi \ge 0$, the
objective sequence $t \mapsto \mathcal{T}^{[t]}$ of any `JPRTAlternateSeq` is bounded above. -/
theorem theorem2_jprt_etr_bddAbove {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (hp : p.IsValid)
    (hpsi_nonneg : 0 ≤ p2Psi p pilotPower hTilde rMin rMax xi numTx numTx)
    (seq : JPRTAlternateSeq p pilotPower hTilde rMin rMax xi numTx dataCUs) :
    BddAbove (Set.range seq.obj) := by
  refine ⟨2 * (p.numRx : ℝ) * ∑ u : Fin p.numUsers,
    Real.logb 2 (1 + p.totalPower * largeScaleFading p u *
      p2Psi p pilotPower hTilde rMin rMax xi numTx numTx), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact totalETR_le_upperBound hp (seq.feasible t).1 hpsi_nonneg

/-- **Theorem 2 (convergence of total ETR, `Section III-G`)**: Along any alternating JPRT
sequence under valid network parameters and $\Psi \ge 0$, the total effective transmission rate
converges to $\sup_{t \in \mathbb{N}} \mathcal{T}^{[t]}$. -/
theorem theorem2_jprt_etr_converges {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (hp : p.IsValid)
    (hpsi_nonneg : 0 ≤ p2Psi p pilotPower hTilde rMin rMax xi numTx numTx)
    (seq : JPRTAlternateSeq p pilotPower hTilde rMin rMax xi numTx dataCUs) :
    Tendsto seq.obj atTop (𝓝 (⨆ t : ℕ, seq.obj t)) :=
  tendsto_atTop_ciSup (theorem2_jprt_etr_monotone seq)
    (theorem2_jprt_etr_bddAbove hp hpsi_nonneg seq)

/-- **Theorem 2 (finite $\Delta_{\mathrm{th}}$-termination criterion, `Section III-G`)**: For
any convergence tolerance $\Delta_{\mathrm{th}} > 0$, there exists an iteration index
$N_{\max} \in \mathbb{N}$ such that $0 \le \mathcal{T}^{[t+1]} - \mathcal{T}^{[t]} <
\Delta_{\mathrm{th}}$ for all $t \ge N_{\max}$. -/
theorem theorem2_jprt_finite_termination {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (hp : p.IsValid)
    (hpsi_nonneg : 0 ≤ p2Psi p pilotPower hTilde rMin rMax xi numTx numTx)
    (seq : JPRTAlternateSeq p pilotPower hTilde rMin rMax xi numTx dataCUs)
    {deltaTh : ℝ} (hdelta : 0 < deltaTh) :
    ∃ Nmax : ℕ, ∀ t : ℕ, Nmax ≤ t →
      0 ≤ seq.obj (t + 1) - seq.obj t ∧ seq.obj (t + 1) - seq.obj t < deltaTh := by
  have hconv := theorem2_jprt_etr_converges hp hpsi_nonneg seq
  have hbdd := theorem2_jprt_etr_bddAbove hp hpsi_nonneg seq
  have hmono := theorem2_jprt_etr_monotone seq
  obtain ⟨Nmax, hNmax⟩ := Metric.tendsto_atTop.mp hconv (deltaTh / 2) (half_pos hdelta)
  refine ⟨Nmax, fun t ht ↦ ⟨sub_nonneg.mpr (hmono (Nat.le_succ t)), ?_⟩⟩
  have hdist := hNmax t ht
  rw [Real.dist_eq, abs_lt] at hdist
  have hle_sup : seq.obj (t + 1) ≤ ⨆ n : ℕ, seq.obj n := le_ciSup hbdd (t + 1)
  linarith

/-- Single-step rate-splitting update for constructive JPRT iteration (`Eqs. (52)`–`(54)`):
selects a tie-broken maximizer $u^*$ of $1 - \varepsilon_{c,u}(\mathcal{R}_c)$ and allocates the
simplex-optimal common-stream rate split `p7OptimalSplit`. -/
def jprtRateStep (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (numTx dataCUs : ℕ) (hU : 0 < p.numUsers)
    (rates : RateSplitVars p.numUsers) (power : PowerAllocVars p.numUsers) :
    RateSplitVars p.numUsers :=
  let w : Fin p.numUsers → ℝ := fun u ↦
    1 - commonDEP (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u) rates.commonRate
  let uStar : Fin p.numUsers :=
    (Finset.exists_max_image Finset.univ w ⟨⟨0, hU⟩, Finset.mem_univ _⟩).choose
  let lowerBnd : Fin p.numUsers → ℝ := fun u ↦
    commonSplitLowerBound p.minRate (rates.privateRate u)
  { rates with
    userCommonRate := p7OptimalSplit p.numUsers uStar rates.commonRate lowerBnd }

/-- Single-step power-allocation update for constructive JPRT iteration (`Subproblem I`):
allocates all remaining transmit power budget $\rho_{\mathrm{tot}} - \sum_u \rho_{p,u}$ to the
common stream $\rho_c$. -/
def jprtPowerStep (p : NetworkParams) (power : PowerAllocVars p.numUsers) :
    PowerAllocVars p.numUsers :=
  { power with
    commonPower := p.totalPower - ∑ u : Fin p.numUsers, power.privatePower u }

private lemma jprtRateStep_feasible_and_nondec {p : NetworkParams}
    {pilotPower hTilde rMin rMax : ℝ} {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (hp : p.IsValid) {rates : RateSplitVars p.numUsers} {power : PowerAllocVars p.numUsers}
    (hfeas : IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi
      { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx, rates := rates, power := power }) :
    let rates' := jprtRateStep p pilotPower hTilde rMin rMax xi numTx dataCUs hp.2.2.1 rates power
    IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi
      { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx, rates := rates', power := power } ∧
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power)
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx power) rates ≤
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power)
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx power) rates' := by
  dsimp only [jprtRateStep]
  set w : Fin p.numUsers → ℝ := fun u ↦
    1 - commonDEP (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u) rates.commonRate
  have hex := Finset.exists_max_image Finset.univ w ⟨⟨0, hp.2.2.1⟩, Finset.mem_univ _⟩
  set uStar : Fin p.numUsers := hex.choose
  set lowerBnd : Fin p.numUsers → ℝ := fun u ↦
    commonSplitLowerBound p.minRate (rates.privateRate u)
  have hx := hfeas.1
  have hlow_le : ∀ u : Fin p.numUsers, lowerBnd u ≤ rates.userCommonRate u := fun u ↦ by
    dsimp only [lowerBnd]
    rw [commonSplitLowerBound_def, max_le_iff]
    exact ⟨by linarith [hx.minRate_le u], hx.userCommonRate_nonneg u⟩
  have hsum_low : (∑ u : Fin p.numUsers, lowerBnd u) ≤ rates.commonRate :=
    (Finset.sum_le_sum fun u _ ↦ hlow_le u).trans hx.sum_userCommonRate_le
  have hp7 := p7OptimalSplit_feasible uStar hsum_low
  refine ⟨⟨?_, hfeas.2.1, hp7.2⟩, ?_⟩
  · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, h12, h13, h14, h15⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hp7.2.le, ?_, h12, ?_, h14, h15⟩
    · intro u
      have hu_ge : lowerBnd u ≤ p7OptimalSplit p.numUsers uStar rates.commonRate lowerBnd u :=
        hp7.1 u
      have hmin_le : p.minRate - rates.privateRate u ≤ lowerBnd u := by
        dsimp only [lowerBnd]; rw [commonSplitLowerBound_def]; exact le_max_left _ _
      linarith
    · intro u
      refine ⟨?_, (h13 u).2⟩
      exact (commonSplitLowerBound_nonneg p.minRate (rates.privateRate u)).trans (hp7.1 u)
  · rw [totalETR_eq_add, totalETR_eq_add]
    refine add_le_add ?_ le_rfl
    have hslack : 0 ≤ rates.commonRate - ∑ k : Fin p.numUsers, rates.userCommonRate k :=
      sub_nonneg.mpr hx.sum_userCommonRate_le
    let pad : Fin p.numUsers → ℝ := Function.update rates.userCommonRate uStar
      (rates.userCommonRate uStar + (rates.commonRate - ∑ k, rates.userCommonRate k))
    have hpad_feas : IsFeasibleP7 p.numUsers rates.commonRate lowerBnd pad := by
      refine ⟨fun u ↦ ?_, ?_⟩
      · dsimp only [pad]
        by_cases hu : u = uStar
        · rw [hu, Function.update_self]; linarith [hlow_le uStar]
        · rw [Function.update_of_ne hu]; exact hlow_le u
      · dsimp only [pad]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar), Function.update_self]
        have herase : (∑ u ∈ Finset.univ.erase uStar, Function.update rates.userCommonRate uStar
            (rates.userCommonRate uStar + (rates.commonRate - ∑ k, rates.userCommonRate k)) u) =
            ∑ u ∈ Finset.univ.erase uStar, rates.userCommonRate u :=
          Finset.sum_congr rfl fun u hu ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
        rw [herase]
        have hsplit : rates.userCommonRate uStar +
            ∑ u ∈ Finset.univ.erase uStar, rates.userCommonRate u =
            ∑ u : Fin p.numUsers, rates.userCommonRate u :=
          Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar)
        linarith
    have hle_pad : commonTotalETR (dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power)
        rates.commonRate rates.userCommonRate ≤
        commonTotalETR (dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power)
          rates.commonRate pad := by
      rw [commonTotalETR_def, commonTotalETR_def,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar)]
      have herase : (∑ u ∈ Finset.univ.erase uStar,
          commonETR (dataCUs : ℝ)
            (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
            rates.commonRate (pad u)) =
          ∑ u ∈ Finset.univ.erase uStar,
            commonETR (dataCUs : ℝ)
              (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
              rates.commonRate (rates.userCommonRate u) :=
        Finset.sum_congr rfl fun u hu ↦ by
          dsimp only [pad]
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      rw [herase]
      dsimp only [pad]
      rw [Function.update_self, commonETR_def, commonETR_def]
      have hw0 : 0 ≤ 1 - commonDEP (dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power uStar)
          rates.commonRate := by
        have hle1 : commonDEP (dataCUs : ℝ)
            (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power uStar)
            rates.commonRate ≤ 1 := (InformationTheory.fblDecodingError_lt_one _ _ _).le
        linarith
      linarith [mul_nonneg hslack hw0]
    have hpad_le_opt : commonTotalETR (dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power)
        rates.commonRate pad ≤
        commonTotalETR (dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power)
          rates.commonRate (p7OptimalSplit p.numUsers uStar rates.commonRate lowerBnd) := by
      rw [commonTotalETR_def, commonTotalETR_def]
      have hcomm1 : (∑ u : Fin p.numUsers, commonETR (dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
          rates.commonRate (pad u)) = ∑ u : Fin p.numUsers, w u * pad u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [commonETR_def]; dsimp only [w]; ring
      have hcomm2 : (∑ u : Fin p.numUsers, commonETR (dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
          rates.commonRate (p7OptimalSplit p.numUsers uStar rates.commonRate lowerBnd u)) =
          ∑ u : Fin p.numUsers,
            w u * p7OptimalSplit p.numUsers uStar rates.commonRate lowerBnd u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [commonETR_def]; dsimp only [w]; ring
      rw [hcomm1, hcomm2]
      exact p7OptimalSplit_optimal (fun k ↦ hex.choose_spec.2 k (Finset.mem_univ k)) hpad_feas
    exact hle_pad.trans hpad_le_opt

private lemma jprtPowerStep_feasible_and_nondec {p : NetworkParams}
    {pilotPower hTilde rMin rMax : ℝ} {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (hp : p.IsValid) (hpilot : 0 ≤ pilotPower) (hxi : ∀ u : Fin p.numUsers, 0 ≤ xi u)
    {rates : RateSplitVars p.numUsers} {power : PowerAllocVars p.numUsers}
    (hfeas : IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi
      { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx, rates := rates, power := power }) :
    let power' := jprtPowerStep p power
    IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi
      { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx, rates := rates, power := power' } ∧
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power)
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx power) rates ≤
    totalETR (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power')
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx power') rates := by
  dsimp only [jprtPowerStep]
  have hx := hfeas.1
  have hNR : 0 < p.numRx := hp.2.1
  have hNd : 0 < (dataCUs : ℝ) := Nat.cast_pos.mpr hx.dataCUs_pos
  have heps0 : 0 < p.epsTh := hp.2.2.2.2.2.2.1
  have heps1 : p.epsTh < 1 / 2 := hp.2.2.2.2.2.2.2.1
  have hsumP_nonneg : 0 ≤ ∑ u : Fin p.numUsers, power.privatePower u :=
    Finset.sum_nonneg fun u _ ↦ hx.privatePower_nonneg u
  have hc_le : power.commonPower ≤ p.totalPower - ∑ u : Fin p.numUsers, power.privatePower u := by
    linarith [hx.power_sum_le]
  have hc'_nonneg : 0 ≤ p.totalPower - ∑ u : Fin p.numUsers, power.privatePower u :=
    (hx.commonPower_nonneg).trans hc_le
  set power' : PowerAllocVars p.numUsers :=
    { power with commonPower := p.totalPower - ∑ u : Fin p.numUsers, power.privatePower u }
  have hpriv_eq : p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx power' =
      p2PrivateSINR p pilotPower hTilde rMin rMax xi numTx numTx power := rfl
  set psi := p2Psi p pilotPower hTilde rMin rMax xi numTx numTx
  have hpsi_nonneg : 0 ≤ psi := by
    dsimp only [psi]
    rw [p2Psi_def]
    exact psiFactor_nonneg (hx.numTx_pos : 0 < numTx) (Real.sqrt p.smallScaleVar)
      (mul_nonneg (Nat.cast_nonneg numTx) hpilot)
      p.wavelength hTilde rMin rMax hxi
  have hsinr_le : ∀ u : Fin p.numUsers,
      closedFormCommonSINR power.commonPower power.privatePower (largeScaleFading p u) psi ≤
        closedFormCommonSINR power'.commonPower power'.privatePower (largeScaleFading p u) psi :=
    fun u ↦ by
      rw [closedFormCommonSINR_def, closedFormCommonSINR_def]
      have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
      have hden_pos : 0 < largeScaleFading p u * psi * (∑ k, power.privatePower k) + 1 := by
        positivity
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le hkap.le) hpsi_nonneg)
        hden_pos.le
  have hdep_anti : ∀ u : Fin p.numUsers,
      commonDEP (dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power' u) rates.commonRate ≤
      commonDEP (dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u) rates.commonRate :=
    fun u ↦ by
      have hsinr0 : 0 ≤ closedFormCommonSINR power.commonPower power.privatePower
          (largeScaleFading p u) psi := by
        rw [closedFormCommonSINR_def]
        have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
        have hc0 : 0 ≤ power.commonPower := hx.commonPower_nonneg
        positivity
      rcases eq_or_lt_of_le (hsinr_le u) with heq | hlt
      · change commonDEP (dataCUs : ℝ)
          (fun _ ↦ closedFormCommonSINR power'.commonPower power'.privatePower
            (largeScaleFading p u) psi) rates.commonRate ≤
          commonDEP (dataCUs : ℝ)
            (fun _ ↦ closedFormCommonSINR power.commonPower power.privatePower
              (largeScaleFading p u) psi) rates.commonRate
        rw [heq]
      · rcases eq_or_lt_of_le hsinr0 with hzero | hpos
        · exfalso
          have harg0 : InformationTheory.fblNormalArg (dataCUs : ℝ)
              (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
              rates.commonRate = 0 := by
            rw [InformationTheory.fblNormalArg_def]
            have hz : p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u =
                fun _ ↦ 0 := funext fun _ ↦ by
                  rw [p2CommonSINR_def]; dsimp only [psi]; exact hzero.symm
            rw [hz]
            simp [InformationTheory.channelDispersion_zero]
          have herr_half : commonDEP (dataCUs : ℝ)
              (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
              rates.commonRate = 1 / 2 := by
            rw [commonDEP_def, InformationTheory.fblDecodingError_def, harg0,
              ProbabilityTheory.gaussianQ_zero]
          linarith [hx.commonDEP_le u]
        · exact (InformationTheory.strictAntiOn_fblDecodingError_const_snr hNR hNd
            hx.commonRate_nonneg hpos (hpos.trans hlt) hlt).le
  refine ⟨⟨?_, hfeas.2⟩, ?_⟩
  · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13, h14, h15⟩
    refine ⟨h1, h2, h3, h4, h5, fun u ↦ (hdep_anti u).trans (h6 u), ?_, h8, ?_, h10, h11, ?_,
      h13, hc'_nonneg, h15⟩
    · intro u; rw [hpriv_eq]; exact h7 u
    · intro u
      have hsinr'_pos : ∀ j : Fin p.numRx,
          0 < p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power' u j := fun _ ↦ by
        rw [p2CommonSINR_def]; dsimp only [psi]
        have hsinr0 : 0 ≤ closedFormCommonSINR power.commonPower power.privatePower
            (largeScaleFading p u) psi := by
          rw [closedFormCommonSINR_def]
          have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
          have hc0 : 0 ≤ power.commonPower := h14
          positivity
        rcases eq_or_lt_of_le hsinr0 with hzero | hpos
        · exfalso
          have harg0 : InformationTheory.fblNormalArg (dataCUs : ℝ)
              (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
              rates.commonRate = 0 := by
            rw [InformationTheory.fblNormalArg_def]
            have hz : p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u =
                fun _ ↦ 0 := funext fun _ ↦ by
                  rw [p2CommonSINR_def]; dsimp only [psi]; exact hzero.symm
            rw [hz]
            simp [InformationTheory.channelDispersion_zero]
          have herr_half : commonDEP (dataCUs : ℝ)
              (p2CommonSINR p pilotPower hTilde rMin rMax xi numTx numTx power u)
              rates.commonRate = 1 / 2 := by
            rw [commonDEP_def, InformationTheory.fblDecodingError_def, harg0,
              ProbabilityTheory.gaussianQ_zero]
          linarith [h6 u]
        · exact hpos.trans_le (hsinr_le u)
      rw [← commonDEP_le_iff_le_commonMaxRate hNR hNd hsinr'_pos heps0 (by linarith)]
      exact (hdep_anti u).trans (h6 u)
    · dsimp only [power']; linarith
  · rw [totalETR_eq_add, totalETR_eq_add, hpriv_eq]
    refine add_le_add ?_ le_rfl
    rw [commonTotalETR_def, commonTotalETR_def]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [commonETR_def, commonETR_def]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hdep_anti u) 1)
      (hx.userCommonRate_nonneg u)

private noncomputable def jprtPairSeq (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (numTx dataCUs : ℕ) (hU : 0 < p.numUsers)
    (rates₀ : RateSplitVars p.numUsers) (power₀ : PowerAllocVars p.numUsers) :
    ℕ → RateSplitVars p.numUsers × PowerAllocVars p.numUsers
  | 0 => (rates₀, power₀)
  | t + 1 =>
      let prev := jprtPairSeq p pilotPower hTilde rMin rMax xi numTx dataCUs hU rates₀ power₀ t
      let rNext := jprtRateStep p pilotPower hTilde rMin rMax xi numTx dataCUs hU prev.1 prev.2
      (rNext, jprtPowerStep p prev.2)

/-- **Constructive inhabitation of `JPRTAlternateSeq`**: Starting from any feasible iterate
$(\boldsymbol{\mathcal{R}}^{[0]}, \boldsymbol{\rho}^{[0]})$ of $\widetilde{\mathcal{P}}2$ with
nonnegative pilot power $\rho_p \ge 0$ and combining weights $\xi_u \ge 0$, alternating
`jprtRateStep` and `jprtPowerStep` produces a valid `JPRTAlternateSeq` trajectory. -/
theorem exists_jprtAlternateSeq_of_feasible {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {numTx dataCUs : ℕ}
    (hp : p.IsValid) (hpilot : 0 ≤ pilotPower) (hxi : ∀ u : Fin p.numUsers, 0 ≤ xi u)
    {rates₀ : RateSplitVars p.numUsers} {power₀ : PowerAllocVars p.numUsers}
    (hfeas₀ : IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi
      { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx,
        rates := rates₀, power := power₀ }) :
    ∃ seq : JPRTAlternateSeq p pilotPower hTilde rMin rMax xi numTx dataCUs,
      seq.ratesSeq 0 = rates₀ ∧ seq.powerSeq 0 = power₀ := by
  let pair := jprtPairSeq p pilotPower hTilde rMin rMax xi numTx dataCUs hp.2.2.1 rates₀ power₀
  have hfeas : ∀ t : ℕ, IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi
      { pilotCUs := numTx, dataCUs := dataCUs, numTx := numTx,
        rates := (pair t).1, power := (pair t).2 } := by
    intro t
    induction t with
    | zero => exact hfeas₀
    | succ t ih =>
        have h1 := (jprtRateStep_feasible_and_nondec hp ih).1
        exact (jprtPowerStep_feasible_and_nondec hp hpilot hxi h1).1
  refine ⟨{
    ratesSeq := fun t ↦ (pair t).1
    powerSeq := fun t ↦ (pair t).2
    feasible := hfeas
    rate_step_nondec := fun t ↦ (jprtRateStep_feasible_and_nondec hp (hfeas t)).2
    power_step_nondec := fun t ↦
      (jprtPowerStep_feasible_and_nondec hp hpilot hxi
        (jprtRateStep_feasible_and_nondec hp (hfeas t)).1).2
  }, rfl, rfl⟩

/-- **Transmit antenna selection (`Section III-F`, `Algorithm 2`)**: Over any nonempty finite
integer interval $[N_T^{\min}, N_T^{\max}]$, any antenna-dependent ETR objective
$f : \mathbb{N} \to \mathbb{R}$ attains its global maximum at some
$N_T^* \in [N_T^{\min}, N_T^{\max}]$. -/
theorem exists_optimal_numTx_on_Icc {minTx maxTx : ℕ} (hle : minTx ≤ maxTx) (f : ℕ → ℝ) :
    ∃ numTxStar ∈ Finset.Icc minTx maxTx,
      ∀ numTx ∈ Finset.Icc minTx maxTx, f numTx ≤ f numTxStar :=
  Finset.exists_max_image (Finset.Icc minTx maxTx) f
    ⟨minTx, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩


end JPRTConvergence

end Papers.arxiv_2402_16027

end
