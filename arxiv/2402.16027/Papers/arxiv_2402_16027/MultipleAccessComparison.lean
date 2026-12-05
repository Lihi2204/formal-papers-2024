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

public import Papers.arxiv_2402_16027.JPRTConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multiple-Access Comparison (RSMA vs. SDMA) and Table I Benchmark

This module formalizes the interference-limited multiple-access comparison between `RSMA` and
`SDMA` (`Section IV-B`) and instantiates the `Table I` numerical network benchmark of Chen, Lu,
Zhang, Deng, and Nallanathan, *Enhancing xURLLC with RSMA-Assisted Massive-MIMO Networks:
Performance Analysis and Optimization* (`arXiv:2402.16027v1`).

## Main declarations

- **SDMA sub-scheme and two-user interference-limited ceiling (`Section IV-B`)**:
  `Papers.arxiv_2402_16027.IsFeasibleSDMA`, `Papers.arxiv_2402_16027.isFeasibleSDMA_def`,
  `Papers.arxiv_2402_16027.sdma_two_user_min_sinr_lt_one`,
  `Papers.arxiv_2402_16027.sdma_two_user_infeasible_of_numRx_le_minRate`,
  `Papers.arxiv_2402_16027.sdma_two_user_infeasible_of_one_le_minRate`.
- **`Table I` benchmark parameters and joint intended-domain non-vacuity witnesses (`Section IV`)**:
  `Papers.arxiv_2402_16027.table1NetworkParams`,
  `Papers.arxiv_2402_16027.table1NetworkParams_isValid`,
  `Papers.arxiv_2402_16027.totalChannelUses_table1`,
  `Papers.arxiv_2402_16027.table1Xi`, `Papers.arxiv_2402_16027.table1Power`,
  `Papers.arxiv_2402_16027.table1Rates`, `Papers.arxiv_2402_16027.table1ResourceAlloc`,
  `Papers.arxiv_2402_16027.exists_feasible_p2Tilde_table1`,
  `Papers.arxiv_2402_16027.rsma_two_user_feasible_above_sdma_threshold`,
  `Papers.arxiv_2402_16027.exists_jprtAlternateSeq_table1`,
  `Papers.arxiv_2402_16027.exists_jprtAlternateSeq_not_local_optimum`,
  `Papers.arxiv_2402_16027.exists_feasible_p4_table1`,
  `Papers.arxiv_2402_16027.exists_feasible_sdma_inhabited`.

## Source correspondence

From `arXiv_RSMA_mMIMO_xURLLC.tex` (`arXiv:2402.16027v1`):

- **Section III-G (`Theorem 2`, `Eqs. (55)`–`(58)`) & Section IV (`Table I`, `RSMA` vs. `SDMA`)**:
  `IsFeasibleSDMA`, `isFeasibleSDMA_def`, `sdma_two_user_min_sinr_lt_one`,
  `sdma_two_user_infeasible_of_numRx_le_minRate`, `sdma_two_user_infeasible_of_one_le_minRate`,
  `table1NetworkParams`, `table1NetworkParams_isValid`, `totalChannelUses_table1`, `table1Xi`,
  `table1Power`, `table1Rates`, `table1ResourceAlloc`, `exists_feasible_p2Tilde_table1`,
  `rsma_two_user_feasible_above_sdma_threshold`, `exists_jprtAlternateSeq_table1`,
  `exists_jprtAlternateSeq_not_local_optimum`, `exists_feasible_p4_table1`,
  `exists_feasible_sdma_inhabited`.

## Formalization Notes

1. **Section III-G, Theorem 2 (`\label{theo2}`, `Eqs. (55)`–`(58)`, `arXiv:2402.16027v1`)**:
   - `Theorem 2` states that the JPRT alternating algorithm *"eventually converges to a local
     optimum"*, while its proof (`Eqs. (55)`–`(58)`) establishes only monotone nondecrease of the
     objective $\mathcal{T}$ across alternating rate-splitting and power-allocation updates.
   - `exists_jprtAlternateSeq_not_local_optimum` constructs a concrete feasible allocation $x_0$
     on `table1NetworkParams`, a stationary `JPRTAlternateSeq` satisfying `Eqs. (55)`–`(58)`
     whose objective converges to `p2Objective ... x_0`, and an explicit feasible family $x_\delta$
     ($0 < \delta < 1/16$) arbitrarily close to $x_0$ (`commonRate`, `privateRate`, and `power`
     unchanged; `userCommonRate` shifted by $\pm\delta$ from user $1$ at $75\text{ m}$ to user $0$
     at $45\text{ m}$) that achieves strictly higher total ETR `p2Objective ... x_0 <
     p2Objective ... (x_δ)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2402_16027

section MultipleAccessComparison

/-- Feasibility predicate for the SDMA sub-scheme (`Section IV-B`): prohibiting common-stream
power and rate allocation ($\rho_c = 0$, $\mathcal{R}_c = 0$, $\mathcal{R}_{c,u} = 0$) reduces
RSMA to pure spatial-division multiple access where each user's QoS requirement $\mathcal{R}_{\min}$
must be met solely by its private stream. -/
def IsFeasibleSDMA (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) : Prop :=
  0 < x.numTx ∧ 0 < x.dataCUs ∧
    x.pilotCUs = x.numTx ∧
    (x.numTx : ℝ) + (x.dataCUs : ℝ) ≤ totalChannelUses p ∧
    x.power.commonPower = 0 ∧
    x.rates.commonRate = 0 ∧
    (∀ u, x.rates.userCommonRate u = 0) ∧
    (∀ u, privateDEP (x.dataCUs : ℝ)
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
      (x.rates.privateRate u) ≤ p.epsTh) ∧
    (∀ u, p.minRate ≤ x.rates.privateRate u) ∧
    (∑ u, x.power.privatePower u) ≤ p.totalPower ∧
    (∀ u, 0 ≤ x.rates.privateRate u) ∧
    (∀ u, 0 ≤ x.power.privatePower u)

/-- Defining predicate for `IsFeasibleSDMA`. -/
theorem isFeasibleSDMA_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) :
    IsFeasibleSDMA p pilotPower hTilde rMin rMax xi x ↔
      0 < x.numTx ∧ 0 < x.dataCUs ∧
        x.pilotCUs = x.numTx ∧
        (x.numTx : ℝ) + (x.dataCUs : ℝ) ≤ totalChannelUses p ∧
        x.power.commonPower = 0 ∧
        x.rates.commonRate = 0 ∧
        (∀ u, x.rates.userCommonRate u = 0) ∧
        (∀ u, privateDEP (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          (x.rates.privateRate u) ≤ p.epsTh) ∧
        (∀ u, p.minRate ≤ x.rates.privateRate u) ∧
        (∑ u, x.power.privatePower u) ≤ p.totalPower ∧
        (∀ u, 0 ≤ x.rates.privateRate u) ∧
        (∀ u, 0 ≤ x.power.privatePower u) :=
  Iff.rfl

/-- **Two-user SDMA interference ceiling (`Section IV-B`)**: In any $2$-user network with
positive effective channel gains $\kappa_0 \Psi > 0$ and $\kappa_1 \Psi > 0$ and nonnegative
private powers $\rho_{p,0}, \rho_{p,1} \ge 0$, at least one user's closed-form private-stream
SINR is strictly less than $1$. -/
theorem sdma_two_user_min_sinr_lt_one {rhoP : Fin 2 → ℝ} {kappa0 kappa1 psi : ℝ}
    (hrho0 : 0 ≤ rhoP 0) (hrho1 : 0 ≤ rhoP 1)
    (hkappa0 : 0 < kappa0) (hkappa1 : 0 < kappa1) (hpsi : 0 < psi) :
    closedFormPrivateSINR 0 rhoP kappa0 psi < 1 ∨
      closedFormPrivateSINR 1 rhoP kappa1 psi < 1 := by
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [closedFormPrivateSINR_def, closedFormPrivateSINR_def, herase0, herase1,
    Finset.sum_singleton, Finset.sum_singleton]
  by_cases h0 : (rhoP 0 * kappa0 * psi) / (kappa0 * psi * rhoP 1 + 1) < 1
  · exact Or.inl h0
  · right
    push Not at h0
    have hd0 : 0 < kappa0 * psi * rhoP 1 + 1 := by positivity
    have hd1 : 0 < kappa1 * psi * rhoP 0 + 1 := by positivity
    rw [le_div_iff₀ hd0] at h0
    rw [div_lt_iff₀ hd1]
    have hkp0 : 0 < kappa0 * psi := mul_pos hkappa0 hpsi
    have hkp1 : 0 < kappa1 * psi := mul_pos hkappa1 hpsi
    have hlt_rho : rhoP 1 < rhoP 0 := by nlinarith
    nlinarith

/-- **Universal two-user SDMA infeasibility above the $N_R$-bit/s/Hz ceiling (`Section IV-B`)**:
For any valid $2$-user network ($U = 2$) with $0 < \Psi$ and $\mathcal{R}_{\min} \ge N_R$,
pure SDMA (`IsFeasibleSDMA`) has no feasible solution for any transmit antenna count $N_T$,
power budget $\rho_{\mathrm{tot}}$, or blocklength split $(N_p, N_d)$. -/
theorem sdma_two_user_infeasible_of_numRx_le_minRate {p : NetworkParams}
    {pilotPower hTilde rMin rMax : ℝ} {xi : Fin p.numUsers → ℝ}
    {x : ResourceAllocVars p.numUsers} (hp : p.IsValid) (hU : p.numUsers = 2)
    (hminRate : (p.numRx : ℝ) ≤ p.minRate)
    (hpsi : 0 < p2Psi p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx)
    (hx : IsFeasibleSDMA p pilotPower hTilde rMin rMax xi x) : False := by
  rcases hx with ⟨_, hNd_pos, _, _, _, _, _, hdep, hmin, _, _, hpowP0⟩
  have hNR : 0 < p.numRx := hp.2.1
  have hNd : 0 < (x.dataCUs : ℝ) := Nat.cast_pos.mpr hNd_pos
  have heps0 : 0 < p.epsTh := hp.2.2.2.2.2.2.1
  have heps1 : p.epsTh < 1 / 2 := hp.2.2.2.2.2.2.2.1
  set psi := p2Psi p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx
  let u₀ : Fin p.numUsers := Fin.cast hU.symm 0
  let u₁ : Fin p.numUsers := Fin.cast hU.symm 1
  let rhoP2 : Fin 2 → ℝ := fun i ↦ x.power.privatePower (Fin.cast hU.symm i)
  have hsum_eq : ∀ i : Fin 2,
      (∑ k ∈ Finset.univ.erase i, rhoP2 k) =
        ∑ k ∈ Finset.univ.erase (Fin.cast hU.symm i), x.power.privatePower k := fun i ↦ by
    refine Finset.sum_bij (fun k _ ↦ Fin.cast hU.symm k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_erase] at hk ⊢
      exact ⟨fun h ↦ hk.1 (Fin.cast_injective _ h), Finset.mem_univ _⟩
    · intro a _ b _ h
      exact Fin.cast_injective _ h
    · intro v hv
      rw [Finset.mem_erase] at hv
      refine ⟨Fin.cast hU v, Finset.mem_erase.mpr ⟨fun h ↦ hv.1 ?_, Finset.mem_univ _⟩, ?_⟩
      · have h' := congrArg (Fin.cast hU.symm) h
        simpa using h'
      · simp
  have hsinr_or := sdma_two_user_min_sinr_lt_one (rhoP := rhoP2)
    (hpowP0 u₀) (hpowP0 u₁)
    (largeScaleFading_pos hp u₀) (largeScaleFading_pos hp u₁) hpsi
  have hex_lt1 : ∃ u : Fin p.numUsers,
      closedFormPrivateSINR u x.power.privatePower (largeScaleFading p u) psi < 1 := by
    rcases hsinr_or with h0 | h1
    · refine ⟨u₀, ?_⟩
      rw [closedFormPrivateSINR_def] at h0 ⊢
      rw [← hsum_eq 0]
      exact h0
    · refine ⟨u₁, ?_⟩
      rw [closedFormPrivateSINR_def] at h1 ⊢
      rw [← hsum_eq 1]
      exact h1
  obtain ⟨u, hu_lt1⟩ := hex_lt1
  have hu_nonneg : 0 ≤ closedFormPrivateSINR u x.power.privatePower (largeScaleFading p u) psi := by
    rw [closedFormPrivateSINR_def]
    have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
    have hsumE : 0 ≤ ∑ k ∈ Finset.univ.erase u, x.power.privatePower k :=
      Finset.sum_nonneg fun k _ ↦ hpowP0 k
    have hp0 : 0 ≤ x.power.privatePower u := hpowP0 u
    positivity
  rcases eq_or_lt_of_le hu_nonneg with hzero | hpos
  · have harg0 : InformationTheory.fblNormalArg (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
        (x.rates.privateRate u) = 0 := by
      rw [InformationTheory.fblNormalArg_def]
      have hz : p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u =
          fun _ ↦ 0 := funext fun _ ↦ by
            rw [p2PrivateSINR_def]; dsimp only [psi]; exact hzero.symm
      rw [hz]
      simp [InformationTheory.channelDispersion_zero]
    have herr_half : privateDEP (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
        (x.rates.privateRate u) = 1 / 2 := by
      rw [privateDEP_def, InformationTheory.fblDecodingError_def, harg0,
        ProbabilityTheory.gaussianQ_zero]
    linarith [hdep u]
  · have hle_ach : x.rates.privateRate u ≤ InformationTheory.fblAchievableRate (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh :=
      (InformationTheory.fblDecodingError_le_iff_le_fblAchievableRate hNR hNd
        (fun _ ↦ hpos) heps0 (by linarith)).mp (hdep u)
    have hach_lt : InformationTheory.fblAchievableRate (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh <
        ∑ j : Fin p.numRx, Real.logb 2 (1 + p2PrivateSINR p pilotPower hTilde rMin rMax xi
          x.pilotCUs x.numTx x.power u j) :=
      InformationTheory.fblAchievableRate_lt_shannon_of_lt_half hNR hNd
        (fun _ ↦ hpos) heps0 heps1
    have hshannon_lt : (∑ j : Fin p.numRx, Real.logb 2 (1 + p2PrivateSINR p pilotPower hTilde
        rMin rMax xi x.pilotCUs x.numTx x.power u j)) < (p.numRx : ℝ) := by
      have : Nonempty (Fin p.numRx) := ⟨⟨0, hNR⟩⟩
      calc (∑ j : Fin p.numRx, Real.logb 2 (1 + p2PrivateSINR p pilotPower hTilde
            rMin rMax xi x.pilotCUs x.numTx x.power u j))
          < ∑ _j : Fin p.numRx, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun j _ ↦ by
              rw [p2PrivateSINR_def]; dsimp only [psi]
              calc Real.logb 2 (1 + closedFormPrivateSINR u x.power.privatePower
                    (largeScaleFading p u) psi)
                  < Real.logb 2 2 := Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
                _ = 1 := Real.logb_self_eq_one one_lt_two
        _ = (p.numRx : ℝ) := by simp
    linarith [hmin u]

/-- **Two-user single-receive-antenna SDMA infeasibility for $\mathcal{R}_{\min} \ge 1$**:
Specializing `sdma_two_user_infeasible_of_numRx_le_minRate` to $N_R = 1$ shows that no $2$-user
single-receive-antenna SDMA allocation can meet $\mathcal{R}_{\min} \ge 1$ bit/s/Hz. -/
theorem sdma_two_user_infeasible_of_one_le_minRate {p : NetworkParams}
    {pilotPower hTilde rMin rMax : ℝ} {xi : Fin p.numUsers → ℝ}
    {x : ResourceAllocVars p.numUsers} (hp : p.IsValid) (hU : p.numUsers = 2)
    (hNR1 : p.numRx = 1) (hminRate : 1 ≤ p.minRate)
    (hpsi : 0 < p2Psi p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx)
    (hx : IsFeasibleSDMA p pilotPower hTilde rMin rMax xi x) : False :=
  sdma_two_user_infeasible_of_numRx_le_minRate hp hU (by simp [hNR1, hminRate]) hpsi hx

/-- Concrete `Table I` (`Section IV`, `arXiv:2402.16027v1`) network parameter configuration:
$N_T = 64$, $N_R = 2$, $U = 2$, $\lambda = 0.15\text{ m}$ ($15\text{ cm}$),
$B_{\mathrm{tot}} = 1\text{ MHz}$, $D_{\mathrm{th}} = 1\text{ ms}$,
$\varepsilon_{\mathrm{th}} = 10^{-5}$, $\mathcal{R}_{\min} = 2.0\text{ bits/s/Hz}$, and
user distances $d_0 = 45\text{ m}, d_1 = 75\text{ m} \in (35\text{ m}, 95\text{ m})$. -/
def table1NetworkParams : NetworkParams where
  numTx := 64
  numRx := 2
  numUsers := 2
  wavelength := 3 / 20
  bandwidth := 1000000
  delayTh := 1 / 1000
  epsTh := 1 / 100000
  pilotPower := 10 ^ 14
  totalPower := 4 * 10 ^ 14
  minRate := 2
  smallScaleVar := 1
  userDistances := ![45, 75]

/-- `table1NetworkParams` satisfies all physical-layer and xURLLC validity conditions. -/
theorem table1NetworkParams_isValid : table1NetworkParams.IsValid := by
  refine ⟨by norm_num [table1NetworkParams], by norm_num [table1NetworkParams],
    by norm_num [table1NetworkParams], by norm_num [table1NetworkParams],
    by norm_num [table1NetworkParams], by norm_num [table1NetworkParams],
    by norm_num [table1NetworkParams], by norm_num [table1NetworkParams],
    by norm_num [table1NetworkParams], by norm_num [table1NetworkParams],
    by norm_num [table1NetworkParams], by norm_num [table1NetworkParams], fun u ↦ ?_⟩
  fin_cases u <;> simp [table1NetworkParams]

/-- Total available channel uses for `table1NetworkParams` equals $N_{\mathrm{tot}} = 1000$ CUs. -/
theorem totalChannelUses_table1 : totalChannelUses table1NetworkParams = 1000 := by
  rw [totalChannelUses_def, symbolDuration_def]
  norm_num [table1NetworkParams]

/-- Uniform combining weights $\xi_u = 1/2$ for the `Table I` two-user benchmark. -/
def table1Xi : Fin table1NetworkParams.numUsers → ℝ := fun _ ↦ 1 / 2

/-- Transmit power allocation for the `Table I` two-user benchmark: $\rho_c = 3.8 \times 10^{14}$
and $\rho_{p,0} = \rho_{p,1} = 10^{13}$ (summing to $\rho_{\mathrm{tot}} = 4 \times 10^{14}$). -/
def table1Power : PowerAllocVars table1NetworkParams.numUsers where
  commonPower := 38 * 10 ^ 13
  privatePower := fun _ ↦ 10 ^ 13

/-- Rate-splitting allocation for the `Table I` two-user benchmark: $\mathcal{R}_c = 15/4$,
$\mathcal{R}_{c,u} = 15/8$, and $\mathcal{R}_{p,u} = 1/8$ (satisfying $\mathcal{R}_{c,u} +
\mathcal{R}_{p,u} = 2 = \mathcal{R}_{\min}$). -/
def table1Rates : RateSplitVars table1NetworkParams.numUsers where
  commonRate := 15 / 4
  userCommonRate := fun _ ↦ 15 / 8
  privateRate := fun _ ↦ 1 / 8

/-- Complete resource allocation tuple $(N_p = 64, N_d = 936, N_T = 64,
\boldsymbol{\mathcal{R}}, \boldsymbol{\rho})$ for `table1NetworkParams`. -/
def table1ResourceAlloc : ResourceAllocVars table1NetworkParams.numUsers where
  pilotCUs := 64
  dataCUs := 936
  numTx := 64
  rates := table1Rates
  power := table1Power

private lemma fblDecodingError_le_ten_pow_neg_five_of_five_le {n : ℕ} {blocklength rate : ℝ}
    {snr : Fin n → ℝ} (h5 : 5 ≤ InformationTheory.fblNormalArg blocklength snr rate) :
    InformationTheory.fblDecodingError blocklength snr rate ≤ 1 / 100000 := by
  rw [InformationTheory.fblDecodingError_def]
  have hq5 : ProbabilityTheory.gaussianQ (InformationTheory.fblNormalArg blocklength snr rate) ≤
      ProbabilityTheory.gaussianQ 5 :=
    ProbabilityTheory.strictAnti_gaussianQ.antitone h5
  have htail : ProbabilityTheory.gaussianQ 5 ≤ (1 / 2) * Real.exp (-(5 : ℝ) ^ 2 / 2) :=
    ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (by norm_num)
  have hexp_bound : (1 / 2) * Real.exp (-(5 : ℝ) ^ 2 / 2) ≤ 1 / 100000 := by
    have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have hpow : (5 / 2 : ℝ) ^ 12 < Real.exp ((12 : ℕ) * (1 : ℝ)) := by
      rw [Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hle : Real.exp ((12 : ℕ) * (1 : ℝ)) ≤ Real.exp ((5 : ℝ) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hgt50000 : (50000 : ℝ) < Real.exp ((5 : ℝ) ^ 2 / 2) := by
      have hnum : (50000 : ℝ) < (5 / 2 : ℝ) ^ 12 := by norm_num
      linarith
    have hneg : Real.exp (-(5 : ℝ) ^ 2 / 2) = (Real.exp ((5 : ℝ) ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hneg]
    have hinv : (Real.exp ((5 : ℝ) ^ 2 / 2))⁻¹ < 1 / 50000 := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  exact hq5.trans (htail.trans hexp_bound)

private lemma piTilde2_table1_ge :
    (1 / 10 ^ 5 : ℝ) / (2 * ((64 : ℝ) * 10 ^ 14)) ≤
      piTilde2 (3 / 20) 10 ((64 : ℝ) * 10 ^ 14) 35 95 := by
  set a : ℝ := (64 : ℝ) * 10 ^ 14
  have ha_pos : 0 < a := by positivity
  rw [piTilde2_def, integral_radial_annularCellMeasure (by norm_num) (by norm_num)
    (fun r ↦ (pathLossAtRadius (3 / 20) 10 r) ^ (3 / 2 : ℝ) /
      (1 + a * pathLossAtRadius (3 / 20) 10 r))]
  set c : ℝ := (1 / 10 ^ 5 : ℝ) / (2 * a)
  have hF_deriv : ∀ r ∈ Set.uIcc (35 : ℝ) 95,
      HasDerivAt (fun t : ℝ ↦ c * (t ^ 2 / (95 ^ 2 - 35 ^ 2)))
        (c * (2 * r / (95 ^ 2 - 35 ^ 2))) r := fun r _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (95 ^ 2 - 35 ^ 2))
        (2 * r / (95 ^ 2 - 35 ^ 2)) r := by
      simpa using (hasDerivAt_pow 2 r).div_const (95 ^ 2 - 35 ^ 2)
    exact hd.const_mul c
  have hconst_int : (∫ r in (35 : ℝ)..95, c * (2 * r / (95 ^ 2 - 35 ^ 2))) = c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (Continuous.intervalIntegrable (by fun_prop) 35 95)]
    norm_num
  rw [← hconst_int]
  have hpath_cont : ContinuousOn (pathLossAtRadius (3 / 20) 10) (Set.Icc (35 : ℝ) 95) := by
    refine ContinuousOn.pow (continuousOn_const.div ?_ fun r hr ↦ ?_) 2
    · exact (continuous_const.mul (Continuous.sqrt (by fun_prop))).continuousOn
    · have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
      positivity
  have hpath_pos : ∀ r ∈ Set.Icc (35 : ℝ) 95, 0 < pathLossAtRadius (3 / 20) 10 r :=
    fun r hr ↦ by
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
      exact pathLossAtRadius_pos (by norm_num) (by positivity)
  have hrhs_cont : ContinuousOn (fun r : ℝ ↦
      ((pathLossAtRadius (3 / 20) 10 r) ^ (3 / 2 : ℝ) /
        (1 + a * pathLossAtRadius (3 / 20) 10 r)) * (2 * r / (95 ^ 2 - 35 ^ 2)))
      (Set.Icc (35 : ℝ) 95) := by
    refine ((hpath_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).div
      (continuousOn_const.add (continuousOn_const.mul hpath_cont)) fun r hr ↦ ?_).mul
      (by fun_prop)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have hkp := hpath_pos r hr
    exact (by positivity : 0 < 1 + a * pathLossAtRadius (3 / 20) 10 r).ne'
  refine intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) 35 95)
    (hrhs_cont.intervalIntegrable_of_Icc (by norm_num)) fun r hr ↦ ?_
  have hr_ge : 35 ≤ r := hr.1
  have hr_le : r ≤ 95 := hr.2
  have hr0 : 0 < r := by linarith
  have hκ_pos : 0 < pathLossAtRadius (3 / 20) 10 r := hpath_pos r hr
  have hκ_gt : (1 / 10 ^ 10 : ℝ) < pathLossAtRadius (3 / 20) 10 r := by
    rw [pathLossAtRadius_eq_div (by positivity)]
    have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq : (4 * Real.pi) ^ 2 ≤ 256 := by nlinarith
    have hr_sq : r ^ 2 + 10 ^ 2 ≤ 9125 := by nlinarith
    have hden_lt : (4 * Real.pi) ^ 2 * (r ^ 2 + 10 ^ 2) ≤ 256 * 9125 := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hden_le : 1 + a * pathLossAtRadius (3 / 20) 10 r ≤
      2 * a * pathLossAtRadius (3 / 20) 10 r := by
    have hprod_ge : 1 ≤ a * pathLossAtRadius (3 / 20) 10 r := by
      dsimp only [a]
      nlinarith
    linarith
  have hsqrt_ge : (1 / 10 ^ 5 : ℝ) ≤ Real.sqrt (pathLossAtRadius (3 / 20) 10 r) := by
    rw [show (1 / 10 ^ 5 : ℝ) = Real.sqrt ((1 / 10 ^ 5 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num at hκ_gt ⊢; linarith)
  have hrpow_eq : (pathLossAtRadius (3 / 20) 10 r) ^ (3 / 2 : ℝ) =
      pathLossAtRadius (3 / 20) 10 r * Real.sqrt (pathLossAtRadius (3 / 20) 10 r) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hκ_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hfrac_le : c ≤ (pathLossAtRadius (3 / 20) 10 r) ^ (3 / 2 : ℝ) /
      (1 + a * pathLossAtRadius (3 / 20) 10 r) := by
    dsimp only [c]
    rw [hrpow_eq]
    calc (1 / 10 ^ 5 : ℝ) / (2 * a)
        = (pathLossAtRadius (3 / 20) 10 r * (1 / 10 ^ 5)) /
            (2 * a * pathLossAtRadius (3 / 20) 10 r) := by
          field_simp [hκ_pos.ne', ha_pos.ne']
      _ ≤ (pathLossAtRadius (3 / 20) 10 r * Real.sqrt (pathLossAtRadius (3 / 20) 10 r)) /
            (2 * a * pathLossAtRadius (3 / 20) 10 r) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge hκ_pos.le) (by positivity)
      _ ≤ (pathLossAtRadius (3 / 20) 10 r * Real.sqrt (pathLossAtRadius (3 / 20) 10 r)) /
            (1 + a * pathLossAtRadius (3 / 20) 10 r) :=
          div_le_div_of_nonneg_left (mul_nonneg hκ_pos.le (Real.sqrt_nonneg _))
            (by positivity) hden_le
  exact mul_le_mul_of_nonneg_right hfrac_le (div_nonneg (by positivity) (by norm_num))

private lemma psi_table1_gt :
    (1 / 100 : ℝ) <
      p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 := by
  have hU_card : Fintype.card (Fin table1NetworkParams.numUsers) = 2 := rfl
  rw [p2Psi_def, psiFactor_def]
  set a : ℝ := ((64 : ℕ) : ℝ) * table1NetworkParams.pilotPower
  have ha_eq : a = (64 : ℝ) * 10 ^ 14 := by dsimp only [a, table1NetworkParams]; norm_num
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hlam : table1NetworkParams.wavelength = 3 / 20 := rfl
  have hvar : table1NetworkParams.smallScaleVar = 1 := rfl
  rw [hlam, hvar]
  have hpi1 : 0 ≤ piTilde1 (3 / 20) 10 a 35 95 :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpi2 : (1 / 10 ^ 5 : ℝ) / (2 * ((64 : ℝ) * 10 ^ 14)) ≤ piTilde2 (3 / 20) 10 a 35 95 := by
    rw [ha_eq]; exact piTilde2_table1_ge
  have hpi3 : 0 ≤ piTilde3 (3 / 20) 10 a 35 95 :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (sq_nonneg _) 3) (sq_nonneg _)
  have hpi4 : 0 ≤ piTilde4 (3 / 20) 10 a 35 95 :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (sq_nonneg _) 4) (sq_nonneg _)
  have hpi5 : 0 ≤ piTilde5 (3 / 20) 10 a 35 95 :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg ha_pos.le (pathLossAtRadius_nonneg _ _ _)))
  have hxi_sq : (∑ k : Fin table1NetworkParams.numUsers, table1Xi k ^ 2) = 1 / 2 := by
    simp only [table1Xi, Finset.sum_const, Finset.card_univ, hU_card, nsmul_eq_mul]
    norm_num
  have hxi_cross : 0 ≤ ∑ k : Fin table1NetworkParams.numUsers,
      ∑ v ∈ Finset.univ.erase k, table1Xi k * table1Xi v :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun v _ ↦ by
      dsimp only [table1Xi]; norm_num
  have hterm1 : 0 ≤ (Real.sqrt 1) ^ 2 * a *
      (piTilde3 (3 / 20) 10 a 35 95 + (((64 : ℕ) : ℝ) - 1) * piTilde4 (3 / 20) 10 a 35 95) := by
    have : (0 : ℝ) ≤ ((64 : ℕ) : ℝ) - 1 := by norm_num
    positivity
  have hterm2 : 0 ≤ (∑ k : Fin table1NetworkParams.numUsers,
      ∑ v ∈ Finset.univ.erase k, table1Xi k * table1Xi v) *
      ((Real.sqrt 1) ^ 2 * a * (piTilde1 (3 / 20) 10 a 35 95 ^ 2 +
        (((64 : ℕ) : ℝ) - 1) * piTilde5 (3 / 20) 10 a 35 95 ^ 2) +
        ((64 : ℕ) : ℝ) * piTilde1 (3 / 20) 10 a 35 95 ^ 2) := by
    have : (0 : ℝ) ≤ ((64 : ℕ) : ℝ) - 1 := by norm_num
    positivity
  have hmain : ((64 : ℕ) : ℝ) * (Real.sqrt 1) ^ 2 * a *
      ((∑ k : Fin table1NetworkParams.numUsers, table1Xi k ^ 2) *
        (((64 : ℕ) : ℝ) * piTilde2 (3 / 20) 10 a 35 95)) ≤
      ((64 : ℕ) : ℝ) * (Real.sqrt 1) ^ 2 * a *
        ((∑ k : Fin table1NetworkParams.numUsers, table1Xi k ^ 2) *
            ((Real.sqrt 1) ^ 2 * a * (piTilde3 (3 / 20) 10 a 35 95 +
              (((64 : ℕ) : ℝ) - 1) * piTilde4 (3 / 20) 10 a 35 95) +
              ((64 : ℕ) : ℝ) * piTilde2 (3 / 20) 10 a 35 95) +
          (∑ k : Fin table1NetworkParams.numUsers,
            ∑ v ∈ Finset.univ.erase k, table1Xi k * table1Xi v) *
            ((Real.sqrt 1) ^ 2 * a * (piTilde1 (3 / 20) 10 a 35 95 ^ 2 +
              (((64 : ℕ) : ℝ) - 1) * piTilde5 (3 / 20) 10 a 35 95 ^ 2) +
              ((64 : ℕ) : ℝ) * piTilde1 (3 / 20) 10 a 35 95 ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinner : ((64 : ℕ) : ℝ) * piTilde2 (3 / 20) 10 a 35 95 ≤
        (Real.sqrt 1) ^ 2 * a * (piTilde3 (3 / 20) 10 a 35 95 +
          (((64 : ℕ) : ℝ) - 1) * piTilde4 (3 / 20) 10 a 35 95) +
          ((64 : ℕ) : ℝ) * piTilde2 (3 / 20) 10 a 35 95 := by linarith
    have hsum_nonneg : 0 ≤ ∑ k : Fin table1NetworkParams.numUsers, table1Xi k ^ 2 := by
      rw [hxi_sq]; norm_num
    linarith [mul_le_mul_of_nonneg_left hinner hsum_nonneg]
  have hval : (1 / 100 : ℝ) < ((64 : ℕ) : ℝ) * (Real.sqrt 1) ^ 2 * a *
      ((∑ k : Fin table1NetworkParams.numUsers, table1Xi k ^ 2) *
        (((64 : ℕ) : ℝ) * piTilde2 (3 / 20) 10 a 35 95)) := by
    rw [hxi_sq, Real.sqrt_one]
    rw [ha_eq] at hpi2 ⊢
    norm_num at hpi2 ⊢
    nlinarith
  exact hval.trans_le hmain

private lemma kappa_table1_gt (u : Fin table1NetworkParams.numUsers) :
    (1 / 10 ^ 8 : ℝ) < largeScaleFading table1NetworkParams u := by
  have hd_pos : 0 < table1NetworkParams.userDistances u :=
    table1NetworkParams_isValid.2.2.2.2.2.2.2.2.2.2.2.2 u
  have hd_le : table1NetworkParams.userDistances u ≤ 75 := by
    fin_cases u
    · dsimp only [table1NetworkParams]; norm_num
    · dsimp only [table1NetworkParams]; norm_num
  have hlam : table1NetworkParams.wavelength = 3 / 20 := rfl
  rw [largeScaleFading_def, hlam]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hprod : 4 * Real.pi * table1NetworkParams.userDistances u ≤ 1200 := by nlinarith
  have hsq : (4 * Real.pi * table1NetworkParams.userDistances u) ^ 2 ≤ 1200 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprod 2
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma sinr_table1_gt (u : Fin table1NetworkParams.numUsers) :
    15 < closedFormCommonSINR table1Power.commonPower table1Power.privatePower
      (largeScaleFading table1NetworkParams u)
      (p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64) ∧
    (1 / 2 : ℝ) < closedFormPrivateSINR u table1Power.privatePower
      (largeScaleFading table1NetworkParams u)
      (p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64) := by
  have hU_card : Fintype.card (Fin table1NetworkParams.numUsers) = 2 := rfl
  set psi := p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64
  have hpsi : (1 / 100 : ℝ) < psi := psi_table1_gt
  have hkap : (1 / 10 ^ 8 : ℝ) < largeScaleFading table1NetworkParams u := kappa_table1_gt u
  have hkp : (1 / 10 ^ 10 : ℝ) < largeScaleFading table1NetworkParams u * psi := by
    have : (1 / 10 ^ 8 : ℝ) * (1 / 100) = 1 / 10 ^ 10 := by norm_num
    rw [← this]
    exact mul_lt_mul'' hkap hpsi (by norm_num) (by norm_num)
  have hsumP : (∑ k : Fin table1NetworkParams.numUsers, table1Power.privatePower k) =
      2 * 10 ^ 13 := by
    simp only [table1Power, Finset.sum_const, Finset.card_univ, hU_card, nsmul_eq_mul]
    norm_num
  have herase_card : (Finset.univ.erase u).card = 1 := by fin_cases u <;> decide
  have heraseP : (∑ k ∈ Finset.univ.erase u, table1Power.privatePower k) = 10 ^ 13 := by
    simp [table1Power, herase_card]
  refine ⟨?_, ?_⟩
  · rw [closedFormCommonSINR_def, hsumP]
    dsimp only [table1Power]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [closedFormPrivateSINR_def, heraseP]
    dsimp only [table1Power]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp_lt

private lemma commonDEP_table1_le {rate : ℝ} (hrate : rate ≤ 4)
    (u : Fin table1NetworkParams.numUsers) :
    commonDEP (936 : ℝ) (p2CommonSINR table1NetworkParams table1NetworkParams.pilotPower
      10 35 95 table1Xi 64 64 table1Power u) rate ≤ 1 / 100000 := by
  have hRx_card : Fintype.card (Fin table1NetworkParams.numRx) = 2 := rfl
  have hRx_ne : (Finset.univ : Finset (Fin table1NetworkParams.numRx)).Nonempty :=
    ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  have hlog2_gt : 1 / 2 < Real.log 2 := half_lt_log_two
  rw [commonDEP_def]
  refine fblDecodingError_le_ten_pow_neg_five_of_five_le ?_
  have hsinr : 15 < closedFormCommonSINR table1Power.commonPower table1Power.privatePower
      (largeScaleFading table1NetworkParams u)
      (p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64) :=
    (sinr_table1_gt u).1
  have hgamma_pos : ∀ j : Fin table1NetworkParams.numRx, 0 < p2CommonSINR table1NetworkParams
      table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j := fun _ ↦ by
    rw [p2CommonSINR_def]; linarith
  rw [InformationTheory.fblNormalArg_eq_logb _ (by norm_num) hgamma_pos]
  have hlog_ge : ∀ j : Fin table1NetworkParams.numRx,
      4 < Real.logb 2 (1 + p2CommonSINR table1NetworkParams
        table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) := fun j ↦ by
    rw [p2CommonSINR_def]
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 4) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring
      _ < Real.logb 2 (1 + closedFormCommonSINR table1Power.commonPower
            table1Power.privatePower (largeScaleFading table1NetworkParams u)
            (p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95
              table1Xi 64 64)) :=
          Real.logb_lt_logb one_lt_two (by norm_num) (by linarith)
  have hsum_log : 8 < ∑ j : Fin table1NetworkParams.numRx,
      Real.logb 2 (1 + p2CommonSINR table1NetworkParams
        table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) := by
    have h8 : (8 : ℝ) = ∑ _j : Fin table1NetworkParams.numRx, (4 : ℝ) := by
      simp [hRx_card]; norm_num
    rw [h8]
    exact Finset.sum_lt_sum_of_nonempty hRx_ne fun j _ ↦ hlog_ge j
  have hden_pos : 0 < ∑ j : Fin table1NetworkParams.numRx,
      Real.sqrt (InformationTheory.channelDispersion
        (p2CommonSINR table1NetworkParams table1NetworkParams.pilotPower
          10 35 95 table1Xi 64 64 table1Power u j) / 936) :=
    Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (div_pos
      (InformationTheory.channelDispersion_pos (hgamma_pos j)) (by norm_num)))
      hRx_ne
  have hden_lt : (∑ j : Fin table1NetworkParams.numRx,
      Real.sqrt (InformationTheory.channelDispersion
        (p2CommonSINR table1NetworkParams table1NetworkParams.pilotPower
          10 35 95 table1Xi 64 64 table1Power u j) / 936)) < 1 / 15 := by
    have hterm : ∀ j : Fin table1NetworkParams.numRx,
        Real.sqrt (InformationTheory.channelDispersion
          (p2CommonSINR table1NetworkParams table1NetworkParams.pilotPower
            10 35 95 table1Xi 64 64 table1Power u j) / 936) < 1 / 30 := fun j ↦ by
      have hv1 : InformationTheory.channelDispersion (p2CommonSINR table1NetworkParams
          table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) < 1 :=
        InformationTheory.channelDispersion_lt_one (hgamma_pos j)
      have hv0 : 0 ≤ InformationTheory.channelDispersion (p2CommonSINR table1NetworkParams
          table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) :=
        InformationTheory.channelDispersion_nonneg (hgamma_pos j).le
      rw [show (1 / 30 : ℝ) = Real.sqrt ((1 / 30 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h15 : (∑ _j : Fin table1NetworkParams.numRx, (1 / 30 : ℝ)) = 1 / 15 := by
      simp [hRx_card]; norm_num
    rw [← h15]
    exact Finset.sum_lt_sum_of_nonempty hRx_ne fun j _ ↦ hterm j
  rw [le_div_iff₀ hden_pos]
  nlinarith

private lemma privateDEP_table1_le (u : Fin table1NetworkParams.numUsers) :
    privateDEP (936 : ℝ) (p2PrivateSINR table1NetworkParams table1NetworkParams.pilotPower
      10 35 95 table1Xi 64 64 table1Power u) (1 / 8) ≤ 1 / 100000 := by
  have hRx_card : Fintype.card (Fin table1NetworkParams.numRx) = 2 := rfl
  have hRx_ne : (Finset.univ : Finset (Fin table1NetworkParams.numRx)).Nonempty :=
    ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  have hlog2_gt : 1 / 2 < Real.log 2 := half_lt_log_two
  rw [privateDEP_def]
  refine fblDecodingError_le_ten_pow_neg_five_of_five_le ?_
  have hsinr : (1 / 2 : ℝ) < closedFormPrivateSINR u table1Power.privatePower
      (largeScaleFading table1NetworkParams u)
      (p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64) :=
    (sinr_table1_gt u).2
  have hgamma_pos : ∀ j : Fin table1NetworkParams.numRx, 0 < p2PrivateSINR table1NetworkParams
      table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j := fun _ ↦ by
    rw [p2PrivateSINR_def]; linarith
  rw [InformationTheory.fblNormalArg_eq_logb _ (by norm_num) hgamma_pos]
  have hlog_ge : ∀ j : Fin table1NetworkParams.numRx,
      (1 / 2 : ℝ) < Real.logb 2 (1 + p2PrivateSINR table1NetworkParams
        table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) := fun j ↦ by
    rw [p2PrivateSINR_def]
    set g := closedFormPrivateSINR u table1Power.privatePower
      (largeScaleFading table1NetworkParams u)
      (p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64)
    have hsq : (2 : ℝ) < (1 + g) ^ 2 := by nlinarith
    have hlt2 : 1 < 2 * Real.logb 2 (1 + g) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ < Real.logb 2 ((1 + g) ^ 2) := Real.logb_lt_logb one_lt_two (by norm_num) hsq
        _ = 2 * Real.logb 2 (1 + g) := by rw [Real.logb_pow]; norm_num
    linarith
  have hsum_log : 1 < ∑ j : Fin table1NetworkParams.numRx,
      Real.logb 2 (1 + p2PrivateSINR table1NetworkParams
        table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) := by
    calc (1 : ℝ) = ∑ _j : Fin table1NetworkParams.numRx, (1 / 2 : ℝ) := by
          simp [hRx_card]
      _ < ∑ j : Fin table1NetworkParams.numRx,
            Real.logb 2 (1 + p2PrivateSINR table1NetworkParams
              table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) :=
          Finset.sum_lt_sum_of_nonempty hRx_ne fun j _ ↦ hlog_ge j
  have hden_pos : 0 < ∑ j : Fin table1NetworkParams.numRx,
      Real.sqrt (InformationTheory.channelDispersion
        (p2PrivateSINR table1NetworkParams table1NetworkParams.pilotPower
          10 35 95 table1Xi 64 64 table1Power u j) / 936) :=
    Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (div_pos
      (InformationTheory.channelDispersion_pos (hgamma_pos j)) (by norm_num)))
      hRx_ne
  have hden_lt : (∑ j : Fin table1NetworkParams.numRx,
      Real.sqrt (InformationTheory.channelDispersion
        (p2PrivateSINR table1NetworkParams table1NetworkParams.pilotPower
          10 35 95 table1Xi 64 64 table1Power u j) / 936)) < 1 / 15 := by
    have hterm : ∀ j : Fin table1NetworkParams.numRx,
        Real.sqrt (InformationTheory.channelDispersion
          (p2PrivateSINR table1NetworkParams table1NetworkParams.pilotPower
            10 35 95 table1Xi 64 64 table1Power u j) / 936) < 1 / 30 := fun j ↦ by
      have hv1 : InformationTheory.channelDispersion (p2PrivateSINR table1NetworkParams
          table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) < 1 :=
        InformationTheory.channelDispersion_lt_one (hgamma_pos j)
      have hv0 : 0 ≤ InformationTheory.channelDispersion (p2PrivateSINR table1NetworkParams
          table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j) :=
        InformationTheory.channelDispersion_nonneg (hgamma_pos j).le
      rw [show (1 / 30 : ℝ) = Real.sqrt ((1 / 30 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h15 : (∑ _j : Fin table1NetworkParams.numRx, (1 / 30 : ℝ)) = 1 / 15 := by
      simp [hRx_card]; norm_num
    rw [← h15]
    exact Finset.sum_lt_sum_of_nonempty hRx_ne fun j _ ↦ hterm j
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-- **Non-vacuity of $\widetilde{\mathcal{P}}2$ and $\mathcal{P}2$ on the `Table I` benchmark**:
`table1ResourceAlloc` is strictly feasible for `IsFeasibleP2Tilde` (and hence `IsFeasibleP2`)
under `table1NetworkParams`. -/
theorem exists_feasible_p2Tilde_table1 :
    IsFeasibleP2Tilde table1NetworkParams table1NetworkParams.pilotPower 10 35 95
      table1Xi table1ResourceAlloc := by
  have hU_card : Fintype.card (Fin table1NetworkParams.numUsers) = 2 := rfl
  have hdepC : ∀ u : Fin table1NetworkParams.numUsers,
      commonDEP (936 : ℝ) (p2CommonSINR table1NetworkParams table1NetworkParams.pilotPower
        10 35 95 table1Xi 64 64 table1Power u) table1Rates.commonRate ≤ 1 / 100000 :=
    fun u ↦ commonDEP_table1_le (by norm_num [table1Rates]) u
  have hdepP : ∀ u : Fin table1NetworkParams.numUsers,
      privateDEP (936 : ℝ) (p2PrivateSINR table1NetworkParams table1NetworkParams.pilotPower
        10 35 95 table1Xi 64 64 table1Power u) (table1Rates.privateRate u) ≤ 1 / 100000 :=
    fun u ↦ privateDEP_table1_le u
  have h500 : ((936 : ℕ) : ℝ) = 936 := Nat.cast_ofNat
  refine ⟨⟨by norm_num [table1ResourceAlloc], by norm_num [table1ResourceAlloc],
    by norm_num [table1ResourceAlloc], ?_, by norm_num [table1ResourceAlloc], ?_, ?_,
    by norm_num [table1ResourceAlloc, table1Rates], ?_, ?_, ?_, ?_, ?_,
    by norm_num [table1ResourceAlloc, table1Power],
    fun _ ↦ by norm_num [table1ResourceAlloc, table1Power]⟩,
    by norm_num [table1ResourceAlloc], ?_⟩
  · rw [totalChannelUses_table1]; norm_num [table1ResourceAlloc]
  · intro u; dsimp only [table1ResourceAlloc]; rw [h500]; exact hdepC u
  · intro u; dsimp only [table1ResourceAlloc]; rw [h500]; exact hdepP u
  · intro u
    have hgamma_pos : ∀ j : Fin table1NetworkParams.numRx, 0 < p2CommonSINR table1NetworkParams
        table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j := fun _ ↦ by
      rw [p2CommonSINR_def]; linarith [(sinr_table1_gt u).1]
    have heps0 : (0 : ℝ) < table1NetworkParams.epsTh := by norm_num [table1NetworkParams]
    have heps1 : table1NetworkParams.epsTh < 1 := by norm_num [table1NetworkParams]
    dsimp only [table1ResourceAlloc]
    rw [h500, ← commonDEP_le_iff_le_commonMaxRate (by norm_num [table1NetworkParams])
      (by norm_num) hgamma_pos heps0 heps1]
    exact hdepC u
  · simp only [table1ResourceAlloc, table1Rates, Finset.sum_const, Finset.card_univ, hU_card,
      nsmul_eq_mul]
    norm_num
  · intro u; dsimp only [table1ResourceAlloc, table1Rates, table1NetworkParams]; norm_num
  · simp only [table1ResourceAlloc, table1Power, Finset.sum_const, Finset.card_univ, hU_card,
      nsmul_eq_mul]
    norm_num [table1NetworkParams]
  · intro u; refine ⟨by norm_num [table1ResourceAlloc, table1Rates],
      by norm_num [table1ResourceAlloc, table1Rates]⟩
  · simp only [table1ResourceAlloc, table1Rates, Finset.sum_const, Finset.card_univ, hU_card,
      nsmul_eq_mul]
    norm_num

/-- **Strict superiority of RSMA over SDMA above the SDMA rate ceiling (`Section IV-B`)**:
On the `Table I` two-user network (`table1NetworkParams`, where $U = 2$, $N_R = 2$, and
$\mathcal{R}_{\min} = 2 = N_R$), RSMA (`IsFeasibleP2Tilde`) is feasible (`table1ResourceAlloc`),
whereas SDMA (`IsFeasibleSDMA`) is infeasible for every resource allocation $x$ with $\Psi > 0$. -/
theorem rsma_two_user_feasible_above_sdma_threshold :
    (∃ x : ResourceAllocVars table1NetworkParams.numUsers,
      IsFeasibleP2Tilde table1NetworkParams table1NetworkParams.pilotPower 10 35 95
        table1Xi x) ∧
    (∀ x : ResourceAllocVars table1NetworkParams.numUsers,
      0 < p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95
        table1Xi x.pilotCUs x.numTx →
      ¬ IsFeasibleSDMA table1NetworkParams table1NetworkParams.pilotPower 10 35 95
        table1Xi x) :=
  ⟨⟨table1ResourceAlloc, exists_feasible_p2Tilde_table1⟩,
    fun _ hpsi hx ↦ sdma_two_user_infeasible_of_numRx_le_minRate table1NetworkParams_isValid
      rfl (by norm_num [table1NetworkParams]) hpsi hx⟩

/-- **Non-vacuity of `JPRTAlternateSeq` on the `Table I` benchmark**: instantiates a
concrete, monotonically nondecreasing JPRT optimization trajectory on `table1NetworkParams`. -/
theorem exists_jprtAlternateSeq_table1 :
    ∃ seq : JPRTAlternateSeq table1NetworkParams table1NetworkParams.pilotPower 10 35 95
      table1Xi 64 936,
      seq.ratesSeq 0 = table1Rates ∧ seq.powerSeq 0 = table1Power :=
  exists_jprtAlternateSeq_of_feasible table1NetworkParams_isValid
    (by norm_num [table1NetworkParams])
    (fun _ ↦ by norm_num [table1Xi]) exists_feasible_p2Tilde_table1

/-- **Non-vacuity of `P4AuxVars` and `IsFeasibleP4` on the `Table I` benchmark**: instantiates
the convex SCA subproblem $\widetilde{\mathcal{P}}4$ at `table1ResourceAlloc`. -/
theorem exists_feasible_p4_table1 :
    ∃ (eCenter fCenter : Fin table1NetworkParams.numUsers → ℝ)
      (aux : P4AuxVars table1NetworkParams.numUsers),
      IsFeasibleP4 table1NetworkParams (936 : ℝ) table1Rates eCenter fCenter aux table1Power := by
  have hfeas := exists_feasible_p2Tilde_table1.1
  have hsub1 : IsFeasibleSubproblem1 table1NetworkParams table1NetworkParams.pilotPower 10 35 95
      table1Xi 64 936 64 table1Rates table1Power :=
    ⟨hfeas.commonPower_nonneg, hfeas.privatePower_nonneg, hfeas.power_sum_le,
      hfeas.commonDEP_le, hfeas.privateDEP_le⟩
  exact exists_feasible_p4_of_subproblem1 table1NetworkParams_isValid
    (lt_trans (by norm_num) psi_table1_gt) hsub1
    (by norm_num [table1Power]) (fun _ ↦ by norm_num [table1Power])

/-- **Non-vacuity of `IsFeasibleSDMA` at moderate rate requirements**: when $\mathcal{R}_{\min} =
1/8 < 1$, `table1NetworkParams` with relaxed `minRate := 1 / 8` admits a feasible SDMA
allocation. -/
theorem exists_feasible_sdma_inhabited :
    let pRelax : NetworkParams := { table1NetworkParams with minRate := 1 / 8 }
    let xiRelax : Fin pRelax.numUsers → ℝ := fun _ ↦ 1 / 2
    ∃ x : ResourceAllocVars pRelax.numUsers,
      IsFeasibleSDMA pRelax pRelax.pilotPower 10 35 95 xiRelax x := by
  dsimp only
  let pRelax : NetworkParams := { table1NetworkParams with minRate := 1 / 8 }
  let xiRelax : Fin pRelax.numUsers → ℝ := fun _ ↦ 1 / 2
  let x : ResourceAllocVars pRelax.numUsers := {
    pilotCUs := 64, dataCUs := 936, numTx := 64,
    rates := { commonRate := 0, userCommonRate := fun _ ↦ 0, privateRate := fun _ ↦ 1 / 8 },
    power := { commonPower := 0, privatePower := fun _ ↦ 10 ^ 13 }
  }
  refine ⟨x, by norm_num [x], by norm_num [x], by norm_num [x], ?_,
    by norm_num [x], by norm_num [x], fun _ ↦ by norm_num [x], ?_,
    fun _ ↦ by norm_num [x, pRelax], ?_, fun _ ↦ by norm_num [x], fun _ ↦ by norm_num [x]⟩
  · have htot : totalChannelUses pRelax = 1000 := by
      rw [totalChannelUses_def, symbolDuration_def]
      norm_num [pRelax, table1NetworkParams]
    rw [htot]; norm_num [x]
  · intro u
    have hsinr_eq : p2PrivateSINR pRelax pRelax.pilotPower 10 35 95 xiRelax 64 64 x.power u =
        p2PrivateSINR table1NetworkParams table1NetworkParams.pilotPower 10 35 95
          table1Xi 64 64 table1Power u := rfl
    have h500 : ((936 : ℕ) : ℝ) = 936 := Nat.cast_ofNat
    dsimp only [x]
    rw [h500, hsinr_eq]
    exact privateDEP_table1_le u
  · simp only [x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [pRelax, table1NetworkParams]

/-- **Sharpness counterexample to primal local optimality in `Theorem 2` (`Eqs. (55)`–`(58)`)**:
on `table1NetworkParams`, there exist a feasible allocation $x_0$, an alternating sequence
`seq : JPRTAlternateSeq` satisfying `Eqs. (55)`–`(58)` whose objective converges to
`p2Objective ... x_0`, and an explicit feasible family $x_\delta$ ($0 < \delta < 1/16$)
arbitrarily close to $x_0$ (`commonRate`, `privateRate`, and `power` unchanged; `userCommonRate`
perturbed by $\pm\delta$) that achieves strictly higher total ETR
`p2Objective ... x_0 < p2Objective ... (x_δ)`. -/
theorem exists_jprtAlternateSeq_not_local_optimum :
    let x₀ : ResourceAllocVars table1NetworkParams.numUsers := {
      pilotCUs := 64, dataCUs := 936, numTx := 64,
      rates := {
        commonRate := 61 / 16,
        userCommonRate := fun u ↦ if (u : ℕ) = 0 then 30 / 16 else 31 / 16,
        privateRate := fun _ ↦ 1 / 8
      },
      power := table1Power
    }
    let xδ : ℝ → ResourceAllocVars table1NetworkParams.numUsers := fun δ ↦ {
      pilotCUs := 64, dataCUs := 936, numTx := 64,
      rates := {
        commonRate := 61 / 16,
        userCommonRate := fun u ↦ if (u : ℕ) = 0 then 30 / 16 + δ else 31 / 16 - δ,
        privateRate := fun _ ↦ 1 / 8
      },
      power := table1Power
    }
    (∃ seq : JPRTAlternateSeq table1NetworkParams table1NetworkParams.pilotPower 10 35 95
        table1Xi 64 936,
      seq.ratesSeq 0 = x₀.rates ∧ seq.powerSeq 0 = x₀.power ∧
      Tendsto seq.obj atTop
        (𝓝 (p2Objective table1NetworkParams table1NetworkParams.pilotPower 10 35 95
          table1Xi x₀))) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 16 →
      IsFeasibleP2Tilde table1NetworkParams table1NetworkParams.pilotPower 10 35 95
        table1Xi (xδ δ) ∧
      p2Objective table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi x₀ <
        p2Objective table1NetworkParams table1NetworkParams.pilotPower 10 35 95
          table1Xi (xδ δ)) := by
  dsimp only
  let u₀ : Fin table1NetworkParams.numUsers := ⟨0, by decide⟩
  let u₁ : Fin table1NetworkParams.numUsers := ⟨1, by decide⟩
  have hsum2 : ∀ g : Fin table1NetworkParams.numUsers → ℝ, (∑ u, g u) = g u₀ + g u₁ := fun g ↦ by
    change (∑ u : Fin 2, g u) = g (0 : Fin 2) + g (1 : Fin 2)
    exact Fin.sum_univ_two _
  let x₀ : ResourceAllocVars table1NetworkParams.numUsers := {
    pilotCUs := 64, dataCUs := 936, numTx := 64,
    rates := {
      commonRate := 61 / 16,
      userCommonRate := fun u ↦ if (u : ℕ) = 0 then 30 / 16 else 31 / 16,
      privateRate := fun _ ↦ 1 / 8
    },
    power := table1Power
  }
  let xδ : ℝ → ResourceAllocVars table1NetworkParams.numUsers := fun δ ↦ {
    pilotCUs := 64, dataCUs := 936, numTx := 64,
    rates := {
      commonRate := 61 / 16,
      userCommonRate := fun u ↦ if (u : ℕ) = 0 then 30 / 16 + δ else 31 / 16 - δ,
      privateRate := fun _ ↦ 1 / 8
    },
    power := table1Power
  }
  have hbase := exists_feasible_p2Tilde_table1
  have hU_card : Fintype.card (Fin table1NetworkParams.numUsers) = 2 := rfl
  have hdepC61 : ∀ u : Fin table1NetworkParams.numUsers,
      commonDEP (936 : ℝ) (p2CommonSINR table1NetworkParams table1NetworkParams.pilotPower
        10 35 95 table1Xi 64 64 table1Power u) (61 / 16) ≤ 1 / 100000 :=
    fun u ↦ commonDEP_table1_le (by norm_num) u
  have h500 : ((936 : ℕ) : ℝ) = 936 := Nat.cast_ofNat
  have hfeas_δ : ∀ δ : ℝ, 0 ≤ δ → δ < 1 / 16 →
      IsFeasibleP2Tilde table1NetworkParams table1NetworkParams.pilotPower 10 35 95
        table1Xi (xδ δ) := fun δ hδ0 hδ1 ↦ by
    rcases hbase with ⟨⟨h1, h2, h3, h4, h5, _, h7, _, _, _, _, h12, _, h14, h15⟩, h16, _⟩
    refine ⟨⟨h1, h2, h3, h4, h5, ?_, h7, by dsimp only [xδ]; norm_num, ?_, ?_, ?_,
      h12, ?_, h14, h15⟩, h16, ?_⟩
    · intro u; dsimp only [xδ]; rw [h500]; exact hdepC61 u
    · intro u
      have hgamma_pos : ∀ j : Fin table1NetworkParams.numRx, 0 < p2CommonSINR table1NetworkParams
          table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u j := fun _ ↦ by
        rw [p2CommonSINR_def]; linarith [(sinr_table1_gt u).1]
      have heps0 : (0 : ℝ) < table1NetworkParams.epsTh := by norm_num [table1NetworkParams]
      have heps1 : table1NetworkParams.epsTh < 1 := by norm_num [table1NetworkParams]
      dsimp only [xδ]
      rw [h500, ← commonDEP_le_iff_le_commonMaxRate (by norm_num [table1NetworkParams])
        (by norm_num) hgamma_pos heps0 heps1]
      exact hdepC61 u
    · rw [hsum2]; dsimp only [xδ, u₀, u₁]; simp; linarith
    · intro u; fin_cases u <;> (dsimp only [xδ, table1NetworkParams]; simp; linarith)
    · intro u; fin_cases u <;> (refine ⟨by dsimp only [xδ]; simp; linarith,
        by dsimp only [xδ]; norm_num⟩)
    · rw [hsum2]; dsimp only [xδ, u₀, u₁]; simp; linarith
  have hx₀_eq : x₀ = xδ 0 := by
    dsimp only [x₀, xδ]
    congr 1
    exact RateSplitVars.ext rfl (funext fun u ↦ by simp) rfl
  have hfeas0 : IsFeasibleP2Tilde table1NetworkParams table1NetworkParams.pilotPower 10 35 95
      table1Xi x₀ := by
    rw [hx₀_eq]; exact hfeas_δ 0 le_rfl (by norm_num)
  refine ⟨?_, ?_⟩
  · let seq : JPRTAlternateSeq table1NetworkParams table1NetworkParams.pilotPower 10 35 95
        table1Xi 64 936 := {
      ratesSeq := fun _ ↦ x₀.rates,
      powerSeq := fun _ ↦ x₀.power,
      feasible := fun _ ↦ hfeas0,
      rate_step_nondec := fun _ ↦ le_rfl,
      power_step_nondec := fun _ ↦ le_rfl
    }
    refine ⟨seq, rfl, rfl, ?_⟩
    have hobj_const : seq.obj = fun _ ↦
        p2Objective table1NetworkParams table1NetworkParams.pilotPower 10 35 95
          table1Xi x₀ := rfl
    rw [hobj_const]
    exact tendsto_const_nhds
  · intro δ hδ0 hδ1
    refine ⟨hfeas_δ δ hδ0.le hδ1, ?_⟩
    have hkap_lt : largeScaleFading table1NetworkParams u₁ <
        largeScaleFading table1NetworkParams u₀ := by
      rw [largeScaleFading_def, largeScaleFading_def]
      have hd0 : table1NetworkParams.userDistances u₀ = 45 := rfl
      have hd1 : table1NetworkParams.userDistances u₁ = 75 := rfl
      have hlam : table1NetworkParams.wavelength = 3 / 20 := rfl
      rw [hd0, hd1, hlam]
      have hpi : 0 < Real.pi := Real.pi_pos
      refine sq_lt_sq.mpr ?_
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    set psi := p2Psi table1NetworkParams table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64
    have hpsi : 0 < psi := lt_trans (by norm_num) psi_table1_gt
    have hk0 : 0 < largeScaleFading table1NetworkParams u₀ :=
      largeScaleFading_pos table1NetworkParams_isValid u₀
    have hk1 : 0 < largeScaleFading table1NetworkParams u₁ :=
      largeScaleFading_pos table1NetworkParams_isValid u₁
    have hsumP : (∑ k : Fin table1NetworkParams.numUsers, table1Power.privatePower k) =
        2 * 10 ^ 13 := by
      simp only [table1Power, Finset.sum_const, Finset.card_univ, hU_card, nsmul_eq_mul]
      norm_num
    have hsinr1_pos : 0 < closedFormCommonSINR table1Power.commonPower table1Power.privatePower
        (largeScaleFading table1NetworkParams u₁) psi := by
      rw [closedFormCommonSINR_def]
      have hp0 : ∀ k, 0 ≤ table1Power.privatePower k := fun _ ↦ by norm_num [table1Power]
      have hsum_nn : 0 ≤ ∑ k, table1Power.privatePower k := Finset.sum_nonneg fun k _ ↦ hp0 k
      dsimp only [table1Power]; positivity
    have hsinr0_pos : 0 < closedFormCommonSINR table1Power.commonPower table1Power.privatePower
        (largeScaleFading table1NetworkParams u₀) psi := by
      rw [closedFormCommonSINR_def]
      have hp0 : ∀ k, 0 ≤ table1Power.privatePower k := fun _ ↦ by norm_num [table1Power]
      have hsum_nn : 0 ≤ ∑ k, table1Power.privatePower k := Finset.sum_nonneg fun k _ ↦ hp0 k
      dsimp only [table1Power]; positivity
    have hsinr_lt : closedFormCommonSINR table1Power.commonPower table1Power.privatePower
        (largeScaleFading table1NetworkParams u₁) psi <
        closedFormCommonSINR table1Power.commonPower table1Power.privatePower
          (largeScaleFading table1NetworkParams u₀) psi := by
      rw [closedFormCommonSINR_def, closedFormCommonSINR_def, hsumP]
      dsimp only [table1Power]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdep_lt : commonDEP (936 : ℝ) (p2CommonSINR table1NetworkParams
        table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u₀) (61 / 16) <
        commonDEP (936 : ℝ) (p2CommonSINR table1NetworkParams
          table1NetworkParams.pilotPower 10 35 95 table1Xi 64 64 table1Power u₁) (61 / 16) := by
      rw [commonDEP_def, commonDEP_def]
      exact InformationTheory.strictAntiOn_fblDecodingError_const_snr
        table1NetworkParams_isValid.2.1 (by norm_num) (by norm_num)
        hsinr1_pos hsinr0_pos hsinr_lt
    rw [p2Objective_def, p2Objective_def, totalETR_def, totalETR_def]
    rw [hsum2, hsum2]
    dsimp only [x₀, xδ]
    rw [h500, commonETR_def, commonETR_def, commonETR_def, commonETR_def]
    simp only [u₀, u₁]
    norm_num
    nlinarith

end MultipleAccessComparison

end Papers.arxiv_2402_16027

end
