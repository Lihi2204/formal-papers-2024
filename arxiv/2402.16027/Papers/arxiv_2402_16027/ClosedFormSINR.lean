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

public import PaperLib.Probability.Distributions.WickComplex
public import Papers.arxiv_2402_16027.ChannelExpectations
public import Papers.arxiv_2402_16027.SystemModel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form RSMA SINRs and Rayleigh Matched-Filter Second Moments

This module formalizes the closed-form rate-splitting multiple access (RSMA)
signal-to-interference-plus-noise ratios (SINRs), high-SINR interference-limited approximations,
product-space complex-symbol variance factorization on `SystemModel` SINRs, and exact Rayleigh
fading / pilot-noise fourth-order Gaussian moment calculations (`Theorem 1`) for RSMA-assisted
massive-MIMO xURLLC networks (`arXiv:2402.16027v1`).

## Main declarations

- **Effective channel-precoder gain and closed-form SINRs**:
  `Papers.arxiv_2402_16027.psiFactor`, `Papers.arxiv_2402_16027.psiFactor_def`,
  `Papers.arxiv_2402_16027.psiFactor_nonneg`, `Papers.arxiv_2402_16027.psiFactor_pos`,
  `Papers.arxiv_2402_16027.closedFormCommonSINR`,
  `Papers.arxiv_2402_16027.closedFormPrivateSINR`,
  `Papers.arxiv_2402_16027.closedFormPrivateSINRFailedSIC`,
  `Papers.arxiv_2402_16027.approxCommonSINR`, `Papers.arxiv_2402_16027.approxPrivateSINR`,
  `Papers.arxiv_2402_16027.approxPrivateSINRFailedSIC` (and `_def` lemmas),
  `Papers.arxiv_2402_16027.IsCircularUnitVarSymbol`,
  `Papers.arxiv_2402_16027.complexVar_prod_circularSymbol`,
  `Papers.arxiv_2402_16027.commonSINR_prod_circularSymbol`,
  `Papers.arxiv_2402_16027.privateSINR_prod_circularSymbol`,
  `Papers.arxiv_2402_16027.privateSINRFailedSIC_prod_circularSymbol`,
  `Papers.arxiv_2402_16027.theorem1_closedFormSINR_of_effectiveGain`,
  `Papers.arxiv_2402_16027.tendsto_closedFormCommonSINR_atTop`,
  `Papers.arxiv_2402_16027.tendsto_closedFormPrivateSINR_atTop`,
  `Papers.arxiv_2402_16027.tendsto_closedFormPrivateSINRFailedSIC_atTop`.
- **Rayleigh channel second moment, ZF precoder connection, and sharpness witnesses**:
  `Papers.arxiv_2402_16027.rayleighChannelGain`,
  `Papers.arxiv_2402_16027.rayleighMMSEEstimate`,
  `Papers.arxiv_2402_16027.commonPrecoderInner`,
  `Papers.arxiv_2402_16027.rayleighCommonGain`,
  `Papers.arxiv_2402_16027.commonPrecoder_rayleigh_secondMoment`,
  `Papers.arxiv_2402_16027.commonPrecoder_rayleigh_signalVar`,
  `Papers.arxiv_2402_16027.zfPrecoder_exact_csi_privateSINR`,
  `Papers.arxiv_2402_16027.exists_rayleighCommonGain_ne_eq32`,
  `Papers.arxiv_2402_16027.exists_zfPrecoder_cross_talk_zero_vs_eq37`,
  `Papers.arxiv_2402_16027.witness_theorem1_sinr_two_users`.

## Source correspondence

From `arXiv_RSMA_mMIMO_xURLLC.tex` (`arXiv:2402.16027v1`):

- **Section III-B, Theorem 1 (`\label{theo1}`, `Eqs. (28a)`–`(28c)`, `(30)`–`(37)`)**:
  - Product-measure SINR factorization and closed-form SINRs (`Eqs. (14)`–`(16)`,
    `(28a)`–`(28c)`, `(35)`–`(37)`): `IsCircularUnitVarSymbol`,
    `complexVar_prod_circularSymbol`, `commonSINR_prod_circularSymbol`,
    `privateSINR_prod_circularSymbol`, `privateSINRFailedSIC_prod_circularSymbol`,
    `psiFactor`, `closedFormCommonSINR`, `closedFormPrivateSINR`,
    `closedFormPrivateSINRFailedSIC`, `approxCommonSINR`, `approxPrivateSINR`,
    `approxPrivateSINRFailedSIC`, `theorem1_closedFormSINR_of_effectiveGain`,
    `tendsto_closedFormCommonSINR_atTop`, `tendsto_closedFormPrivateSINR_atTop`,
    `tendsto_closedFormPrivateSINRFailedSIC_atTop`.
  - Matched-filter common precoder second moment and ZF private precoder connection
    (`Eqs. (6)`, `(8)`, `(10)`, `(30)`): `rayleighChannelGain`, `rayleighMMSEEstimate`,
    `commonPrecoderInner`, `rayleighCommonGain`, `commonPrecoder_rayleigh_secondMoment`,
    `commonPrecoder_rayleigh_signalVar`, `zfPrecoder_exact_csi_privateSINR`.

## Formalization Notes

1. **Section III-B, Theorem 1 (`\label{theo1}`, `Eqs. (28a)`–`(28c)`, `(31)`–`(37)`,
   `arXiv:2402.16027v1`)**:
   - In `Eqs. (31)`–`(36)`, the derivation treats zero-mean cross-user and cross-antenna Gaussian
     products as having nonzero expectation (`Eqs. (33b)` and `(34b)`), producing cross-user
     $\xi_k \xi_v$ terms (with index slip $v \neq u$ for $v \neq k$ and $\widetilde{\Pi}_2$ in
     place of $\widetilde{\Pi}_1$ in `Eq. (36)`). Under independent zero-mean Gaussian fading and
     pilot noise, `commonPrecoder_rayleigh_secondMoment` and `commonPrecoder_rayleigh_signalVar`
     prove via Wick's theorem on `ProbabilityTheory.stdRealGaussianPi` and `commonPrecoder` that
     all cross-user terms vanish identically and the self-user term $k = u$ carries a coherent
     $N_T(N_T + 1)$ fourth-moment factor (`exists_rayleighCommonGain_ne_eq32`).
   - In `Eq. (37)`, $\sum_{k=1}^U \mathrm{Var}[\sqrt{\rho_{p,k}}\mathbf{g}_u^{(j)}\mathbf{w}_{p,k}
     s_{p,k}] = \kappa_u \Psi \sum_{k=1}^U \rho_{p,k}$ attributes the matched-filter common-precoder
     gain $\kappa_u \Psi$ to every ZF private precoder $\mathbf{w}_{p,k}$ (`Eq. (8)`), whereas
     whereas `zfPrecoderMatrix` is independent of $\xi$ and $\Psi$ and annihilates cross-user
     interference under exact CSI (`zfPrecoder_exact_csi_privateSINR`,
     `exists_zfPrecoder_cross_talk_zero_vs_eq37`).
   - Under the effective-channel-gain model $\mathbb{E}[\|\mathbf{g}_u^{(j)}\mathbf{w}_c\|^2] =
     \kappa_u \Psi$ and $\mathbb{E}[\|\mathbf{g}_u^{(j)}\mathbf{w}_{p,k}\|^2] = \kappa_u \Psi$,
     `theorem1_closedFormSINR_of_effectiveGain` derives `Eqs. (28a)`–`(28c)` directly from
     `commonSINR`, `privateSINR`, and `privateSINRFailedSIC`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Filter Matrix Topology

namespace Papers.arxiv_2402_16027

/-! ### 1. Closed-Form RSMA SINRs and High-SINR Limits -/

section ClosedFormSINRs

/-- Effective channel-precoder gain factor `Ψ` expressed in terms of the annular expectations
`Π̃₁, …, Π̃₅` (with corrected inner sum `v ≠ k`). -/
def psiFactor (N_T : ℕ) (hBar a lam hTilde R_min R_max : ℝ) {U : ℕ} (xi : Fin U → ℝ) : ℝ :=
  let pi1 := piTilde1 lam hTilde a R_min R_max
  let pi2 := piTilde2 lam hTilde a R_min R_max
  let pi3 := piTilde3 lam hTilde a R_min R_max
  let pi4 := piTilde4 lam hTilde a R_min R_max
  let pi5 := piTilde5 lam hTilde a R_min R_max
  (N_T : ℝ) * hBar ^ 2 * a *
    ((∑ k : Fin U, xi k ^ 2) *
        (hBar ^ 2 * a * (pi3 + ((N_T : ℝ) - 1) * pi4) + (N_T : ℝ) * pi2) +
      (∑ k : Fin U, ∑ v ∈ Finset.univ.erase k, xi k * xi v) *
        (hBar ^ 2 * a * (pi1 ^ 2 + ((N_T : ℝ) - 1) * pi5 ^ 2) + (N_T : ℝ) * pi1 ^ 2))

theorem psiFactor_def (N_T : ℕ) (hBar a lam hTilde R_min R_max : ℝ) {U : ℕ} (xi : Fin U → ℝ) :
    psiFactor N_T hBar a lam hTilde R_min R_max xi =
      let pi1 := piTilde1 lam hTilde a R_min R_max
      let pi2 := piTilde2 lam hTilde a R_min R_max
      let pi3 := piTilde3 lam hTilde a R_min R_max
      let pi4 := piTilde4 lam hTilde a R_min R_max
      let pi5 := piTilde5 lam hTilde a R_min R_max
      (N_T : ℝ) * hBar ^ 2 * a *
        ((∑ k : Fin U, xi k ^ 2) *
            (hBar ^ 2 * a * (pi3 + ((N_T : ℝ) - 1) * pi4) + (N_T : ℝ) * pi2) +
          (∑ k : Fin U, ∑ v ∈ Finset.univ.erase k, xi k * xi v) *
            (hBar ^ 2 * a * (pi1 ^ 2 + ((N_T : ℝ) - 1) * pi5 ^ 2) + (N_T : ℝ) * pi1 ^ 2)) := rfl

/-- Nonnegativity of `psiFactor` for `1 ≤ N_T`, `0 ≤ a`, and nonnegative weights `xi`. -/
theorem psiFactor_nonneg {N_T : ℕ} (hNT : 1 ≤ N_T) (hBar : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (lam hTilde R_min R_max : ℝ) {U : ℕ} {xi : Fin U → ℝ} (hxi : ∀ k, 0 ≤ xi k) :
    0 ≤ psiFactor N_T hBar a lam hTilde R_min R_max xi := by
  rw [psiFactor_def]; dsimp only
  have hNT1 : (0 : ℝ) ≤ (N_T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N_T : ℝ) := by exact_mod_cast hNT
    linarith
  have hden : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ 1 + a * pathLossAtRadius lam hTilde ‖x‖ :=
    fun x ↦ add_nonneg zero_le_one (mul_nonneg ha (pathLossAtRadius_nonneg _ _ _))
  have hpi1 : 0 ≤ piTilde1 lam hTilde a R_min R_max :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpi2 : 0 ≤ piTilde2 lam hTilde a R_min R_max :=
    integral_nonneg fun x ↦ div_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (hden x)
  have hpi3 : 0 ≤ piTilde3 lam hTilde a R_min R_max :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (sq_nonneg _) 3) (sq_nonneg _)
  have hpi4 : 0 ≤ piTilde4 lam hTilde a R_min R_max :=
    integral_nonneg fun x ↦ div_nonneg (pow_nonneg (sq_nonneg _) 4) (sq_nonneg _)
  have hpi5 : 0 ≤ piTilde5 lam hTilde a R_min R_max :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hden x)
  have hsum1 : 0 ≤ ∑ k : Fin U, xi k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hsum2 : 0 ≤ ∑ k : Fin U, ∑ v ∈ Finset.univ.erase k, xi k * xi v :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hxi k) (hxi v)
  positivity

/-- Strict positivity of `psiFactor` under positive physical parameters and at least one nonzero
combining weight `xi k₀ > 0`. -/
theorem psiFactor_pos {N_T : ℕ} (hNT : 1 ≤ N_T) {hBar a lam R_min R_max : ℝ} (hTilde : ℝ)
    (hhBar : hBar ≠ 0) (ha : 0 < a) (hlam : 0 < lam) (hmin : 0 < R_min) (hlt : R_min < R_max)
    {U : ℕ} {xi : Fin U → ℝ} (hxi : ∀ k, 0 ≤ xi k) (hxi_pos : ∃ k₀, 0 < xi k₀) :
    0 < psiFactor N_T hBar a lam hTilde R_min R_max xi := by
  rw [psiFactor_def]; dsimp only
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := by exact_mod_cast (by omega : 0 < N_T)
  have hNT1 : (0 : ℝ) ≤ (N_T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N_T : ℝ) := by exact_mod_cast hNT
    linarith
  have hpi1_pos : 0 < piTilde1 lam hTilde a R_min R_max := piTilde1_pos hlam ha.le hmin hlt
  have hpi2_pos : 0 < piTilde2 lam hTilde a R_min R_max := piTilde2_pos hlam ha.le hmin hlt
  have hpi3_pos : 0 < piTilde3 lam hTilde a R_min R_max := piTilde3_pos hlam ha.le hmin hlt
  have hpi4_pos : 0 < piTilde4 lam hTilde a R_min R_max := piTilde4_pos hlam ha.le hmin hlt
  have hpi5_pos : 0 < piTilde5 lam hTilde a R_min R_max := piTilde5_pos hlam ha.le hmin hlt
  obtain ⟨k₀, hk₀⟩ := hxi_pos
  have hsum1 : 0 < ∑ k : Fin U, xi k ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos hk₀⟩
  have hsum2 : 0 ≤ ∑ k : Fin U, ∑ v ∈ Finset.univ.erase k, xi k * xi v :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hxi k) (hxi v)
  have hhBar_sq : 0 < hBar ^ 2 := sq_pos_of_ne_zero hhBar
  positivity

/-- Closed-form common-stream SINR `Γ_{c,u}`. -/
def closedFormCommonSINR {U : ℕ} (rho_c : ℝ) (rho_p : Fin U → ℝ) (kappa_u psi : ℝ) : ℝ :=
  (rho_c * kappa_u * psi) / (kappa_u * psi * (∑ k : Fin U, rho_p k) + 1)

theorem closedFormCommonSINR_def {U : ℕ} (rho_c : ℝ) (rho_p : Fin U → ℝ) (kappa_u psi : ℝ) :
    closedFormCommonSINR rho_c rho_p kappa_u psi =
      (rho_c * kappa_u * psi) / (kappa_u * psi * (∑ k : Fin U, rho_p k) + 1) := rfl

/-- Closed-form private-stream SINR `Γ_{p,u}` under successful SIC. -/
def closedFormPrivateSINR {U : ℕ} (u : Fin U) (rho_p : Fin U → ℝ) (kappa_u psi : ℝ) : ℝ :=
  (rho_p u * kappa_u * psi) / (kappa_u * psi * (∑ k ∈ Finset.univ.erase u, rho_p k) + 1)

theorem closedFormPrivateSINR_def {U : ℕ} (u : Fin U) (rho_p : Fin U → ℝ) (kappa_u psi : ℝ) :
    closedFormPrivateSINR u rho_p kappa_u psi =
      (rho_p u * kappa_u * psi) / (kappa_u * psi * (∑ k ∈ Finset.univ.erase u, rho_p k) + 1) := rfl

/-- Closed-form private-stream SINR `Γ̂_{p,u}` under failed SIC. -/
def closedFormPrivateSINRFailedSIC {U : ℕ} (u : Fin U) (rho_c : ℝ) (rho_p : Fin U → ℝ)
    (kappa_u psi : ℝ) : ℝ :=
  (rho_p u * kappa_u * psi) /
    (kappa_u * psi * (∑ k ∈ Finset.univ.erase u, rho_p k) + rho_c * kappa_u * psi + 1)

theorem closedFormPrivateSINRFailedSIC_def {U : ℕ} (u : Fin U) (rho_c : ℝ) (rho_p : Fin U → ℝ)
    (kappa_u psi : ℝ) : closedFormPrivateSINRFailedSIC u rho_c rho_p kappa_u psi =
    (rho_p u * kappa_u * psi) /
      (kappa_u * psi * (∑ k ∈ Finset.univ.erase u, rho_p k) + rho_c * kappa_u * psi + 1) := rfl

/-- High-SINR interference-limited approximation of the common-stream SINR. -/
def approxCommonSINR {U : ℕ} (rho_c : ℝ) (rho_p : Fin U → ℝ) : ℝ :=
  rho_c / (∑ k : Fin U, rho_p k)

theorem approxCommonSINR_def {U : ℕ} (rho_c : ℝ) (rho_p : Fin U → ℝ) :
    approxCommonSINR rho_c rho_p = rho_c / (∑ k : Fin U, rho_p k) := rfl

/-- High-SINR interference-limited approximation of the private-stream SINR. -/
def approxPrivateSINR {U : ℕ} (u : Fin U) (rho_p : Fin U → ℝ) : ℝ :=
  rho_p u / (∑ k ∈ Finset.univ.erase u, rho_p k)

theorem approxPrivateSINR_def {U : ℕ} (u : Fin U) (rho_p : Fin U → ℝ) :
    approxPrivateSINR u rho_p = rho_p u / (∑ k ∈ Finset.univ.erase u, rho_p k) := rfl

/-- High-SINR interference-limited approximation of the failed-SIC private-stream SINR. -/
def approxPrivateSINRFailedSIC {U : ℕ} (u : Fin U) (rho_c : ℝ) (rho_p : Fin U → ℝ) : ℝ :=
  rho_p u / ((∑ k ∈ Finset.univ.erase u, rho_p k) + rho_c)

theorem approxPrivateSINRFailedSIC_def {U : ℕ} (u : Fin U) (rho_c : ℝ) (rho_p : Fin U → ℝ) :
    approxPrivateSINRFailedSIC u rho_c rho_p =
      rho_p u / ((∑ k ∈ Finset.univ.erase u, rho_p k) + rho_c) := rfl

/-- Circularly symmetric zero-mean unit-variance complex data symbol on a probability space
$(\Omega_{\mathrm{sym}}, P_{\mathrm{sym}})$: $\mathbb{E}[\mathrm{Re}(s)] =
\mathbb{E}[\mathrm{Im}(s)] = 0$, $\mathrm{Var}(\mathrm{Re}(s)) =
\mathrm{Var}(\mathrm{Im}(s)) = 1/2$, and $\mathrm{Cov}(\mathrm{Re}(s),
\mathrm{Im}(s)) = 0$. -/
def IsCircularUnitVarSymbol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Ω → ℂ) : Prop :=
  MemLp (fun ω ↦ (s ω).re) 2 P ∧
    MemLp (fun ω ↦ (s ω).im) 2 P ∧
    (∫ ω, (s ω).re ∂P = 0) ∧
    (∫ ω, (s ω).im ∂P = 0) ∧
    variance (fun ω ↦ (s ω).re) P = 1 / 2 ∧
    variance (fun ω ↦ (s ω).im) P = 1 / 2 ∧
    covariance (fun ω ↦ (s ω).re) (fun ω ↦ (s ω).im) P = 0

/-- Defining predicate for `IsCircularUnitVarSymbol`. -/
theorem isCircularUnitVarSymbol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Ω → ℂ) :
    IsCircularUnitVarSymbol P s ↔
      MemLp (fun ω ↦ (s ω).re) 2 P ∧
        MemLp (fun ω ↦ (s ω).im) 2 P ∧
        (∫ ω, (s ω).re ∂P = 0) ∧
        (∫ ω, (s ω).im ∂P = 0) ∧
        variance (fun ω ↦ (s ω).re) P = 1 / 2 ∧
        variance (fun ω ↦ (s ω).im) P = 1 / 2 ∧
        covariance (fun ω ↦ (s ω).re) (fun ω ↦ (s ω).im) P = 0 :=
  Iff.rfl

private lemma memLp_prod_mul_of_memLp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) {f : Ω₁ → ℝ} {g : Ω₂ → ℝ}
    (hf : MemLp f 2 P₁) (hg : MemLp g 2 P₂) :
    MemLp (fun ω : Ω₁ × Ω₂ ↦ f ω.1 * g ω.2) 2 (P₁.prod P₂) := by
  refine (memLp_two_iff_integrable_sq
    ((hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd))).2 ?_
  have hsq : (fun x : Ω₁ × Ω₂ ↦ ((fun z : Ω₁ × Ω₂ ↦ f z.1) *
      fun z : Ω₁ × Ω₂ ↦ g z.2) x ^ 2) = fun ω ↦ f ω.1 ^ 2 * g ω.2 ^ 2 := by
    ext ω; dsimp only [Pi.mul_apply]; ring
  rw [hsq]
  exact hf.integrable_sq.mul_prod hg.integrable_sq

/-- **Product-space complex variance factorization**: when channel/precoder gain $Z(\omega_1)$ is
independent of a circularly symmetric zero-mean unit-variance symbol $s(\omega_2)$ on
$P_{\mathrm{chan}} \otimes P_{\mathrm{sym}}$, $\mathrm{Var}(\sqrt{c}\,Z\,s) =
c\,\mathbb{E}[\|Z\|^2]$ for $c \ge 0$. -/
theorem complexVar_prod_circularSymbol {Ω_chan Ω_sym : Type*}
    [MeasurableSpace Ω_chan] [MeasurableSpace Ω_sym]
    (P_chan : Measure Ω_chan) (P_sym : Measure Ω_sym)
    [IsProbabilityMeasure P_chan] [IsProbabilityMeasure P_sym]
    {c : ℝ} (hc : 0 ≤ c) {Z : Ω_chan → ℂ}
    (hZ_re : MemLp (fun ω ↦ (Z ω).re) 2 P_chan)
    (hZ_im : MemLp (fun ω ↦ (Z ω).im) 2 P_chan)
    {s : Ω_sym → ℂ} (hs : IsCircularUnitVarSymbol P_sym s) :
    complexVar (P_chan.prod P_sym)
      (fun ω ↦ ((Real.sqrt c : ℝ) : ℂ) * Z ω.1 * s ω.2) =
      c * ∫ ω₁, ‖Z ω₁‖ ^ 2 ∂P_chan := by
  rcases hs with ⟨hU_lp, hV_lp, hU_mean, hV_mean, hU_var, hV_var, hUV_cov⟩
  set P := P_chan.prod P_sym
  let A : Ω_chan → ℝ := fun ω₁ ↦ Real.sqrt c * (Z ω₁).re
  let B : Ω_chan → ℝ := fun ω₁ ↦ Real.sqrt c * (Z ω₁).im
  let U : Ω_sym → ℝ := fun ω₂ ↦ (s ω₂).re
  let V : Ω_sym → ℝ := fun ω₂ ↦ (s ω₂).im
  have hA_lp : MemLp A 2 P_chan := hZ_re.const_mul (Real.sqrt c)
  have hB_lp : MemLp B 2 P_chan := hZ_im.const_mul (Real.sqrt c)
  have hAU_lp : MemLp (fun ω : Ω_chan × Ω_sym ↦ A ω.1 * U ω.2) 2 P :=
    memLp_prod_mul_of_memLp P_chan P_sym hA_lp hU_lp
  have hBV_lp : MemLp (fun ω : Ω_chan × Ω_sym ↦ B ω.1 * V ω.2) 2 P :=
    memLp_prod_mul_of_memLp P_chan P_sym hB_lp hV_lp
  have hAV_lp : MemLp (fun ω : Ω_chan × Ω_sym ↦ A ω.1 * V ω.2) 2 P :=
    memLp_prod_mul_of_memLp P_chan P_sym hA_lp hV_lp
  have hBU_lp : MemLp (fun ω : Ω_chan × Ω_sym ↦ B ω.1 * U ω.2) 2 P :=
    memLp_prod_mul_of_memLp P_chan P_sym hB_lp hU_lp
  have hre_eq : (fun ω : Ω_chan × Ω_sym ↦
      (((Real.sqrt c : ℝ) : ℂ) * Z ω.1 * s ω.2).re) =
      fun ω ↦ A ω.1 * U ω.2 - B ω.1 * V ω.2 := by
    ext ω
    simp [A, B, U, V, Complex.mul_re]
  have him_eq : (fun ω : Ω_chan × Ω_sym ↦
      (((Real.sqrt c : ℝ) : ℂ) * Z ω.1 * s ω.2).im) =
      fun ω ↦ A ω.1 * V ω.2 + B ω.1 * U ω.2 := by
    ext ω
    simp [A, B, U, V, Complex.mul_im]
  have hU_sq : ∫ ω₂, U ω₂ ^ 2 ∂P_sym = 1 / 2 := by
    have h := variance_eq_sub hU_lp
    change variance U P_sym = (∫ ω₂, U ω₂ ^ 2 ∂P_sym) - (∫ ω₂, U ω₂ ∂P_sym) ^ 2 at h
    rw [hU_var, hU_mean] at h
    linarith
  have hV_sq : ∫ ω₂, V ω₂ ^ 2 ∂P_sym = 1 / 2 := by
    have h := variance_eq_sub hV_lp
    change variance V P_sym = (∫ ω₂, V ω₂ ^ 2 ∂P_sym) - (∫ ω₂, V ω₂ ∂P_sym) ^ 2 at h
    rw [hV_var, hV_mean] at h
    linarith
  have hUV_int : ∫ ω₂, U ω₂ * V ω₂ ∂P_sym = 0 := by
    have h := covariance_eq_sub hU_lp hV_lp
    change covariance U V P_sym =
      (∫ ω₂, U ω₂ * V ω₂ ∂P_sym) - (∫ ω₂, U ω₂ ∂P_sym) * (∫ ω₂, V ω₂ ∂P_sym) at h
    rw [hUV_cov, hU_mean, hV_mean] at h
    linarith
  have hAB_int : Integrable (fun ω₁ ↦ A ω₁ * B ω₁) P_chan := hA_lp.integrable_mul hB_lp
  have hUV_int_meas : Integrable (fun ω₂ ↦ U ω₂ * V ω₂) P_sym := hU_lp.integrable_mul hV_lp
  have hmean_re : ∫ ω, (A ω.1 * U ω.2 - B ω.1 * V ω.2) ∂P = 0 := by
    rw [integral_sub (hAU_lp.integrable (by norm_num)) (hBV_lp.integrable (by norm_num)),
      integral_prod_mul A U, integral_prod_mul B V, hU_mean, hV_mean]
    ring
  have hmean_im : ∫ ω, (A ω.1 * V ω.2 + B ω.1 * U ω.2) ∂P = 0 := by
    rw [integral_add (hAV_lp.integrable (by norm_num)) (hBU_lp.integrable (by norm_num)),
      integral_prod_mul A V, integral_prod_mul B U, hV_mean, hU_mean]
    ring
  have hsq_re : ∫ ω, (A ω.1 * U ω.2 - B ω.1 * V ω.2) ^ 2 ∂P =
      (1 / 2) * ((∫ ω₁, A ω₁ ^ 2 ∂P_chan) + (∫ ω₁, B ω₁ ^ 2 ∂P_chan)) := by
    have hexp : (fun ω : Ω_chan × Ω_sym ↦ (A ω.1 * U ω.2 - B ω.1 * V ω.2) ^ 2) =
        fun ω ↦ (A ω.1 ^ 2 * U ω.2 ^ 2 - 2 * ((A ω.1 * B ω.1) * (U ω.2 * V ω.2))) +
          B ω.1 ^ 2 * V ω.2 ^ 2 := by
      ext ω; ring
    have h1 : Integrable (fun ω : Ω_chan × Ω_sym ↦ A ω.1 ^ 2 * U ω.2 ^ 2) P :=
      hA_lp.integrable_sq.mul_prod hU_lp.integrable_sq
    have h2 : Integrable (fun ω : Ω_chan × Ω_sym ↦ (A ω.1 * B ω.1) * (U ω.2 * V ω.2)) P :=
      hAB_int.mul_prod hUV_int_meas
    have h12 : Integrable (fun ω : Ω_chan × Ω_sym ↦
        A ω.1 ^ 2 * U ω.2 ^ 2 - 2 * ((A ω.1 * B ω.1) * (U ω.2 * V ω.2))) P :=
      h1.sub (h2.const_mul 2)
    have h3 : Integrable (fun ω : Ω_chan × Ω_sym ↦ B ω.1 ^ 2 * V ω.2 ^ 2) P :=
      hB_lp.integrable_sq.mul_prod hV_lp.integrable_sq
    rw [hexp, integral_add h12 h3,
      integral_sub h1 (h2.const_mul 2), integral_const_mul,
      integral_prod_mul (fun ω₁ ↦ A ω₁ ^ 2) (fun ω₂ ↦ U ω₂ ^ 2),
      integral_prod_mul (fun ω₁ ↦ A ω₁ * B ω₁) (fun ω₂ ↦ U ω₂ * V ω₂),
      integral_prod_mul (fun ω₁ ↦ B ω₁ ^ 2) (fun ω₂ ↦ V ω₂ ^ 2),
      hU_sq, hUV_int, hV_sq]
    ring
  have hsq_im : ∫ ω, (A ω.1 * V ω.2 + B ω.1 * U ω.2) ^ 2 ∂P =
      (1 / 2) * ((∫ ω₁, A ω₁ ^ 2 ∂P_chan) + (∫ ω₁, B ω₁ ^ 2 ∂P_chan)) := by
    have hexp : (fun ω : Ω_chan × Ω_sym ↦ (A ω.1 * V ω.2 + B ω.1 * U ω.2) ^ 2) =
        fun ω ↦ (A ω.1 ^ 2 * V ω.2 ^ 2 + 2 * ((A ω.1 * B ω.1) * (U ω.2 * V ω.2))) +
          B ω.1 ^ 2 * U ω.2 ^ 2 := by
      ext ω; ring
    have h1 : Integrable (fun ω : Ω_chan × Ω_sym ↦ A ω.1 ^ 2 * V ω.2 ^ 2) P :=
      hA_lp.integrable_sq.mul_prod hV_lp.integrable_sq
    have h2 : Integrable (fun ω : Ω_chan × Ω_sym ↦ (A ω.1 * B ω.1) * (U ω.2 * V ω.2)) P :=
      hAB_int.mul_prod hUV_int_meas
    have h12 : Integrable (fun ω : Ω_chan × Ω_sym ↦
        A ω.1 ^ 2 * V ω.2 ^ 2 + 2 * ((A ω.1 * B ω.1) * (U ω.2 * V ω.2))) P :=
      h1.add (h2.const_mul 2)
    have h3 : Integrable (fun ω : Ω_chan × Ω_sym ↦ B ω.1 ^ 2 * U ω.2 ^ 2) P :=
      hB_lp.integrable_sq.mul_prod hU_lp.integrable_sq
    rw [hexp, integral_add h12 h3,
      integral_add h1 (h2.const_mul 2), integral_const_mul,
      integral_prod_mul (fun ω₁ ↦ A ω₁ ^ 2) (fun ω₂ ↦ V ω₂ ^ 2),
      integral_prod_mul (fun ω₁ ↦ A ω₁ * B ω₁) (fun ω₂ ↦ U ω₂ * V ω₂),
      integral_prod_mul (fun ω₁ ↦ B ω₁ ^ 2) (fun ω₂ ↦ U ω₂ ^ 2),
      hV_sq, hUV_int, hU_sq]
    ring
  have hre_lp : MemLp (fun ω : Ω_chan × Ω_sym ↦ A ω.1 * U ω.2 - B ω.1 * V ω.2) 2 P :=
    hAU_lp.sub hBV_lp
  have him_lp : MemLp (fun ω : Ω_chan × Ω_sym ↦ A ω.1 * V ω.2 + B ω.1 * U ω.2) 2 P :=
    hAV_lp.add hBU_lp
  have hvar_re : variance (fun ω ↦ A ω.1 * U ω.2 - B ω.1 * V ω.2) P =
      (1 / 2) * ((∫ ω₁, A ω₁ ^ 2 ∂P_chan) + (∫ ω₁, B ω₁ ^ 2 ∂P_chan)) := by
    have hv := variance_eq_sub hre_lp
    change variance (fun ω ↦ A ω.1 * U ω.2 - B ω.1 * V ω.2) P =
      (∫ ω, (A ω.1 * U ω.2 - B ω.1 * V ω.2) ^ 2 ∂P) -
        (∫ ω, (A ω.1 * U ω.2 - B ω.1 * V ω.2) ∂P) ^ 2 at hv
    rw [hv, hsq_re, hmean_re]
    ring
  have hvar_im : variance (fun ω ↦ A ω.1 * V ω.2 + B ω.1 * U ω.2) P =
      (1 / 2) * ((∫ ω₁, A ω₁ ^ 2 ∂P_chan) + (∫ ω₁, B ω₁ ^ 2 ∂P_chan)) := by
    have hv := variance_eq_sub him_lp
    change variance (fun ω ↦ A ω.1 * V ω.2 + B ω.1 * U ω.2) P =
      (∫ ω, (A ω.1 * V ω.2 + B ω.1 * U ω.2) ^ 2 ∂P) -
        (∫ ω, (A ω.1 * V ω.2 + B ω.1 * U ω.2) ∂P) ^ 2 at hv
    rw [hv, hsq_im, hmean_im]
    ring
  have hsum_AB : (∫ ω₁, A ω₁ ^ 2 ∂P_chan) + (∫ ω₁, B ω₁ ^ 2 ∂P_chan) =
      c * ∫ ω₁, ‖Z ω₁‖ ^ 2 ∂P_chan := by
    rw [← integral_add hA_lp.integrable_sq hB_lp.integrable_sq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω₁ ↦ ?_)
    have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    have hnorm : ‖Z ω₁‖ ^ 2 = (Z ω₁).re ^ 2 + (Z ω₁).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    dsimp only [A, B]
    rw [hnorm, mul_pow, mul_pow, hsq_c]
    ring
  rw [complexVar_def, hre_eq, him_eq, hvar_re, hvar_im, ← hsum_AB]
  ring

/-- **Common-stream SINR factorization on `SystemModel.commonSINR`**: under circularly symmetric
unit-variance data symbols independent of the channel and precoders, `commonSINR` reduces to the
ratio of expected squared channel-precoder inner products. -/
theorem commonSINR_prod_circularSymbol {Ω_chan Ω_sym : Type*}
    [MeasurableSpace Ω_chan] [MeasurableSpace Ω_sym]
    (P_chan : Measure Ω_chan) (P_sym : Measure Ω_sym)
    [IsProbabilityMeasure P_chan] [IsProbabilityMeasure P_sym]
    {N_T U : ℕ} {commonPower : ℝ} {privatePower : Fin U → ℝ}
    (hP_c : 0 ≤ commonPower) (hP_p : ∀ k, 0 ≤ privatePower k)
    {gRow : Ω_chan → (Fin N_T → ℂ)} {wc : Ω_chan → (Fin N_T → ℂ)}
    {wp : Fin U → Ω_chan → (Fin N_T → ℂ)}
    (hWc_re : MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wc ω₁)).re) 2 P_chan)
    (hWc_im : MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wc ω₁)).im) 2 P_chan)
    (hWp_re : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).re) 2 P_chan)
    (hWp_im : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).im) 2 P_chan)
    {sc : Ω_sym → ℂ} {sp : Fin U → Ω_sym → ℂ}
    (hsc : IsCircularUnitVarSymbol P_sym sc)
    (hsp : ∀ k, IsCircularUnitVarSymbol P_sym (sp k)) :
    commonSINR (P_chan.prod P_sym) commonPower privatePower
      (fun ω ↦ gRow ω.1) (fun ω ↦ wc ω.1) (fun k ω ↦ wp k ω.1)
      (fun ω ↦ sc ω.2) (fun k ω ↦ sp k ω.2) =
      (commonPower * ∫ ω₁, ‖dotProduct (gRow ω₁) (wc ω₁)‖ ^ 2 ∂P_chan) /
        ((∑ k : Fin U,
          privatePower k * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp k ω₁)‖ ^ 2 ∂P_chan) + 1) := by
  rw [commonSINR_def, complexVar_prod_circularSymbol P_chan P_sym hP_c hWc_re hWc_im hsc]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact complexVar_prod_circularSymbol P_chan P_sym (hP_p k) (hWp_re k) (hWp_im k) (hsp k)

/-- **Private-stream SINR factorization on `SystemModel.privateSINR`** under circularly symmetric
unit-variance data symbols independent of the channel and precoders. -/
theorem privateSINR_prod_circularSymbol {Ω_chan Ω_sym : Type*}
    [MeasurableSpace Ω_chan] [MeasurableSpace Ω_sym]
    (P_chan : Measure Ω_chan) (P_sym : Measure Ω_sym)
    [IsProbabilityMeasure P_chan] [IsProbabilityMeasure P_sym]
    {N_T U : ℕ} {privatePower : Fin U → ℝ} (hP_p : ∀ k, 0 ≤ privatePower k)
    {gRow : Ω_chan → (Fin N_T → ℂ)} {wp : Fin U → Ω_chan → (Fin N_T → ℂ)}
    (hWp_re : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).re) 2 P_chan)
    (hWp_im : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).im) 2 P_chan)
    {sp : Fin U → Ω_sym → ℂ} (hsp : ∀ k, IsCircularUnitVarSymbol P_sym (sp k))
    (u : Fin U) :
    privateSINR (P_chan.prod P_sym) privatePower
      (fun ω ↦ gRow ω.1) (fun k ω ↦ wp k ω.1) (fun k ω ↦ sp k ω.2) u =
      (privatePower u * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp u ω₁)‖ ^ 2 ∂P_chan) /
        ((∑ k ∈ Finset.univ.erase u,
          privatePower k * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp k ω₁)‖ ^ 2 ∂P_chan) + 1) := by
  rw [privateSINR_def, complexVar_prod_circularSymbol P_chan P_sym (hP_p u) (hWp_re u) (hWp_im u)
    (hsp u)]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact complexVar_prod_circularSymbol P_chan P_sym (hP_p k) (hWp_re k) (hWp_im k) (hsp k)

/-- **Failed-SIC private-stream SINR factorization on `SystemModel.privateSINRFailedSIC`** under
circularly symmetric unit-variance data symbols independent of the channel and precoders. -/
theorem privateSINRFailedSIC_prod_circularSymbol {Ω_chan Ω_sym : Type*}
    [MeasurableSpace Ω_chan] [MeasurableSpace Ω_sym]
    (P_chan : Measure Ω_chan) (P_sym : Measure Ω_sym)
    [IsProbabilityMeasure P_chan] [IsProbabilityMeasure P_sym]
    {N_T U : ℕ} {commonPower : ℝ} {privatePower : Fin U → ℝ}
    (hP_c : 0 ≤ commonPower) (hP_p : ∀ k, 0 ≤ privatePower k)
    {gRow : Ω_chan → (Fin N_T → ℂ)} {wc : Ω_chan → (Fin N_T → ℂ)}
    {wp : Fin U → Ω_chan → (Fin N_T → ℂ)}
    (hWc_re : MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wc ω₁)).re) 2 P_chan)
    (hWc_im : MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wc ω₁)).im) 2 P_chan)
    (hWp_re : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).re) 2 P_chan)
    (hWp_im : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).im) 2 P_chan)
    {sc : Ω_sym → ℂ} {sp : Fin U → Ω_sym → ℂ}
    (hsc : IsCircularUnitVarSymbol P_sym sc)
    (hsp : ∀ k, IsCircularUnitVarSymbol P_sym (sp k))
    (u : Fin U) :
    privateSINRFailedSIC (P_chan.prod P_sym) commonPower privatePower
      (fun ω ↦ gRow ω.1) (fun ω ↦ wc ω.1) (fun k ω ↦ wp k ω.1)
      (fun ω ↦ sc ω.2) (fun k ω ↦ sp k ω.2) u =
      (privatePower u * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp u ω₁)‖ ^ 2 ∂P_chan) /
        ((commonPower * ∫ ω₁, ‖dotProduct (gRow ω₁) (wc ω₁)‖ ^ 2 ∂P_chan) +
          (∑ k ∈ Finset.univ.erase u,
            privatePower k * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp k ω₁)‖ ^ 2 ∂P_chan) + 1) := by
  rw [privateSINRFailedSIC_def,
    complexVar_prod_circularSymbol P_chan P_sym (hP_p u) (hWp_re u) (hWp_im u) (hsp u),
    complexVar_prod_circularSymbol P_chan P_sym hP_c hWc_re hWc_im hsc]
  have hsum : (∑ k ∈ Finset.univ.erase u,
      complexVar (P_chan.prod P_sym) fun ω ↦
        ((Real.sqrt (privatePower k) : ℝ) : ℂ) * dotProduct (gRow ω.1) (wp k ω.1) * sp k ω.2) =
      ∑ k ∈ Finset.univ.erase u,
        privatePower k * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp k ω₁)‖ ^ 2 ∂P_chan :=
    Finset.sum_congr rfl fun k _ ↦
      complexVar_prod_circularSymbol P_chan P_sym (hP_p k) (hWp_re k) (hWp_im k) (hsp k)
  rw [hsum]

/-- **Repaired Theorem 1 (`Eqs. (28a)`–`(28c)`)**: directly on `SystemModel.commonSINR`,
`SystemModel.privateSINR`, and `SystemModel.privateSINRFailedSIC`, whenever the expected squared
channel-precoder inner products equal the effective channel gain $\kappa_u \Psi$, the three SINRs
evaluate to `closedFormCommonSINR`, `closedFormPrivateSINR`, and
`closedFormPrivateSINRFailedSIC`. -/
theorem theorem1_closedFormSINR_of_effectiveGain {Ω_chan Ω_sym : Type*}
    [MeasurableSpace Ω_chan] [MeasurableSpace Ω_sym]
    (P_chan : Measure Ω_chan) (P_sym : Measure Ω_sym)
    [IsProbabilityMeasure P_chan] [IsProbabilityMeasure P_sym]
    {N_T U : ℕ} (u : Fin U) {commonPower kappa_u psi : ℝ}
    {privatePower : Fin U → ℝ}
    (hP_c : 0 ≤ commonPower) (hP_p : ∀ k, 0 ≤ privatePower k)
    {gRow : Ω_chan → (Fin N_T → ℂ)} {wc : Ω_chan → (Fin N_T → ℂ)}
    {wp : Fin U → Ω_chan → (Fin N_T → ℂ)}
    (hWc_re : MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wc ω₁)).re) 2 P_chan)
    (hWc_im : MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wc ω₁)).im) 2 P_chan)
    (hWp_re : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).re) 2 P_chan)
    (hWp_im : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (gRow ω₁) (wp k ω₁)).im) 2 P_chan)
    {sc : Ω_sym → ℂ} {sp : Fin U → Ω_sym → ℂ}
    (hsc : IsCircularUnitVarSymbol P_sym sc)
    (hsp : ∀ k, IsCircularUnitVarSymbol P_sym (sp k))
    (hGainC : ∫ ω₁, ‖dotProduct (gRow ω₁) (wc ω₁)‖ ^ 2 ∂P_chan = kappa_u * psi)
    (hGainP : ∀ k, ∫ ω₁, ‖dotProduct (gRow ω₁) (wp k ω₁)‖ ^ 2 ∂P_chan = kappa_u * psi) :
    commonSINR (P_chan.prod P_sym) commonPower privatePower
        (fun ω ↦ gRow ω.1) (fun ω ↦ wc ω.1) (fun k ω ↦ wp k ω.1)
        (fun ω ↦ sc ω.2) (fun k ω ↦ sp k ω.2) =
      closedFormCommonSINR commonPower privatePower kappa_u psi ∧
    privateSINR (P_chan.prod P_sym) privatePower
        (fun ω ↦ gRow ω.1) (fun k ω ↦ wp k ω.1) (fun k ω ↦ sp k ω.2) u =
      closedFormPrivateSINR u privatePower kappa_u psi ∧
    privateSINRFailedSIC (P_chan.prod P_sym) commonPower privatePower
        (fun ω ↦ gRow ω.1) (fun ω ↦ wc ω.1) (fun k ω ↦ wp k ω.1)
        (fun ω ↦ sc ω.2) (fun k ω ↦ sp k ω.2) u =
      closedFormPrivateSINRFailedSIC u commonPower privatePower kappa_u psi := by
  have hsum_all : (∑ k : Fin U,
      privatePower k * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp k ω₁)‖ ^ 2 ∂P_chan) =
      kappa_u * psi * (∑ k : Fin U, privatePower k) := by
    simp_rw [hGainP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_erase : (∑ k ∈ Finset.univ.erase u,
      privatePower k * ∫ ω₁, ‖dotProduct (gRow ω₁) (wp k ω₁)‖ ^ 2 ∂P_chan) =
      kappa_u * psi * (∑ k ∈ Finset.univ.erase u, privatePower k) := by
    simp_rw [hGainP, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [commonSINR_prod_circularSymbol P_chan P_sym hP_c hP_p hWc_re hWc_im hWp_re hWp_im hsc hsp,
      hGainC, hsum_all, closedFormCommonSINR_def]
    ring_nf
  · rw [privateSINR_prod_circularSymbol P_chan P_sym hP_p hWp_re hWp_im hsp u,
      hGainP u, hsum_erase, closedFormPrivateSINR_def]
    ring_nf
  · rw [privateSINRFailedSIC_prod_circularSymbol P_chan P_sym hP_c hP_p
        hWc_re hWc_im hWp_re hWp_im hsc hsp u,
      hGainC, hGainP u, hsum_erase, closedFormPrivateSINRFailedSIC_def]
    ring_nf

private lemma tendsto_ratio_mul_add_one_atTop (num den : ℝ) (hden : den ≠ 0) :
    Tendsto (fun x : ℝ ↦ (num * x) / (x * den + 1)) atTop (nhds (num / den)) := by
  have hev : (fun x : ℝ ↦ (num * x) / (x * den + 1)) =ᶠ[atTop] fun x ↦ num / (den + x⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']
  rw [tendsto_congr' hev]
  have hdiv : Tendsto (fun x : ℝ ↦ num / (den + x⁻¹)) atTop (nhds (num / (den + 0))) :=
    (tendsto_const_nhds (x := num)).div
      ((tendsto_const_nhds (x := den)).add tendsto_inv_atTop_zero) (by simpa using hden)
  simpa using hdiv

/-- High-SINR limit of `closedFormCommonSINR` as effective channel gain `x = κ_u Ψ → +∞`. -/
theorem tendsto_closedFormCommonSINR_atTop {U : ℕ} (rho_c : ℝ) {rho_p : Fin U → ℝ}
    (hden : (∑ k : Fin U, rho_p k) ≠ 0) :
    Tendsto (fun x : ℝ ↦ closedFormCommonSINR rho_c rho_p x 1) atTop
      (nhds (approxCommonSINR rho_c rho_p)) := by
  simp_rw [closedFormCommonSINR_def, mul_one]; exact tendsto_ratio_mul_add_one_atTop rho_c _ hden

/-- High-SINR limit of `closedFormPrivateSINR` as effective channel gain `x = κ_u Ψ → +∞`. -/
theorem tendsto_closedFormPrivateSINR_atTop {U : ℕ} (u : Fin U) {rho_p : Fin U → ℝ}
    (hden : (∑ k ∈ Finset.univ.erase u, rho_p k) ≠ 0) :
    Tendsto (fun x : ℝ ↦ closedFormPrivateSINR u rho_p x 1) atTop
      (nhds (approxPrivateSINR u rho_p)) := by
  simp_rw [closedFormPrivateSINR_def, mul_one]
  exact tendsto_ratio_mul_add_one_atTop (rho_p u) _ hden

/-- High-SINR limit of `closedFormPrivateSINRFailedSIC` as effective channel gain
`x = κ_u Ψ → +∞`. -/
theorem tendsto_closedFormPrivateSINRFailedSIC_atTop {U : ℕ} (u : Fin U) (rho_c : ℝ)
    {rho_p : Fin U → ℝ} (hden : (∑ k ∈ Finset.univ.erase u, rho_p k) + rho_c ≠ 0) :
    Tendsto (fun x : ℝ ↦ closedFormPrivateSINRFailedSIC u rho_c rho_p x 1) atTop
      (nhds (approxPrivateSINRFailedSIC u rho_c rho_p)) := by
  have heq : (fun x : ℝ ↦ closedFormPrivateSINRFailedSIC u rho_c rho_p x 1) =
      fun x ↦ (rho_p u * x) / (x * ((∑ k ∈ Finset.univ.erase u, rho_p k) + rho_c) + 1) := by
    ext x; rw [closedFormPrivateSINRFailedSIC_def]; ring_nf
  rw [heq, approxPrivateSINRFailedSIC_def]; exact tendsto_ratio_mul_add_one_atTop (rho_p u) _ hden

end ClosedFormSINRs

/-! ### 2. Rayleigh Channel and Pilot-Noise Second Moment via Wick's Theorem -/

section RayleighSecondMoment

/-- Small-scale Rayleigh channel gain `g_{k,n} = √(κ_k) h_{k,n}` where `h_{k,n} = h̄ z^{(h)}_{k,n}`
has variance `h̄²` under `stdRealGaussianPi (U * N_T + U * N_T)`. -/
def rayleighChannelGain {U N_T : ℕ} (kappa : Fin U → ℝ) (hBar : ℝ)
    (k : Fin U) (n : Fin N_T) (ω : Fin (U * N_T + U * N_T) → ℝ) : ℝ :=
  Real.sqrt (kappa k) * (hBar * ω (finSumFinEquiv (Sum.inl (finProdFinEquiv (k, n)))))

theorem rayleighChannelGain_def {U N_T : ℕ} (kappa : Fin U → ℝ) (hBar : ℝ)
    (k : Fin U) (n : Fin N_T) (ω : Fin (U * N_T + U * N_T) → ℝ) :
    rayleighChannelGain kappa hBar k n ω =
      Real.sqrt (kappa k) * (hBar * ω (finSumFinEquiv (Sum.inl (finProdFinEquiv (k, n))))) := rfl

/-- Real-coordinate MMSE channel estimate
`ĝ_{k,n} = (a κ_k / (1 + a κ_k)) g_{k,n} + (√a κ_k / (1 + a κ_k)) n_{k,n}`
with `a = N_p ρ_p` and independent standard Gaussian pilot noise `n_{k,n}`. -/
def rayleighMMSEEstimate {U N_T : ℕ} (a : ℝ) (kappa : Fin U → ℝ) (hBar : ℝ)
    (k : Fin U) (n : Fin N_T) (ω : Fin (U * N_T + U * N_T) → ℝ) : ℝ :=
  (a * kappa k / (1 + a * kappa k)) * rayleighChannelGain kappa hBar k n ω +
    (Real.sqrt a * kappa k / (1 + a * kappa k)) *
      ω (finSumFinEquiv (Sum.inr (finProdFinEquiv (k, n))))

theorem rayleighMMSEEstimate_def {U N_T : ℕ} (a : ℝ) (kappa : Fin U → ℝ) (hBar : ℝ)
    (k : Fin U) (n : Fin N_T) (ω : Fin (U * N_T + U * N_T) → ℝ) :
    rayleighMMSEEstimate a kappa hBar k n ω =
      (a * kappa k / (1 + a * kappa k)) * rayleighChannelGain kappa hBar k n ω +
        (Real.sqrt a * kappa k / (1 + a * kappa k)) *
          ω (finSumFinEquiv (Sum.inr (finProdFinEquiv (k, n)))) := rfl

/-- Matched-filter common-stream inner product `∑_{n=1}^{N_T} g_{u,n} ∑_{k=1}^U ξ_k ĝ_{k,n}`. -/
def commonPrecoderInner {U N_T : ℕ} (a : ℝ) (kappa xi : Fin U → ℝ) (hBar : ℝ)
    (u : Fin U) (ω : Fin (U * N_T + U * N_T) → ℝ) : ℝ :=
  ∑ n : Fin N_T, rayleighChannelGain kappa hBar u n ω *
    ∑ k : Fin U, xi k * rayleighMMSEEstimate a kappa hBar k n ω

theorem commonPrecoderInner_def {U N_T : ℕ} (a : ℝ) (kappa xi : Fin U → ℝ) (hBar : ℝ)
    (u : Fin U) (ω : Fin (U * N_T + U * N_T) → ℝ) :
    commonPrecoderInner a kappa xi hBar u ω =
      ∑ n : Fin N_T, rayleighChannelGain kappa hBar u n ω *
        ∑ k : Fin U, xi k * rayleighMMSEEstimate a kappa hBar k n ω := rfl

private abbrev fadingIdx {U N_T : ℕ} (k : Fin U) (n : Fin N_T) : Fin (U * N_T + U * N_T) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (k, n)))

private abbrev noiseIdx {U N_T : ℕ} (k : Fin U) (n : Fin N_T) : Fin (U * N_T + U * N_T) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (k, n)))

private lemma fadingIdx_inj {U N_T : ℕ} {k₁ k₂ : Fin U} {n₁ n₂ : Fin N_T} :
    fadingIdx k₁ n₁ = fadingIdx k₂ n₂ ↔ k₁ = k₂ ∧ n₁ = n₂ := by simp [fadingIdx, Prod.ext_iff]

private lemma noiseIdx_inj {U N_T : ℕ} {k₁ k₂ : Fin U} {n₁ n₂ : Fin N_T} :
    noiseIdx k₁ n₁ = noiseIdx k₂ n₂ ↔ k₁ = k₂ ∧ n₁ = n₂ := by simp [noiseIdx, Prod.ext_iff]

private lemma fadingIdx_ne_noiseIdx {U N_T : ℕ} (k₁ k₂ : Fin U) (n₁ n₂ : Fin N_T) :
    fadingIdx k₁ n₁ ≠ noiseIdx k₂ n₂ := by
  intro h; have := finSumFinEquiv.injective h; cases this

private lemma noiseIdx_ne_fadingIdx {U N_T : ℕ} (k₁ k₂ : Fin U) (n₁ n₂ : Fin N_T) :
    noiseIdx k₁ n₁ ≠ fadingIdx k₂ n₂ := (fadingIdx_ne_noiseIdx k₂ k₁ n₂ n₁).symm

private lemma integrable_coord_four_stdRealGaussianPi {r : ℕ} (i₁ i₂ i₃ i₄ : Fin r) :
    Integrable (fun ω : Fin r → ℝ ↦ ω i₁ * ω i₂ * ω i₃ * ω i₄) (stdRealGaussianPi r) := by
  classical
  let idx : Fin 4 → Fin r := ![i₁, i₂, i₃, i₄]
  let c : Fin 4 → Fin r → ℂ := fun j b ↦ if b = idx j then 1 else 0
  refine (integrable_prod_linForm_stdRealGaussianPi c).re.congr (ae_of_all _ fun ω ↦ ?_)
  have hlin : ∀ j : Fin 4, linForm c j ω = (ω (idx j) : ℂ) := fun j ↦ by simp [linForm_apply, c]
  simp only [Fin.prod_univ_four, hlin, idx, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_cast

private lemma sum_isPairing_empty {α : Type*} [DecidableEq α] (g : Finset α → ℂ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing),
      ∏ B ∈ P.parts, g B) = 1 := by
  have hbot : ∀ Q : Finpartition (∅ : Finset α), Q = ⊥ := fun Q ↦ by
    ext B
    have hnot : B ∉ Q.parts := fun hB ↦ by
      have hBe : B = ∅ := Finset.subset_empty.mp (Q.le hB)
      subst hBe
      exact Q.bot_notMem hB
    simp [hnot]
  have huniv : Finset.univ.filter (fun Q : Finpartition (∅ : Finset α) ↦ Q.IsPairing) = {⊥} := by
    ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ hbot Q, by rintro rfl; simp [Finpartition.isPairing_iff]⟩
  rw [huniv, Finset.sum_singleton]; simp

private lemma sum_isPairing_two {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v)
    (g : Finset α → ℂ) :
    (∑ P ∈ Finset.univ.filter (fun P : Finpartition ({u, v} : Finset α) ↦ P.IsPairing),
      ∏ B ∈ P.parts, g B) = g {u, v} := by
  have hu : u ∈ ({u, v} : Finset α) := by simp
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase hu g]
  have herase : ({u, v} : Finset α).erase u = {v} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨huv.symm, Or.inr rfl⟩⟩
    rintro ⟨hzu, h | h⟩
    · exact absurd h hzu
    · exact h
  rw [herase, Finset.sum_singleton, show ({v} : Finset α).erase v = ∅ by simp,
    sum_isPairing_empty, mul_one]

private lemma re_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℂ) else 0) * (if Q then 1 else 0)).re =
      (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma integral_coord_four_stdRealGaussianPi {r : ℕ} (i₁ i₂ i₃ i₄ : Fin r) :
    ∫ ω : Fin r → ℝ, ω i₁ * ω i₂ * ω i₃ * ω i₄ ∂(stdRealGaussianPi r) =
      (if i₁ = i₂ then (1 : ℝ) else 0) * (if i₃ = i₄ then 1 else 0) +
        (if i₁ = i₃ then 1 else 0) * (if i₂ = i₄ then 1 else 0) +
        (if i₁ = i₄ then 1 else 0) * (if i₂ = i₃ then 1 else 0) := by
  classical
  let idx : Fin 4 → Fin r := ![i₁, i₂, i₃, i₄]
  let c : Fin 4 → Fin r → ℂ := fun j b ↦ if b = idx j then 1 else 0
  have hwick := integral_prod_linForm_stdRealGaussianPi_even (E := 2) (r := r) c
  have hlin : ∀ j : Fin 4, linForm c j = fun ω ↦ (ω (idx j) : ℂ) := fun j ↦ by
    ext ω; simp [linForm_apply, c]
  have hprod : (fun ω : Fin r → ℝ ↦ ∏ j : Fin (2 * 2), linForm c j ω) =
      fun ω ↦ ((ω i₁ * ω i₂ * ω i₃ * ω i₄ : ℝ) : ℂ) := by
    ext ω; change (∏ j : Fin 4, linForm c j ω) = _
    simp only [Fin.prod_univ_four, hlin, idx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  rw [hprod] at hwick
  have hre := congrArg Complex.re hwick
  have hint_re : (∫ ω : Fin r → ℝ, ((ω i₁ * ω i₂ * ω i₃ * ω i₄ : ℝ) : ℂ)
      ∂(stdRealGaussianPi r)).re =
      ∫ ω : Fin r → ℝ, ω i₁ * ω i₂ * ω i₃ * ω i₄ ∂(stdRealGaussianPi r) :=
    (Complex.reCLM.integral_comp_comm
      (integrable_coord_four_stdRealGaussianPi i₁ i₂ i₃ i₄).ofReal).symm
  rw [hint_re] at hre; rw [hre]
  have h0 : (0 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ 0
  change (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦
      P.IsPairing), ∏ B ∈ P.parts, blockPairCov c B).re = _
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase h0 (blockPairCov c),
    show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
  have hpair : ∀ a b : Fin 4, pairCov c a b = if idx a = idx b then (1 : ℂ) else 0 := fun a b ↦ by
    simp only [pairCov_apply, c]
    by_cases hab : idx a = idx b
    · rw [ite_eq_left hab, Finset.sum_eq_single (idx a)]
      · simp [hab]
      · intro x _ hx; simp [hx]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · rw [ite_eq_right hab]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxa : x = idx a; · subst hxa; simp [hab]
      · simp [hxa]
  have h2_pair : ∀ {a b : Fin 4} (hab : a ≠ b),
      (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ({a, b} : Finset (Fin 4)) ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, blockPairCov c B) = pairCov c a b := fun hab ↦ by
    rw [sum_isPairing_two hab, blockPairCov_pair c hab]
  simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
  rw [show (({1, 2, 3} : Finset (Fin 4)).erase 1) = {2, 3} by decide,
    show (({1, 2, 3} : Finset (Fin 4)).erase 2) = {1, 3} by decide,
    show (({1, 2, 3} : Finset (Fin 4)).erase 3) = {1, 2} by decide,
    h2_pair (by decide), h2_pair (by decide), h2_pair (by decide),
    blockPairCov_pair c (by decide : (0 : Fin 4) ≠ 1),
    blockPairCov_pair c (by decide : (0 : Fin 4) ≠ 2),
    blockPairCov_pair c (by decide : (0 : Fin 4) ≠ 3),
    hpair 0 1, hpair 2 3, hpair 0 2, hpair 1 3, hpair 0 3, hpair 1 2]
  simp only [Complex.add_re, re_mul_ite]
  exact (add_assoc _ _ _).symm

private lemma integrable_quad_combo {r : ℕ} (a₁ a₂ a₃ a₄ : ℝ)
    (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ : Fin r) :
    Integrable (fun ω : Fin r → ℝ ↦
        a₁ * (ω i₁ * ω i₂ * ω i₃ * ω i₄) + a₂ * (ω j₁ * ω j₂ * ω j₃ * ω j₄) +
          a₃ * (ω k₁ * ω k₂ * ω k₃ * ω k₄) + a₄ * (ω l₁ * ω l₂ * ω l₃ * ω l₄))
      (stdRealGaussianPi r) :=
  ((((integrable_coord_four_stdRealGaussianPi i₁ i₂ i₃ i₄).const_mul a₁).add
    ((integrable_coord_four_stdRealGaussianPi j₁ j₂ j₃ j₄).const_mul a₂)).add
    ((integrable_coord_four_stdRealGaussianPi k₁ k₂ k₃ k₄).const_mul a₃)).add
    ((integrable_coord_four_stdRealGaussianPi l₁ l₂ l₃ l₄).const_mul a₄)

private lemma integral_quad_combo {r : ℕ} (a₁ a₂ a₃ a₄ : ℝ)
    (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ : Fin r) :
    ∫ ω : Fin r → ℝ,
        (a₁ * (ω i₁ * ω i₂ * ω i₃ * ω i₄) + a₂ * (ω j₁ * ω j₂ * ω j₃ * ω j₄) +
          a₃ * (ω k₁ * ω k₂ * ω k₃ * ω k₄) + a₄ * (ω l₁ * ω l₂ * ω l₃ * ω l₄))
      ∂(stdRealGaussianPi r) =
      a₁ * ∫ ω, ω i₁ * ω i₂ * ω i₃ * ω i₄ ∂(stdRealGaussianPi r) +
        a₂ * ∫ ω, ω j₁ * ω j₂ * ω j₃ * ω j₄ ∂(stdRealGaussianPi r) +
        a₃ * ∫ ω, ω k₁ * ω k₂ * ω k₃ * ω k₄ ∂(stdRealGaussianPi r) +
        a₄ * ∫ ω, ω l₁ * ω l₂ * ω l₃ * ω l₄ ∂(stdRealGaussianPi r) := by
  have h1 := (integrable_coord_four_stdRealGaussianPi i₁ i₂ i₃ i₄).const_mul a₁
  have h2 := (integrable_coord_four_stdRealGaussianPi j₁ j₂ j₃ j₄).const_mul a₂
  have h3 := (integrable_coord_four_stdRealGaussianPi k₁ k₂ k₃ k₄).const_mul a₃
  have h4 := (integrable_coord_four_stdRealGaussianPi l₁ l₂ l₃ l₄).const_mul a₄
  have h12 : Integrable (fun ω : Fin r → ℝ ↦
      a₁ * (ω i₁ * ω i₂ * ω i₃ * ω i₄) + a₂ * (ω j₁ * ω j₂ * ω j₃ * ω j₄))
      (stdRealGaussianPi r) := h1.add h2
  have h123 : Integrable (fun ω : Fin r → ℝ ↦
      a₁ * (ω i₁ * ω i₂ * ω i₃ * ω i₄) + a₂ * (ω j₁ * ω j₂ * ω j₃ * ω j₄) +
        a₃ * (ω k₁ * ω k₂ * ω k₃ * ω k₄)) (stdRealGaussianPi r) := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma sum_fin_eq_ite {U : ℕ} (u : Fin U) (x : ℝ) :
    (∑ k : Fin U, if k = u then x else 0) = x := by
  rw [Finset.sum_eq_single u]; · simp
  · intro k _ hk; simp [hk]
  · intro hu; exact absurd (Finset.mem_univ _) hu

private lemma sum_fin_prod_eq_ite {N_T U : ℕ} (n : Fin N_T) (u : Fin U) (x : ℝ) :
    (∑ m : Fin N_T, ∑ k : Fin U, if m = n ∧ k = u then x else 0) = x := by
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single u]; · simp
    · intro k _ hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hk
    · intro hu; exact absurd (Finset.mem_univ _) hu
  · intro m _ hm
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hm
  · intro hn; exact absurd (Finset.mem_univ _) hn

private lemma sum_fin_prod_diag_apply {N_T U : ℕ} (f : Fin U → ℝ) :
    (∑ n₁ : Fin N_T, ∑ k₁ : Fin U, ∑ n₂ : Fin N_T, ∑ k₂ : Fin U,
      if n₁ = n₂ ∧ k₁ = k₂ then f k₁ else 0) = (N_T : ℝ) * ∑ k : Fin U, f k := by
  have h1 : ∀ n₁ : Fin N_T, ∀ k₁ : Fin U,
      (∑ n₂ : Fin N_T, ∑ k₂ : Fin U, if n₁ = n₂ ∧ k₁ = k₂ then f k₁ else 0) = f k₁ :=
    fun n₁ k₁ ↦ by
      have hc : (∑ n₂ : Fin N_T, ∑ k₂ : Fin U, if n₁ = n₂ ∧ k₁ = k₂ then f k₁ else 0) =
          ∑ n₂ : Fin N_T, ∑ k₂ : Fin U, if n₂ = n₁ ∧ k₂ = k₁ then f k₁ else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [eq_comm]
      rw [hc, sum_fin_prod_eq_ite]
  rw [Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ h1 n₁ k₁]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_fin_prod_four_diag {N_T U : ℕ} (u : Fin U) (α β : Fin U → ℝ) :
    (∑ p : Fin N_T × Fin U, ∑ q : Fin N_T × Fin U,
      (α p.2 * α q.2 *
        ((if u = p.2 then (1 : ℝ) else 0) * (if u = q.2 then 1 else 0) +
          (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0) +
          (if p.1 = q.1 ∧ u = q.2 ∧ p.2 = u then 1 else 0)) +
      β p.2 * β q.2 * ((if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0)))) =
    (N_T : ℝ) * ∑ k : Fin U, (α k ^ 2 + β k ^ 2) +
      (N_T : ℝ) * ((N_T : ℝ) + 1) * α u ^ 2 := by
  have hprod_sum : ∀ F : (Fin N_T × Fin U) → (Fin N_T × Fin U) → ℝ,
      (∑ p : Fin N_T × Fin U, ∑ q : Fin N_T × Fin U, F p q) =
        ∑ n₁ : Fin N_T, ∑ k₁ : Fin U, ∑ n₂ : Fin N_T, ∑ k₂ : Fin U, F (n₁, k₁) (n₂, k₂) := by
    intro F; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ Fintype.sum_prod_type _
  rw [hprod_sum]
  have hterm_split : ∀ n₁ n₂ : Fin N_T, ∀ k₁ k₂ : Fin U,
      (α k₁ * α k₂ *
        ((if u = k₁ then (1 : ℝ) else 0) * (if u = k₂ then 1 else 0) +
          (if n₁ = n₂ then 1 else 0) * (if k₁ = k₂ then 1 else 0) +
          (if n₁ = n₂ ∧ u = k₂ ∧ k₁ = u then 1 else 0)) +
        β k₁ * β k₂ * ((if n₁ = n₂ then 1 else 0) * (if k₁ = k₂ then 1 else 0))) =
      (if k₁ = u ∧ k₂ = u then α u ^ 2 else 0) +
        (if n₁ = n₂ ∧ k₁ = k₂ then α k₁ ^ 2 + β k₁ ^ 2 else 0) +
        (if n₁ = n₂ ∧ k₁ = u ∧ k₂ = u then α u ^ 2 else 0) := by
    intro n₁ n₂ k₁ k₂
    by_cases hk1 : k₁ = u
    · rw [hk1]
      by_cases hk2 : k₂ = u
      · rw [hk2]; by_cases hn : n₁ = n₂
        · simp [hn, sq]; ring
        · simp [hn, sq]
      · by_cases hn : n₁ = n₂ <;> simp [hk2, Ne.symm hk2, hn]
    · by_cases hk2 : k₂ = u
      · rw [hk2]; by_cases hn : n₁ = n₂ <;> simp [hk1, Ne.symm hk1, hn]
      · by_cases hn : n₁ = n₂
        · rw [hn]
          by_cases hk12 : k₁ = k₂
          · rw [hk12]; simp [hk2, Ne.symm hk2, sq]
          · simp [hk1, Ne.symm hk1, hk2, Ne.symm hk2, hk12]
        · simp [hk1, Ne.symm hk1, hk2, Ne.symm hk2, hn]
  simp_rw [hterm_split]; conv_lhs => simp only [Finset.sum_add_distrib]
  have hs1 : (∑ _n₁ : Fin N_T, ∑ k₁ : Fin U, ∑ _n₂ : Fin N_T, ∑ k₂ : Fin U,
      if k₁ = u ∧ k₂ = u then α u ^ 2 else 0) = (N_T : ℝ) ^ 2 * α u ^ 2 := by
    have hk : ∀ k₁ : Fin U,
        (∑ _n₂ : Fin N_T, ∑ k₂ : Fin U, if k₁ = u ∧ k₂ = u then α u ^ 2 else 0) =
          if k₁ = u then (N_T : ℝ) * α u ^ 2 else 0 := fun k₁ ↦ by
      by_cases h : k₁ = u
      · rw [ite_eq_left h]
        have hinner : ∀ n₂ : Fin N_T,
            (∑ k₂ : Fin U, if k₁ = u ∧ k₂ = u then α u ^ 2 else 0) = α u ^ 2 := fun _ ↦ by
          rw [Finset.sum_eq_single u]; · simp [h]
          · intro k₂ _ hk2; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 hk2
          · intro hu; exact absurd (Finset.mem_univ _) hu
        rw [Finset.sum_congr rfl fun n₂ _ ↦ hinner n₂]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 h
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ hk k₁]
    simp_rw [sum_fin_eq_ite u ((N_T : ℝ) * α u ^ 2),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hs3 : (∑ n₁ : Fin N_T, ∑ k₁ : Fin U, ∑ n₂ : Fin N_T, ∑ k₂ : Fin U,
      if n₁ = n₂ ∧ k₁ = u ∧ k₂ = u then α u ^ 2 else 0) = (N_T : ℝ) * α u ^ 2 := by
    have hrew : (∑ n₁ : Fin N_T, ∑ k₁ : Fin U, ∑ n₂ : Fin N_T, ∑ k₂ : Fin U,
        if n₁ = n₂ ∧ k₁ = u ∧ k₂ = u then α u ^ 2 else 0) =
        ∑ n₁ : Fin N_T, ∑ k₁ : Fin U, ∑ n₂ : Fin N_T, ∑ k₂ : Fin U,
          if n₁ = n₂ ∧ k₁ = k₂ then (if k₁ = u then α u ^ 2 else 0) else 0 :=
      Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦
        Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by
          by_cases hn : n₁ = n₂
          · rw [hn]
            by_cases hk1 : k₁ = u
            · rw [hk1]; by_cases hk2 : k₂ = u
              · rw [hk2]; simp
              · simp [hk2, Ne.symm hk2]
            · by_cases hk2 : k₂ = u <;> simp [hk1, hk2]
          · simp [hn]
    rw [hrew, sum_fin_prod_diag_apply, sum_fin_eq_ite]
  rw [hs1, sum_fin_prod_diag_apply (fun k ↦ α k ^ 2 + β k ^ 2), hs3]; ring

private lemma pair_eval_alg {U N_T : ℕ} (A₁ A₂ B₁ B₂ : ℝ) (u k₁ k₂ : Fin U) (n₁ n₂ : Fin N_T) :
    A₁ * A₂ * ((((if u = k₁ then (1 : ℝ) else 0) * (if u = k₂ then 1 else 0)) +
          (if n₁ = n₂ then 1 else 0) * (if k₁ = k₂ ∧ n₁ = n₂ then 1 else 0)) +
        (if u = k₂ ∧ n₁ = n₂ then 1 else 0) * (if k₁ = u ∧ n₁ = n₂ then 1 else 0)) +
      B₁ * B₂ * ((if n₁ = n₂ then 1 else 0) * (if k₁ = k₂ ∧ n₁ = n₂ then 1 else 0)) =
    A₁ * A₂ * ((((if u = k₁ then 1 else 0) * (if u = k₂ then 1 else 0)) +
          (if n₁ = n₂ then 1 else 0) * (if k₁ = k₂ then 1 else 0)) +
        (if n₁ = n₂ ∧ u = k₂ ∧ k₁ = u then 1 else 0)) +
      B₁ * B₂ * ((if n₁ = n₂ then 1 else 0) * (if k₁ = k₂ then 1 else 0)) := by
  by_cases hn : n₁ = n₂
  · rw [hn]
    by_cases hk1 : k₁ = u
    · rw [hk1]
      by_cases hk2 : k₂ = u
      · rw [hk2]; simp
      · simp [Ne.symm hk2]
    · by_cases hk2 : k₂ = u
      · rw [hk2]; simp [hk1, Ne.symm hk1]
      · by_cases h12 : k₁ = k₂
        · rw [h12]; simp [hk2, Ne.symm hk2]
        · simp [hk1, Ne.symm hk1, Ne.symm hk2, h12]
  · by_cases hk1 : k₁ = u
    · rw [hk1]
      by_cases hk2 : k₂ = u
      · rw [hk2]; simp [hn]
      · simp [hn, Ne.symm hk2]
    · by_cases hk2 : k₂ = u
      · rw [hk2]; simp [hn, Ne.symm hk1]
      · simp [hn, Ne.symm hk1, Ne.symm hk2]

/-- Exact Gaussian second moment of `commonPrecoderInner` under independent zero-mean Gaussian
fading `h_{k,n}` of variance `h̄²` and independent standard Gaussian pilot noise `n_{k,n}`:
`𝔼[(∑_n g_{u,n} ∑_k ξ_k ĝ_{k,n})²] = N_T κ_u h̄² a ∑_k ξ_k² κ_k² (1 + a κ_k h̄²) / (1 + a κ_k)²
+ N_T (N_T + 1) ξ_u² a² κ_u⁴ h̄⁴ / (1 + a κ_u)²`. -/
theorem commonPrecoder_rayleigh_secondMoment {U N_T : ℕ} (u : Fin U)
    {a hBar : ℝ} (ha : 0 ≤ a) {kappa : Fin U → ℝ} (hkappa : ∀ k, 0 ≤ kappa k)
    (xi : Fin U → ℝ) :
    ∫ ω : Fin (U * N_T + U * N_T) → ℝ,
        (commonPrecoderInner a kappa xi hBar u ω) ^ 2
      ∂(stdRealGaussianPi (U * N_T + U * N_T)) =
      (N_T : ℝ) * kappa u * hBar ^ 2 * a *
        (∑ k : Fin U, xi k ^ 2 * (kappa k ^ 2 * (1 + a * kappa k * hBar ^ 2) /
          (1 + a * kappa k) ^ 2)) +
      (N_T : ℝ) * ((N_T : ℝ) + 1) * xi u ^ 2 *
        (a ^ 2 * kappa u ^ 4 * hBar ^ 4 / (1 + a * kappa u) ^ 2) := by
  classical
  let α : Fin U → ℝ := fun k ↦
    xi k * Real.sqrt (kappa u) * hBar * (a * kappa k / (1 + a * kappa k)) *
      Real.sqrt (kappa k) * hBar
  let β : Fin U → ℝ := fun k ↦
    xi k * Real.sqrt (kappa u) * hBar * (Real.sqrt a * kappa k / (1 + a * kappa k))
  let term : (Fin N_T × Fin U) → (Fin N_T × Fin U) → (Fin (U * N_T + U * N_T) → ℝ) → ℝ :=
    fun p q ω ↦
      α p.2 * α q.2 * (ω (fadingIdx u p.1) * ω (fadingIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (fadingIdx q.2 q.1)) +
        α p.2 * β q.2 * (ω (fadingIdx u p.1) * ω (fadingIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (noiseIdx q.2 q.1)) +
        β p.2 * α q.2 * (ω (fadingIdx u p.1) * ω (noiseIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (fadingIdx q.2 q.1)) +
        β p.2 * β q.2 * (ω (fadingIdx u p.1) * ω (noiseIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (noiseIdx q.2 q.1))
  have hterm_eq : ∀ (n : Fin N_T) (k : Fin U) (ω : Fin (U * N_T + U * N_T) → ℝ),
      rayleighChannelGain kappa hBar u n ω * (xi k * rayleighMMSEEstimate a kappa hBar k n ω) =
        α k * (ω (fadingIdx u n) * ω (fadingIdx k n)) +
          β k * (ω (fadingIdx u n) * ω (noiseIdx k n)) := fun n k ω ↦ by
    simp only [rayleighChannelGain_def, rayleighMMSEEstimate_def]; dsimp [α, β]; ring
  have hinner_eq : ∀ ω : Fin (U * N_T + U * N_T) → ℝ,
      commonPrecoderInner a kappa xi hBar u ω =
        ∑ p : Fin N_T × Fin U,
          (α p.2 * (ω (fadingIdx u p.1) * ω (fadingIdx p.2 p.1)) +
            β p.2 * (ω (fadingIdx u p.1) * ω (noiseIdx p.2 p.1))) := fun ω ↦ by
    rw [commonPrecoderInner_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm_eq n k ω
  have hsq_eq : (fun ω : Fin (U * N_T + U * N_T) → ℝ ↦
      (commonPrecoderInner a kappa xi hBar u ω) ^ 2) =
      fun ω ↦ ∑ p : Fin N_T × Fin U, ∑ q : Fin N_T × Fin U, term p q ω := by
    ext ω; rw [hinner_eq ω, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp [term]; ring
  have hint_term : ∀ p q : Fin N_T × Fin U,
      Integrable (term p q) (stdRealGaussianPi (U * N_T + U * N_T)) := fun p q ↦
    integrable_quad_combo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hsq_eq, integral_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ hint_term p q]
  simp_rw [integral_finsetSum Finset.univ fun q _ ↦ hint_term _ q]
  have hpair_eval : ∀ (p q : Fin N_T × Fin U),
      ∫ ω, term p q ω ∂(stdRealGaussianPi (U * N_T + U * N_T)) =
        α p.2 * α q.2 *
          ((if u = p.2 then (1 : ℝ) else 0) * (if u = q.2 then 1 else 0) +
            (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0) +
            (if p.1 = q.1 ∧ u = q.2 ∧ p.2 = u then 1 else 0)) +
        β p.2 * β q.2 * ((if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0)) := by
    intro p q; dsimp only [term]
    rw [integral_quad_combo, integral_coord_four_stdRealGaussianPi,
      integral_coord_four_stdRealGaussianPi, integral_coord_four_stdRealGaussianPi,
      integral_coord_four_stdRealGaussianPi]
    simp only [fadingIdx_inj, noiseIdx_inj, fadingIdx_ne_noiseIdx, noiseIdx_ne_fadingIdx,
      ite_false, mul_zero, zero_mul, add_zero, zero_add, true_and, and_true]
    exact pair_eval_alg (α p.2) (α q.2) (β p.2) (β q.2) u p.2 q.2 p.1 q.1
  simp_rw [hpair_eval]; rw [sum_fin_prod_four_diag u α β]
  have hα_sq : ∀ k : Fin U, α k ^ 2 = kappa u * hBar ^ 2 * a *
      (xi k ^ 2 * (a * kappa k ^ 3 * hBar ^ 2 / (1 + a * kappa k) ^ 2)) := fun k ↦ by
    simp only [α, mul_pow, div_pow, Real.sq_sqrt (hkappa u), Real.sq_sqrt (hkappa k)]; ring
  have hβ_sq : ∀ k : Fin U, β k ^ 2 =
      kappa u * hBar ^ 2 * a * (xi k ^ 2 * (kappa k ^ 2 / (1 + a * kappa k) ^ 2)) := fun k ↦ by
    simp only [β, mul_pow, div_pow, Real.sq_sqrt (hkappa u), Real.sq_sqrt ha]; ring
  have hsum_simpl : (N_T : ℝ) * ∑ k : Fin U, (α k ^ 2 + β k ^ 2) =
      (N_T : ℝ) * kappa u * hBar ^ 2 * a *
        (∑ k : Fin U, xi k ^ 2 * (kappa k ^ 2 * (1 + a * kappa k * hBar ^ 2) /
          (1 + a * kappa k) ^ 2)) := by
    rw [Finset.mul_sum, mul_assoc (N_T : ℝ), mul_assoc (N_T : ℝ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hα_sq k, hβ_sq k]; ring
  rw [hsum_simpl, hα_sq u]; ring

/-- Exact Gaussian common-precoder channel gain
$\mathbb{E}[|\mathbf{g}_u^{\mathrm{T}} \mathbf{w}_c|^2]$ under independent zero-mean Gaussian
fading and pilot noise (`Eqs. (6)`, `(10)`). -/
def rayleighCommonGain {U : ℕ} (N_T : ℕ) (u : Fin U) (a hBar : ℝ)
    (kappa xi : Fin U → ℝ) : ℝ :=
  (N_T : ℝ) * kappa u * hBar ^ 2 * a *
    (∑ k : Fin U, xi k ^ 2 * (kappa k ^ 2 * (1 + a * kappa k * hBar ^ 2) /
      (1 + a * kappa k) ^ 2)) +
  (N_T : ℝ) * ((N_T : ℝ) + 1) * xi u ^ 2 *
    (a ^ 2 * kappa u ^ 4 * hBar ^ 4 / (1 + a * kappa u) ^ 2)

/-- Defining formula for `rayleighCommonGain`. -/
theorem rayleighCommonGain_def {U : ℕ} (N_T : ℕ) (u : Fin U) (a hBar : ℝ)
    (kappa xi : Fin U → ℝ) :
    rayleighCommonGain N_T u a hBar kappa xi =
      (N_T : ℝ) * kappa u * hBar ^ 2 * a *
        (∑ k : Fin U, xi k ^ 2 * (kappa k ^ 2 * (1 + a * kappa k * hBar ^ 2) /
          (1 + a * kappa k) ^ 2)) +
      (N_T : ℝ) * ((N_T : ℝ) + 1) * xi u ^ 2 *
        (a ^ 2 * kappa u ^ 4 * hBar ^ 4 / (1 + a * kappa u) ^ 2) :=
  rfl

/-- **Exact Rayleigh common-stream signal variance on `SystemModel.commonPrecoder` and
`SystemModel.complexVar`**: evaluating `commonPrecoder` at `rayleighMMSEEstimate` and
`rayleighChannelGain` on `stdRealGaussianPi (U * N_T + U * N_T)` paired with a circularly
symmetric unit-variance symbol yields `commonPower * rayleighCommonGain N_T u a hBar kappa xi`. -/
theorem commonPrecoder_rayleigh_signalVar {U N_T : ℕ} (u : Fin U)
    {commonPower a hBar : ℝ} (hP_c : 0 ≤ commonPower) (ha : 0 ≤ a)
    {kappa : Fin U → ℝ} (hkappa : ∀ k, 0 ≤ kappa k) (xi : Fin U → ℝ)
    {Ω_sym : Type*} [MeasurableSpace Ω_sym] (P_sym : Measure Ω_sym)
    [IsProbabilityMeasure P_sym] {sc : Ω_sym → ℂ}
    (hsc : IsCircularUnitVarSymbol P_sym sc) :
    complexVar ((stdRealGaussianPi (U * N_T + U * N_T)).prod P_sym)
      (fun ω ↦ ((Real.sqrt commonPower : ℝ) : ℂ) *
        dotProduct (fun n ↦ (rayleighChannelGain kappa hBar u n ω.1 : ℂ))
          (commonPrecoder xi (fun k n ↦ (rayleighMMSEEstimate a kappa hBar k n ω.1 : ℂ))) *
        sc ω.2) =
      commonPower * rayleighCommonGain N_T u a hBar kappa xi := by
  classical
  let P_chan := stdRealGaussianPi (U * N_T + U * N_T)
  let Z : (Fin (U * N_T + U * N_T) → ℝ) → ℂ :=
    fun ω₁ ↦ (commonPrecoderInner a kappa xi hBar u ω₁ : ℂ)
  have hdot : ∀ ω₁ : Fin (U * N_T + U * N_T) → ℝ,
      dotProduct (fun n ↦ (rayleighChannelGain kappa hBar u n ω₁ : ℂ))
        (commonPrecoder xi (fun k n ↦ (rayleighMMSEEstimate a kappa hBar k n ω₁ : ℂ))) =
        Z ω₁ := fun ω₁ ↦ by
    simp only [Z, dotProduct, commonPrecoder_apply, commonPrecoderInner_def,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  have hZ_re_eq : (fun ω₁ ↦ (Z ω₁).re) = commonPrecoderInner a kappa xi hBar u := by
    ext ω₁; simp [Z]
  have hZ_im_eq : (fun ω₁ ↦ (Z ω₁).im) = fun _ ↦ 0 := by
    ext ω₁; simp [Z]
  let α : Fin U → ℝ := fun k ↦
    xi k * Real.sqrt (kappa u) * hBar * (a * kappa k / (1 + a * kappa k)) *
      Real.sqrt (kappa k) * hBar
  let β : Fin U → ℝ := fun k ↦
    xi k * Real.sqrt (kappa u) * hBar * (Real.sqrt a * kappa k / (1 + a * kappa k))
  let term : (Fin N_T × Fin U) → (Fin N_T × Fin U) → (Fin (U * N_T + U * N_T) → ℝ) → ℝ :=
    fun p q ω ↦
      α p.2 * α q.2 * (ω (fadingIdx u p.1) * ω (fadingIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (fadingIdx q.2 q.1)) +
        α p.2 * β q.2 * (ω (fadingIdx u p.1) * ω (fadingIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (noiseIdx q.2 q.1)) +
        β p.2 * α q.2 * (ω (fadingIdx u p.1) * ω (noiseIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (fadingIdx q.2 q.1)) +
        β p.2 * β q.2 * (ω (fadingIdx u p.1) * ω (noiseIdx p.2 p.1) *
          ω (fadingIdx u q.1) * ω (noiseIdx q.2 q.1))
  have hterm_eq : ∀ (n : Fin N_T) (k : Fin U) (ω : Fin (U * N_T + U * N_T) → ℝ),
      rayleighChannelGain kappa hBar u n ω * (xi k * rayleighMMSEEstimate a kappa hBar k n ω) =
        α k * (ω (fadingIdx u n) * ω (fadingIdx k n)) +
          β k * (ω (fadingIdx u n) * ω (noiseIdx k n)) := fun n k ω ↦ by
    simp only [rayleighChannelGain_def, rayleighMMSEEstimate_def]; dsimp [α, β]; ring
  have hinner_eq : (commonPrecoderInner (N_T := N_T) a kappa xi hBar u) =
      fun ω ↦ ∑ p : Fin N_T × Fin U,
        (α p.2 * (ω (fadingIdx u p.1) * ω (fadingIdx p.2 p.1)) +
          β p.2 * (ω (fadingIdx u p.1) * ω (noiseIdx p.2 p.1))) := by
    ext ω
    rw [commonPrecoderInner_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm_eq n k ω
  have hcont : Continuous (commonPrecoderInner (N_T := N_T) a kappa xi hBar u) := by
    rw [hinner_eq]
    fun_prop
  have hsq_int : Integrable (fun ω₁ ↦ (commonPrecoderInner a kappa xi hBar u ω₁) ^ 2) P_chan := by
    have hsq_eq : (fun ω : Fin (U * N_T + U * N_T) → ℝ ↦
        (commonPrecoderInner a kappa xi hBar u ω) ^ 2) =
        fun ω ↦ ∑ p : Fin N_T × Fin U, ∑ q : Fin N_T × Fin U, term p q ω := by
      ext ω; rw [congrFun hinner_eq ω, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp [term]; ring
    have hint_term : ∀ p q : Fin N_T × Fin U,
        Integrable (term p q) P_chan := fun p q ↦
      integrable_quad_combo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hsq_eq]
    exact integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint_term p q
  have hZ_re : MemLp (fun ω₁ ↦ (Z ω₁).re) 2 P_chan := by
    rw [hZ_re_eq]
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hsq_int
  have hZ_im : MemLp (fun ω₁ ↦ (Z ω₁).im) 2 P_chan := by
    rw [hZ_im_eq]
    exact memLp_const (0 : ℝ)
  have hfun_eq : (fun ω : (Fin (U * N_T + U * N_T) → ℝ) × Ω_sym ↦
      ((Real.sqrt commonPower : ℝ) : ℂ) *
        dotProduct (fun n ↦ (rayleighChannelGain kappa hBar u n ω.1 : ℂ))
          (commonPrecoder xi (fun k n ↦ (rayleighMMSEEstimate a kappa hBar k n ω.1 : ℂ))) *
        sc ω.2) =
      fun ω ↦ ((Real.sqrt commonPower : ℝ) : ℂ) * Z ω.1 * sc ω.2 := by
    ext ω; rw [hdot ω.1]
  rw [hfun_eq, complexVar_prod_circularSymbol P_chan P_sym hP_c hZ_re hZ_im hsc]
  have hnorm_eq : (fun ω₁ : Fin (U * N_T + U * N_T) → ℝ ↦ ‖Z ω₁‖ ^ 2) =
      fun ω₁ ↦ (commonPrecoderInner a kappa xi hBar u ω₁) ^ 2 := by
    ext ω₁; simp [Z]
  rw [hnorm_eq, commonPrecoder_rayleigh_secondMoment u ha hkappa xi, rayleighCommonGain_def]

/-- **Exact-CSI zero-forcing private SINR on `SystemModel.zfPrecoderMatrix` and
`SystemModel.privateSINR`**: when the channel matrix $\mathbf{Z}(\omega_1)$ is known at the
transmitter (`gRow ω₁ n = Z ω₁ n u`) and $\mathbf{Z}(\omega_1)^{\mathrm{T}}\mathbf{Z}(\omega_1)^*$
is nonsingular, `zfPrecoderMatrix` cancels all inter-user interference ($k \neq u$) identically and
yields `privateSINR = privatePower u * (N_T - N_R)` (independent of $\xi$ and $\Psi$). -/
theorem zfPrecoder_exact_csi_privateSINR {Ω_chan Ω_sym : Type*}
    [MeasurableSpace Ω_chan] [MeasurableSpace Ω_sym]
    (P_chan : Measure Ω_chan) (P_sym : Measure Ω_sym)
    [IsProbabilityMeasure P_chan] [IsProbabilityMeasure P_sym]
    {N_T N_R U : ℕ} (hNR_le : N_R ≤ N_T) (u : Fin U)
    {privatePower : Fin U → ℝ} (hP_p : ∀ k, 0 ≤ privatePower k)
    (Z : Ω_chan → Matrix (Fin N_T) (Fin U) ℂ)
    (hZ_det : ∀ ω₁, IsUnit ((Z ω₁)ᵀ * (Z ω₁).map star).det)
    {sp : Fin U → Ω_sym → ℂ} (hsp : ∀ k, IsCircularUnitVarSymbol P_sym (sp k)) :
    privateSINR (P_chan.prod P_sym) privatePower
      (fun ω n ↦ Z ω.1 n u)
      (fun k ω n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω.1) n k)
      (fun k ω ↦ sp k ω.2) u =
      privatePower u * ((N_T : ℝ) - (N_R : ℝ)) := by
  have hdot : ∀ (ω₁ : Ω_chan) (k : Fin U),
      dotProduct (fun n ↦ Z ω₁ n u) (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k) =
        if u = k then ((Real.sqrt ((N_T : ℝ) - (N_R : ℝ)) : ℝ) : ℂ) else 0 := fun ω₁ k ↦ by
    have hmul : dotProduct (fun n ↦ Z ω₁ n u)
        (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k) =
        ((Z ω₁)ᵀ * zfPrecoderMatrix (N_R := N_R) (Z ω₁)) u k := by
      simp [dotProduct, Matrix.mul_apply]
    rw [hmul, zfPrecoderMatrix_transpose_mul_apply (Z ω₁) (hZ_det ω₁) u k]
  have hWp_re : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (fun n ↦ Z ω₁ n u)
      (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k)).re) 2 P_chan := fun k ↦ by
    have heq : (fun ω₁ ↦ (dotProduct (fun n ↦ Z ω₁ n u)
        (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k)).re) =
        fun _ ↦ (if u = k then ((Real.sqrt ((N_T : ℝ) - (N_R : ℝ)) : ℝ) : ℂ) else 0).re := by
      ext ω₁; rw [hdot ω₁ k]
    rw [heq]; exact memLp_const _
  have hWp_im : ∀ k, MemLp (fun ω₁ ↦ (dotProduct (fun n ↦ Z ω₁ n u)
      (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k)).im) 2 P_chan := fun k ↦ by
    have heq : (fun ω₁ ↦ (dotProduct (fun n ↦ Z ω₁ n u)
        (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k)).im) =
        fun _ ↦ (if u = k then ((Real.sqrt ((N_T : ℝ) - (N_R : ℝ)) : ℝ) : ℂ) else 0).im := by
      ext ω₁; rw [hdot ω₁ k]
    rw [heq]; exact memLp_const _
  rw [privateSINR_prod_circularSymbol P_chan P_sym hP_p hWp_re hWp_im hsp u]
  have hint_self : (∫ ω₁, ‖dotProduct (fun n ↦ Z ω₁ n u)
      (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n u)‖ ^ 2 ∂P_chan) =
      (N_T : ℝ) - (N_R : ℝ) := by
    have heq : (fun ω₁ ↦ ‖dotProduct (fun n ↦ Z ω₁ n u)
        (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n u)‖ ^ 2) =
        fun _ ↦ (N_T : ℝ) - (N_R : ℝ) := by
      ext ω₁
      simp [hdot ω₁ u, Real.sq_sqrt (sub_nonneg.mpr (Nat.cast_le.mpr hNR_le))]
    rw [heq, integral_const, probReal_univ, one_smul]
  have hint_erase : (∑ k ∈ Finset.univ.erase u,
      privatePower k * ∫ ω₁, ‖dotProduct (fun n ↦ Z ω₁ n u)
        (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k)‖ ^ 2 ∂P_chan) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : u ≠ k := (Finset.ne_of_mem_erase hk).symm
    have heq : (fun ω₁ ↦ ‖dotProduct (fun n ↦ Z ω₁ n u)
        (fun n ↦ zfPrecoderMatrix (N_R := N_R) (Z ω₁) n k)‖ ^ 2) = fun _ ↦ 0 := by
      ext ω₁; simp [hdot ω₁ k, hne]
    rw [heq, integral_zero, mul_zero]
  rw [hint_self, hint_erase, zero_add, div_one]

/-- **Sharpness counterexample to `Eqs. (31)`–`(36)`**: for $U = 2$, $N_T = 2$, $a = 1$,
$\bar{h} = 1$, $\boldsymbol{\kappa} = (1, 1)$, and $\boldsymbol{\xi} = (1/2, 1/2)$ (which
satisfies $\sum_{k=0}^1 \xi_k^2 = 1/2 = 1/N_T$), the exact Rayleigh common-stream gain
`rayleighCommonGain` equals $7/8$, whereas the `Eq. (32)` / `Eq. (36)` expression (with
$\Pi_1 = \Pi_2 = \Pi_5 = 1/2$ and $\Pi_3 = \Pi_4 = 1/4$) evaluates to $5/2 \neq 7/8$. -/
theorem exists_rayleighCommonGain_ne_eq32 :
    let xi : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let kappa : Fin 2 → ℝ := fun _ ↦ 1
    let eq32Gain : ℝ :=
      (2 : ℝ) * 1 * 1 ^ 2 * 1 *
        ((∑ k : Fin 2, xi k ^ 2) *
            (1 ^ 2 * 1 * ((1 / 4 : ℝ) + ((2 : ℝ) - 1) * (1 / 4)) + (2 : ℝ) * (1 / 2)) +
          (∑ k : Fin 2, ∑ v ∈ Finset.univ.erase k, xi k * xi v) *
            (1 ^ 2 * 1 * ((1 / 2 : ℝ) ^ 2 + ((2 : ℝ) - 1) * (1 / 2) ^ 2) +
              (2 : ℝ) * (1 / 2) ^ 2))
    (∑ k : Fin 2, xi k ^ 2 = 1 / (2 : ℝ)) ∧
      rayleighCommonGain (U := 2) 2 0 1 1 kappa xi = 7 / 8 ∧
      eq32Gain = 5 / 2 ∧
      rayleighCommonGain (U := 2) 2 0 1 1 kappa xi ≠ eq32Gain := by
  dsimp only
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have h1 : (∑ k : Fin 2, (1 / 2 : ℝ) ^ 2) = 1 / (2 : ℝ) := by
    rw [Fin.sum_univ_two]; norm_num
  have h2 : rayleighCommonGain (U := 2) 2 0 1 1 (fun _ ↦ 1) (fun _ ↦ 1 / 2) = 7 / 8 := by
    rw [rayleighCommonGain_def, Fin.sum_univ_two]; norm_num
  have h3 : (2 : ℝ) * 1 * 1 ^ 2 * 1 *
      ((∑ k : Fin 2, (1 / 2 : ℝ) ^ 2) *
          (1 ^ 2 * 1 * ((1 / 4 : ℝ) + ((2 : ℝ) - 1) * (1 / 4)) + (2 : ℝ) * (1 / 2)) +
        (∑ k : Fin 2, ∑ v ∈ Finset.univ.erase k, (1 / 2 : ℝ) * (1 / 2)) *
          (1 ^ 2 * 1 * ((1 / 2 : ℝ) ^ 2 + ((2 : ℝ) - 1) * (1 / 2) ^ 2) +
            (2 : ℝ) * (1 / 2) ^ 2)) = 5 / 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, herase0, herase1]
    simp only [Finset.sum_singleton]
    norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [h2, h3]
  norm_num

/-- **Sharpness counterexample to `Eq. (37)`**: for $N_T = 3$, $N_R = 1$, $U = 2$, and the
full-column-rank channel matrix $\mathbf{Z} \in \mathbb{C}^{3 \times 2}$ with $\mathbf{Z}_{0,0} =
\mathbf{Z}_{1,1} = 1$, `zfPrecoderMatrix` satisfies `IsUnit (Zᵀ * Z.map star).det` and produces
**zero** inter-user inner product $\mathbf{Z}_{\cdot, 0}^{\mathrm{T}} \mathbf{w}_{p,1} = 0$
(independent of $\xi$ and $\Psi$), whereas `Eq. (37)` assigns positive interference power
$\rho_{p,1} \kappa_0 \Psi > 0$ whenever $\rho_{p,1}, \kappa_0, \Psi > 0$. -/
theorem exists_zfPrecoder_cross_talk_zero_vs_eq37 :
    let Z : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun n k ↦ if (n : ℕ) = (k : ℕ) then 1 else 0
    IsUnit (Zᵀ * Z.map star).det ∧
      dotProduct (fun n ↦ Z n 0) (fun n ↦ zfPrecoderMatrix (N_R := 1) Z n 1) = 0 ∧
      ∀ {rhoP1 kappa0 psi : ℝ}, 0 < rhoP1 → 0 < kappa0 → 0 < psi →
        0 < rhoP1 * kappa0 * psi := by
  dsimp only
  let Z : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of fun n k ↦ if (n : ℕ) = (k : ℕ) then 1 else 0
  have hgram : Zᵀ * Z.map star = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : IsUnit (Zᵀ * Z.map star).det := by
    rw [hgram, Matrix.det_one]
    exact isUnit_one
  have hdot : dotProduct (fun n ↦ Z n 0) (fun n ↦ zfPrecoderMatrix (N_R := 1) Z n 1) = 0 := by
    have hmul : dotProduct (fun n ↦ Z n 0) (fun n ↦ zfPrecoderMatrix (N_R := 1) Z n 1) =
        (Zᵀ * zfPrecoderMatrix (N_R := 1) Z) 0 1 := by
      simp [dotProduct, Matrix.mul_apply]
    rw [hmul, zfPrecoderMatrix_transpose_mul_apply Z hdet 0 1]
    simp
  exact ⟨hdet, hdot, fun hr hk hp ↦ by positivity⟩

end RayleighSecondMoment

/-! ### 3. Non-Vacuity Benchmark Witness -/

section Witnesses

/-- Concrete non-vacuity witness for `closedFormCommonSINR`, `closedFormPrivateSINR`, and
`closedFormPrivateSINRFailedSIC` with `U = 2` users. -/
theorem witness_theorem1_sinr_two_users :
    let rho_p : Fin 2 → ℝ := ![1, 2]
    closedFormCommonSINR 3 rho_p 2 5 = 30 / 31 ∧
      closedFormPrivateSINR 0 rho_p 2 5 = 10 / 21 ∧
      closedFormPrivateSINRFailedSIC 0 3 rho_p 2 5 = 10 / 51 := by
  dsimp only
  rw [closedFormCommonSINR_def, closedFormPrivateSINR_def, closedFormPrivateSINRFailedSIC_def]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase]; simp [Fin.sum_univ_two]; norm_num

end Witnesses

end Papers.arxiv_2402_16027

end
