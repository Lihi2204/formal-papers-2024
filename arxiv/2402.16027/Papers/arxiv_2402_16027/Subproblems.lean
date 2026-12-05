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

public import Papers.arxiv_2402_16027.ProblemFormulation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Decoupled Power-Allocation and Rate-Splitting Subproblems

This module formalizes the decoupled power-allocation (`Subproblem I`, `Lemma 3`, `Algorithm 1`)
and rate-splitting (`Subproblem II`, `Lemma 4`, `Lemma 5`) optimization subproblems of Chen, Lu,
Zhang, Deng, and Nallanathan, *Enhancing xURLLC with RSMA-Assisted Massive-MIMO Networks:
Performance Analysis and Optimization* (`arXiv:2402.16027v1`).

## Main declarations

- **Subproblem I: Power allocation, `Lemma 3`, and SCA minorization (`Eqs. (40)`–`(46)`)**:
  `Papers.arxiv_2402_16027.IsFeasibleSubproblem1`,
  `Papers.arxiv_2402_16027.lemma3_homogeneous_normalArg_strictMonoOn`,
  `Papers.arxiv_2402_16027.lemma3_homogeneous_normalArg_strictConcaveOn`,
  `Papers.arxiv_2402_16027.lemma3_homogeneous_hypograph_convex`,
  `Papers.arxiv_2402_16027.lemma3_heterogeneous_not_monotone`,
  `Papers.arxiv_2402_16027.scaRatioSurrogate`, `Papers.arxiv_2402_16027.scaRatioSurrogate_def`,
  `Papers.arxiv_2402_16027.scaRatioSurrogate_le_div`,
  `Papers.arxiv_2402_16027.not_concaveOn_scaRatioSurrogate`,
  `Papers.arxiv_2402_16027.exact_sinr_sca_lower_bound`,
  `Papers.arxiv_2402_16027.P4AuxVars`, `Papers.arxiv_2402_16027.IsFeasibleP4`,
  `Papers.arxiv_2402_16027.exists_feasible_p4_of_subproblem1`.
- **Subproblem II: Rate-splitting optimization, `Lemma 4`, and `Lemma 5` (`Eqs. (47)`–`(54)`)**:
  `Papers.arxiv_2402_16027.privateMaxRate`, `Papers.arxiv_2402_16027.privateMaxRate_def`,
  `Papers.arxiv_2402_16027.IsFeasibleSubproblem2`,
  `Papers.arxiv_2402_16027.IsFeasibleP5`, `Papers.arxiv_2402_16027.IsFeasibleP6`,
  `Papers.arxiv_2402_16027.subproblem2_feasibility_of_p5_p6`,
  `Papers.arxiv_2402_16027.lemma4_privateETR_strictConcaveOn`,
  `Papers.arxiv_2402_16027.lemma4_exists_unique_private_maximizer`,
  `Papers.arxiv_2402_16027.commonSplitLowerBound`,
  `Papers.arxiv_2402_16027.IsFeasibleP7`,
  `Papers.arxiv_2402_16027.p7OptimalSplit`, `Papers.arxiv_2402_16027.p7OptimalSplit_feasible`,
  `Papers.arxiv_2402_16027.p7OptimalSplit_optimal`,
  `Papers.arxiv_2402_16027.exists_literal_eq53_infeasible`,
  `Papers.arxiv_2402_16027.p8CommonObjective`,
  `Papers.arxiv_2402_16027.lemma5_p8_strictConcaveOn`.

## Source correspondence

From `arXiv_RSMA_mMIMO_xURLLC.tex` (`arXiv:2402.16027v1`):

- **Section III-D (`Eqs. (40)`–`(46)`, `Lemma 3`, `Algorithm 1`, `Appendix D`)**:
  `IsFeasibleSubproblem1`, `lemma3_homogeneous_normalArg_strictMonoOn`,
  `lemma3_homogeneous_normalArg_strictConcaveOn`, `lemma3_homogeneous_hypograph_convex`,
  `lemma3_heterogeneous_not_monotone`, `scaRatioSurrogate`, `scaRatioSurrogate_le_div`,
  `not_concaveOn_scaRatioSurrogate`, `exact_sinr_sca_lower_bound`, `P4AuxVars`, `IsFeasibleP4`,
  `exists_feasible_p4_of_subproblem1`.
- **Section III-E (`Eqs. (47)`–`(54)`, `Lemma 4`, `Lemma 5`, `Appendices E–F`)**:
  `privateMaxRate`, `IsFeasibleSubproblem2`, `IsFeasibleP5`, `IsFeasibleP6`,
  `subproblem2_feasibility_of_p5_p6`, `lemma4_privateETR_strictConcaveOn`,
  `lemma4_exists_unique_private_maximizer`, `commonSplitLowerBound`, `IsFeasibleP7`,
  `p7OptimalSplit`, `p7OptimalSplit_feasible`, `p7OptimalSplit_optimal`,
  `exists_literal_eq53_infeasible`, `p8CommonObjective`, `lemma5_p8_strictConcaveOn`.

## Formalization Notes

1. **Section III-D, Lemma 3 (`\label{le3}`, `Eqs. (41c)`–`(43)`, `Appendix D`,
   `arXiv:2402.16027v1`)**:
   In the equal-per-antenna SINR regime $\boldsymbol{\Gamma} = (\gamma, \dots, \gamma)$ of
   Theorem 1 (`Eqs. (42)`–`(43)`), $g(N_d, (\gamma, \dots, \gamma), R)$ is strictly increasing and
   strictly concave in $\gamma > 0$ (`lemma3_homogeneous_normalArg_strictMonoOn`,
   `lemma3_homogeneous_normalArg_strictConcaveOn`). For general heterogeneous multi-antenna vectors
   $\boldsymbol{\Gamma} \in (0, \infty)^{N_R}$ ($N_R \ge 2$), $g(N_d, \boldsymbol{\Gamma}, R)$ is
   not monotone in each coordinate (`lemma3_heterogeneous_not_monotone`).
2. **Section III-D, SCA surrogate and $\widetilde{\mathcal{P}}4$
   (`Eqs. (44)`–`(46)`, `arXiv:2402.16027v1`)**:
   - The ratio surrogate $\frac{2\rho_c}{\mathscr{E}_u^{[t]}} - \frac{\rho_c \mathscr{E}_u}
     {(\mathscr{E}_u^{[t]})^2}$ in `Eqs. (45a)` and `(45c)` is a valid minorizer of $\rho_c /
     \mathscr{E}_u$ (`scaRatioSurrogate_le_div`), and bounds the exact closed-form SINR from below
     when $\mathscr{E}_u$ includes the inverse effective channel gain $(\kappa_u \Psi)^{-1}$
     (`exact_sinr_sca_lower_bound`), whereas `Eq. (44)` bounds the high-SINR approximation
     $\overline{\Gamma}_{c,u} > \Gamma_{c,u}$. Moreover, because both $\rho_c$ and $\mathscr{E}_u$
     are decision variables in $\widetilde{\mathcal{P}}4$, the bilinear term $-\rho_c \mathscr{E}_u$
     is not jointly concave (`not_concaveOn_scaRatioSurrogate`), and `Eq. (46)` omits `Eq. (41b)`
     from its explicit constraint list.
3. **Section III-E, $\widetilde{\mathcal{P}}7$, $\widetilde{\mathcal{P}}8$, and Lemma 5
   (`Eqs. (53)`–`(54)`, `Appendices E–F`, `arXiv:2402.16027v1`)**:
   - In `Eq. (53)`, $\mathcal{R}_{c,u}^{\max}$ is printed as $\max\{\mathcal{R}_c -
     \mathcal{R}_{p,u}^*, 0\}$ rather than the simplex-feasible excess $\mathcal{R}_c -
     \sum_{k \neq u^*} \mathcal{R}_{c,k}^{\min}$ used in `Eq. (54a)`, and assigning
     $\mathcal{R}_{c,u}^{\max}$ to every user achieving $\max_k \overline{\Gamma}_{c,k}$ violates
     $\sum_u \mathcal{R}_{c,u} = \mathcal{R}_c$ whenever ties occur
     (`exists_literal_eq53_infeasible`); selecting a single maximizer $u^*$ of
     $1 - \varepsilon_{c,u}(\mathcal{R}_c)$ restores exact feasibility and LP optimality
     (`p7OptimalSplit_feasible`, `p7OptimalSplit_optimal`).
   - In `Eq. (54a)`, the second survival factor carries index $k$ instead of $u^*$; in `Lemma 4`
     and `Lemma 5`, "strictly convex problem" refers to maximizing a strictly concave objective;
     and strict concavity of $\widetilde{\mathcal{P}}8$ (`lemma5_p8_strictConcaveOn`) holds on
     the feasible open interval $(\sum_{k \neq u^*} \mathcal{R}_{c,k}^{\min},
     \mathcal{R}_c^\uparrow)$ where $\mathcal{R}_c - \sum_{k \neq u^*} \mathcal{R}_{c,k}^{\min} > 0$
     (which coincides with $(0, \mathcal{R}_c^\uparrow)$ when $\mathcal{R}_{c,k}^{\min} = 0$ for
     all $k \neq u^*$).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2402_16027

/-! ### Section 1: Subproblem I — Power Allocation, Lemma 3, and SCA Minorization -/

section SubproblemIPowerAllocation

/-- Feasibility predicate for `Subproblem I` ($\widetilde{\mathcal{P}}2$-I, `Eq. (40)`):
optimizing transmit power $\boldsymbol{\rho} = (\rho_c, \boldsymbol{\rho}_p)$ for a fixed
rate-splitting strategy $\overline{\boldsymbol{\mathcal{R}}}$ and fixed $(N_p, N_d, N_T)$. -/
def IsFeasibleSubproblem1 (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs dataCUs numTx : ℕ)
    (rates : RateSplitVars p.numUsers) (power : PowerAllocVars p.numUsers) : Prop :=
  0 ≤ power.commonPower ∧ (∀ u, 0 ≤ power.privatePower u) ∧
    power.commonPower + (∑ u, power.privatePower u) ≤ p.totalPower ∧
    (∀ u, commonDEP (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u)
      rates.commonRate ≤ p.epsTh) ∧
    (∀ u, privateDEP (dataCUs : ℝ)
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u)
      (rates.privateRate u) ≤ p.epsTh)

/-- Defining predicate for `IsFeasibleSubproblem1`. -/
theorem isFeasibleSubproblem1_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs dataCUs numTx : ℕ)
    (rates : RateSplitVars p.numUsers) (power : PowerAllocVars p.numUsers) :
    IsFeasibleSubproblem1 p pilotPower hTilde rMin rMax xi pilotCUs dataCUs numTx rates power ↔
      0 ≤ power.commonPower ∧ (∀ u, 0 ≤ power.privatePower u) ∧
        power.commonPower + (∑ u, power.privatePower u) ≤ p.totalPower ∧
        (∀ u, commonDEP (dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u)
          rates.commonRate ≤ p.epsTh) ∧
        (∀ u, privateDEP (dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u)
          (rates.privateRate u) ≤ p.epsTh) :=
  Iff.rfl

/-- **Lemma 3 (homogeneous-SINR monotonicity, `Eqs. (42)`–`(43)`, `Appendix D`)**: For
$N_R > 0$, $N_d > 0$, and $R \ge 0$, the normal-approximation argument
$\gamma \mapsto g(N_d, (\gamma, \dots, \gamma), R)$ is strictly increasing on $(0, \infty)$. -/
theorem lemma3_homogeneous_normalArg_strictMonoOn {N_R : ℕ} {dataCUs rate : ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hr : 0 ≤ rate) :
    StrictMonoOn (fun γ : ℝ ↦ InformationTheory.fblNormalArg dataCUs (fun _ : Fin N_R ↦ γ) rate)
      (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [InformationTheory.fblNormalArg_const hNR, InformationTheory.fblNormalArg_const hNR]
  exact InformationTheory.strictMonoOn_fblNormalArgScalar_snr hNd
    (div_nonneg hr (Nat.cast_nonneg N_R)) hγ₁ hγ₂ hlt

/-- **Lemma 3 (homogeneous-SINR strict concavity, `Eqs. (42)`–`(43)`, `Appendix D`)**: For
$N_R > 0$, $N_d > 0$, and $R \ge 0$, the normal-approximation argument
$\gamma \mapsto g(N_d, (\gamma, \dots, \gamma), R)$ is strictly concave on $(0, \infty)$. -/
theorem lemma3_homogeneous_normalArg_strictConcaveOn {N_R : ℕ} {dataCUs rate : ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hr : 0 ≤ rate) :
    StrictConcaveOn ℝ (Set.Ioi 0)
      (fun γ : ℝ ↦ InformationTheory.fblNormalArg dataCUs (fun _ : Fin N_R ↦ γ) rate) := by
  have heq : (fun γ : ℝ ↦ InformationTheory.fblNormalArg dataCUs (fun _ : Fin N_R ↦ γ) rate) =
      fun γ : ℝ ↦ InformationTheory.fblNormalArgScalar dataCUs γ (rate / (N_R : ℝ)) :=
    funext fun γ ↦ InformationTheory.fblNormalArg_const hNR dataCUs γ rate
  rw [heq]
  exact InformationTheory.strictConcaveOn_fblNormalArgScalar_snr hNd
    (div_nonneg hr (Nat.cast_nonneg N_R))

/-- Convexity of the SCA hypograph constraints `Eqs. (42)` and `(43)`:
$\{(\mathscr{A}, \mathscr{C}) \in \mathbb{R} \times (0, \infty) :
\mathscr{A} \le g(N_d, (\mathscr{C}, \dots, \mathscr{C}), R)\}$ is a convex set. -/
theorem lemma3_homogeneous_hypograph_convex {N_R : ℕ} {dataCUs rate : ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hr : 0 ≤ rate) :
    Convex ℝ { q : ℝ × ℝ | 0 < q.2 ∧
      q.1 ≤ InformationTheory.fblNormalArg dataCUs (fun _ : Fin N_R ↦ q.2) rate } := by
  have hconc := (lemma3_homogeneous_normalArg_strictConcaveOn hNR hNd hr).concaveOn
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx2, hx1⟩
  rcases hy with ⟨hy2, hy1⟩
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy2
    · have h1 : 0 < a * x.2 := mul_pos ha_pos hx2
      have h2 : 0 ≤ b * y.2 := mul_nonneg hb hy2.le
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      linarith
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have hcomb := hconc.2 hx2 hy2 ha hb hab
    simp only [smul_eq_mul] at hcomb
    calc a * x.1 + b * y.1
        ≤ a * InformationTheory.fblNormalArg dataCUs (fun _ : Fin N_R ↦ x.2) rate +
            b * InformationTheory.fblNormalArg dataCUs (fun _ : Fin N_R ↦ y.2) rate :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
      _ ≤ InformationTheory.fblNormalArg dataCUs (fun _ : Fin N_R ↦ a * x.2 + b * y.2) rate :=
          hcomb

/-- **Sharpness witness for Lemma 3**: on heterogeneous multi-antenna SINR vectors
$\boldsymbol{\Gamma} \in (0, \infty)^2$, `InformationTheory.fblNormalArg` is not coordinatewise
monotone (`fblNormalArg 1 ![1000, 1 / 100] 0 < fblNormalArg 1 ![1000, 1 / 1000] 0`). -/
theorem lemma3_heterogeneous_not_monotone :
    InformationTheory.fblNormalArg 1 ![1000, 1 / 100] 0 <
      InformationTheory.fblNormalArg 1 ![1000, 1 / 1000] 0 :=
  InformationTheory.not_monotone_fblNormalArg_heterogeneous_fin2

/-- First-order Taylor ratio surrogate $\frac{2\rho}{\mathscr{E}^{[t]}} -
\frac{\rho \mathscr{E}}{(\mathscr{E}^{[t]})^2}$ used in `Eqs. (45a)` and `(45c)`. -/
def scaRatioSurrogate (rho e e0 : ℝ) : ℝ :=
  2 * rho / e0 - rho * e / e0 ^ 2

/-- Defining formula for `scaRatioSurrogate`. -/
theorem scaRatioSurrogate_def (rho e e0 : ℝ) :
    scaRatioSurrogate rho e e0 = 2 * rho / e0 - rho * e / e0 ^ 2 :=
  rfl

/-- Tangency of `scaRatioSurrogate` at the expansion center
$\mathscr{E} = \mathscr{E}^{[t]} > 0$. -/
theorem scaRatioSurrogate_self (rho : ℝ) {e0 : ℝ} (he0 : e0 ≠ 0) :
    scaRatioSurrogate rho e0 e0 = rho / e0 := by
  rw [scaRatioSurrogate_def]
  field_simp [he0]
  ring

/-- **SCA minorization property (`Eqs. (45a)`, `(45c)`)**: for $\rho \ge 0$, $\mathscr{E} > 0$,
and $\mathscr{E}^{[t]} > 0$, the surrogate is a global lower bound on $\rho / \mathscr{E}$. -/
theorem scaRatioSurrogate_le_div {rho e e0 : ℝ} (hrho : 0 ≤ rho) (he : 0 < e) (he0 : 0 < e0) :
    scaRatioSurrogate rho e e0 ≤ rho / e := by
  rw [scaRatioSurrogate_def, sub_le_iff_le_add]
  have hdiff : 0 ≤ rho * (e - e0) ^ 2 / (e * e0 ^ 2) := by positivity
  have hid : rho / e - (2 * rho / e0 - rho * e / e0 ^ 2) = rho * (e - e0) ^ 2 / (e * e0 ^ 2) := by
    field_simp [he.ne', he0.ne']
    ring
  linarith

/-- **Non-concavity of the bilinear SCA right-hand side (`Eqs. (45a)`, `(45c)`)**: viewed as a
joint function of both decision variables $(\rho, \mathscr{E}) \in (0, \infty)^2$ at
$\mathscr{E}^{[t]} = 1$, $(\rho, \mathscr{E}) \mapsto 2\rho - \rho \mathscr{E}$ is not concave. -/
theorem not_concaveOn_scaRatioSurrogate :
    ¬ ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ scaRatioSurrogate q.1 q.2 1) := by
  intro hconc
  have hx : ((1 : ℝ), (3 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hy : ((3 : ℝ), (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hmid := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [scaRatioSurrogate_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hmid
  norm_num at hmid

/-- Exact closed-form SINR vs. high-SINR approximation (`Eq. (44)`): for positive power and
channel gain, $\Gamma_{c,u} < \overline{\Gamma}_{c,u}$. -/
theorem closedFormCommonSINR_lt_approxCommonSINR {U : ℕ} {rhoC kappa_u psi : ℝ}
    {rhoP : Fin U → ℝ} (hrhoC : 0 < rhoC) (hkappa : 0 < kappa_u) (hpsi : 0 < psi)
    (hsum : 0 < ∑ k : Fin U, rhoP k) :
    closedFormCommonSINR rhoC rhoP kappa_u psi < approxCommonSINR rhoC rhoP := by
  rw [closedFormCommonSINR_def, approxCommonSINR_def]
  have hkp : 0 < kappa_u * psi := mul_pos hkappa hpsi
  rw [div_lt_div_iff₀ (by positivity) hsum]
  nlinarith

/-- Noise-augmented SCA lower bound on the exact closed-form common SINR: when $\mathscr{E}_u \ge
\sum_{k=1}^U \rho_{p,k} + (\kappa_u \Psi)^{-1}$, `scaRatioSurrogate` is a guaranteed lower
bound on `closedFormCommonSINR`. -/
theorem exact_sinr_sca_lower_bound {U : ℕ} {rhoC kappa_u psi e e0 : ℝ}
    {rhoP : Fin U → ℝ} (hrhoC : 0 ≤ rhoC) (hkappa : 0 < kappa_u) (hpsi : 0 < psi)
    (hrhoP : ∀ k, 0 ≤ rhoP k) (he0 : 0 < e0)
    (he_ge : (∑ k : Fin U, rhoP k) + (kappa_u * psi)⁻¹ ≤ e) :
    scaRatioSurrogate rhoC e e0 ≤ closedFormCommonSINR rhoC rhoP kappa_u psi := by
  have hkp : 0 < kappa_u * psi := mul_pos hkappa hpsi
  have hsum_nonneg : 0 ≤ ∑ k : Fin U, rhoP k := Finset.sum_nonneg fun k _ ↦ hrhoP k
  have he_pos : 0 < e := lt_of_lt_of_le (by positivity) he_ge
  have h1 := scaRatioSurrogate_le_div hrhoC he_pos he0
  have hsinr_eq : closedFormCommonSINR rhoC rhoP kappa_u psi =
      rhoC / ((∑ k : Fin U, rhoP k) + (kappa_u * psi)⁻¹) := by
    rw [closedFormCommonSINR_def]
    field_simp [hkp.ne']
  rw [hsinr_eq]
  exact h1.trans (div_le_div_of_nonneg_left hrhoC (by positivity) he_ge)

/-- Auxiliary variable bundle $(\boldsymbol{\mathcal{A}}, \boldsymbol{\mathcal{B}},
\boldsymbol{\mathcal{C}}, \boldsymbol{\mathcal{D}}, \boldsymbol{\mathcal{E}},
\boldsymbol{\mathcal{F}})$ for the SCA reformulation $\widetilde{\mathcal{P}}4$ (`Eq. (46)`). -/
@[ext]
structure P4AuxVars (U : ℕ) where
  /-- Common-stream normal-argument lower bounds $\mathscr{A}_u$. -/
  auxA : Fin U → ℝ
  /-- Private-stream normal-argument lower bounds $\mathscr{B}_u$. -/
  auxB : Fin U → ℝ
  /-- Common-stream SINR lower bounds $\mathscr{C}_u$. -/
  auxC : Fin U → ℝ
  /-- Private-stream SINR lower bounds $\mathscr{D}_u$. -/
  auxD : Fin U → ℝ
  /-- Common-stream interference upper bounds $\mathscr{E}_u$. -/
  auxE : Fin U → ℝ
  /-- Private-stream interference upper bounds $\mathscr{F}_u$. -/
  auxF : Fin U → ℝ

/-- Feasibility predicate for the SCA subproblem $\widetilde{\mathcal{P}}4$ (`Eqs. (41b)`,
`(42)`, `(43)`, `(45a)`–`(45d)`, `(46)`) around expansion centers $(\boldsymbol{\mathscr{E}}^{[t]},
\boldsymbol{\mathscr{F}}^{[t]})$. -/
def IsFeasibleP4 (p : NetworkParams) (dataCUs : ℝ) (rates : RateSplitVars p.numUsers)
    (eCenter fCenter : Fin p.numUsers → ℝ)
    (aux : P4AuxVars p.numUsers) (power : PowerAllocVars p.numUsers) : Prop :=
  0 ≤ power.commonPower ∧ (∀ u, 0 ≤ power.privatePower u) ∧
    power.commonPower + (∑ u, power.privatePower u) ≤ p.totalPower ∧
    (∀ u, 0 < aux.auxC u ∧ 0 < aux.auxD u ∧ 0 < aux.auxE u ∧ 0 < aux.auxF u) ∧
    (∀ u, ProbabilityTheory.gaussianQ (aux.auxA u) ≤ p.epsTh ∧
      ProbabilityTheory.gaussianQ (aux.auxB u) ≤ p.epsTh) ∧
    (∀ u, aux.auxA u ≤ InformationTheory.fblNormalArg dataCUs
      (fun _ : Fin p.numRx ↦ aux.auxC u) rates.commonRate) ∧
    (∀ u, aux.auxB u ≤ InformationTheory.fblNormalArg dataCUs
      (fun _ : Fin p.numRx ↦ aux.auxD u) (rates.privateRate u)) ∧
    (∀ u, aux.auxC u ≤ scaRatioSurrogate power.commonPower (aux.auxE u) (eCenter u)) ∧
    (∀ u, (∑ k : Fin p.numUsers, power.privatePower k) ≤ aux.auxE u) ∧
    (∀ u, aux.auxD u ≤ scaRatioSurrogate (power.privatePower u) (aux.auxF u) (fCenter u)) ∧
    (∀ u, (∑ k ∈ Finset.univ.erase u, power.privatePower k) ≤ aux.auxF u)

/-- **Constructive inhabitation of `P4AuxVars` and `IsFeasibleP4` (`Eq. (46)`)**: Any feasible
power-allocation iterate `(rates, power)` of `IsFeasibleSubproblem1` with positive transmit
powers and positive effective channel gain $\Psi > 0$ induces a feasible auxiliary variable
bundle `P4AuxVars` for the convex SCA subproblem $\widetilde{\mathcal{P}}4$. -/
theorem exists_feasible_p4_of_subproblem1 {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {pilotCUs dataCUs numTx : ℕ}
    {rates : RateSplitVars p.numUsers} {power : PowerAllocVars p.numUsers}
    (hp : p.IsValid)
    (hpsi : 0 < p2Psi p pilotPower hTilde rMin rMax xi pilotCUs numTx)
    (hsub1 : IsFeasibleSubproblem1 p pilotPower hTilde rMin rMax xi pilotCUs dataCUs numTx
      rates power)
    (hpowC : 0 < power.commonPower) (hpowP : ∀ u, 0 < power.privatePower u) :
    ∃ (eCenter fCenter : Fin p.numUsers → ℝ) (aux : P4AuxVars p.numUsers),
      IsFeasibleP4 p (dataCUs : ℝ) rates eCenter fCenter aux power := by
  set psi := p2Psi p pilotPower hTilde rMin rMax xi pilotCUs numTx
  let eCenter : Fin p.numUsers → ℝ := fun u ↦
    (∑ k : Fin p.numUsers, power.privatePower k) + (largeScaleFading p u * psi)⁻¹
  let fCenter : Fin p.numUsers → ℝ := fun u ↦
    (∑ k ∈ Finset.univ.erase u, power.privatePower k) + (largeScaleFading p u * psi)⁻¹
  let aux : P4AuxVars p.numUsers := {
    auxA := fun u ↦ InformationTheory.fblNormalArg (dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u) rates.commonRate
    auxB := fun u ↦ InformationTheory.fblNormalArg (dataCUs : ℝ)
      (p2PrivateSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u) (rates.privateRate u)
    auxC := fun u ↦ closedFormCommonSINR power.commonPower power.privatePower
      (largeScaleFading p u) psi
    auxD := fun u ↦ closedFormPrivateSINR u power.privatePower (largeScaleFading p u) psi
    auxE := eCenter
    auxF := fCenter
  }
  refine ⟨eCenter, fCenter, aux, hsub1.1, hsub1.2.1, hsub1.2.2.1, fun u ↦ ?_, fun u ↦ ?_,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
    have hsumP : 0 ≤ ∑ k : Fin p.numUsers, power.privatePower k :=
      Finset.sum_nonneg fun k _ ↦ hsub1.2.1 k
    have hsumE : 0 ≤ ∑ k ∈ Finset.univ.erase u, power.privatePower k :=
      Finset.sum_nonneg fun k _ ↦ hsub1.2.1 k
    have hpu : 0 < power.privatePower u := hpowP u
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [aux]; rw [closedFormCommonSINR_def]; positivity
    · dsimp only [aux]; rw [closedFormPrivateSINR_def]; positivity
    · dsimp only [aux, eCenter]; positivity
    · dsimp only [aux, fCenter]; positivity
  · exact ⟨by simpa [commonDEP_def, InformationTheory.fblDecodingError_def] using hsub1.2.2.2.1 u,
      by simpa [privateDEP_def, InformationTheory.fblDecodingError_def] using hsub1.2.2.2.2 u⟩
  · have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
    have hkp : 0 < largeScaleFading p u * psi := mul_pos hkap hpsi
    have hsumP : 0 ≤ ∑ k : Fin p.numUsers, power.privatePower k :=
      Finset.sum_nonneg fun k _ ↦ hsub1.2.1 k
    have he_pos : 0 < eCenter u := by dsimp only [eCenter]; positivity
    refine le_of_eq ?_
    dsimp only [aux]
    rw [scaRatioSurrogate_self power.commonPower he_pos.ne', closedFormCommonSINR_def]
    dsimp only [eCenter]
    field_simp [hkp.ne']
  · have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
    have hkp : 0 < largeScaleFading p u * psi := mul_pos hkap hpsi
    dsimp only [aux, eCenter]
    linarith [inv_pos.mpr hkp]
  · have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
    have hkp : 0 < largeScaleFading p u * psi := mul_pos hkap hpsi
    have hsumE : 0 ≤ ∑ k ∈ Finset.univ.erase u, power.privatePower k :=
      Finset.sum_nonneg fun k _ ↦ hsub1.2.1 k
    have hf_pos : 0 < fCenter u := by dsimp only [fCenter]; positivity
    refine le_of_eq ?_
    dsimp only [aux]
    rw [scaRatioSurrogate_self (power.privatePower u) hf_pos.ne', closedFormPrivateSINR_def]
    dsimp only [fCenter]
    field_simp [hkp.ne']
  · have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
    have hkp : 0 < largeScaleFading p u * psi := mul_pos hkap hpsi
    dsimp only [aux, fCenter]
    linarith [inv_pos.mpr hkp]

end SubproblemIPowerAllocation

/-! ### Section 2: Subproblem II — Rate-Splitting Optimization, Lemma 4, and Lemma 5 -/

section SubproblemIIRateSplitting

/-- Per-user maximum achievable private-stream rate
$\mathcal{R}_{p,u}^\uparrow = C_{p,u}(N_d, \boldsymbol{\Gamma}_{p,u}, \varepsilon_{\mathrm{th}})$
(`Eq. (49b)`). -/
def privateMaxRate {N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin N_R → ℝ) (epsTh : ℝ) : ℝ :=
  InformationTheory.fblAchievableRate dataCUs gammaP epsTh

/-- Defining formula for `privateMaxRate`. -/
theorem privateMaxRate_def {N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin N_R → ℝ) (epsTh : ℝ) :
    privateMaxRate dataCUs gammaP epsTh =
      InformationTheory.fblAchievableRate dataCUs gammaP epsTh :=
  rfl

/-- Feasibility predicate for `Subproblem II` ($\widetilde{\mathcal{P}}2$-II, `Eq. (47)`):
optimizing rate splitting $\boldsymbol{\mathcal{R}}$ for fixed SINR profiles $\boldsymbol{\Gamma}_c,
\boldsymbol{\Gamma}_p$ and blocklength $N_d$. -/
def IsFeasibleSubproblem2 {U N_R : ℕ} (hU : 0 < U) (dataCUs epsTh minRate : ℝ)
    (gammaC gammaP : Fin U → Fin N_R → ℝ) (rates : RateSplitVars U) : Prop :=
  0 ≤ rates.commonRate ∧
    rates.commonRate ≤ minCommonMaxRate hU dataCUs gammaC epsTh ∧
    (∀ u, 0 ≤ rates.privateRate u ∧ rates.privateRate u ≤ privateMaxRate dataCUs (gammaP u) epsTh) ∧
    (∀ u, 0 ≤ rates.userCommonRate u) ∧
    (∑ u : Fin U, rates.userCommonRate u) = rates.commonRate ∧
    (∀ u, minRate ≤ rates.userCommonRate u + rates.privateRate u)

/-- Feasibility predicate for the private-rate subproblem $\widetilde{\mathcal{P}}5$
(`Eq. (50)`). -/
def IsFeasibleP5 {U N_R : ℕ} (dataCUs epsTh : ℝ) (gammaP : Fin U → Fin N_R → ℝ)
    (privateRate : Fin U → ℝ) : Prop :=
  ∀ u : Fin U, 0 ≤ privateRate u ∧ privateRate u ≤ privateMaxRate dataCUs (gammaP u) epsTh

/-- Feasibility predicate for the common-rate subproblem $\widetilde{\mathcal{P}}6$
(`Eq. (51)`) given an optimal private-rate vector $\boldsymbol{\mathcal{R}}_p^*$. -/
def IsFeasibleP6 {U N_R : ℕ} (hU : 0 < U) (dataCUs epsTh minRate : ℝ)
    (gammaC : Fin U → Fin N_R → ℝ) (privRateStar : Fin U → ℝ)
    (commonRate : ℝ) (userCommonRate : Fin U → ℝ) : Prop :=
  0 ≤ commonRate ∧
    commonRate ≤ minCommonMaxRate hU dataCUs gammaC epsTh ∧
    (∀ u, 0 ≤ userCommonRate u) ∧
    (∑ u : Fin U, userCommonRate u) = commonRate ∧
    (∀ u, minRate - privRateStar u ≤ userCommonRate u)

/-- Sequential feasibility lifting (`Eqs. (50)`–`(51)`): any feasible solution of
$\widetilde{\mathcal{P}}5$ followed by any feasible solution of $\widetilde{\mathcal{P}}6$
yields a feasible rate-splitting strategy for $\widetilde{\mathcal{P}}2$-II. -/
theorem subproblem2_feasibility_of_p5_p6 {U N_R : ℕ} {hU : 0 < U}
    {dataCUs epsTh minRate : ℝ} {gammaC gammaP : Fin U → Fin N_R → ℝ}
    {privRate : Fin U → ℝ} {commonRate : ℝ} {userCommonRate : Fin U → ℝ}
    (hp5 : IsFeasibleP5 dataCUs epsTh gammaP privRate)
    (hp6 : IsFeasibleP6 hU dataCUs epsTh minRate gammaC privRate commonRate userCommonRate) :
    IsFeasibleSubproblem2 hU dataCUs epsTh minRate gammaC gammaP
      { commonRate := commonRate, userCommonRate := userCommonRate, privateRate := privRate } := by
  rcases hp6 with ⟨hRc0, hRc_le, huc0, hsum, hmin⟩
  refine ⟨hRc0, hRc_le, hp5, huc0, hsum, fun u ↦ ?_⟩
  linarith [hmin u]

/-- **Lemma 4 (`\label{le4}`, `Appendix E`)**: For $N_R > 0$, $N_d > 0$, positive private SINRs
$\Gamma_{p,u}^{(j)} > 0$, and $\varepsilon_{\mathrm{th}} \in (0, 1/2)$, each user's private-stream
ETR $\mathcal{R}_{p,u} \mapsto \widetilde{\mathcal{R}}_{p,u}(\mathcal{R}_{p,u})$ is strictly
concave on $(0, \mathcal{R}_{p,u}^\uparrow)$. -/
theorem lemma4_privateETR_strictConcaveOn {N_R : ℕ} {dataCUs epsTh : ℝ}
    {gammaP : Fin N_R → ℝ} (hNR : 0 < N_R) (hNd : 0 < dataCUs)
    (hgamma : ∀ j, 0 < gammaP j) (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2) :
    StrictConcaveOn ℝ (Set.Ioo 0 (privateMaxRate dataCUs gammaP epsTh))
      (privateETR dataCUs gammaP) := by
  have heq : privateETR dataCUs gammaP = InformationTheory.fblEffectiveRate dataCUs gammaP :=
    funext fun r ↦ privateETR_def dataCUs gammaP r
  rw [heq, privateMaxRate_def]
  exact InformationTheory.strictConcaveOn_fblEffectiveRate hNR hNd hgamma heps0 heps1

/-- Existence and uniqueness of the per-user optimal private rate $\mathcal{R}_{p,u}^*$ on
$[0, \mathcal{R}_{p,u}^\uparrow]$ (`Eq. (50)`): when $0 < \mathcal{R}_{p,u}^\uparrow$, a
maximizer exists on $[0, \mathcal{R}_{p,u}^\uparrow]$ and is unique on
$(0, \mathcal{R}_{p,u}^\uparrow)$. -/
theorem lemma4_exists_unique_private_maximizer {N_R : ℕ} {dataCUs epsTh : ℝ}
    {gammaP : Fin N_R → ℝ} (hNR : 0 < N_R) (hNd : 0 < dataCUs)
    (hgamma : ∀ j, 0 < gammaP j) (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2)
    (hpos : 0 < privateMaxRate dataCUs gammaP epsTh) :
    (∃ rStar ∈ Set.Icc 0 (privateMaxRate dataCUs gammaP epsTh),
      ∀ r ∈ Set.Icc 0 (privateMaxRate dataCUs gammaP epsTh),
        privateETR dataCUs gammaP r ≤ privateETR dataCUs gammaP rStar) ∧
    (∀ r₁ ∈ Set.Ioo 0 (privateMaxRate dataCUs gammaP epsTh),
      ∀ r₂ ∈ Set.Ioo 0 (privateMaxRate dataCUs gammaP epsTh),
        (∀ r ∈ Set.Ioo 0 (privateMaxRate dataCUs gammaP epsTh),
          privateETR dataCUs gammaP r ≤ privateETR dataCUs gammaP r₁) →
        (∀ r ∈ Set.Ioo 0 (privateMaxRate dataCUs gammaP epsTh),
          privateETR dataCUs gammaP r ≤ privateETR dataCUs gammaP r₂) →
        r₁ = r₂) := by
  set Rup := privateMaxRate dataCUs gammaP epsTh
  refine ⟨?_, ?_⟩
  · have hcomp : IsCompact (Set.Icc (0 : ℝ) Rup) := isCompact_Icc
    have hne : (Set.Icc (0 : ℝ) Rup).Nonempty := ⟨0, ⟨le_rfl, hpos.le⟩⟩
    have hcont : ContinuousOn (privateETR dataCUs gammaP) (Set.Icc 0 Rup) := by
      have heq : privateETR dataCUs gammaP = fun r : ℝ ↦
          r * (1 - ProbabilityTheory.gaussianQ
            (InformationTheory.fblNormalArg dataCUs gammaP r)) :=
        funext fun r ↦ by
          rw [privateETR_def, InformationTheory.fblEffectiveRate_def,
            InformationTheory.fblDecodingError_def]
      rw [heq]
      exact fun r _ ↦ (continuousAt_id.mul (continuousAt_const.sub
        (((ProbabilityTheory.hasDerivAt_gaussianQ _).continuousAt).comp
          (InformationTheory.hasDerivAt_fblNormalArg_rate dataCUs gammaP r).continuousAt)))
        |>.continuousWithinAt
    exact hcomp.exists_isMaxOn hne hcont
  · intro r₁ hr₁ r₂ hr₂ hmax₁ hmax₂
    by_contra hne
    have hconc := lemma4_privateETR_strictConcaveOn hNR hNd hgamma heps0 heps1
    have hmid_mem : (1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂ ∈ Set.Ioo 0 Rup :=
      hconc.1 hr₁ hr₂ (by norm_num) (by norm_num) (by norm_num)
    have hlt := hconc.2 hr₁ hr₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hle1 := hmax₁ _ hmid_mem
    have hle2 := hmax₂ _ hmid_mem
    simp only [smul_eq_mul] at hlt hle1 hle2
    linarith

/-- Minimum per-user common-rate floor $\mathcal{R}_{c,u}^{\min} = \max\{\mathcal{R}_{\min} -
\mathcal{R}_{p,u}^*, 0\}$ (`Eq. (53)`). -/
def commonSplitLowerBound (minRate privRateStar : ℝ) : ℝ :=
  max (minRate - privRateStar) 0

/-- Defining formula for `commonSplitLowerBound`. -/
theorem commonSplitLowerBound_def (minRate privRateStar : ℝ) :
    commonSplitLowerBound minRate privRateStar = max (minRate - privRateStar) 0 :=
  rfl

/-- `commonSplitLowerBound` is always nonnegative. -/
theorem commonSplitLowerBound_nonneg (minRate privRateStar : ℝ) :
    0 ≤ commonSplitLowerBound minRate privRateStar :=
  le_max_right _ _

/-- Feasibility predicate for the inner common-rate linear program $\widetilde{\mathcal{P}}7$
(`Eq. (52)`): $\mathcal{R}_{c,u} \ge \mathcal{R}_{c,u}^{\min}$ and
$\sum_{u \in \mathcal{U}} \mathcal{R}_{c,u} = \mathcal{R}_c$. -/
def IsFeasibleP7 (U : ℕ) (commonRate : ℝ) (lowerBnd : Fin U → ℝ)
    (userCommonRate : Fin U → ℝ) : Prop :=
  (∀ u : Fin U, lowerBnd u ≤ userCommonRate u) ∧
    (∑ u : Fin U, userCommonRate u) = commonRate

/-- Closed-form vertex allocation for $\widetilde{\mathcal{P}}7$ (`Eqs. (53)`–`(54a)`):
assigns the simplex-feasible excess $\mathcal{R}_c - \sum_{k \neq u^*} \mathcal{R}_{c,k}^{\min}$
to a single tie-broken maximizer $u^*$, and $\mathcal{R}_{c,u}^{\min}$ to all $u \neq u^*$. -/
def p7OptimalSplit (U : ℕ) (uStar : Fin U) (commonRate : ℝ)
    (lowerBnd : Fin U → ℝ) : Fin U → ℝ :=
  fun u ↦ if u = uStar then commonRate - ∑ k ∈ Finset.univ.erase uStar, lowerBnd k else lowerBnd u

/-- Defining formula for `p7OptimalSplit`. -/
theorem p7OptimalSplit_def (U : ℕ) (uStar : Fin U) (commonRate : ℝ)
    (lowerBnd : Fin U → ℝ) (u : Fin U) :
    p7OptimalSplit U uStar commonRate lowerBnd u =
      if u = uStar then commonRate - ∑ k ∈ Finset.univ.erase uStar, lowerBnd k else lowerBnd u :=
  rfl

/-- Feasibility of `p7OptimalSplit` whenever the lower bounds fit within $\mathcal{R}_c$
($\sum_{k=1}^U \mathcal{R}_{c,k}^{\min} \le \mathcal{R}_c$). -/
theorem p7OptimalSplit_feasible {U : ℕ} (uStar : Fin U) {commonRate : ℝ}
    {lowerBnd : Fin U → ℝ} (hsum : (∑ k : Fin U, lowerBnd k) ≤ commonRate) :
    IsFeasibleP7 U commonRate lowerBnd (p7OptimalSplit U uStar commonRate lowerBnd) := by
  have hsplit : lowerBnd uStar + ∑ k ∈ Finset.univ.erase uStar, lowerBnd k =
      ∑ k : Fin U, lowerBnd k :=
    Finset.add_sum_erase Finset.univ lowerBnd (Finset.mem_univ uStar)
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [p7OptimalSplit_def]
    by_cases hu : u = uStar
    · subst hu; simp only [↓reduceIte]; linarith
    · simp only [hu, ↓reduceIte]; exact le_rfl
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar), p7OptimalSplit_def]
    simp only [↓reduceIte]
    have herase : (∑ u ∈ Finset.univ.erase uStar,
        p7OptimalSplit U uStar commonRate lowerBnd u) =
        ∑ u ∈ Finset.univ.erase uStar, lowerBnd u :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hne : u ≠ uStar := Finset.ne_of_mem_erase hu
        rw [p7OptimalSplit_def]
        simp only [hne, ↓reduceIte]
    rw [herase]
    ring

/-- Global linear-programming optimality of `p7OptimalSplit` for $\widetilde{\mathcal{P}}7$
(`Eq. (52)`): if $w_{u^*} = \max_{k \in \mathcal{U}} w_k$, then `p7OptimalSplit` maximizes
$\sum_{u=1}^U w_u \mathcal{R}_{c,u}$ over all feasible common-rate splits. -/
theorem p7OptimalSplit_optimal {U : ℕ} {uStar : Fin U} {commonRate : ℝ}
    {lowerBnd w userCommonRate : Fin U → ℝ}
    (hw : ∀ k : Fin U, w k ≤ w uStar)
    (hfeas : IsFeasibleP7 U commonRate lowerBnd userCommonRate) :
    (∑ u : Fin U, w u * userCommonRate u) ≤
      ∑ u : Fin U, w u * p7OptimalSplit U uStar commonRate lowerBnd u := by
  rcases hfeas with ⟨hlow, hsum⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar)]
  have hsum_split : userCommonRate uStar +
      ∑ k ∈ Finset.univ.erase uStar, userCommonRate k = commonRate := by
    rw [Finset.add_sum_erase Finset.univ userCommonRate (Finset.mem_univ uStar), hsum]
  have herase_opt : (∑ u ∈ Finset.univ.erase uStar,
      w u * p7OptimalSplit U uStar commonRate lowerBnd u) =
      ∑ u ∈ Finset.univ.erase uStar, w u * lowerBnd u :=
    Finset.sum_congr rfl fun u hu ↦ by
      have hne : u ≠ uStar := Finset.ne_of_mem_erase hu
      rw [p7OptimalSplit_def]
      simp only [hne, ↓reduceIte]
  rw [herase_opt, p7OptimalSplit_def]
  simp only [↓reduceIte]
  have hdiff : (w uStar * (commonRate - ∑ k ∈ Finset.univ.erase uStar, lowerBnd k) +
      ∑ k ∈ Finset.univ.erase uStar, w k * lowerBnd k) -
      (w uStar * userCommonRate uStar +
        ∑ k ∈ Finset.univ.erase uStar, w k * userCommonRate k) =
      ∑ k ∈ Finset.univ.erase uStar, (w uStar - w k) * (userCommonRate k - lowerBnd k) := by
    have hrc : commonRate - userCommonRate uStar =
        ∑ k ∈ Finset.univ.erase uStar, userCommonRate k := by linarith
    have hsum_exp : ∑ k ∈ Finset.univ.erase uStar,
          (w uStar - w k) * (userCommonRate k - lowerBnd k) =
        w uStar * (∑ k ∈ Finset.univ.erase uStar, userCommonRate k) -
          w uStar * (∑ k ∈ Finset.univ.erase uStar, lowerBnd k) -
          (∑ k ∈ Finset.univ.erase uStar, w k * userCommonRate k) +
          ∑ k ∈ Finset.univ.erase uStar, w k * lowerBnd k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_exp, ← hrc]
    ring
  have hnonneg : 0 ≤ ∑ k ∈ Finset.univ.erase uStar,
      (w uStar - w k) * (userCommonRate k - lowerBnd k) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hw k)) (sub_nonneg.mpr (hlow k))
  linarith

/-- **Sharpness counterexample to literal `Eq. (53)`**: for $U = 2$ symmetric users with
$\mathcal{R}_c = 2$ and $\mathcal{R}_{p,0}^* = \mathcal{R}_{p,1}^* = 0$, the literal formula
$u \mapsto \max\{\mathcal{R}_c - \mathcal{R}_{p,u}^*, 0\}$ assigns $2$ to both users, giving
sum $4 \neq 2 = \mathcal{R}_c$. -/
theorem exists_literal_eq53_infeasible :
    let commonRate : ℝ := 2
    let privRateStar : Fin 2 → ℝ := fun _ ↦ 0
    (∑ u : Fin 2, max (commonRate - privRateStar u) 0) ≠ commonRate := by
  simp

/-- Reduced single-variable common-stream ETR objective of $\widetilde{\mathcal{P}}8$
(`Eq. (54a)`, corrected to use survival factor $1 - \varepsilon_{c, u^*}(\mathcal{R}_c)$ on the
excess term):
$\widetilde{\mathcal{T}}_c(\mathcal{R}_c) = \sum_{k \neq u^*} \mathcal{R}_{c,k}^{\min}
(1 - \varepsilon_{c,k}(\mathcal{R}_c)) + (\mathcal{R}_c - \sum_{k \neq u^*}
\mathcal{R}_{c,k}^{\min})(1 - \varepsilon_{c, u^*}(\mathcal{R}_c))$. -/
def p8CommonObjective {U N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin U → Fin N_R → ℝ)
    (uStar : Fin U) (lowerBnd : Fin U → ℝ) (commonRate : ℝ) : ℝ :=
  (∑ k ∈ Finset.univ.erase uStar,
    lowerBnd k * (1 - commonDEP dataCUs (gammaC k) commonRate)) +
  (commonRate - ∑ k ∈ Finset.univ.erase uStar, lowerBnd k) *
    (1 - commonDEP dataCUs (gammaC uStar) commonRate)

/-- Defining formula for `p8CommonObjective`. -/
theorem p8CommonObjective_def {U N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin U → Fin N_R → ℝ)
    (uStar : Fin U) (lowerBnd : Fin U → ℝ) (commonRate : ℝ) :
    p8CommonObjective dataCUs gammaC uStar lowerBnd commonRate =
      (∑ k ∈ Finset.univ.erase uStar,
        lowerBnd k * (1 - commonDEP dataCUs (gammaC k) commonRate)) +
      (commonRate - ∑ k ∈ Finset.univ.erase uStar, lowerBnd k) *
        (1 - commonDEP dataCUs (gammaC uStar) commonRate) :=
  rfl

/-- Exact agreement between `p8CommonObjective` and `commonTotalETR` evaluated at
`p7OptimalSplit`. -/
theorem p8CommonObjective_eq_commonTotalETR {U N_R : ℕ} (dataCUs : ℝ)
    (gammaC : Fin U → Fin N_R → ℝ) (uStar : Fin U) (lowerBnd : Fin U → ℝ)
    (commonRate : ℝ) :
    p8CommonObjective dataCUs gammaC uStar lowerBnd commonRate =
      commonTotalETR dataCUs gammaC commonRate
        (p7OptimalSplit U uStar commonRate lowerBnd) := by
  rw [p8CommonObjective_def, commonTotalETR_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uStar),
    p7OptimalSplit_def, commonETR_def]
  simp only [↓reduceIte]
  have herase : (∑ k ∈ Finset.univ.erase uStar,
      commonETR dataCUs (gammaC k) commonRate
        (p7OptimalSplit U uStar commonRate lowerBnd k)) =
      ∑ k ∈ Finset.univ.erase uStar,
        lowerBnd k * (1 - commonDEP dataCUs (gammaC k) commonRate) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hne : k ≠ uStar := Finset.ne_of_mem_erase hk
      rw [p7OptimalSplit_def, commonETR_def]
      simp only [hne, ↓reduceIte]
  rw [herase, add_comm]

/-- **Lemma 5 (`\label{le5}`, `Eq. (54)`, `Appendix F`)**: For $U > 0$, $N_R > 0$, $N_d > 0$,
positive common SINRs, $\varepsilon_{\mathrm{th}} \in (0, 1/2)$, nonnegative lower bounds
$l_k \ge 0$, and $c_{u^*} = \sum_{k \neq u^*} l_k < \mathcal{R}_c^\uparrow$, the reduced
common-stream ETR objective `p8CommonObjective` is strictly concave on
$(c_{u^*}, \mathcal{R}_c^\uparrow)$ (and hence on $(0, \mathcal{R}_c^\uparrow)$ when
$c_{u^*} = 0$). -/
theorem lemma5_p8_strictConcaveOn {U N_R : ℕ} {hU : 0 < U} {dataCUs epsTh : ℝ}
    {gammaC : Fin U → Fin N_R → ℝ} (uStar : Fin U) {lowerBnd : Fin U → ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hgamma : ∀ u j, 0 < gammaC u j)
    (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2)
    (hlow : ∀ k, 0 ≤ lowerBnd k)
    (hc_lt : (∑ k ∈ Finset.univ.erase uStar, lowerBnd k) <
      minCommonMaxRate hU dataCUs gammaC epsTh) :
    StrictConcaveOn ℝ
      (Set.Ioo (∑ k ∈ Finset.univ.erase uStar, lowerBnd k)
        (minCommonMaxRate hU dataCUs gammaC epsTh))
      (p8CommonObjective dataCUs gammaC uStar lowerBnd) := by
  set c : ℝ := ∑ k ∈ Finset.univ.erase uStar, lowerBnd k
  set RcUp : ℝ := minCommonMaxRate hU dataCUs gammaC epsTh
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun k _ ↦ hlow k
  have hsub_u : Set.Ioo c RcUp ⊆ Set.Ioo c (commonMaxRate dataCUs (gammaC uStar) epsTh) :=
    Set.Ioo_subset_Ioo_right (minCommonMaxRate_le hU dataCUs gammaC epsTh uStar)
  have hstrict_u : StrictConcaveOn ℝ (Set.Ioo c RcUp)
      (fun r ↦ (r - c) * (1 - commonDEP dataCUs (gammaC uStar) r)) := by
    have haff := InformationTheory.strictConcaveOn_affine_one_sub_fblDecodingError
      hNR hNd (hgamma uStar) heps0 heps1 hc0
      (hc_lt.trans_le (minCommonMaxRate_le hU dataCUs gammaC epsTh uStar))
    have heq : (fun r : ℝ ↦ (r - c) * (1 - commonDEP dataCUs (gammaC uStar) r)) =
        fun r : ℝ ↦ (r - c) * (1 - InformationTheory.fblDecodingError dataCUs (gammaC uStar) r) :=
      funext fun r ↦ by rw [commonDEP_def]
    rw [heq]
    exact ⟨convex_Ioo c RcUp, fun x hx y hy hxy a b ha hb hab ↦
      haff.2 (hsub_u hx) (hsub_u hy) hxy ha hb hab⟩
  have hconc_sum : ConcaveOn ℝ (Set.Ioo c RcUp)
      (fun r : ℝ ↦ ∑ k ∈ Finset.univ.erase uStar,
        lowerBnd k * (1 - commonDEP dataCUs (gammaC k) r)) := by
    refine ⟨convex_Ioo c RcUp, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsub_k : Set.Ioo c RcUp ⊆ Set.Ioo 0 (commonMaxRate dataCUs (gammaC k) epsTh) :=
      Set.Ioo_subset_Ioo hc0 (minCommonMaxRate_le hU dataCUs gammaC epsTh k)
    have hck : ConcaveOn ℝ (Set.Ioo c RcUp)
        (fun r ↦ 1 - commonDEP dataCUs (gammaC k) r) := by
      have hc := InformationTheory.concaveOn_one_sub_fblDecodingError
        hNR hNd (hgamma k) heps0 heps1
      have heq : (fun r : ℝ ↦ 1 - commonDEP dataCUs (gammaC k) r) =
          fun r : ℝ ↦ 1 - InformationTheory.fblDecodingError dataCUs (gammaC k) r :=
        funext fun r ↦ by rw [commonDEP_def]
      rw [heq]
      exact ⟨convex_Ioo c RcUp, fun x hx y hy a b ha hb hab ↦
        hc.2 (hsub_k hx) (hsub_k hy) ha hb hab⟩
    have hk_ineq := hck.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hk_ineq
    calc a * (lowerBnd k * (1 - commonDEP dataCUs (gammaC k) x)) +
          b * (lowerBnd k * (1 - commonDEP dataCUs (gammaC k) y))
        = lowerBnd k * (a * (1 - commonDEP dataCUs (gammaC k) x) +
            b * (1 - commonDEP dataCUs (gammaC k) y)) := by ring
      _ ≤ lowerBnd k * (1 - commonDEP dataCUs (gammaC k) (a * x + b * y)) :=
          mul_le_mul_of_nonneg_left hk_ineq (hlow k)
  have heq_obj : p8CommonObjective dataCUs gammaC uStar lowerBnd =
      fun r : ℝ ↦ (∑ k ∈ Finset.univ.erase uStar,
        lowerBnd k * (1 - commonDEP dataCUs (gammaC k) r)) +
        (r - c) * (1 - commonDEP dataCUs (gammaC uStar) r) :=
    funext fun r ↦ p8CommonObjective_def dataCUs gammaC uStar lowerBnd r
  rw [heq_obj]
  refine ⟨convex_Ioo c RcUp, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h1 := hconc_sum.2 hx hy ha.le hb.le hab
  have h2 := hstrict_u.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

end SubproblemIIRateSplitting

end Papers.arxiv_2402_16027

end
