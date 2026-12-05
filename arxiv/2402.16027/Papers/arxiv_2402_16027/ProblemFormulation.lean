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

public import Papers.arxiv_2402_16027.ClosedFormSINR
public import Papers.arxiv_2402_16027.SystemModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Problem Formulation and Optimality Analysis for RSMA-mMIMO-xURLLC

This module formalizes the joint rate-splitting, power-allocation, transmit-antenna-selection,
and pilot/data blocklength optimization problems ($\mathcal{P}1$, $\mathcal{P}2$, and
$\widetilde{\mathcal{P}}2$), together with the decoding error probability (DEP) monotonicity
analysis (`Lemma 2`) and optimality conditions (`Corollary 1`) of Chen, Lu, Zhang, Deng, and
Nallanathan, *Enhancing xURLLC with RSMA-Assisted Massive-MIMO Networks: Performance Analysis
and Optimization* (`arXiv:2402.16027v1`).

## Main declarations

- **Decision variables and objective (`Eqs. (23)`, `(38)`, `(48)`)**:
  `Papers.arxiv_2402_16027.RateSplitVars`,
  `Papers.arxiv_2402_16027.PowerAllocVars`,
  `Papers.arxiv_2402_16027.ResourceAllocVars`,
  `Papers.arxiv_2402_16027.commonTotalETR`, `Papers.arxiv_2402_16027.commonTotalETR_def`,
  `Papers.arxiv_2402_16027.privateTotalETR`, `Papers.arxiv_2402_16027.privateTotalETR_def`,
  `Papers.arxiv_2402_16027.totalETR`, `Papers.arxiv_2402_16027.totalETR_def`,
  `Papers.arxiv_2402_16027.minCommonMaxRate`, `Papers.arxiv_2402_16027.minCommonMaxRate_def`.
- **Optimization problems $\mathcal{P}1$, $\mathcal{P}2$, and $\widetilde{\mathcal{P}}2$**:
  `Papers.arxiv_2402_16027.p2Psi`, `Papers.arxiv_2402_16027.p2CommonSINR`,
  `Papers.arxiv_2402_16027.p2PrivateSINR`,
  `Papers.arxiv_2402_16027.IsFeasibleP1`, `Papers.arxiv_2402_16027.IsFeasibleP2`,
  `Papers.arxiv_2402_16027.IsFeasibleP2Tilde`,
  `Papers.arxiv_2402_16027.p2Objective`,
  `Papers.arxiv_2402_16027.IsOptimalP2`, `Papers.arxiv_2402_16027.IsOptimalP2Tilde`.
- **DEP monotonicity (`Lemma 2`, `Eqs. (B-1)`–`(B-2)`)**:
  `Papers.arxiv_2402_16027.lemma2_commonDEP_strictAntiOn_dataCUs`,
  `Papers.arxiv_2402_16027.lemma2_privateDEP_strictAntiOn_dataCUs`,
  `Papers.arxiv_2402_16027.lemma2_commonDEP_strictMono_rate`,
  `Papers.arxiv_2402_16027.lemma2_privateDEP_strictMono_rate`,
  `Papers.arxiv_2402_16027.lemma2_commonDEP_strictAntiOn_commonPower`,
  `Papers.arxiv_2402_16027.lemma2_privateDEP_strictAntiOn_privatePower`,
  `Papers.arxiv_2402_16027.hasDerivAt_commonDEP_rate`.
- **Optimality conditions (`Corollary 1`, `Appendix C`) and sharpness witnesses**:
  `Papers.arxiv_2402_16027.corollary1_pilot_length_reduction`,
  `Papers.arxiv_2402_16027.corollary1_common_split_active`,
  `Papers.arxiv_2402_16027.corollary1_private_reliability_active`,
  `Papers.arxiv_2402_16027.corollary1_common_bottleneck_active`,
  `Papers.arxiv_2402_16027.exists_not_all_commonDEP_eq_epsTh`,
  `Papers.arxiv_2402_16027.exists_interior_etr_strictly_gt_boundary`.

## Source correspondence

From `arXiv_RSMA_mMIMO_xURLLC.tex` (`arXiv:2402.16027v1`):

- **Section III-A (`Eqs. (23a)`–`(23k)`)**: `RateSplitVars`, `PowerAllocVars`,
  `ResourceAllocVars`, `totalETR`, `minCommonMaxRate`, `IsFeasibleP1`.
- **Section III-B (`Eqs. (38a)`–`(38e)`)**: `p2Psi`, `p2CommonSINR`, `p2PrivateSINR`,
  `IsFeasibleP2`, `p2Objective`, `IsOptimalP2`.
- **Section III-C, Lemma 2 (`\label{le2}`, `Eqs. (B-1)`–`(B-2)`)**:
  `lemma2_commonDEP_strictAntiOn_dataCUs`, `lemma2_privateDEP_strictAntiOn_dataCUs`,
  `lemma2_commonDEP_strictMono_rate`, `lemma2_privateDEP_strictMono_rate`,
  `lemma2_commonDEP_strictAntiOn_commonPower`, `lemma2_privateDEP_strictAntiOn_privatePower`,
  `hasDerivAt_commonDEP_rate`.
- **Section III-C, Corollary 1 (`\label{coro1}`, `Appendix C`) & $\widetilde{\mathcal{P}}2$
  (`Eqs. (39a)`–`(39c)`)**: `corollary1_pilot_length_reduction`,
  `corollary1_common_split_active`, `corollary1_private_reliability_active`,
  `corollary1_common_bottleneck_active`, `IsFeasibleP2Tilde`, `IsOptimalP2Tilde`,
  `exists_not_all_commonDEP_eq_epsTh`, `exists_interior_etr_strictly_gt_boundary`.

## Formalization Notes

1. **Section III-C, Lemma 2 (`Eq. (B-1)`, `arXiv:2402.16027v1`)**: The strict decrease of
   $\varepsilon_{c,u}(N_d, \boldsymbol{\rho}, \mathcal{R}_c)$ and
   $\varepsilon_{p,u}(N_d, \boldsymbol{\rho}, \mathcal{R}_{p,u})$ with respect to $N_d > 0$
   requires the rate to lie strictly below the Shannon sum capacity
   $\sum_{j=1}^{N_R} \log_2(1 + \Gamma^{(j)})$
   (guaranteed in the xURLLC regime $\varepsilon \le \varepsilon_{\mathrm{th}} < 1/2$);
   above Shannon capacity the normal-approximation DEP strictly increases with $N_d$. Also,
   the closing sentence of Appendix B (line 1400) has a
   typographical slip stating that $\varepsilon_{p,u}$ "monotonically decreases" with
   $\mathcal{R}_{p,u}$ (contradicting Eq. `(B-2)` and Lemma 2 itself, which state strict increase).
2. **Section III-C, Corollary 1 (`Eqs. (38b)`–`(38c)`, `Appendix C`, `arXiv:2402.16027v1`)**:
   - Because $\mathcal{R}_c$ is a single common scalar shared across all users $u \in \mathcal{U}$,
     whenever $U \ge 2$ users have distinct distances $d_{u_0} \neq d_{u_1}$ (hence distinct
     $\kappa_{u_0} \neq \kappa_{u_1}$ and $\Gamma_{c, u_0} \neq \Gamma_{c, u_1}$), the common
     reliability constraint `(38b)` cannot hold with equality for all $u \in \mathcal{U}$
     simultaneously (`exists_not_all_commonDEP_eq_epsTh`); at most the bottleneck user
     $\arg\min_{u \in \mathcal{U}} C_{c,u}$ attains equality
     (`corollary1_common_bottleneck_active`).
   - Activity of `(38b)` and `(38c)` at an optimal solution holds if and only if the marginal
     effective transmission rate $\partial [R(1 - \varepsilon)] / \partial R$ remains nonnegative
     at the threshold rate $R^\uparrow$, i.e. $(1 - \varepsilon_{\mathrm{th}}) - R^\uparrow \beta
     \phi(Q^{-1}(\varepsilon_{\mathrm{th}})) \ge 0$ (`corollary1_private_reliability_active`).
     When this boundary derivative is negative (for instance at $N_d = 100$, $\Gamma = 15$,
     $\varepsilon_{\mathrm{th}} = Q(1)$), an interior rate strictly below $R^\uparrow$ achieves a
     strictly larger effective transmission rate than the active boundary
     (`exists_interior_etr_strictly_gt_boundary`).
   - In Appendix C (line 1406), the $N_p = N_T$ reduction relies on scaling $\rho_p^* =
     (N_p^\dagger / N_T) \rho_p^\dagger$ so that the pilot energy product $N_p \rho_p$ is
     preserved (`corollary1_pilot_length_reduction`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2402_16027

/-! ### Section 1: Decision Variables, Total ETR, and Problems P1, P2, P2-Tilde -/

section ProblemDefinitions

/-- Rate-splitting decision vector $\boldsymbol{\mathcal{R}}$ comprising the super-common
rate $\mathcal{R}_c$, per-user common split rates $\mathcal{R}_{c,u}$, and per-user private
rates $\mathcal{R}_{p,u}$. -/
@[ext]
structure RateSplitVars (U : ℕ) where
  /-- Common-stream transmission rate $\mathcal{R}_c$. -/
  commonRate : ℝ
  /-- Per-user allocated common-stream rate $\mathcal{R}_{c,u}$. -/
  userCommonRate : Fin U → ℝ
  /-- Per-user allocated private-stream rate $\mathcal{R}_{p,u}$. -/
  privateRate : Fin U → ℝ

/-- Downlink transmit power allocation vector $\boldsymbol{\rho} = [\rho_c, \rho_{p,1}, \dots,
\rho_{p,U}]^{\mathrm{T}}$. -/
@[ext]
structure PowerAllocVars (U : ℕ) where
  /-- Common-stream transmit power $\rho_c$. -/
  commonPower : ℝ
  /-- Per-user private-stream transmit power $\rho_{p,u}$. -/
  privatePower : Fin U → ℝ

/-- Joint resource allocation decision tuple $(N_p, N_d, N_T, \boldsymbol{\mathcal{R}},
\boldsymbol{\rho})$ for $\mathcal{P}1$ and $\mathcal{P}2$. -/
@[ext]
structure ResourceAllocVars (U : ℕ) where
  /-- Uplink pilot channel uses $N_p$. -/
  pilotCUs : ℕ
  /-- Downlink short-packet data channel uses $N_d$. -/
  dataCUs : ℕ
  /-- Active transmit antennas $N_T$. -/
  numTx : ℕ
  /-- Rate-splitting variables $\boldsymbol{\mathcal{R}}$. -/
  rates : RateSplitVars U
  /-- Power allocation variables $\boldsymbol{\rho}$. -/
  power : PowerAllocVars U

/-- Total common-stream effective transmission rate
$\mathcal{T}_c(\boldsymbol{\mathcal{R}}_c) = \sum_{u=1}^U \mathcal{R}_{c,u}(1 -
\varepsilon_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \mathcal{R}_c))$ (`Eq. (48a)`). -/
def commonTotalETR {U N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin U → Fin N_R → ℝ)
    (commonRate : ℝ) (userCommonRate : Fin U → ℝ) : ℝ :=
  ∑ u : Fin U, commonETR dataCUs (gammaC u) commonRate (userCommonRate u)

/-- Defining formula for `commonTotalETR`. -/
theorem commonTotalETR_def {U N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin U → Fin N_R → ℝ)
    (commonRate : ℝ) (userCommonRate : Fin U → ℝ) :
    commonTotalETR dataCUs gammaC commonRate userCommonRate =
      ∑ u : Fin U, commonETR dataCUs (gammaC u) commonRate (userCommonRate u) :=
  rfl

/-- Total private-stream effective transmission rate
$\mathcal{T}_p(\boldsymbol{\mathcal{R}}_p) = \sum_{u=1}^U \mathcal{R}_{p,u}(1 -
\varepsilon_{p,u}(N_d, \boldsymbol{\Gamma}_{p,u}, \mathcal{R}_{p,u}))$ (`Eq. (48b)`). -/
def privateTotalETR {U N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin U → Fin N_R → ℝ)
    (privateRate : Fin U → ℝ) : ℝ :=
  ∑ u : Fin U, privateETR dataCUs (gammaP u) (privateRate u)

/-- Defining formula for `privateTotalETR`. -/
theorem privateTotalETR_def {U N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin U → Fin N_R → ℝ)
    (privateRate : Fin U → ℝ) :
    privateTotalETR dataCUs gammaP privateRate =
      ∑ u : Fin U, privateETR dataCUs (gammaP u) (privateRate u) :=
  rfl

/-- Total system effective transmission rate $\mathcal{T} = \sum_{u \in \mathcal{U}}
(\widetilde{\mathcal{R}}_{c,u} + \widetilde{\mathcal{R}}_{p,u})$ (`Eqs. (23a)`, `(38a)`). -/
def totalETR {U N_R : ℕ} (dataCUs : ℝ) (gammaC gammaP : Fin U → Fin N_R → ℝ)
    (rates : RateSplitVars U) : ℝ :=
  ∑ u : Fin U, (commonETR dataCUs (gammaC u) rates.commonRate (rates.userCommonRate u) +
    privateETR dataCUs (gammaP u) (rates.privateRate u))

/-- Defining formula for `totalETR`. -/
theorem totalETR_def {U N_R : ℕ} (dataCUs : ℝ) (gammaC gammaP : Fin U → Fin N_R → ℝ)
    (rates : RateSplitVars U) :
    totalETR dataCUs gammaC gammaP rates =
      ∑ u : Fin U, (commonETR dataCUs (gammaC u) rates.commonRate (rates.userCommonRate u) +
        privateETR dataCUs (gammaP u) (rates.privateRate u)) :=
  rfl

/-- Decomposition $\mathcal{T} = \mathcal{T}_c(\boldsymbol{\mathcal{R}}_c) +
\mathcal{T}_p(\boldsymbol{\mathcal{R}}_p)$ (`Eq. (47a)`). -/
theorem totalETR_eq_add {U N_R : ℕ} (dataCUs : ℝ) (gammaC gammaP : Fin U → Fin N_R → ℝ)
    (rates : RateSplitVars U) :
    totalETR dataCUs gammaC gammaP rates =
      commonTotalETR dataCUs gammaC rates.commonRate rates.userCommonRate +
        privateTotalETR dataCUs gammaP rates.privateRate := by
  rw [totalETR_def, commonTotalETR_def, privateTotalETR_def, Finset.sum_add_distrib]

/-- Bottleneck common-stream maximum achievable rate
$\mathcal{R}_c^\uparrow = \min_{u \in \mathcal{U}} C_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u},
\varepsilon_{\mathrm{th}})$ (`Eqs. (23e)`, `(38d)`, `(49a)`). -/
def minCommonMaxRate {U N_R : ℕ} (hU : 0 < U) (dataCUs : ℝ)
    (gammaC : Fin U → Fin N_R → ℝ) (epsTh : ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hU⟩, Finset.mem_univ _⟩
    (fun u ↦ commonMaxRate dataCUs (gammaC u) epsTh)

/-- Defining formula for `minCommonMaxRate`. -/
theorem minCommonMaxRate_def {U N_R : ℕ} (hU : 0 < U) (dataCUs : ℝ)
    (gammaC : Fin U → Fin N_R → ℝ) (epsTh : ℝ) :
    minCommonMaxRate hU dataCUs gammaC epsTh =
      Finset.univ.inf' ⟨⟨0, hU⟩, Finset.mem_univ _⟩
        (fun u ↦ commonMaxRate dataCUs (gammaC u) epsTh) :=
  rfl

/-- Each user's maximum common rate dominates `minCommonMaxRate`. -/
theorem minCommonMaxRate_le {U N_R : ℕ} (hU : 0 < U) (dataCUs : ℝ)
    (gammaC : Fin U → Fin N_R → ℝ) (epsTh : ℝ) (u : Fin U) :
    minCommonMaxRate hU dataCUs gammaC epsTh ≤ commonMaxRate dataCUs (gammaC u) epsTh :=
  Finset.inf'_le _ (Finset.mem_univ u)

/-- Characterization of `r ≤ minCommonMaxRate`: $\mathcal{R}_c \le \min_{u \in \mathcal{U}}
C_{c,u} \iff \forall u, \mathcal{R}_c \le C_{c,u}$. -/
theorem le_minCommonMaxRate_iff {U N_R : ℕ} (hU : 0 < U) (dataCUs : ℝ)
    (gammaC : Fin U → Fin N_R → ℝ) (epsTh r : ℝ) :
    r ≤ minCommonMaxRate hU dataCUs gammaC epsTh ↔
      ∀ u : Fin U, r ≤ commonMaxRate dataCUs (gammaC u) epsTh :=
  ⟨fun h u ↦ h.trans (minCommonMaxRate_le hU dataCUs gammaC epsTh u),
    fun h ↦ Finset.le_inf' _ _ fun u _ ↦ h u⟩

/-- Feasibility predicate for problem $\mathcal{P}1$ (`Eqs. (23b)`–`(23k)`). -/
def IsFeasibleP1 (p : NetworkParams)
    (gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ)
    (x : ResourceAllocVars p.numUsers) : Prop :=
  0 < x.numTx ∧ 0 < x.dataCUs ∧
    x.numTx ≤ x.pilotCUs + x.dataCUs ∧
    (x.pilotCUs : ℝ) + (x.dataCUs : ℝ) ≤ totalChannelUses p ∧
    x.numTx ≤ x.pilotCUs ∧
    (∀ u, commonDEP (x.dataCUs : ℝ) (gammaC u) x.rates.commonRate ≤ p.epsTh) ∧
    (∀ u, privateDEP (x.dataCUs : ℝ) (gammaP u) (x.rates.privateRate u) ≤ p.epsTh) ∧
    0 ≤ x.rates.commonRate ∧
    (∀ u, x.rates.commonRate ≤ commonMaxRate (x.dataCUs : ℝ) (gammaC u) p.epsTh) ∧
    (∑ u, x.rates.userCommonRate u) ≤ x.rates.commonRate ∧
    (∀ u, p.minRate ≤ x.rates.userCommonRate u + x.rates.privateRate u) ∧
    x.power.commonPower + (∑ u, x.power.privatePower u) ≤ p.totalPower ∧
    (∀ u, 0 ≤ x.rates.userCommonRate u ∧ 0 ≤ x.rates.privateRate u) ∧
    0 ≤ x.power.commonPower ∧ (∀ u, 0 ≤ x.power.privatePower u)

/-- Defining predicate for `IsFeasibleP1`. -/
theorem isFeasibleP1_def (p : NetworkParams)
    (gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ)
    (x : ResourceAllocVars p.numUsers) :
    IsFeasibleP1 p gammaC gammaP x ↔
      0 < x.numTx ∧ 0 < x.dataCUs ∧
        x.numTx ≤ x.pilotCUs + x.dataCUs ∧
        (x.pilotCUs : ℝ) + (x.dataCUs : ℝ) ≤ totalChannelUses p ∧
        x.numTx ≤ x.pilotCUs ∧
        (∀ u, commonDEP (x.dataCUs : ℝ) (gammaC u) x.rates.commonRate ≤ p.epsTh) ∧
        (∀ u, privateDEP (x.dataCUs : ℝ) (gammaP u) (x.rates.privateRate u) ≤ p.epsTh) ∧
        0 ≤ x.rates.commonRate ∧
        (∀ u, x.rates.commonRate ≤ commonMaxRate (x.dataCUs : ℝ) (gammaC u) p.epsTh) ∧
        (∑ u, x.rates.userCommonRate u) ≤ x.rates.commonRate ∧
        (∀ u, p.minRate ≤ x.rates.userCommonRate u + x.rates.privateRate u) ∧
        x.power.commonPower + (∑ u, x.power.privatePower u) ≤ p.totalPower ∧
        (∀ u, 0 ≤ x.rates.userCommonRate u ∧ 0 ≤ x.rates.privateRate u) ∧
        0 ≤ x.power.commonPower ∧ (∀ u, 0 ≤ x.power.privatePower u) :=
  Iff.rfl

theorem IsFeasibleP1.numTx_pos {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x) : 0 < x.numTx :=
  hx.1

theorem IsFeasibleP1.dataCUs_pos {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x) : 0 < x.dataCUs :=
  hx.2.1

theorem IsFeasibleP1.commonDEP_le {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x)
    (u : Fin p.numUsers) : commonDEP (x.dataCUs : ℝ) (gammaC u) x.rates.commonRate ≤ p.epsTh :=
  hx.2.2.2.2.2.1 u

theorem IsFeasibleP1.privateDEP_le {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x)
    (u : Fin p.numUsers) :
    privateDEP (x.dataCUs : ℝ) (gammaP u) (x.rates.privateRate u) ≤ p.epsTh :=
  hx.2.2.2.2.2.2.1 u

theorem IsFeasibleP1.commonRate_nonneg {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x) :
    0 ≤ x.rates.commonRate :=
  hx.2.2.2.2.2.2.2.1

theorem IsFeasibleP1.commonRate_le {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x)
    (u : Fin p.numUsers) :
    x.rates.commonRate ≤ commonMaxRate (x.dataCUs : ℝ) (gammaC u) p.epsTh :=
  hx.2.2.2.2.2.2.2.2.1 u

theorem IsFeasibleP1.sum_userCommonRate_le {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x) :
    (∑ u, x.rates.userCommonRate u) ≤ x.rates.commonRate :=
  hx.2.2.2.2.2.2.2.2.2.1

theorem IsFeasibleP1.minRate_le {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x)
    (u : Fin p.numUsers) : p.minRate ≤ x.rates.userCommonRate u + x.rates.privateRate u :=
  hx.2.2.2.2.2.2.2.2.2.2.1 u

theorem IsFeasibleP1.power_sum_le {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x) :
    x.power.commonPower + (∑ u, x.power.privatePower u) ≤ p.totalPower :=
  hx.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsFeasibleP1.userCommonRate_nonneg {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x)
    (u : Fin p.numUsers) : 0 ≤ x.rates.userCommonRate u :=
  (hx.2.2.2.2.2.2.2.2.2.2.2.2.1 u).1

theorem IsFeasibleP1.privateRate_nonneg {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x)
    (u : Fin p.numUsers) : 0 ≤ x.rates.privateRate u :=
  (hx.2.2.2.2.2.2.2.2.2.2.2.2.1 u).2

theorem IsFeasibleP1.commonPower_nonneg {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x) :
    0 ≤ x.power.commonPower :=
  hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsFeasibleP1.privatePower_nonneg {p : NetworkParams}
    {gammaC gammaP : Fin p.numUsers → Fin p.numRx → ℝ}
    {x : ResourceAllocVars p.numUsers} (hx : IsFeasibleP1 p gammaC gammaP x)
    (u : Fin p.numUsers) : 0 ≤ x.power.privatePower u :=
  hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u

/-- Effective channel-precoder gain $\Psi$ evaluated at pilot length $N_p$, pilot power $\rho_p$,
and active transmit antennas $N_T$ (`Eq. (36)`). -/
def p2Psi (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs numTx : ℕ) : ℝ :=
  psiFactor numTx (Real.sqrt p.smallScaleVar) ((pilotCUs : ℝ) * pilotPower)
    p.wavelength hTilde rMin rMax xi

/-- Defining formula for `p2Psi`. -/
theorem p2Psi_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs numTx : ℕ) :
    p2Psi p pilotPower hTilde rMin rMax xi pilotCUs numTx =
      psiFactor numTx (Real.sqrt p.smallScaleVar) ((pilotCUs : ℝ) * pilotPower)
        p.wavelength hTilde rMin rMax xi :=
  rfl

/-- Closed-form common-stream SINR vector $\boldsymbol{\Gamma}_{c,u}$ across all $N_R$
antennas of user $u$ in problem $\mathcal{P}2$ (`Eqs. (28a)`, `(38)`). -/
def p2CommonSINR (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs numTx : ℕ)
    (power : PowerAllocVars p.numUsers) (u : Fin p.numUsers) : Fin p.numRx → ℝ :=
  fun _ ↦ closedFormCommonSINR power.commonPower power.privatePower
    (largeScaleFading p u) (p2Psi p pilotPower hTilde rMin rMax xi pilotCUs numTx)

/-- Defining formula for `p2CommonSINR`. -/
theorem p2CommonSINR_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs numTx : ℕ)
    (power : PowerAllocVars p.numUsers) (u : Fin p.numUsers) :
    p2CommonSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u =
      fun _ ↦ closedFormCommonSINR power.commonPower power.privatePower
        (largeScaleFading p u) (p2Psi p pilotPower hTilde rMin rMax xi pilotCUs numTx) :=
  rfl

/-- Closed-form private-stream SINR vector $\boldsymbol{\Gamma}_{p,u}$ across all $N_R$
antennas of user $u$ in problem $\mathcal{P}2$ (`Eqs. (28b)`, `(38)`). -/
def p2PrivateSINR (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs numTx : ℕ)
    (power : PowerAllocVars p.numUsers) (u : Fin p.numUsers) : Fin p.numRx → ℝ :=
  fun _ ↦ closedFormPrivateSINR u power.privatePower
    (largeScaleFading p u) (p2Psi p pilotPower hTilde rMin rMax xi pilotCUs numTx)

/-- Defining formula for `p2PrivateSINR`. -/
theorem p2PrivateSINR_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (pilotCUs numTx : ℕ)
    (power : PowerAllocVars p.numUsers) (u : Fin p.numUsers) :
    p2PrivateSINR p pilotPower hTilde rMin rMax xi pilotCUs numTx power u =
      fun _ ↦ closedFormPrivateSINR u power.privatePower
        (largeScaleFading p u) (p2Psi p pilotPower hTilde rMin rMax xi pilotCUs numTx) :=
  rfl

/-- Feasibility predicate for the closed-form problem $\mathcal{P}2$ (`Eqs. (38b)`–`(38e)`). -/
def IsFeasibleP2 (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) : Prop :=
  IsFeasibleP1 p
    (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power)
    (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power) x

/-- Defining predicate for `IsFeasibleP2`. -/
theorem isFeasibleP2_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) :
    IsFeasibleP2 p pilotPower hTilde rMin rMax xi x ↔
      IsFeasibleP1 p
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power) x :=
  Iff.rfl

/-- Objective value $\mathcal{T}(N_p, N_d, N_T, \boldsymbol{\mathcal{R}}, \boldsymbol{\rho})$
of problem $\mathcal{P}2$ (`Eq. (38a)`). -/
def p2Objective (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) : ℝ :=
  totalETR (x.dataCUs : ℝ)
    (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power)
    (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power) x.rates

/-- Defining formula for `p2Objective`. -/
theorem p2Objective_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) :
    p2Objective p pilotPower hTilde rMin rMax xi x =
      totalETR (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power) x.rates :=
  rfl

/-- Global optimality predicate for $\mathcal{P}2$. -/
def IsOptimalP2 (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) : Prop :=
  IsFeasibleP2 p pilotPower hTilde rMin rMax xi x ∧
    ∀ y, IsFeasibleP2 p pilotPower hTilde rMin rMax xi y →
      p2Objective p pilotPower hTilde rMin rMax xi y ≤
        p2Objective p pilotPower hTilde rMin rMax xi x

/-- Feasibility predicate for the reduced problem $\widetilde{\mathcal{P}}2$
(`Eqs. (39a)`–`(39c)`), incorporating $N_p = N_T$ and $\sum_{u=1}^U \mathcal{R}_{c,u} =
\mathcal{R}_c$. -/
def IsFeasibleP2Tilde (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) : Prop :=
  IsFeasibleP2 p pilotPower hTilde rMin rMax xi x ∧
    x.pilotCUs = x.numTx ∧
    (∑ u, x.rates.userCommonRate u) = x.rates.commonRate

/-- Defining predicate for `IsFeasibleP2Tilde`. -/
theorem isFeasibleP2Tilde_def (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) :
    IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi x ↔
      IsFeasibleP2 p pilotPower hTilde rMin rMax xi x ∧
        x.pilotCUs = x.numTx ∧
        (∑ u, x.rates.userCommonRate u) = x.rates.commonRate :=
  Iff.rfl

/-- Any feasible solution of $\widetilde{\mathcal{P}}2$ is feasible for $\mathcal{P}2$. -/
theorem IsFeasibleP2Tilde.toP2 {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {x : ResourceAllocVars p.numUsers}
    (hx : IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi x) :
    IsFeasibleP2 p pilotPower hTilde rMin rMax xi x :=
  hx.1

/-- Global optimality predicate for $\widetilde{\mathcal{P}}2$. -/
def IsOptimalP2Tilde (p : NetworkParams) (pilotPower hTilde rMin rMax : ℝ)
    (xi : Fin p.numUsers → ℝ) (x : ResourceAllocVars p.numUsers) : Prop :=
  IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi x ∧
    ∀ y, IsFeasibleP2Tilde p pilotPower hTilde rMin rMax xi y →
      p2Objective p pilotPower hTilde rMin rMax xi y ≤
        p2Objective p pilotPower hTilde rMin rMax xi x

end ProblemDefinitions

/-! ### Section 2: Lemma 2 — Monotonicity of Decoding Error Probabilities -/

section Lemma2Monotonicity

/-- **Lemma 2 (blocklength monotonicity, common stream, `Eq. (B-1)`)**: Below the Shannon sum
capacity $\sum_{j=1}^{N_R} \log_2(1 + \Gamma_{c,u}^{(j)})$, the common-stream DEP
$\varepsilon_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \mathcal{R}_c)$ strictly decreases with
$N_d > 0$. -/
theorem lemma2_commonDEP_strictAntiOn_dataCUs {N_R : ℕ} {gammaC : Fin N_R → ℝ} {rate : ℝ}
    (hNR : 0 < N_R) (hgamma : ∀ j, 0 < gammaC j)
    (hr : rate < ∑ j : Fin N_R, Real.logb 2 (1 + gammaC j)) :
    StrictAntiOn (fun dataCUs ↦ commonDEP dataCUs gammaC rate) (Set.Ioi 0) :=
  InformationTheory.strictAntiOn_fblDecodingError_blocklength_of_lt_shannon hNR hgamma hr

/-- **Lemma 2 (blocklength monotonicity, private stream, `Eq. (B-1)`)**: Below the Shannon sum
capacity $\sum_{j=1}^{N_R} \log_2(1 + \Gamma_{p,u}^{(j)})$, the private-stream DEP
$\varepsilon_{p,u}(N_d, \boldsymbol{\Gamma}_{p,u}, \mathcal{R}_{p,u})$ strictly decreases with
$N_d > 0$. -/
theorem lemma2_privateDEP_strictAntiOn_dataCUs {N_R : ℕ} {gammaP : Fin N_R → ℝ} {rate : ℝ}
    (hNR : 0 < N_R) (hgamma : ∀ j, 0 < gammaP j)
    (hr : rate < ∑ j : Fin N_R, Real.logb 2 (1 + gammaP j)) :
    StrictAntiOn (fun dataCUs ↦ privateDEP dataCUs gammaP rate) (Set.Ioi 0) :=
  InformationTheory.strictAntiOn_fblDecodingError_blocklength_of_lt_shannon hNR hgamma hr

/-- **Lemma 2 (rate monotonicity, common stream, `Eq. (B-2)`)**: For $N_R > 0$, $N_d > 0$, and
positive SINRs $\Gamma_{c,u}^{(j)} > 0$, the common-stream DEP
$\varepsilon_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \mathcal{R}_c)$ strictly increases with
$\mathcal{R}_c$. -/
theorem lemma2_commonDEP_strictMono_rate {N_R : ℕ} {dataCUs : ℝ} {gammaC : Fin N_R → ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hgamma : ∀ j, 0 < gammaC j) :
    StrictMono (fun rate ↦ commonDEP dataCUs gammaC rate) :=
  InformationTheory.strictMono_fblDecodingError_rate hNR hNd hgamma

/-- **Lemma 2 (rate monotonicity, private stream, `Eq. (B-2)`)**: For $N_R > 0$, $N_d > 0$, and
positive SINRs $\Gamma_{p,u}^{(j)} > 0$, the private-stream DEP
$\varepsilon_{p,u}(N_d, \boldsymbol{\Gamma}_{p,u}, \mathcal{R}_{p,u})$ strictly increases with
$\mathcal{R}_{p,u}$. -/
theorem lemma2_privateDEP_strictMono_rate {N_R : ℕ} {dataCUs : ℝ} {gammaP : Fin N_R → ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hgamma : ∀ j, 0 < gammaP j) :
    StrictMono (fun rate ↦ privateDEP dataCUs gammaP rate) :=
  InformationTheory.strictMono_fblDecodingError_rate hNR hNd hgamma

/-- Exact rate derivative of `commonDEP` (`Eq. (B-2)`):
$\frac{\partial \varepsilon_{c,u}}{\partial \mathcal{R}_c} = \frac{\sqrt{N_d} \ln 2}
{\sum_{j=1}^{N_R} \sqrt{\mathcal{V}(\Gamma_{c,u}^{(j)})}} \phi(g(N_d, \boldsymbol{\Gamma}_{c,u},
\mathcal{R}_c)) > 0$. -/
theorem hasDerivAt_commonDEP_rate {N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin N_R → ℝ) (rate : ℝ) :
    HasDerivAt (fun r ↦ commonDEP dataCUs gammaC r)
      ((Real.sqrt dataCUs * Real.log 2 /
          ∑ j : Fin N_R, Real.sqrt (InformationTheory.channelDispersion (gammaC j))) *
        gaussianPDFReal 0 1 (InformationTheory.fblNormalArg dataCUs gammaC rate)) rate := by
  have heq : (fun r ↦ commonDEP dataCUs gammaC r) =
      fun r ↦ ProbabilityTheory.gaussianQ (InformationTheory.fblNormalArg dataCUs gammaC r) :=
    funext fun r ↦ by rw [commonDEP_def, InformationTheory.fblDecodingError_def]
  rw [heq]
  have hq := (ProbabilityTheory.hasDerivAt_gaussianQ
    (InformationTheory.fblNormalArg dataCUs gammaC rate)).comp rate
    (InformationTheory.hasDerivAt_fblNormalArg_rate dataCUs gammaC rate)
  refine hq.congr_deriv ?_
  ring

/-- **Lemma 2 (common-power monotonicity)**: For $N_R > 0$, $N_d > 0$, $\kappa_u > 0$, $\Psi > 0$,
$\rho_{p,k} \ge 0$, and $\mathcal{R}_c \ge 0$, the closed-form common-stream DEP
$\varepsilon_{c,u}(N_d, \boldsymbol{\rho}, \mathcal{R}_c)$ strictly decreases with
$\rho_c \in (0, \infty)$. -/
theorem lemma2_commonDEP_strictAntiOn_commonPower {U N_R : ℕ} {dataCUs kappa_u psi rate : ℝ}
    {rhoP : Fin U → ℝ} (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hkappa : 0 < kappa_u)
    (hpsi : 0 < psi) (hrhoP : ∀ k, 0 ≤ rhoP k) (hrate : 0 ≤ rate) :
    StrictAntiOn (fun rhoC ↦
      commonDEP dataCUs (fun _ : Fin N_R ↦ closedFormCommonSINR rhoC rhoP kappa_u psi) rate)
      (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [Set.mem_Ioi] at hr₁ hr₂
  have hden : 0 < kappa_u * psi * (∑ k : Fin U, rhoP k) + 1 := by
    have : 0 ≤ ∑ k : Fin U, rhoP k := Finset.sum_nonneg fun k _ ↦ hrhoP k
    positivity
  have hsnr1 : 0 < closedFormCommonSINR r₁ rhoP kappa_u psi := by
    rw [closedFormCommonSINR_def]
    positivity
  have hsnr2 : 0 < closedFormCommonSINR r₂ rhoP kappa_u psi := by
    rw [closedFormCommonSINR_def]
    positivity
  have hsnr_lt : closedFormCommonSINR r₁ rhoP kappa_u psi <
      closedFormCommonSINR r₂ rhoP kappa_u psi := by
    rw [closedFormCommonSINR_def, closedFormCommonSINR_def]
    exact div_lt_div_of_pos_right (by nlinarith [mul_pos hkappa hpsi]) hden
  exact InformationTheory.strictAntiOn_fblDecodingError_const_snr hNR hNd hrate
    hsnr1 hsnr2 hsnr_lt

/-- **Lemma 2 (private-power monotonicity)**: For $N_R > 0$, $N_d > 0$, $\kappa_u > 0$, $\Psi > 0$,
$\rho_{p,k} \ge 0$, and $\mathcal{R}_{p,u} \ge 0$, the closed-form private-stream DEP
$\varepsilon_{p,u}(N_d, \boldsymbol{\rho}, \mathcal{R}_{p,u})$ strictly decreases with
$\rho_{p,u} \in (0, \infty)$. -/
theorem lemma2_privateDEP_strictAntiOn_privatePower {U N_R : ℕ} (u : Fin U)
    {dataCUs kappa_u psi rate : ℝ} {rhoP : Fin U → ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hkappa : 0 < kappa_u) (hpsi : 0 < psi)
    (hrhoP : ∀ k, 0 ≤ rhoP k) (hrate : 0 ≤ rate) :
    StrictAntiOn (fun r ↦
      privateDEP dataCUs
        (fun _ : Fin N_R ↦ closedFormPrivateSINR u (Function.update rhoP u r) kappa_u psi)
        rate)
      (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [Set.mem_Ioi] at hr₁ hr₂
  have herase_eq : ∀ r : ℝ,
      (∑ k ∈ Finset.univ.erase u, Function.update rhoP u r k) =
        ∑ k ∈ Finset.univ.erase u, rhoP k := fun r ↦
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) r rhoP
  have hden : 0 < kappa_u * psi * (∑ k ∈ Finset.univ.erase u, rhoP k) + 1 := by
    have : 0 ≤ ∑ k ∈ Finset.univ.erase u, rhoP k :=
      Finset.sum_nonneg fun k _ ↦ hrhoP k
    positivity
  have hsinr_eq : ∀ r : ℝ,
      closedFormPrivateSINR u (Function.update rhoP u r) kappa_u psi =
        (r * kappa_u * psi) / (kappa_u * psi * (∑ k ∈ Finset.univ.erase u, rhoP k) + 1) :=
    fun r ↦ by
      rw [closedFormPrivateSINR_def, Function.update_self, herase_eq]
  have hsnr1 : 0 < closedFormPrivateSINR u (Function.update rhoP u r₁) kappa_u psi := by
    rw [hsinr_eq]; positivity
  have hsnr2 : 0 < closedFormPrivateSINR u (Function.update rhoP u r₂) kappa_u psi := by
    rw [hsinr_eq]; positivity
  have hsnr_lt : closedFormPrivateSINR u (Function.update rhoP u r₁) kappa_u psi <
      closedFormPrivateSINR u (Function.update rhoP u r₂) kappa_u psi := by
    rw [hsinr_eq, hsinr_eq]
    exact div_lt_div_of_pos_right (by nlinarith [mul_pos hkappa hpsi]) hden
  exact InformationTheory.strictAntiOn_fblDecodingError_const_snr hNR hNd hrate
    hsnr1 hsnr2 hsnr_lt

end Lemma2Monotonicity

/-! ### Section 3: Corollary 1 — Optimality Conditions and Sharpness Witnesses -/

section Corollary1Optimality

/-- **Corollary 1 (pilot-length reduction $N_p = N_T$, `Appendix C`)**: Given any feasible
solution `x` of $\mathcal{P}2$ with pilot power $\rho_p > 0$, reducing $N_p$ to $N_T$ while
scaling pilot power to $\rho_p' = (N_p / N_T) \rho_p$ preserves the pilot energy product
$N_p \rho_p$, preserves all closed-form SINRs, yields a feasible solution `x'` of $\mathcal{P}2$
with $N_p' = N_T$, and achieves the exact same total ETR. -/
theorem corollary1_pilot_length_reduction {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {x : ResourceAllocVars p.numUsers}
    (hx : IsFeasibleP2 p pilotPower hTilde rMin rMax xi x) :
    let x' : ResourceAllocVars p.numUsers := { x with pilotCUs := x.numTx }
    let pilotPower' : ℝ := ((x.pilotCUs : ℝ) / (x.numTx : ℝ)) * pilotPower
    x'.pilotCUs = x'.numTx ∧
      (x'.pilotCUs : ℝ) * pilotPower' = (x.pilotCUs : ℝ) * pilotPower ∧
      IsFeasibleP2 p pilotPower' hTilde rMin rMax xi x' ∧
      p2Objective p pilotPower' hTilde rMin rMax xi x' =
        p2Objective p pilotPower hTilde rMin rMax xi x := by
  intro x' pilotPower'
  rcases hx with ⟨hNT_pos, hNd_pos, hNT_le_sum, hsum_le_tot, hNT_le_Np,
    hdepC, hdepP, hRc0, hRc_le, hsum_Rc, hmin_rate, hpow_sum, hr_nonneg, hpowC0, hpowP0⟩
  have hNT_ne : (x.numTx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT_pos.ne'
  have hprod : (x'.pilotCUs : ℝ) * pilotPower' = (x.pilotCUs : ℝ) * pilotPower := by
    dsimp only [x', pilotPower']
    rw [← mul_assoc, mul_div_cancel₀ _ hNT_ne]
  have hpsi : p2Psi p pilotPower' hTilde rMin rMax xi x'.pilotCUs x'.numTx =
      p2Psi p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx := by
    dsimp only [p2Psi, x']
    rw [hprod]
  have hgammaC : p2CommonSINR p pilotPower' hTilde rMin rMax xi x'.pilotCUs x'.numTx x'.power =
      p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power := by
    ext u j
    dsimp only [p2CommonSINR, x']
    rw [hpsi]
  have hgammaP : p2PrivateSINR p pilotPower' hTilde rMin rMax xi x'.pilotCUs x'.numTx x'.power =
      p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power := by
    ext u j
    dsimp only [p2PrivateSINR, x']
    rw [hpsi]
  have hsum_le_tot' : (x'.pilotCUs : ℝ) + (x'.dataCUs : ℝ) ≤ totalChannelUses p := by
    have hcast : (x.numTx : ℝ) ≤ (x.pilotCUs : ℝ) := Nat.cast_le.mpr hNT_le_Np
    dsimp only [x']
    linarith
  refine ⟨rfl, hprod, ?_, ?_⟩
  · refine ⟨hNT_pos, hNd_pos, Nat.le_add_right _ _, hsum_le_tot', le_rfl, ?_, ?_,
      hRc0, ?_, hsum_Rc, hmin_rate, hpow_sum, hr_nonneg, hpowC0, hpowP0⟩
    · intro u; rw [hgammaC]; exact hdepC u
    · intro u; rw [hgammaP]; exact hdepP u
    · intro u; rw [hgammaC]; exact hRc_le u
  · dsimp only [p2Objective, x']
    rw [hgammaC, hgammaP]

/-- **Corollary 1 (common-rate split equality `Eq. (39b)`)**: At any optimal solution of
$\mathcal{P}2$ with positive common-rate survival probability ($1 - \varepsilon_{c,u} > 0$),
the common-rate split constraint $\sum_{u=1}^U \mathcal{R}_{c,u} \le \mathcal{R}_c$ holds
with equality whenever $U > 0$. -/
theorem corollary1_common_split_active {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {x : ResourceAllocVars p.numUsers}
    (hU : 0 < p.numUsers)
    (hopt : IsOptimalP2 p pilotPower hTilde rMin rMax xi x) :
    (∑ u : Fin p.numUsers, x.rates.userCommonRate u) = x.rates.commonRate := by
  rcases hopt with ⟨hx, hmax⟩
  have hsum_le : (∑ u : Fin p.numUsers, x.rates.userCommonRate u) ≤ x.rates.commonRate :=
    hx.2.2.2.2.2.2.2.2.2.1
  by_contra hne
  have hlt : (∑ u : Fin p.numUsers, x.rates.userCommonRate u) < x.rates.commonRate :=
    lt_of_le_of_ne hsum_le hne
  let u₀ : Fin p.numUsers := ⟨0, hU⟩
  let δ : ℝ := x.rates.commonRate - ∑ u : Fin p.numUsers, x.rates.userCommonRate u
  have hδ : 0 < δ := sub_pos.mpr hlt
  let x' : ResourceAllocVars p.numUsers :=
    { x with rates := { x.rates with
        userCommonRate := Function.update x.rates.userCommonRate u₀
          (x.rates.userCommonRate u₀ + δ) } }
  have hsum_eq : (∑ u : Fin p.numUsers, x'.rates.userCommonRate u) = x.rates.commonRate := by
    dsimp only [x']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀), Function.update_self]
    have herase : (∑ u ∈ Finset.univ.erase u₀,
        Function.update x.rates.userCommonRate u₀ (x.rates.userCommonRate u₀ + δ) u) =
        ∑ u ∈ Finset.univ.erase u₀, x.rates.userCommonRate u :=
      Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
    rw [herase]
    have hsplit : x.rates.userCommonRate u₀ +
        ∑ u ∈ Finset.univ.erase u₀, x.rates.userCommonRate u =
        ∑ u : Fin p.numUsers, x.rates.userCommonRate u :=
      Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)
    dsimp only [δ]
    linarith
  have hx'_feas : IsFeasibleP2 p pilotPower hTilde rMin rMax xi x' := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hsum_eq.le, ?_, h12, ?_, h14, h15⟩
    · intro u
      dsimp only [x']
      by_cases hu : u = u₀
      · rw [hu, Function.update_self]; linarith [h11 u₀]
      · rw [Function.update_of_ne hu]; exact h11 u
    · intro u
      dsimp only [x']
      refine ⟨?_, (h13 u).2⟩
      by_cases hu : u = u₀
      · rw [hu, Function.update_self]; linarith [(h13 u₀).1]
      · rw [Function.update_of_ne hu]; exact (h13 u).1
  have hobj_lt : p2Objective p pilotPower hTilde rMin rMax xi x <
      p2Objective p pilotPower hTilde rMin rMax xi x' := by
    dsimp only [p2Objective, totalETR, x']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
    have herase : (∑ u ∈ Finset.univ.erase u₀,
        (commonETR (x.dataCUs : ℝ)
            (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
            x.rates.commonRate
            (Function.update x.rates.userCommonRate u₀ (x.rates.userCommonRate u₀ + δ) u) +
          privateETR (x.dataCUs : ℝ)
            (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
            (x.rates.privateRate u))) =
        ∑ u ∈ Finset.univ.erase u₀,
          (commonETR (x.dataCUs : ℝ)
              (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
              x.rates.commonRate (x.rates.userCommonRate u) +
            privateETR (x.dataCUs : ℝ)
              (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
              (x.rates.privateRate u)) :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    rw [herase, Function.update_self]
    have hsurv : 0 < 1 - commonDEP (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u₀)
        x.rates.commonRate := by
      have hlt1 := InformationTheory.fblDecodingError_lt_one (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u₀)
        x.rates.commonRate
      rw [commonDEP_def]
      linarith
    simp only [commonETR_def]
    linarith [mul_pos hδ hsurv]
  exact not_lt_of_ge (hmax x' hx'_feas) hobj_lt

/-- Helper lemma: when the marginal effective transmission rate is nonnegative at the
$\varepsilon_{\mathrm{th}}$-achievable rate $R^\uparrow$, `InformationTheory.fblEffectiveRate` is
strictly increasing on $[0, R^\uparrow]$. -/
theorem strictMonoOn_fblEffectiveRate_Icc_of_deriv_nonneg {N_R : ℕ} {dataCUs epsTh : ℝ}
    {gamma : Fin N_R → ℝ} (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hgamma : ∀ j, 0 < gamma j)
    (heps0 : 0 < epsTh) (heps1 : epsTh < 1 / 2)
    (hderiv : 0 ≤ deriv (InformationTheory.fblEffectiveRate dataCUs gamma)
      (InformationTheory.fblAchievableRate dataCUs gamma epsTh)) :
    StrictMonoOn (InformationTheory.fblEffectiveRate dataCUs gamma)
      (Set.Icc 0 (InformationTheory.fblAchievableRate dataCUs gamma epsTh)) := by
  set Rup : ℝ := InformationTheory.fblAchievableRate dataCUs gamma epsTh
  by_cases hRup : 0 < Rup
  · have hcont : ContinuousOn (InformationTheory.fblEffectiveRate dataCUs gamma)
        (Set.Icc 0 Rup) := fun r _ ↦
      (InformationTheory.hasDerivAt_fblEffectiveRate dataCUs gamma r)
        |>.continuousAt.continuousWithinAt
    have hd_cont : ContinuousOn (deriv (InformationTheory.fblEffectiveRate dataCUs gamma))
        (Set.Icc 0 Rup) := fun r _ ↦
      (InformationTheory.hasDerivAt_deriv_fblEffectiveRate dataCUs gamma r)
        |>.continuousAt.continuousWithinAt
    have hd_anti : StrictAntiOn (deriv (InformationTheory.fblEffectiveRate dataCUs gamma))
        (Set.Icc 0 Rup) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 Rup) hd_cont fun r hr ↦ ?_
      rw [interior_Icc, Set.mem_Ioo] at hr
      rw [(InformationTheory.hasDerivAt_deriv_fblEffectiveRate dataCUs gamma r).deriv]
      have hsum_pos : 0 < ∑ j : Fin N_R,
          Real.sqrt (InformationTheory.channelDispersion (gamma j)) := by
        have : Nonempty (Fin N_R) := ⟨⟨0, hNR⟩⟩
        exact Finset.sum_pos (fun j _ ↦
          Real.sqrt_pos.mpr (InformationTheory.channelDispersion_pos (hgamma j)))
          Finset.univ_nonempty
      have hβ : 0 < Real.sqrt dataCUs * Real.log 2 /
          ∑ j : Fin N_R, Real.sqrt (InformationTheory.channelDispersion (gamma j)) :=
        div_pos (mul_pos (Real.sqrt_pos.mpr hNd) (Real.log_pos one_lt_two)) hsum_pos
      have hφ : 0 < gaussianPDFReal 0 1 (InformationTheory.fblNormalArg dataCUs gamma r) :=
        ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero
      have herr_lt : InformationTheory.fblDecodingError dataCUs gamma r < 1 / 2 :=
        ((InformationTheory.fblDecodingError_lt_iff_lt_fblAchievableRate hNR hNd hgamma
          heps0 (by linarith)).mpr hr.2).trans heps1
      have harg_pos : 0 < InformationTheory.fblNormalArg dataCUs gamma r := by
        by_contra hle
        push Not at hle
        have hge : 1 / 2 ≤ InformationTheory.fblDecodingError dataCUs gamma r := by
          rw [InformationTheory.fblDecodingError_def, ← ProbabilityTheory.gaussianQ_zero]
          exact ProbabilityTheory.strictAnti_gaussianQ.antitone hle
        linarith
      have hfac : 0 < 2 + r * (Real.sqrt dataCUs * Real.log 2 /
          ∑ j : Fin N_R, Real.sqrt (InformationTheory.channelDispersion (gamma j))) *
          InformationTheory.fblNormalArg dataCUs gamma r := by
        have hr0 : 0 < r := hr.1
        positivity
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) hφ) hfac
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Rup) hcont fun r hr ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at hr
    have hlt_d := hd_anti ⟨hr.1.le, hr.2.le⟩ ⟨hRup.le, le_rfl⟩ hr.2
    linarith
  · push Not at hRup
    intro x hx y hy hxy
    exfalso
    linarith [hx.1, hy.2]

/-- **Corollary 1 (private reliability activity `Eq. (38c)`)**: Under the marginal ETR
nonnegativity condition $\mathrm{deriv}(\widetilde{\mathcal{R}}_{p,u})(R_{p,u}^\uparrow) \ge 0$,
any optimal solution of $\mathcal{P}2$ with positive private SINRs attains equality
$\varepsilon_{p,u}(N_d, \boldsymbol{\Gamma}_{p,u}, \mathcal{R}_{p,u}) = \varepsilon_{\mathrm{th}}$
for every user $u \in \mathcal{U}$. -/
theorem corollary1_private_reliability_active {p : NetworkParams} {pilotPower hTilde rMin rMax : ℝ}
    {xi : Fin p.numUsers → ℝ} {x : ResourceAllocVars p.numUsers}
    (hp : p.IsValid)
    (hopt : IsOptimalP2 p pilotPower hTilde rMin rMax xi x)
    (hsinr : ∀ u j,
      0 < p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u j)
    (hderiv_nonneg : ∀ u,
      0 ≤ deriv (privateETR (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u))
        (InformationTheory.fblAchievableRate (x.dataCUs : ℝ)
          (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh)) :
    ∀ u : Fin p.numUsers,
      privateDEP (x.dataCUs : ℝ)
        (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
        (x.rates.privateRate u) = p.epsTh := by
  intro u
  rcases hopt with ⟨hx, hmax⟩
  let gammaP := p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power
  let Rup := InformationTheory.fblAchievableRate (x.dataCUs : ℝ) (gammaP u) p.epsTh
  have hNR : 0 < p.numRx := hp.2.1
  have hNd : 0 < (x.dataCUs : ℝ) := Nat.cast_pos.mpr hx.dataCUs_pos
  have heps0 : 0 < p.epsTh := hp.2.2.2.2.2.2.1
  have heps1 : p.epsTh < 1 / 2 := hp.2.2.2.2.2.2.2.1
  have hdep_le : privateDEP (x.dataCUs : ℝ) (gammaP u) (x.rates.privateRate u) ≤ p.epsTh :=
    hx.privateDEP_le u
  have hr_le : x.rates.privateRate u ≤ Rup :=
    (InformationTheory.fblDecodingError_le_iff_le_fblAchievableRate hNR hNd (hsinr u)
      heps0 (by linarith)).mp hdep_le
  rcases eq_or_lt_of_le hr_le with heq | hlt
  · rw [heq, privateDEP_def]
    exact InformationTheory.fblDecodingError_fblAchievableRate hNR hNd (hsinr u)
      heps0 (by linarith)
  · exfalso
    have hr0 : 0 ≤ x.rates.privateRate u := hx.privateRate_nonneg u
    have hmono := strictMonoOn_fblEffectiveRate_Icc_of_deriv_nonneg hNR hNd (hsinr u)
      heps0 heps1 (hderiv_nonneg u)
    have hpetr_lt : privateETR (x.dataCUs : ℝ) (gammaP u) (x.rates.privateRate u) <
        privateETR (x.dataCUs : ℝ) (gammaP u) Rup :=
      hmono ⟨hr0, hr_le⟩ ⟨hr0.trans hlt.le, le_rfl⟩ hlt
    let x' : ResourceAllocVars p.numUsers :=
      { x with rates := { x.rates with
          privateRate := Function.update x.rates.privateRate u Rup } }
    have hx'_feas : IsFeasibleP2 p pilotPower hTilde rMin rMax xi x' := by
      rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, ?_, h12, ?_, h14, h15⟩
      · intro k
        dsimp only [x']
        by_cases hk : k = u
        · rw [hk, Function.update_self, privateDEP_def]
          exact (InformationTheory.fblDecodingError_fblAchievableRate hNR hNd (hsinr u)
            heps0 (by linarith)).le
        · rw [Function.update_of_ne hk]; exact h7 k
      · intro k
        dsimp only [x']
        by_cases hk : k = u
        · rw [hk, Function.update_self]; linarith [h11 u]
        · rw [Function.update_of_ne hk]; exact h11 k
      · intro k
        dsimp only [x']
        refine ⟨(h13 k).1, ?_⟩
        by_cases hk : k = u
        · rw [hk, Function.update_self]; exact hr0.trans hlt.le
        · rw [Function.update_of_ne hk]; exact (h13 k).2
    have hobj_lt : p2Objective p pilotPower hTilde rMin rMax xi x <
        p2Objective p pilotPower hTilde rMin rMax xi x' := by
      dsimp only [p2Objective, totalETR, x']
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      have herase : (∑ k ∈ Finset.univ.erase u,
          (commonETR (x.dataCUs : ℝ)
              (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power k)
              x.rates.commonRate (x.rates.userCommonRate k) +
            privateETR (x.dataCUs : ℝ)
              (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power k)
              (Function.update x.rates.privateRate u Rup k))) =
          ∑ k ∈ Finset.univ.erase u,
            (commonETR (x.dataCUs : ℝ)
                (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power k)
                x.rates.commonRate (x.rates.userCommonRate k) +
              privateETR (x.dataCUs : ℝ)
                (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power k)
                (x.rates.privateRate k)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase, Function.update_self]
      linarith
    exact not_lt_of_ge (hmax x' hx'_feas) hobj_lt

/-- **Corollary 1 (common bottleneck rate equality `Eqs. (38b)`, `(38d)`)**: Under marginal
ETR nonnegativity at each user's common-rate threshold $C_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u},
\varepsilon_{\mathrm{th}})$, any optimal solution of $\mathcal{P}2$ with $U > 0$ achieves
$\mathcal{R}_c = \min_{u \in \mathcal{U}} C_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u},
\varepsilon_{\mathrm{th}})$. -/
theorem corollary1_common_rate_eq_minCommonMaxRate {p : NetworkParams}
    {pilotPower hTilde rMin rMax : ℝ} {xi : Fin p.numUsers → ℝ}
    {x : ResourceAllocVars p.numUsers} (hp : p.IsValid)
    (hopt : IsOptimalP2 p pilotPower hTilde rMin rMax xi x)
    (hsinr : ∀ u j,
      0 < p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u j)
    (hderiv_nonneg : ∀ u,
      0 ≤ deriv (InformationTheory.fblEffectiveRate (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u))
        (commonMaxRate (x.dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh)) :
    x.rates.commonRate = minCommonMaxRate hp.2.2.1 (x.dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power) p.epsTh := by
  have hU : 0 < p.numUsers := hp.2.2.1
  have hNR : 0 < p.numRx := hp.2.1
  have hNd : 0 < (x.dataCUs : ℝ) := Nat.cast_pos.mpr hopt.1.dataCUs_pos
  have heps0 : 0 < p.epsTh := hp.2.2.2.2.2.2.1
  have heps1 : p.epsTh < 1 / 2 := hp.2.2.2.2.2.2.2.1
  let gammaC := p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power
  let RcUp := minCommonMaxRate hU (x.dataCUs : ℝ) gammaC p.epsTh
  have hRc_le : x.rates.commonRate ≤ RcUp :=
    (le_minCommonMaxRate_iff hU (x.dataCUs : ℝ) gammaC p.epsTh x.rates.commonRate).mpr
      hopt.1.commonRate_le
  rcases eq_or_lt_of_le hRc_le with heq | hlt
  · exact heq
  · exfalso
    have hsplit_eq : (∑ u : Fin p.numUsers, x.rates.userCommonRate u) = x.rates.commonRate :=
      corollary1_common_split_active hU hopt
    have hRc0 : 0 ≤ x.rates.commonRate := hopt.1.commonRate_nonneg
    have hRcUp_pos : 0 < RcUp := lt_of_le_of_lt hRc0 hlt
    have hmono : ∀ u : Fin p.numUsers,
        StrictMonoOn (InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u))
          (Set.Icc 0 (commonMaxRate (x.dataCUs : ℝ) (gammaC u) p.epsTh)) := fun u ↦ by
      rw [commonMaxRate_def]
      exact strictMonoOn_fblEffectiveRate_Icc_of_deriv_nonneg hNR hNd (hsinr u)
        heps0 heps1 (hderiv_nonneg u)
    rcases eq_or_lt_of_le hRc0 with hRc_zero | hRc_pos
    · have hall_zero : ∀ u : Fin p.numUsers, x.rates.userCommonRate u = 0 := by
        have hsum0 : (∑ u : Fin p.numUsers, x.rates.userCommonRate u) = 0 := by linarith
        exact fun u ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          hopt.1.userCommonRate_nonneg k).mp hsum0 u (Finset.mem_univ u)
      let u₀ : Fin p.numUsers := ⟨0, hU⟩
      let x' : ResourceAllocVars p.numUsers :=
        { x with rates := { x.rates with
            commonRate := RcUp
            userCommonRate := Function.update (fun _ ↦ 0) u₀ RcUp } }
      have hx'_feas : IsFeasibleP2 p pilotPower hTilde rMin rMax xi x' := by
        rcases hopt.1 with ⟨h1, h2, h3, h4, h5, _, h7, _, _, _, h11, h12, h13, h14, h15⟩
        have hRcUp_le : ∀ u, RcUp ≤ commonMaxRate (x.dataCUs : ℝ) (gammaC u) p.epsTh :=
          fun u ↦ minCommonMaxRate_le hU (x.dataCUs : ℝ) gammaC p.epsTh u
        refine ⟨h1, h2, h3, h4, h5, ?_, h7, hRcUp_pos.le, hRcUp_le, ?_, ?_, h12, ?_, h14, h15⟩
        · intro u
          dsimp only [x']
          rw [commonDEP_le_iff_le_commonMaxRate hNR hNd (hsinr u) heps0 (by linarith)]
          exact hRcUp_le u
        · dsimp only [x']
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀), Function.update_self]
          have herase : (∑ u ∈ Finset.univ.erase u₀,
              Function.update (fun _ : Fin p.numUsers ↦ (0 : ℝ)) u₀ RcUp u) = 0 :=
            Finset.sum_eq_zero fun u hu ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
          rw [herase, add_zero]
        · intro u
          dsimp only [x']
          have hmin_u := h11 u
          rw [hall_zero u, zero_add] at hmin_u
          by_cases hu : u = u₀
          · subst hu; rw [Function.update_self]; linarith
          · rw [Function.update_of_ne hu, zero_add]; exact hmin_u
        · intro u
          dsimp only [x']
          refine ⟨?_, (h13 u).2⟩
          by_cases hu : u = u₀
          · subst hu; rw [Function.update_self]; exact hRcUp_pos.le
          · rw [Function.update_of_ne hu]
      have hobj_lt : p2Objective p pilotPower hTilde rMin rMax xi x <
          p2Objective p pilotPower hTilde rMin rMax xi x' := by
        dsimp only [p2Objective, totalETR, x']
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
        have herase : (∑ u ∈ Finset.univ.erase u₀,
            (commonETR (x.dataCUs : ℝ) (gammaC u) RcUp
                (Function.update (fun _ : Fin p.numUsers ↦ (0 : ℝ)) u₀ RcUp u) +
              privateETR (x.dataCUs : ℝ)
                (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
                (x.rates.privateRate u))) =
            ∑ u ∈ Finset.univ.erase u₀,
              (commonETR (x.dataCUs : ℝ) (gammaC u) x.rates.commonRate (x.rates.userCommonRate u) +
                privateETR (x.dataCUs : ℝ)
                  (p2PrivateSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
                  (x.rates.privateRate u)) :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hu), hall_zero u]
            simp [commonETR_def]
        rw [herase, Function.update_self, hall_zero u₀]
        simp only [commonETR_def, zero_mul, zero_add]
        have hsurv : 0 < 1 - commonDEP (x.dataCUs : ℝ) (gammaC u₀) RcUp := by
          have := InformationTheory.fblDecodingError_lt_one (x.dataCUs : ℝ) (gammaC u₀) RcUp
          rw [commonDEP_def]
          linarith
        linarith [mul_pos hRcUp_pos hsurv]
      exact not_lt_of_ge (hopt.2 x' hx'_feas) hobj_lt
    · let s : ℝ := RcUp / x.rates.commonRate
      have hs_gt : 1 < s := (one_lt_div hRc_pos).mpr hlt
      let x' : ResourceAllocVars p.numUsers :=
        { x with rates := { x.rates with
            commonRate := RcUp
            userCommonRate := fun u ↦ s * x.rates.userCommonRate u } }
      have hx'_feas : IsFeasibleP2 p pilotPower hTilde rMin rMax xi x' := by
        rcases hopt.1 with ⟨h1, h2, h3, h4, h5, _, h7, _, _, _, h11, h12, h13, h14, h15⟩
        have hRcUp_le : ∀ u, RcUp ≤ commonMaxRate (x.dataCUs : ℝ) (gammaC u) p.epsTh :=
          fun u ↦ minCommonMaxRate_le hU (x.dataCUs : ℝ) gammaC p.epsTh u
        refine ⟨h1, h2, h3, h4, h5, ?_, h7, hRcUp_pos.le, hRcUp_le, ?_, ?_, h12, ?_, h14, h15⟩
        · intro u
          dsimp only [x']
          rw [commonDEP_le_iff_le_commonMaxRate hNR hNd (hsinr u) heps0 (by linarith)]
          exact hRcUp_le u
        · dsimp only [x']
          rw [← Finset.mul_sum, hsplit_eq]
          dsimp only [s]
          rw [div_mul_cancel₀ _ hRc_pos.ne']
        · intro u
          dsimp only [x']
          have hge : x.rates.userCommonRate u ≤ s * x.rates.userCommonRate u :=
            le_mul_of_one_le_left (h13 u).1 hs_gt.le
          linarith [h11 u]
        · intro u
          dsimp only [x']
          exact ⟨mul_nonneg (by positivity) (h13 u).1, (h13 u).2⟩
      have hobj_lt : p2Objective p pilotPower hTilde rMin rMax xi x <
          p2Objective p pilotPower hTilde rMin rMax xi x' := by
        dsimp only [p2Objective, totalETR, x']
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hcommon_lt : (∑ u : Fin p.numUsers,
            commonETR (x.dataCUs : ℝ) (gammaC u) x.rates.commonRate (x.rates.userCommonRate u)) <
            ∑ u : Fin p.numUsers,
              commonETR (x.dataCUs : ℝ) (gammaC u) RcUp (s * x.rates.userCommonRate u) := by
          obtain ⟨u₀, _, hu₀_pos⟩ : ∃ u ∈ (Finset.univ : Finset (Fin p.numUsers)),
              0 < x.rates.userCommonRate u := by
            by_contra hall
            push Not at hall
            have hsum0 : (∑ u : Fin p.numUsers, x.rates.userCommonRate u) ≤ 0 :=
              Finset.sum_nonpos fun u _ ↦ hall u (Finset.mem_univ u)
            linarith
          refine Finset.sum_lt_sum ?_ ⟨u₀, Finset.mem_univ u₀, ?_⟩
          · intro u _
            have hle_max := minCommonMaxRate_le hU (x.dataCUs : ℝ) gammaC p.epsTh u
            have hfu_le : InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u)
                x.rates.commonRate ≤
                InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u) RcUp :=
              (hmono u ⟨hRc_pos.le, hlt.le.trans hle_max⟩ ⟨hRcUp_pos.le, hle_max⟩ hlt).le
            have hrew1 : commonETR (x.dataCUs : ℝ) (gammaC u) x.rates.commonRate
                (x.rates.userCommonRate u) =
                (x.rates.userCommonRate u / x.rates.commonRate) *
                  InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u)
                    x.rates.commonRate := by
              rw [commonETR_def, commonDEP_def, InformationTheory.fblEffectiveRate_def]
              field_simp [hRc_pos.ne']
            have hrew2 : commonETR (x.dataCUs : ℝ) (gammaC u) RcUp (s * x.rates.userCommonRate u) =
                (x.rates.userCommonRate u / x.rates.commonRate) *
                  InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u) RcUp := by
              rw [commonETR_def, commonDEP_def, InformationTheory.fblEffectiveRate_def]
              dsimp only [s]
              field_simp [hRc_pos.ne']
            rw [hrew1, hrew2]
            exact mul_le_mul_of_nonneg_left hfu_le
              (div_nonneg (hopt.1.userCommonRate_nonneg u) hRc_pos.le)
          · have hle_max := minCommonMaxRate_le hU (x.dataCUs : ℝ) gammaC p.epsTh u₀
            have hfu_lt : InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u₀)
                x.rates.commonRate <
                InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u₀) RcUp :=
              hmono u₀ ⟨hRc_pos.le, hlt.le.trans hle_max⟩ ⟨hRcUp_pos.le, hle_max⟩ hlt
            have hrew1 : commonETR (x.dataCUs : ℝ) (gammaC u₀) x.rates.commonRate
                (x.rates.userCommonRate u₀) =
                (x.rates.userCommonRate u₀ / x.rates.commonRate) *
                  InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u₀)
                    x.rates.commonRate := by
              rw [commonETR_def, commonDEP_def, InformationTheory.fblEffectiveRate_def]
              field_simp [hRc_pos.ne']
            have hrew2 : commonETR (x.dataCUs : ℝ) (gammaC u₀) RcUp
                (s * x.rates.userCommonRate u₀) =
                (x.rates.userCommonRate u₀ / x.rates.commonRate) *
                  InformationTheory.fblEffectiveRate (x.dataCUs : ℝ) (gammaC u₀) RcUp := by
              rw [commonETR_def, commonDEP_def, InformationTheory.fblEffectiveRate_def]
              dsimp only [s]
              field_simp [hRc_pos.ne']
            rw [hrew1, hrew2]
            exact mul_lt_mul_of_pos_left hfu_lt (div_pos hu₀_pos hRc_pos)
        linarith
      exact not_lt_of_ge (hopt.2 x' hx'_feas) hobj_lt

/-- **Corollary 1 (common bottleneck user activity)**: Under the hypotheses of
`corollary1_common_rate_eq_minCommonMaxRate`, there exists a bottleneck user $u^* \in \mathcal{U}$
for which the common reliability constraint `(38b)` holds with equality:
$\varepsilon_{c, u^*}(N_d, \boldsymbol{\Gamma}_{c, u^*}, \mathcal{R}_c) =
\varepsilon_{\mathrm{th}}$. -/
theorem corollary1_common_bottleneck_active {p : NetworkParams}
    {pilotPower hTilde rMin rMax : ℝ} {xi : Fin p.numUsers → ℝ}
    {x : ResourceAllocVars p.numUsers} (hp : p.IsValid)
    (hopt : IsOptimalP2 p pilotPower hTilde rMin rMax xi x)
    (hsinr : ∀ u j,
      0 < p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u j)
    (hderiv_nonneg : ∀ u,
      0 ≤ deriv (InformationTheory.fblEffectiveRate (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u))
        (commonMaxRate (x.dataCUs : ℝ)
          (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
          p.epsTh)) :
    ∃ u : Fin p.numUsers,
      commonDEP (x.dataCUs : ℝ)
        (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u)
        x.rates.commonRate = p.epsTh := by
  have heq := corollary1_common_rate_eq_minCommonMaxRate hp hopt hsinr hderiv_nonneg
  have hU : 0 < p.numUsers := hp.2.2.1
  have hNR : 0 < p.numRx := hp.2.1
  have hNd : 0 < (x.dataCUs : ℝ) := Nat.cast_pos.mpr hopt.1.dataCUs_pos
  have heps0 : 0 < p.epsTh := hp.2.2.2.2.2.2.1
  have heps1 : p.epsTh < 1 / 2 := hp.2.2.2.2.2.2.2.1
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hU⟩, Finset.mem_univ _⟩
    (fun u ↦ commonMaxRate (x.dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh)
  refine ⟨u, ?_⟩
  have hRc_u : x.rates.commonRate = commonMaxRate (x.dataCUs : ℝ)
      (p2CommonSINR p pilotPower hTilde rMin rMax xi x.pilotCUs x.numTx x.power u) p.epsTh := by
    rw [heq, minCommonMaxRate_def, ← hu_eq]
  rw [hRc_u, commonDEP_def, commonMaxRate_def]
  exact InformationTheory.fblDecodingError_fblAchievableRate hNR hNd (hsinr u)
    heps0 (by linarith)

/-- **Sharpness counterexample 1 to Corollary 1 (`Eq. (38b)`)**: For $U = 2$ users located at
distinct distances ($d_0 = 40\text{ m}$ and $d_1 = 80\text{ m}$ in a valid $64$-antenna network)
with positive common power $\rho_c > 0$, no single common rate $\mathcal{R}_c \ge 0$
can make $\varepsilon_{c,u}(N_d, \boldsymbol{\rho}, \mathcal{R}_c) = \varepsilon_{\mathrm{th}}$
hold simultaneously for all $u \in \{0, 1\}$. -/
theorem exists_not_all_commonDEP_eq_epsTh :
    ∃ (p : NetworkParams) (hTilde rMin rMax : ℝ) (xi : Fin p.numUsers → ℝ)
      (pilotCUs dataCUs numTx : ℕ) (power : PowerAllocVars p.numUsers),
      p.IsValid ∧ 0 < numTx ∧ 0 < dataCUs ∧
      0 < power.commonPower ∧ (∀ u, 0 ≤ power.privatePower u) ∧
      ∀ commonRate : ℝ, 0 ≤ commonRate → ¬ (∀ u : Fin p.numUsers,
        commonDEP (dataCUs : ℝ)
          (p2CommonSINR p p.pilotPower hTilde rMin rMax xi pilotCUs numTx power u)
          commonRate = p.epsTh) := by
  let p : NetworkParams := {
    numTx := 64, numRx := 2, numUsers := 2,
    wavelength := 3 / 20, bandwidth := 1000000, delayTh := 1 / 1000,
    epsTh := 1 / 100000, pilotPower := 1, totalPower := 5,
    minRate := 1, smallScaleVar := 1,
    userDistances := ![40, 80]
  }
  have hp : p.IsValid := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun u ↦ ?_⟩
    fin_cases u <;> norm_num [p]
  let xi : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let power : PowerAllocVars 2 := { commonPower := 2, privatePower := fun _ ↦ 1 }
  refine ⟨p, 10, 35, 95, xi, 64, 500, 64, power, hp, by norm_num, by norm_num,
    by norm_num [power], fun _ ↦ by norm_num [power], ?_⟩
  intro commonRate hr0 hall
  have h0 := hall ⟨0, by norm_num⟩
  have h1 := hall ⟨1, by norm_num⟩
  have h500 : ((500 : ℕ) : ℝ) = 500 := Nat.cast_ofNat
  rw [h500] at h0 h1
  have hpsi : 0 < p2Psi p p.pilotPower 10 35 95 xi 64 64 := by
    rw [p2Psi_def]
    exact psiFactor_pos (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num [xi])
      ⟨⟨0, by norm_num⟩, by norm_num [xi]⟩
  have hkappa0 : 0 < largeScaleFading p ⟨0, by norm_num⟩ :=
    largeScaleFading_pos hp ⟨0, by norm_num⟩
  have hkappa1 : 0 < largeScaleFading p ⟨1, by norm_num⟩ :=
    largeScaleFading_pos hp ⟨1, by norm_num⟩
  have hkappa_lt : largeScaleFading p ⟨1, by norm_num⟩ <
      largeScaleFading p ⟨0, by norm_num⟩ := by
    rw [largeScaleFading_def, largeScaleFading_def]
    have hd0 : p.userDistances ⟨0, by norm_num⟩ = 40 := by simp [p]
    have hd1 : p.userDistances ⟨1, by norm_num⟩ = 80 := by simp [p]
    rw [hd0, hd1]
    have hlam : 0 < p.wavelength := hp.2.2.2.1
    have hpi : 0 < Real.pi := Real.pi_pos
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact div_lt_div_of_pos_left hlam (by positivity) (by linarith))
  have hsinr0_pos : 0 < closedFormCommonSINR power.commonPower power.privatePower
      (largeScaleFading p ⟨0, by norm_num⟩)
      (p2Psi p p.pilotPower 10 35 95 xi 64 64) := by
    rw [closedFormCommonSINR_def]
    have hsum : 0 ≤ ∑ k : Fin 2, power.privatePower k := by simp [power]
    have hrc : 0 < power.commonPower := by norm_num [power]
    positivity
  have hsinr1_pos : 0 < closedFormCommonSINR power.commonPower power.privatePower
      (largeScaleFading p ⟨1, by norm_num⟩)
      (p2Psi p p.pilotPower 10 35 95 xi 64 64) := by
    rw [closedFormCommonSINR_def]
    have hsum : 0 ≤ ∑ k : Fin 2, power.privatePower k := by simp [power]
    have hrc : 0 < power.commonPower := by norm_num [power]
    positivity
  have hsinr_lt : closedFormCommonSINR power.commonPower power.privatePower
      (largeScaleFading p ⟨1, by norm_num⟩)
      (p2Psi p p.pilotPower 10 35 95 xi 64 64) <
      closedFormCommonSINR power.commonPower power.privatePower
        (largeScaleFading p ⟨0, by norm_num⟩)
        (p2Psi p p.pilotPower 10 35 95 xi 64 64) := by
    rw [closedFormCommonSINR_def, closedFormCommonSINR_def]
    have hsum_pos : 0 < ∑ k : Fin 2, power.privatePower k := by simp [power]
    have hrc : 0 < power.commonPower := by norm_num [power]
    have hx_lt : largeScaleFading p ⟨1, by norm_num⟩ *
        p2Psi p p.pilotPower 10 35 95 xi 64 64 <
        largeScaleFading p ⟨0, by norm_num⟩ *
          p2Psi p p.pilotPower 10 35 95 xi 64 64 :=
      mul_lt_mul_of_pos_right hkappa_lt hpsi
    have hx1 : 0 < largeScaleFading p ⟨1, by norm_num⟩ *
        p2Psi p p.pilotPower 10 35 95 xi 64 64 := mul_pos hkappa1 hpsi
    have hx0 : 0 < largeScaleFading p ⟨0, by norm_num⟩ *
        p2Psi p p.pilotPower 10 35 95 xi 64 64 := mul_pos hkappa0 hpsi
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 0 < power.commonPower *
        (largeScaleFading p ⟨0, by norm_num⟩ * p2Psi p p.pilotPower 10 35 95 xi 64 64 -
          largeScaleFading p ⟨1, by norm_num⟩ * p2Psi p p.pilotPower 10 35 95 xi 64 64) :=
      mul_pos hrc (sub_pos.mpr hx_lt)
    linarith [show power.commonPower * largeScaleFading p ⟨0, by norm_num⟩ *
        p2Psi p p.pilotPower 10 35 95 xi 64 64 *
        (largeScaleFading p ⟨1, by norm_num⟩ * p2Psi p p.pilotPower 10 35 95 xi 64 64 *
          ∑ k : Fin 2, power.privatePower k + 1) -
      power.commonPower * largeScaleFading p ⟨1, by norm_num⟩ *
        p2Psi p p.pilotPower 10 35 95 xi 64 64 *
        (largeScaleFading p ⟨0, by norm_num⟩ * p2Psi p p.pilotPower 10 35 95 xi 64 64 *
          ∑ k : Fin 2, power.privatePower k + 1) =
      power.commonPower *
        (largeScaleFading p ⟨0, by norm_num⟩ * p2Psi p p.pilotPower 10 35 95 xi 64 64 -
          largeScaleFading p ⟨1, by norm_num⟩ * p2Psi p p.pilotPower 10 35 95 xi 64 64) by ring]
  have hdep_lt : commonDEP (500 : ℝ)
      (p2CommonSINR p p.pilotPower 10 35 95 xi 64 64 power ⟨0, by norm_num⟩) commonRate <
      commonDEP (500 : ℝ)
        (p2CommonSINR p p.pilotPower 10 35 95 xi 64 64 power ⟨1, by norm_num⟩) commonRate :=
    InformationTheory.strictAntiOn_fblDecodingError_const_snr (by norm_num) (by norm_num)
      hr0 hsinr1_pos hsinr0_pos hsinr_lt
  linarith

/-- **Sharpness counterexample 2 to Corollary 1 (`Eqs. (38b)`–`(38c)`)**: When the marginal
effective transmission rate is negative at the reliability threshold $R^\uparrow = C(N_d,
\boldsymbol{\Gamma}, \varepsilon_{\mathrm{th}})$, an interior rate $R \in (0, R^\uparrow)$
(with strictly inactive DEP $\varepsilon(N_d, \boldsymbol{\Gamma}, R) < \varepsilon_{\mathrm{th}}$)
achieves a strictly higher effective transmission rate than the active boundary $R^\uparrow$.
Witnessed at $N_d = 100$, $N_R = 1$, $\Gamma = 15$, and $\varepsilon_{\mathrm{th}} = Q(1)
\in (0, 1/2)$. -/
theorem exists_interior_etr_strictly_gt_boundary :
    ∃ (dataCUs epsTh : ℝ) (gamma : Fin 1 → ℝ) (r : ℝ),
      0 < dataCUs ∧ 0 < epsTh ∧ epsTh < 1 / 2 ∧ (∀ j, 0 < gamma j) ∧
      0 < r ∧ r < InformationTheory.fblAchievableRate dataCUs gamma epsTh ∧
      InformationTheory.fblDecodingError dataCUs gamma r < epsTh ∧
      InformationTheory.fblEffectiveRate dataCUs gamma
        (InformationTheory.fblAchievableRate dataCUs gamma epsTh) <
        InformationTheory.fblEffectiveRate dataCUs gamma r := by
  let dataCUs : ℝ := 100
  let epsTh : ℝ := ProbabilityTheory.gaussianQ 1
  let gamma : Fin 1 → ℝ := fun _ ↦ 15
  have hNd : 0 < dataCUs := by norm_num [dataCUs]
  have heps0 : 0 < epsTh := ProbabilityTheory.gaussianQ_pos 1
  have heps1 : epsTh < 1 / 2 := by
    dsimp only [epsTh]
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ zero_lt_one
  have hgamma : ∀ j : Fin 1, 0 < gamma j := fun _ ↦ by norm_num [gamma]
  set Rup : ℝ := InformationTheory.fblAchievableRate dataCUs gamma epsTh
  have herr_eq : InformationTheory.fblDecodingError dataCUs gamma Rup = epsTh :=
    InformationTheory.fblDecodingError_fblAchievableRate (by norm_num) hNd hgamma
      heps0 (by linarith)
  have harg_eq : InformationTheory.fblNormalArg dataCUs gamma Rup = 1 := by
    have hq : ProbabilityTheory.gaussianQ
        (InformationTheory.fblNormalArg dataCUs gamma Rup) =
        ProbabilityTheory.gaussianQ 1 := by
      rw [← InformationTheory.fblDecodingError_def, herr_eq]
    exact ProbabilityTheory.strictAnti_gaussianQ.injective hq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (Real.exp_one_gt_d9.trans' (by norm_num))
  have hlog16_gt : 2 < Real.log 16 := by
    have hexp_lt : Real.exp 2 < 16 := by
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
        _ < 3 * 3 := by nlinarith [Real.exp_pos 1]
        _ < 16 := by norm_num
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp_lt
  have hv_pos : 0 < InformationTheory.channelDispersion 15 :=
    InformationTheory.channelDispersion_pos (by norm_num)
  have hv_lt1 : InformationTheory.channelDispersion 15 < 1 :=
    InformationTheory.channelDispersion_lt_one (by norm_num)
  have hsqrt_v_pos : 0 < Real.sqrt (InformationTheory.channelDispersion 15) :=
    Real.sqrt_pos.mpr hv_pos
  have hsqrt_v_lt1 : Real.sqrt (InformationTheory.channelDispersion 15) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hv_pos.le hv_lt1
  have hRup_eq : Rup = Real.log 16 / Real.log 2 -
      Real.sqrt (InformationTheory.channelDispersion 15) / (10 * Real.log 2) := by
    have harg := InformationTheory.fblNormalArg_eq_logb Rup hNd hgamma
    rw [harg_eq] at harg
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, gamma, dataCUs,
      Real.logb] at harg
    have hsqrt_div : Real.sqrt (InformationTheory.channelDispersion 15 / 100) =
        Real.sqrt (InformationTheory.channelDispersion 15) / 10 := by
      rw [Real.sqrt_div hv_pos.le,
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_div, show (1 + 15 : ℝ) = 16 by norm_num] at harg
    have hden_ne : Real.sqrt (InformationTheory.channelDispersion 15) / 10 ≠ 0 := by positivity
    have hmul : Real.sqrt (InformationTheory.channelDispersion 15) / 10 =
        Real.log 2 * (Real.log 16 / Real.log 2 - Rup) := by
      rw [eq_div_iff hden_ne] at harg
      linarith
    have hdiv : (Real.sqrt (InformationTheory.channelDispersion 15) / 10) / Real.log 2 =
        Real.log 16 / Real.log 2 - Rup := by
      rw [div_eq_iff hlog2_pos.ne']
      linarith
    rw [div_div] at hdiv
    linarith
  have hRup_gt : 19 / 10 < Rup := by
    rw [hRup_eq]
    have h1 : 2 / Real.log 2 < Real.log 16 / Real.log 2 :=
      div_lt_div_of_pos_right hlog16_gt hlog2_pos
    have h2 : Real.sqrt (InformationTheory.channelDispersion 15) / (10 * Real.log 2) <
        1 / (10 * Real.log 2) :=
      div_lt_div_of_pos_right hsqrt_v_lt1 (by positivity)
    have h3 : (19 / 10 : ℝ) / Real.log 2 = 2 / Real.log 2 - 1 / (10 * Real.log 2) := by ring
    have h4 : (19 / 10 : ℝ) < (19 / 10) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]
      linarith
    linarith
  have hRup_pos : 0 < Rup := by linarith
  have hphi_gt : 1 / 5 < gaussianPDFReal 0 1 1 := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, one_pow]
    have hexp_half : (3 / 5 : ℝ) < Real.exp (-(1 : ℝ) / 2) := by
      have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hexp_lt : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
          exact Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith
      have hneg_eq : Real.exp (-(1 : ℝ) / 2) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [hneg_eq, show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ hexp_pos hexp_lt
    have hinv_pi : (39 / 100 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hsq : Real.sqrt (2 * Real.pi) < 100 / 39 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [Real.pi_lt_d2]
      rw [show (39 / 100 : ℝ) = (100 / 39 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsq
    have hmul : (39 / 100 : ℝ) * (3 / 5) <
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) / 2) :=
      mul_lt_mul'' hinv_pi hexp_half (by norm_num) (by norm_num)
    linarith
  have hd_lt : (1 - InformationTheory.fblDecodingError dataCUs gamma Rup) -
      Rup * (Real.sqrt dataCUs * Real.log 2 /
        ∑ j : Fin 1, Real.sqrt (InformationTheory.channelDispersion (gamma j))) *
        gaussianPDFReal 0 1 (InformationTheory.fblNormalArg dataCUs gamma Rup) < 0 := by
    rw [herr_eq, harg_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, gamma, dataCUs]
    have h100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h100]
    have hbeta_gt : 5 < 10 * Real.log 2 / Real.sqrt (InformationTheory.channelDispersion 15) := by
      rw [lt_div_iff₀ hsqrt_v_pos]
      linarith
    have hprod1 : 19 / 2 < Rup * (10 * Real.log 2 /
        Real.sqrt (InformationTheory.channelDispersion 15)) := by
      nlinarith
    have hprod2 : 19 / 10 < Rup * (10 * Real.log 2 /
        Real.sqrt (InformationTheory.channelDispersion 15)) * gaussianPDFReal 0 1 1 := by
      nlinarith [ProbabilityTheory.gaussianPDFReal_pos 0 1 1 one_ne_zero]
    linarith
  have hderiv := InformationTheory.hasDerivAt_fblEffectiveRate dataCUs gamma Rup
  have htend := hderiv.tendsto_slope_zero
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 →
      t⁻¹ • (InformationTheory.fblEffectiveRate dataCUs gamma (Rup + t) -
        InformationTheory.fblEffectiveRate dataCUs gamma Rup) < 0 :=
    eventually_nhdsWithin_iff.mp (htend.eventually (Iio_mem_nhds hd_lt))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε_pos, hε⟩ := hev
  let t : ℝ := -min (ε / 2) (Rup / 2)
  have ht_neg : t < 0 := by
    dsimp only [t]
    linarith [lt_min (half_pos hε_pos) (half_pos hRup_pos)]
  have ht_ne : t ≠ 0 := ht_neg.ne
  have ht_dist : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
    dsimp only [t]
    linarith [min_le_left (ε / 2) (Rup / 2)]
  have hslope_neg : t⁻¹ • (InformationTheory.fblEffectiveRate dataCUs gamma (Rup + t) -
      InformationTheory.fblEffectiveRate dataCUs gamma Rup) < 0 := hε ht_dist ht_ne
  rw [smul_eq_mul] at hslope_neg
  have hdiff_pos : 0 < InformationTheory.fblEffectiveRate dataCUs gamma (Rup + t) -
      InformationTheory.fblEffectiveRate dataCUs gamma Rup := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ t⁻¹ * (InformationTheory.fblEffectiveRate dataCUs gamma (Rup + t) -
        InformationTheory.fblEffectiveRate dataCUs gamma Rup) :=
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht_neg.le) hle
    linarith
  have hr_pos : 0 < Rup + t := by
    dsimp only [t]
    linarith [min_le_right (ε / 2) (Rup / 2)]
  have hr_lt : Rup + t < Rup := by linarith
  refine ⟨dataCUs, epsTh, gamma, Rup + t, hNd, heps0, heps1, hgamma, hr_pos, hr_lt, ?_, ?_⟩
  · exact (InformationTheory.fblDecodingError_lt_iff_lt_fblAchievableRate (by norm_num) hNd hgamma
      heps0 (by linarith)).mpr hr_lt
  · linarith

end Corollary1Optimality

end Papers.arxiv_2402_16027

end

