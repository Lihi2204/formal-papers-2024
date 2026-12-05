module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Xia, Iacopo Savelli, and Thomas Morstyn, "An Incentive Regulation Approach for Balancing
Stakeholder Interests in Transmission Investment", arXiv:2401.03556 (submitted 2024-01-07),
https://arxiv.org/abs/2401.03556. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith

/-!
# Domain Carriers, Bilevel Problem, and MILP Reformulation for Incentive Transmission Regulation

Core definitions, objectives, surpluses, feasibility predicates, and optimality predicates for the
merchant-regulatory transmission expansion model of Yuxin Xia, Iacopo Savelli, and Thomas Morstyn,
*"An Incentive Regulation Approach for Balancing Stakeholder Interests in Transmission Merchant
Investment"* (`pscc2024_template_clean.tex`, arXiv:2401.03556).

## Main declarations

- **Domain carriers (`@[ext]` structures)**: `Papers.arxiv_2401_03556.TransmissionNetwork`,
  `Papers.arxiv_2401_03556.TransmissionNetwork.ofDirected`,
  `Papers.arxiv_2401_03556.ExpansionSpec`,
  `Papers.arxiv_2401_03556.WholesaleMarket`, `Papers.arxiv_2401_03556.UpperDecision`,
  `Papers.arxiv_2401_03556.LowerPrimal`, `Papers.arxiv_2401_03556.LowerDual`,
  `Papers.arxiv_2401_03556.BigMAux`.
- **Discounting, cumulative capacity, costs, surpluses, and welfare objectives**:
  `Papers.arxiv_2401_03556.discountFactor`, `Papers.arxiv_2401_03556.cumExpansion`,
  `Papers.arxiv_2401_03556.lineCap`, `Papers.arxiv_2401_03556.expansionCost`,
  `Papers.arxiv_2401_03556.periodMerchSurplus`, `Papers.arxiv_2401_03556.merchSurplus`,
  `Papers.arxiv_2401_03556.loadSurplusFormula`, `Papers.arxiv_2401_03556.genSurplusFormula`,
  `Papers.arxiv_2401_03556.transcoProfit`, `Papers.arxiv_2401_03556.socialWelfare`,
  `Papers.arxiv_2401_03556.participantBenefit`, `Papers.arxiv_2401_03556.baselineSurplus`,
  `Papers.arxiv_2401_03556.periodLowerPrimalObj`, `Papers.arxiv_2401_03556.lowerPrimalObj`,
  `Papers.arxiv_2401_03556.periodLowerDualObj`, `Papers.arxiv_2401_03556.lowerDualObj`.
- **Feasibility, optimality, and duality predicates**:
  `Papers.arxiv_2401_03556.IsUpperStructuralFeasible`,
  `Papers.arxiv_2401_03556.IsIncentiveFeasible`,
  `Papers.arxiv_2401_03556.IsPeriodLowerPrimalFeasible`,
  `Papers.arxiv_2401_03556.IsLowerPrimalFeasible`,
  `Papers.arxiv_2401_03556.IsPeriodLowerDualFeasible`,
  `Papers.arxiv_2401_03556.IsLowerDualFeasible`,
  `Papers.arxiv_2401_03556.IsPaperLiteralDualStationarity`,
  `Papers.arxiv_2401_03556.IsPeriodLowerPrimalOptimal`,
  `Papers.arxiv_2401_03556.IsPeriodLowerDualOptimal`,
  `Papers.arxiv_2401_03556.IsLowerPrimalOptimal`,
  `Papers.arxiv_2401_03556.IsLowerDualOptimal`, `Papers.arxiv_2401_03556.IsLowerStrongDuality`,
  `Papers.arxiv_2401_03556.IsBilevelFeasible`, `Papers.arxiv_2401_03556.IsBilevelOptimal`,
  `Papers.arxiv_2401_03556.IsSingleLevelFeasible`,
  `Papers.arxiv_2401_03556.IsSingleLevelOptimal`.
- **Big-$M$ linearization and MILP formulation**:
  `Papers.arxiv_2401_03556.IsBigMFeasible`, `Papers.arxiv_2401_03556.milpSurplusSumRHS`,
  `Papers.arxiv_2401_03556.milpStrongDualityRHS`, `Papers.arxiv_2401_03556.milpObj`,
  `Papers.arxiv_2401_03556.IsMILPFeasible`, `Papers.arxiv_2401_03556.IsMILPOptimal`.

## Source correspondence

- `pscc2024_template_clean.tex`:
  - Section 2.1 (`\label{section2a}`, Eq. `\eqref{eq:1}`): discounting, Transco profit, social
    welfare, participant benefits, and incentive fee recurrence.
  - Section 2.3 (`\label{section2c}`, Eqs. `\eqref{eq:upper}` / `\eqref{eq:upper_obj}`--
    `\eqref{eq:upperg}`): upper-level objective `transcoProfit`, surplus formulas
    `loadSurplusFormula` and `genSurplusFormula`, incentive law `IsIncentiveFeasible`, and
    structural constraints `IsUpperStructuralFeasible`.
  - Section 2.4 (`\label{section2d}`, Eqs. `\eqref{eq:lower}` / `\eqref{eq:lower_obj}`--
    `\eqref{eq:loweri}`): lower-level WSM DC-OPF primal objective and constraints
    `IsPeriodLowerPrimalFeasible` / `IsLowerPrimalFeasible`.
  - Section 3 (`\label{section3}`, Eqs. `\eqref{eq:4}` / `\eqref{eq:4a}`--`\eqref{eq:4d}`),
    Section 3.1 (`\label{section3c}`, Eqs. `\eqref{eq:linearise3a}`--`\eqref{eq:linearise3b}`),
    and Section 3.2 (`\label{section3d}`, Eqs. `\eqref{eq:finalsocp}` / `\eqref{eq:finala}`--
    `\eqref{finalsocph}`): single-level KKT/strong-duality reformulation, Big-$M$ constraints
    `IsBigMFeasible`, and final MILP `milpObj`, `IsMILPFeasible`, `IsMILPOptimal`.
  - Appendices A--B (`\label{section3a}`, Eqs. `\eqref{eq:WSMdual}` /
    `\eqref{eq:WSMduala}`--`\eqref{eq:WSMduale}`, `\eqref{eq:strong_duality}`): repaired dual
    feasibility `IsPeriodLowerDualFeasible`, literal dual stationarity
    `IsPaperLiteralDualStationarity`, dual objective `lowerDualObj`, and strong duality
    `IsLowerStrongDuality`.

## Formalization Notes

1. In Appendix A (`\eqref{eq:WSMduald}`--`\eqref{eq:WSMduale}`), susceptance `B_l` is written
   outside the line sum (with a dummy subscript mismatch `\gamma_{t,s,m}`), and the reference-bus
   stationarity equation at `b = 1` omits `+\xi^{\max}_{t,s,b} - \xi^{\min}_{t,s,b}` even though
   phase-angle bounds apply to all `b \in \mathcal{B}`. `IsPeriodLowerDualFeasible` formalizes
   the mathematically repaired stationarity conditions, while `IsPaperLiteralDualStationarity`
   preserves the literal source equations for counterexamples.
2. In Section 3.2 (`\eqref{eq:finalb}`), the operational-period subscript `s` is omitted on the
   generator dual terms inside `\sum_{s \in \mathcal{S}}`, and in `\eqref{eq:finalf}` the bus
   subscript `b` is omitted on `\theta^{\max}` (cf. `\eqref{eq:lowerh}` and
   `\eqref{eq:strong_duality}`); `milpSurplusSumRHS` and `milpStrongDualityRHS` include these
   indices.
3. In Section 2.1, the informal summary formulas for social welfare and cumulative incentive fees
   omit the operational-period scaling factor `\Psi` on `S_t^L + S_t^G` (present in
   `\eqref{eq:upperd}` alongside unscaled `S_t^L, S_t^G` in `\eqref{eq:upperb}`--
   `\eqref{eq:upperc}`); `socialWelfare`, `participantBenefit`, and `baselineSurplus` scale
   `surplusL + surplusG` by `\Psi` consistently with `\eqref{eq:upper_obj}`--`\eqref{eq:upperd}`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03556
/-! ### 1. Domain carriers -/
section Carriers
/-- Transmission network topology and physical parameters for a DC-OPF grid with buses `B` and
directed transmission lines `L`. -/
@[ext]
structure TransmissionNetwork (B L : Type*) where
  /-- Reference (slack) bus whose voltage phase angle is fixed to `0`. -/
  refBus : B
  /-- Sending-node incidence matrix `S_{l, b}` indexed by lines `L` and buses `B`. -/
  sendMat : Matrix L B ℝ
  /-- Receiving-node incidence matrix `R_{l, b}` indexed by lines `L` and buses `B`. -/
  recvMat : Matrix L B ℝ
  /-- Susceptance `B_l` of transmission line `l`. -/
  susceptance : L → ℝ
  /-- Existing transmission capacity `\mathcal{F}_l^0` on line `l`. -/
  baseCap : L → ℝ
  /-- Maximum voltage phase angle magnitude `\theta_b^{\max}` at bus `b`. -/
  maxAngle : B → ℝ

/-- Construct a `TransmissionNetwork` from directed line endpoint maps `src`, `dst : L → B`,
populating the `0`/`1` sending and receiving incidence matrices. -/
def TransmissionNetwork.ofDirected {B L : Type*} [DecidableEq B] (refBus : B) (src dst : L → B)
    (susceptance baseCap : L → ℝ) (maxAngle : B → ℝ) : TransmissionNetwork B L where
  refBus := refBus
  sendMat := Matrix.of fun l b ↦ if src l = b then 1 else 0
  recvMat := Matrix.of fun l b ↦ if dst l = b then 1 else 0
  susceptance := susceptance
  baseCap := baseCap
  maxAngle := maxAngle

section OfDirectedLemmas
variable {B L : Type*} [DecidableEq B] (refBus : B) (src dst : L → B)
  (susceptance baseCap : L → ℝ) (maxAngle : B → ℝ)
@[simp, grind =] lemma TransmissionNetwork.ofDirected_refBus :
    (TransmissionNetwork.ofDirected refBus src dst susceptance baseCap maxAngle).refBus =
      refBus := rfl
@[simp, grind =] lemma TransmissionNetwork.ofDirected_sendMat :
    (TransmissionNetwork.ofDirected refBus src dst susceptance baseCap maxAngle).sendMat =
      Matrix.of (fun l b ↦ if src l = b then 1 else 0) := rfl
@[simp, grind =] lemma TransmissionNetwork.ofDirected_recvMat :
    (TransmissionNetwork.ofDirected refBus src dst susceptance baseCap maxAngle).recvMat =
      Matrix.of (fun l b ↦ if dst l = b then 1 else 0) := rfl
@[simp, grind =] lemma TransmissionNetwork.ofDirected_susceptance :
    (TransmissionNetwork.ofDirected refBus src dst susceptance baseCap maxAngle).susceptance =
      susceptance := rfl
@[simp, grind =] lemma TransmissionNetwork.ofDirected_baseCap :
    (TransmissionNetwork.ofDirected refBus src dst susceptance baseCap maxAngle).baseCap =
      baseCap := rfl
@[simp, grind =] lemma TransmissionNetwork.ofDirected_maxAngle :
    (TransmissionNetwork.ofDirected refBus src dst susceptance baseCap maxAngle).maxAngle =
      maxAngle := rfl
end OfDirectedLemmas

/-- Transmission expansion technology, cost, scaling, discounting, and regulatory parameters. -/
@[ext]
structure ExpansionSpec (L J : Type*) where
  /-- Lumpy capacity increment `\overline{F}_{l, j}` for line `l` and option `j`. -/
  lumpyCap : L → J → ℝ
  /-- Fixed expansion cost `K_l^{fix}` for line `l`. -/
  fixedCost : L → ℝ
  /-- Variable expansion cost `K_l^{var}` per unit expanded capacity for line `l`. -/
  varCost : L → ℝ
  /-- Time-scale factor `\Psi` giving the number of operational periods per planning period. -/
  scaleFactor : ℝ
  /-- Planning-period discount rate `r`. -/
  discountRate : ℝ
  /-- Regulatory incentive tuning parameter `\kappa` (intended in `[0, 1]`). -/
  kappa : ℝ

/-- Wholesale electricity market marginal supply costs, consumer willingness-to-pay bids, and
active-power bounds across planning periods `T`, operational periods `S`, and buses `B`. -/
@[ext]
structure WholesaleMarket {T S B : Type*} (ΩG ΩD : T → S → B → Type*) where
  /-- Generator marginal supply bid price `c_{t, s, k, b}^g`. -/
  genCost : ∀ t s b, ΩG t s b → ℝ
  /-- Generator minimum active power output `g_{t, s, k, b}^{\min}`. -/
  genMin : ∀ t s b, ΩG t s b → ℝ
  /-- Generator maximum active power output `g_{t, s, k, b}^{\max}`. -/
  genMax : ∀ t s b, ΩG t s b → ℝ
  /-- Consumer demand bid price `c_{t, s, k, b}^d`. -/
  demBid : ∀ t s b, ΩD t s b → ℝ
  /-- Consumer minimum active power demand `d_{t, s, k, b}^{\min}`. -/
  demMin : ∀ t s b, ΩD t s b → ℝ
  /-- Consumer maximum active power demand `d_{t, s, k, b}^{\max}`. -/
  demMax : ∀ t s b, ΩD t s b → ℝ

/-- Upper-level Transco expansion decisions and regulatory incentive/surplus variables. -/
@[ext]
structure UpperDecision (T L J : Type*) where
  /-- Line expansion indicator `u_{t, l}` equal to `1` iff line `l` is expanded in period `t`. -/
  u : T → L → ℝ
  /-- Lumpy expansion option indicator `b_{t, l, j}^F`. -/
  bF : T → L → J → ℝ
  /-- Regulatory incentive fee `\Phi_t` paid to the Transco in planning period `t`. -/
  phi : T → ℝ
  /-- Load (consumer) surplus `S_t^L` in planning period `t` (unscaled by `\Psi`). -/
  surplusL : T → ℝ
  /-- Generator surplus `S_t^G` in planning period `t` (unscaled by `\Psi`). -/
  surplusG : T → ℝ

/-- Lower-level wholesale market clearing primal decision variables. -/
@[ext]
structure LowerPrimal {T S B : Type*} (L : Type*) (ΩG ΩD : T → S → B → Type*) where
  /-- Cleared generator dispatch `g_{t, s, k, b}`. -/
  gen : ∀ t s b, ΩG t s b → ℝ
  /-- Cleared consumer demand `d_{t, s, k, b}`. -/
  dem : ∀ t s b, ΩD t s b → ℝ
  /-- Power flow `f_{t, s, l}` on line `l`. -/
  flow : T → S → L → ℝ
  /-- Voltage phase angle `\theta_{t, s, b}` at bus `b`. -/
  angle : T → S → B → ℝ

/-- Lower-level wholesale market clearing dual multipliers. -/
@[ext]
structure LowerDual {T S B : Type*} (L : Type*) (ΩG ΩD : T → S → B → Type*) where
  /-- Nodal wholesale market price `\pi_{t, s, b}` dual to nodal power balance. -/
  pi : T → S → B → ℝ
  /-- Dual multiplier `\varphi_{t, s, k, b}^{G, \min}` for generator lower bound. -/
  phiGMin : ∀ t s b, ΩG t s b → ℝ
  /-- Dual multiplier `\varphi_{t, s, k, b}^{G, \max}` for generator upper bound. -/
  phiGMax : ∀ t s b, ΩG t s b → ℝ
  /-- Dual multiplier `\varphi_{t, s, k, b}^{D, \min}` for consumer lower bound. -/
  phiDMin : ∀ t s b, ΩD t s b → ℝ
  /-- Dual multiplier `\varphi_{t, s, k, b}^{D, \max}` for consumer upper bound. -/
  phiDMax : ∀ t s b, ΩD t s b → ℝ
  /-- Dual multiplier `\gamma_{t, s, l}` for the DC-OPF flow equation. -/
  gamma : T → S → L → ℝ
  /-- Dual multiplier `\mu_{t, s, l}^{\min}` for the reverse line flow capacity bound. -/
  muMin : T → S → L → ℝ
  /-- Dual multiplier `\mu_{t, s, l}^{\max}` for the forward line flow capacity bound. -/
  muMax : T → S → L → ℝ
  /-- Dual multiplier `\xi_{t, s, b}^{\min}` for the lower voltage angle bound. -/
  xiMin : T → S → B → ℝ
  /-- Dual multiplier `\xi_{t, s, b}^{\max}` for the upper voltage angle bound. -/
  xiMax : T → S → B → ℝ
  /-- Dual multiplier `\chi_{t, s}` for the reference-bus zero voltage angle constraint. -/
  chi : T → S → ℝ

/-- Auxiliary continuous variables `y_{\hat{t}, t, s, l, j}^{\max}` and
`y_{\hat{t}, t, s, l, j}^{\min}` used in the Big-$M$ linearization of
`b_{\hat{t}, l, j}^F \mu_{t, s, l}^{\max}` and `b_{\hat{t}, l, j}^F \mu_{t, s, l}^{\min}`. -/
@[ext]
structure BigMAux (T S L J : Type*) where
  /-- Auxiliary variable `y_{\hat{t}, t, s, l, j}^{\max}` linearizing
  `b_{\hat{t}, l, j}^F \mu_{t, s, l}^{\max}`. -/
  yMax : T → T → S → L → J → ℝ
  /-- Auxiliary variable `y_{\hat{t}, t, s, l, j}^{\min}` linearizing
  `b_{\hat{t}, l, j}^F \mu_{t, s, l}^{\min}`. -/
  yMin : T → T → S → L → J → ℝ

end Carriers
/-! ### 2. Discounting, cumulative capacity, costs, surpluses, and objectives -/
section Discounting
/-- Present-value discount factor `1 / (1 + r) ^ (t : ℕ)` for planning period `t : Fin T`,
matching `1 / (1 + r) ^ (t - 1)` under 1-based paper indexing. -/
noncomputable def discountFactor (r : ℝ) {T : ℕ} (t : Fin T) : ℝ := 1 / (1 + r) ^ (t : ℕ)
lemma discountFactor_def (r : ℝ) {T : ℕ} (t : Fin T) :
    discountFactor r t = 1 / (1 + r) ^ (t : ℕ) := rfl
@[simp, grind =] lemma discountFactor_zero (r : ℝ) {T : ℕ} [NeZero T] :
    discountFactor r (0 : Fin T) = 1 := by simp [discountFactor_def]
@[simp, grind =] lemma discountFactor_zero_rate {T : ℕ} (t : Fin T) :
    discountFactor 0 t = 1 := by simp [discountFactor_def]

/-- Under `-1 < r`, `discountFactor r t` is strictly positive for every period `t`. -/
theorem discountFactor_pos {r : ℝ} (hr : -1 < r) {T : ℕ} (t : Fin T) :
    0 < discountFactor r t := by
  rw [discountFactor_def]; exact div_pos zero_lt_one (pow_pos (by linarith) (t : ℕ))

/-- Under `-1 ≤ r`, `discountFactor r t` is nonnegative for every period `t`. -/
theorem discountFactor_nonneg {r : ℝ} (hr : -1 ≤ r) {T : ℕ} (t : Fin T) :
    0 ≤ discountFactor r t := by
  rw [discountFactor_def]; exact div_nonneg zero_le_one (pow_nonneg (by linarith) (t : ℕ))
end Discounting

section CapacityAndCosts
variable {T : ℕ} {B L J : Type*} [Fintype J]

/-- Cumulative irreversible capacity expansion built on line `l` by planning period `t`,
summing over expansion periods `tHat` with `0 < tHat.val ∧ tHat ≤ t`. -/
def cumExpansion (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J)
    (t : Fin T) (l : L) : ℝ :=
  ∑ tHat : Fin T with 0 < tHat.val ∧ tHat ≤ t, ∑ j : J, upper.bF tHat l j * spec.lumpyCap l j
lemma cumExpansion_def (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J)
    (t : Fin T) (l : L) :
    cumExpansion spec upper t l = ∑ tHat : Fin T with 0 < tHat.val ∧ tHat ≤ t,
      ∑ j : J, upper.bF tHat l j * spec.lumpyCap l j := rfl
@[simp, grind =] lemma cumExpansion_zero [NeZero T] (spec : ExpansionSpec L J)
    (upper : UpperDecision (Fin T) L J) (l : L) : cumExpansion spec upper 0 l = 0 := by
  rw [cumExpansion_def]
  refine Finset.sum_eq_zero fun tHat htHat ↦ ?_
  rw [Finset.mem_filter] at htHat; exact absurd htHat.2.1 (Nat.not_lt_of_ge htHat.2.2)

/-- Total available transmission capacity on line `l` in planning period `t`: existing capacity
`net.baseCap l` plus cumulative expansion `cumExpansion spec upper t l`. -/
def lineCap (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (upper : UpperDecision (Fin T) L J) (t : Fin T) (l : L) : ℝ :=
  net.baseCap l + cumExpansion spec upper t l
lemma lineCap_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (upper : UpperDecision (Fin T) L J) (t : Fin T) (l : L) :
    lineCap net spec upper t l = net.baseCap l + cumExpansion spec upper t l := rfl
@[simp, grind =] lemma lineCap_zero [NeZero T] (net : TransmissionNetwork B L)
    (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J) (l : L) :
    lineCap net spec upper 0 l = net.baseCap l := by rw [lineCap_def, cumExpansion_zero, add_zero]

/-- Transmission line expansion cost `C_t` in planning period `t`, scaled by
`spec.scaleFactor` (`\Psi`). -/
def expansionCost [Fintype L] (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J)
    (t : Fin T) : ℝ :=
  spec.scaleFactor * ∑ l : L, (upper.u t l * spec.fixedCost l +
    spec.varCost l * ∑ j : J, upper.bF t l j * spec.lumpyCap l j)
lemma expansionCost_def [Fintype L] (spec : ExpansionSpec L J)
    (upper : UpperDecision (Fin T) L J) (t : Fin T) :
    expansionCost spec upper t = spec.scaleFactor * ∑ l : L, (upper.u t l * spec.fixedCost l +
      spec.varCost l * ∑ j : J, upper.bF t l j * spec.lumpyCap l j) := rfl

end CapacityAndCosts

section SurplusesAndObjectives
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}

section MerchAndPrimal
variable [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Merchandising surplus (congestion rent) `MS_t` in planning period `t`, scaled by
`spec.scaleFactor` (`\Psi`). -/
def periodMerchSurplus (spec : ExpansionSpec L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) : ℝ :=
  spec.scaleFactor * ((∑ s : S, ∑ b : B, ∑ k : ΩD t s b, dual.pi t s b * prim.dem t s b k) -
    (∑ s : S, ∑ b : B, ∑ k : ΩG t s b, dual.pi t s b * prim.gen t s b k))
lemma periodMerchSurplus_def (spec : ExpansionSpec L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    periodMerchSurplus spec prim dual t = spec.scaleFactor *
      ((∑ s : S, ∑ b : B, ∑ k : ΩD t s b, dual.pi t s b * prim.dem t s b k) -
        (∑ s : S, ∑ b : B, ∑ k : ΩG t s b, dual.pi t s b * prim.gen t s b k)) := rfl

/-- Total discounted merchandising surplus over all planning periods `t : Fin T`. -/
noncomputable def merchSurplus (spec : ExpansionSpec L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) : ℝ :=
  ∑ t : Fin T, discountFactor spec.discountRate t * periodMerchSurplus spec prim dual t
lemma merchSurplus_def (spec : ExpansionSpec L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) :
    merchSurplus spec prim dual =
      ∑ t : Fin T, discountFactor spec.discountRate t * periodMerchSurplus spec prim dual t := rfl

/-- Single-period wholesale market clearing primal objective at planning period `t`. -/
def periodLowerPrimalObj (market : WholesaleMarket ΩG ΩD) (prim : LowerPrimal L ΩG ΩD)
    (t : Fin T) : ℝ :=
  ∑ s : S, ∑ b : B, ((∑ k : ΩD t s b, market.demBid t s b k * prim.dem t s b k) -
    (∑ k : ΩG t s b, market.genCost t s b k * prim.gen t s b k))
lemma periodLowerPrimalObj_def (market : WholesaleMarket ΩG ΩD) (prim : LowerPrimal L ΩG ΩD)
    (t : Fin T) :
    periodLowerPrimalObj market prim t = ∑ s : S, ∑ b : B,
      ((∑ k : ΩD t s b, market.demBid t s b k * prim.dem t s b k) -
        (∑ k : ΩG t s b, market.genCost t s b k * prim.gen t s b k)) := rfl

/-- Total wholesale market clearing primal objective summed over all planning periods `t`. -/
def lowerPrimalObj (market : WholesaleMarket ΩG ΩD) (prim : LowerPrimal L ΩG ΩD) : ℝ :=
  ∑ t : Fin T, periodLowerPrimalObj market prim t
lemma lowerPrimalObj_def (market : WholesaleMarket ΩG ΩD) (prim : LowerPrimal L ΩG ΩD) :
    lowerPrimalObj market prim = ∑ t : Fin T, periodLowerPrimalObj market prim t := rfl

end MerchAndPrimal
section LoadGenSurplus
variable [Fintype S] [Fintype B]
/-- Load (consumer) surplus formula `S_t^L` in planning period `t` (unscaled by `\Psi`). -/
def loadSurplusFormula [∀ t s b, Fintype (ΩD t s b)] (market : WholesaleMarket ΩG ΩD)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) (t : Fin T) : ℝ :=
  ∑ s : S, ∑ b : B, ∑ k : ΩD t s b, (market.demBid t s b k - dual.pi t s b) * prim.dem t s b k
lemma loadSurplusFormula_def [∀ t s b, Fintype (ΩD t s b)] (market : WholesaleMarket ΩG ΩD)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    loadSurplusFormula market prim dual t = ∑ s : S, ∑ b : B, ∑ k : ΩD t s b,
      (market.demBid t s b k - dual.pi t s b) * prim.dem t s b k := rfl

/-- Generator surplus formula `S_t^G` in planning period `t` (unscaled by `\Psi`). -/
def genSurplusFormula [∀ t s b, Fintype (ΩG t s b)] (market : WholesaleMarket ΩG ΩD)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) (t : Fin T) : ℝ :=
  ∑ s : S, ∑ b : B, ∑ k : ΩG t s b, (dual.pi t s b - market.genCost t s b k) * prim.gen t s b k
lemma genSurplusFormula_def [∀ t s b, Fintype (ΩG t s b)] (market : WholesaleMarket ΩG ΩD)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    genSurplusFormula market prim dual t = ∑ s : S, ∑ b : B, ∑ k : ΩG t s b,
      (dual.pi t s b - market.genCost t s b k) * prim.gen t s b k := rfl
end LoadGenSurplus
section WelfareAndDual
variable [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Total discounted Transco profit (`TP`): discounted sum of merchandising surplus plus
incentive fee `\Phi_t` minus expansion cost `C_t`. -/
noncomputable def transcoProfit (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) : ℝ :=
  ∑ t : Fin T, discountFactor spec.discountRate t *
    (periodMerchSurplus spec prim dual t + upper.phi t - expansionCost spec upper t)
lemma transcoProfit_def (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) :
    transcoProfit spec upper prim dual = ∑ t : Fin T, discountFactor spec.discountRate t *
      (periodMerchSurplus spec prim dual t + upper.phi t - expansionCost spec upper t) := rfl

/-- Total discounted social welfare (`SW`): discounted sum of merchandising surplus,
`\Psi`-scaled load and generator surpluses, minus expansion cost. -/
noncomputable def socialWelfare (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) : ℝ :=
  ∑ t : Fin T, discountFactor spec.discountRate t * (periodMerchSurplus spec prim dual t +
    spec.scaleFactor * (upper.surplusL t + upper.surplusG t) - expansionCost spec upper t)
lemma socialWelfare_def (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) :
    socialWelfare spec upper prim dual = ∑ t : Fin T, discountFactor spec.discountRate t *
      (periodMerchSurplus spec prim dual t +
        spec.scaleFactor * (upper.surplusL t + upper.surplusG t) - expansionCost spec upper t) :=
  rfl

/-- Single-period wholesale market clearing dual objective at planning period `t`. -/
def periodLowerDualObj (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) : ℝ :=
  ∑ s : S,
    ((∑ b : B, ∑ k : ΩG t s b,
        (dual.phiGMax t s b k * market.genMax t s b k -
          dual.phiGMin t s b k * market.genMin t s b k)) +
      (∑ b : B, ∑ k : ΩD t s b,
        (dual.phiDMax t s b k * market.demMax t s b k -
          dual.phiDMin t s b k * market.demMin t s b k)) +
      (∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l)) +
      (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b)))
lemma periodLowerDualObj_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    periodLowerDualObj net spec market upper dual t = ∑ s : S,
      ((∑ b : B, ∑ k : ΩG t s b,
          (dual.phiGMax t s b k * market.genMax t s b k -
            dual.phiGMin t s b k * market.genMin t s b k)) +
        (∑ b : B, ∑ k : ΩD t s b,
          (dual.phiDMax t s b k * market.demMax t s b k -
            dual.phiDMin t s b k * market.demMin t s b k)) +
        (∑ l : L, lineCap net spec upper t l * (dual.muMax t s l + dual.muMin t s l)) +
        (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b))) := rfl

/-- Total wholesale market clearing dual objective summed over all planning periods `t`. -/
def lowerDualObj (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) : ℝ :=
  ∑ t : Fin T, periodLowerDualObj net spec market upper dual t
lemma lowerDualObj_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) :
    lowerDualObj net spec market upper dual =
      ∑ t : Fin T, periodLowerDualObj net spec market upper dual t := rfl

end WelfareAndDual
section ParticipantBenefit
variable [NeZero T]
/-- Discounted economic benefit retained by market participants (consumers and generators) from
transmission expansion relative to period `0`. -/
noncomputable def participantBenefit (spec : ExpansionSpec L J)
    (upper : UpperDecision (Fin T) L J) : ℝ :=
  ∑ t : Fin T with 0 < t.val,
    discountFactor spec.discountRate t * (1 - spec.kappa) * spec.scaleFactor *
      ((upper.surplusL t + upper.surplusG t) - (upper.surplusL 0 + upper.surplusG 0))
lemma participantBenefit_def (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J) :
    participantBenefit spec upper = ∑ t : Fin T with 0 < t.val,
      discountFactor spec.discountRate t * (1 - spec.kappa) * spec.scaleFactor *
        ((upper.surplusL t + upper.surplusG t) - (upper.surplusL 0 + upper.surplusG 0)) := rfl

/-- Present-value baseline surplus obtained by projecting the initial-period participant surplus
`surplusL 0 + surplusG 0` (scaled by `\Psi`) across the planning horizon. -/
noncomputable def baselineSurplus (spec : ExpansionSpec L J)
    (upper : UpperDecision (Fin T) L J) : ℝ :=
  ∑ t : Fin T,
    discountFactor spec.discountRate t * spec.scaleFactor * (upper.surplusL 0 + upper.surplusG 0)
lemma baselineSurplus_def (spec : ExpansionSpec L J) (upper : UpperDecision (Fin T) L J) :
    baselineSurplus spec upper = ∑ t : Fin T,
      discountFactor spec.discountRate t * spec.scaleFactor *
        (upper.surplusL 0 + upper.surplusG 0) := rfl
end ParticipantBenefit
end SurplusesAndObjectives

/-! ### 3. Upper-level and lower-level feasibility predicates -/
section UpperFeasibility
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
section Structural
variable [NeZero T] [Fintype J]
/-- Upper-level structural expansion constraints: at most one lumpy expansion per line across the
horizon, coupling between `u` and `bF`, binary integrality, zero initial incentive fee, and zero
initial-period expansion. -/
def IsUpperStructuralFeasible (upper : UpperDecision (Fin T) L J) : Prop :=
  (∀ l : L, ∑ t : Fin T, ∑ j : J, upper.bF t l j ≤ 1) ∧
  (∀ t : Fin T, ∀ l : L, upper.u t l = ∑ j : J, upper.bF t l j) ∧
  (∀ t : Fin T, ∀ l : L, Optimization.IsBinary (upper.u t l)) ∧
  (∀ t : Fin T, ∀ l : L, ∀ j : J, Optimization.IsBinary (upper.bF t l j)) ∧
  upper.phi 0 = 0 ∧ (∀ l : L, upper.u 0 l = 0)
lemma isUpperStructuralFeasible_def (upper : UpperDecision (Fin T) L J) :
    IsUpperStructuralFeasible upper =
      ((∀ l : L, ∑ t : Fin T, ∑ j : J, upper.bF t l j ≤ 1) ∧
      (∀ t : Fin T, ∀ l : L, upper.u t l = ∑ j : J, upper.bF t l j) ∧
      (∀ t : Fin T, ∀ l : L, Optimization.IsBinary (upper.u t l)) ∧
      (∀ t : Fin T, ∀ l : L, ∀ j : J, Optimization.IsBinary (upper.bF t l j)) ∧
      upper.phi 0 = 0 ∧ (∀ l : L, upper.u 0 l = 0)) := rfl
section
variable {upper : UpperDecision (Fin T) L J}
@[simp, grind =] lemma isUpperStructuralFeasible_iff :
    IsUpperStructuralFeasible upper ↔
      (∀ l : L, ∑ t : Fin T, ∑ j : J, upper.bF t l j ≤ 1) ∧
      (∀ t : Fin T, ∀ l : L, upper.u t l = ∑ j : J, upper.bF t l j) ∧
      (∀ t : Fin T, ∀ l : L, Optimization.IsBinary (upper.u t l)) ∧
      (∀ t : Fin T, ∀ l : L, ∀ j : J, Optimization.IsBinary (upper.bF t l j)) ∧
      upper.phi 0 = 0 ∧ (∀ l : L, upper.u 0 l = 0) := Iff.rfl
theorem IsUpperStructuralFeasible.sum_bF_le_one (h : IsUpperStructuralFeasible upper) (l : L) :
    ∑ t : Fin T, ∑ j : J, upper.bF t l j ≤ 1 := h.1 l
theorem IsUpperStructuralFeasible.u_eq_sum_bF (h : IsUpperStructuralFeasible upper)
    (t : Fin T) (l : L) : upper.u t l = ∑ j : J, upper.bF t l j := h.2.1 t l
theorem IsUpperStructuralFeasible.isBinary_u (h : IsUpperStructuralFeasible upper)
    (t : Fin T) (l : L) : Optimization.IsBinary (upper.u t l) := h.2.2.1 t l
theorem IsUpperStructuralFeasible.isBinary_bF (h : IsUpperStructuralFeasible upper)
    (t : Fin T) (l : L) (j : J) : Optimization.IsBinary (upper.bF t l j) := h.2.2.2.1 t l j
theorem IsUpperStructuralFeasible.phi_zero (h : IsUpperStructuralFeasible upper) :
    upper.phi 0 = 0 := h.2.2.2.2.1
theorem IsUpperStructuralFeasible.u_zero (h : IsUpperStructuralFeasible upper) (l : L) :
    upper.u 0 l = 0 := h.2.2.2.2.2 l

/-- Under `IsUpperStructuralFeasible`, every initial-period lumpy option indicator `bF 0 l j`
vanishes. -/
theorem IsUpperStructuralFeasible.bF_zero (h : IsUpperStructuralFeasible upper)
    (l : L) (j : J) : upper.bF 0 l j = 0 := by
  have hsum : ∑ k : J, upper.bF 0 l k = 0 := (h.u_eq_sum_bF 0 l).symm.trans (h.u_zero l)
  have hnonneg : ∀ k ∈ (Finset.univ : Finset J), 0 ≤ upper.bF 0 l k := fun k _ ↦
    (h.isBinary_bF 0 l k).nonneg
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)

/-- Under `IsUpperStructuralFeasible`, `cumExpansion` equals the unrestricted sum over all
`tHat ≤ t` (since `bF 0 l j = 0`). -/
theorem IsUpperStructuralFeasible.cumExpansion_eq_sum_le
    (h : IsUpperStructuralFeasible upper) (spec : ExpansionSpec L J) (t : Fin T) (l : L) :
    cumExpansion spec upper t l =
      ∑ tHat : Fin T with tHat ≤ t, ∑ j : J, upper.bF tHat l j * spec.lumpyCap l j := by
  rw [cumExpansion_def]
  refine Finset.sum_subset (fun tHat htHat ↦ ?_) (fun tHat htHat hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htHat ⊢; exact htHat.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htHat hnot
    have h0 : tHat = 0 := Fin.ext (Nat.eq_zero_of_not_pos fun hpos ↦ hnot ⟨hpos, htHat⟩)
    subst h0; simp [h.bF_zero l]

/-- Under `IsUpperStructuralFeasible`, the period-`0` expansion cost is `0`. -/
theorem IsUpperStructuralFeasible.expansionCost_zero [Fintype L]
    (h : IsUpperStructuralFeasible upper) (spec : ExpansionSpec L J) :
    expansionCost spec upper 0 = 0 := by
  rw [expansionCost_def]
  have hsum : ∑ l : L, (upper.u 0 l * spec.fixedCost l +
      spec.varCost l * ∑ j : J, upper.bF 0 l j * spec.lumpyCap l j) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [h.u_zero l, h.bF_zero l]
  rw [hsum, mul_zero]
end
end Structural
section Incentive
variable [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Upper-level regulatory surplus definitions and incentive-fee recurrence across planning periods.
-/
def IsIncentiveFeasible (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) : Prop :=
  (∀ t : Fin T, upper.surplusL t = loadSurplusFormula market prim dual t) ∧
  (∀ t : Fin T, upper.surplusG t = genSurplusFormula market prim dual t) ∧
  (∀ t : Fin T, 0 < t.val →
    upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
      spec.kappa * spec.scaleFactor * (upper.surplusL t -
        upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
        upper.surplusG t -
        upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩))
lemma isIncentiveFeasible_def (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) :
    IsIncentiveFeasible spec market upper prim dual =
      ((∀ t : Fin T, upper.surplusL t = loadSurplusFormula market prim dual t) ∧
      (∀ t : Fin T, upper.surplusG t = genSurplusFormula market prim dual t) ∧
      (∀ t : Fin T, 0 < t.val →
        upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
          spec.kappa * spec.scaleFactor * (upper.surplusL t -
            upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
            upper.surplusG t -
            upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩))) := rfl

section
variable {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
  {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} {dual : LowerDual L ΩG ΩD}

@[simp, grind =] lemma isIncentiveFeasible_iff :
    IsIncentiveFeasible spec market upper prim dual ↔
      (∀ t : Fin T, upper.surplusL t = loadSurplusFormula market prim dual t) ∧
      (∀ t : Fin T, upper.surplusG t = genSurplusFormula market prim dual t) ∧
      (∀ t : Fin T, 0 < t.val →
        upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
          spec.kappa * spec.scaleFactor * (upper.surplusL t -
            upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
            upper.surplusG t -
            upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩)) :=
  Iff.rfl
theorem IsIncentiveFeasible.surplusL_eq (h : IsIncentiveFeasible spec market upper prim dual)
    (t : Fin T) : upper.surplusL t = loadSurplusFormula market prim dual t := h.1 t
theorem IsIncentiveFeasible.surplusG_eq (h : IsIncentiveFeasible spec market upper prim dual)
    (t : Fin T) : upper.surplusG t = genSurplusFormula market prim dual t := h.2.1 t
theorem IsIncentiveFeasible.phi_step (h : IsIncentiveFeasible spec market upper prim dual)
    {t : Fin T} (ht : 0 < t.val) :
    upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
      spec.kappa * spec.scaleFactor * (upper.surplusL t -
        upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
        upper.surplusG t -
        upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩) := h.2.2 t ht

/-- Incentive-fee recurrence stated for any adjacent period pair `tPrev.val + 1 = t.val`. -/
theorem IsIncentiveFeasible.phi_step_of_succ
    (h : IsIncentiveFeasible spec market upper prim dual) {tPrev t : Fin T}
    (hs : tPrev.val + 1 = t.val) :
    upper.phi t - upper.phi tPrev = spec.kappa * spec.scaleFactor *
      (upper.surplusL t - upper.surplusL tPrev + upper.surplusG t - upper.surplusG tPrev) := by
  have ht : 0 < t.val := by omega
  have hprev : (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ : Fin T) = tPrev :=
    Fin.ext (by simp [← hs])
  simpa [hprev] using h.phi_step ht

end
end Incentive
end UpperFeasibility

section LowerFeasibility
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
section PrimalFeasibility
variable [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Lower-level primal feasibility at a single planning period `t`: nodal power balance, generator
and demand bounds, DC-OPF power flow equation, bidirectional line capacity limits, voltage angle
bounds, and reference-bus zero angle. -/
def IsPeriodLowerPrimalFeasible (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (t : Fin T) : Prop :=
  (∀ s b, -(∑ k : ΩG t s b, prim.gen t s b k) + (∑ k : ΩD t s b, prim.dem t s b k) +
    (∑ l, net.sendMat l b * prim.flow t s l) - (∑ l, net.recvMat l b * prim.flow t s l) = 0) ∧
  (∀ s b (k : ΩG t s b), market.genMin t s b k ≤ prim.gen t s b k ∧
    prim.gen t s b k ≤ market.genMax t s b k) ∧
  (∀ s b (k : ΩD t s b), market.demMin t s b k ≤ prim.dem t s b k ∧
    prim.dem t s b k ≤ market.demMax t s b k) ∧
  (∀ s l, prim.flow t s l = net.susceptance l *
    ((∑ b, net.sendMat l b * prim.angle t s b) - (∑ b, net.recvMat l b * prim.angle t s b))) ∧
  (∀ s l, prim.flow t s l ≤ lineCap net spec upper t l) ∧
  (∀ s l, -prim.flow t s l ≤ lineCap net spec upper t l) ∧
  (∀ s b, -net.maxAngle b ≤ prim.angle t s b ∧ prim.angle t s b ≤ net.maxAngle b) ∧
  (∀ s, prim.angle t s net.refBus = 0)
lemma isPeriodLowerPrimalFeasible_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (t : Fin T) :
    IsPeriodLowerPrimalFeasible net spec market upper prim t =
      ((∀ s b, -(∑ k : ΩG t s b, prim.gen t s b k) + (∑ k : ΩD t s b, prim.dem t s b k) +
        (∑ l, net.sendMat l b * prim.flow t s l) -
        (∑ l, net.recvMat l b * prim.flow t s l) = 0) ∧
      (∀ s b (k : ΩG t s b), market.genMin t s b k ≤ prim.gen t s b k ∧
        prim.gen t s b k ≤ market.genMax t s b k) ∧
      (∀ s b (k : ΩD t s b), market.demMin t s b k ≤ prim.dem t s b k ∧
        prim.dem t s b k ≤ market.demMax t s b k) ∧
      (∀ s l, prim.flow t s l = net.susceptance l *
        ((∑ b, net.sendMat l b * prim.angle t s b) -
          (∑ b, net.recvMat l b * prim.angle t s b))) ∧
      (∀ s l, prim.flow t s l ≤ lineCap net spec upper t l) ∧
      (∀ s l, -prim.flow t s l ≤ lineCap net spec upper t l) ∧
      (∀ s b, -net.maxAngle b ≤ prim.angle t s b ∧ prim.angle t s b ≤ net.maxAngle b) ∧
      (∀ s, prim.angle t s net.refBus = 0)) := rfl

section
variable {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
  {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
  {prim : LowerPrimal L ΩG ΩD} {t : Fin T}

@[simp, grind =] lemma isPeriodLowerPrimalFeasible_iff :
    IsPeriodLowerPrimalFeasible net spec market upper prim t ↔
      (∀ s b, -(∑ k : ΩG t s b, prim.gen t s b k) + (∑ k : ΩD t s b, prim.dem t s b k) +
        (∑ l, net.sendMat l b * prim.flow t s l) -
        (∑ l, net.recvMat l b * prim.flow t s l) = 0) ∧
      (∀ s b (k : ΩG t s b), market.genMin t s b k ≤ prim.gen t s b k ∧
        prim.gen t s b k ≤ market.genMax t s b k) ∧
      (∀ s b (k : ΩD t s b), market.demMin t s b k ≤ prim.dem t s b k ∧
        prim.dem t s b k ≤ market.demMax t s b k) ∧
      (∀ s l, prim.flow t s l = net.susceptance l *
        ((∑ b, net.sendMat l b * prim.angle t s b) -
          (∑ b, net.recvMat l b * prim.angle t s b))) ∧
      (∀ s l, prim.flow t s l ≤ lineCap net spec upper t l) ∧
      (∀ s l, -prim.flow t s l ≤ lineCap net spec upper t l) ∧
      (∀ s b, -net.maxAngle b ≤ prim.angle t s b ∧ prim.angle t s b ≤ net.maxAngle b) ∧
      (∀ s, prim.angle t s net.refBus = 0) := Iff.rfl
theorem IsPeriodLowerPrimalFeasible.powerBalance
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) (b : B) :
    -(∑ k : ΩG t s b, prim.gen t s b k) + (∑ k : ΩD t s b, prim.dem t s b k) +
      (∑ l : L, net.sendMat l b * prim.flow t s l) -
      (∑ l : L, net.recvMat l b * prim.flow t s l) = 0 := h.1 s b
theorem IsPeriodLowerPrimalFeasible.gen_bounds
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) (b : B) (k : ΩG t s b) :
    market.genMin t s b k ≤ prim.gen t s b k ∧ prim.gen t s b k ≤ market.genMax t s b k :=
  h.2.1 s b k
theorem IsPeriodLowerPrimalFeasible.dem_bounds
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) (b : B) (k : ΩD t s b) :
    market.demMin t s b k ≤ prim.dem t s b k ∧ prim.dem t s b k ≤ market.demMax t s b k :=
  h.2.2.1 s b k
theorem IsPeriodLowerPrimalFeasible.flow_eq
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) (l : L) :
    prim.flow t s l = net.susceptance l * ((∑ b : B, net.sendMat l b * prim.angle t s b) -
      (∑ b : B, net.recvMat l b * prim.angle t s b)) := h.2.2.2.1 s l
theorem IsPeriodLowerPrimalFeasible.flow_le
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) (l : L) :
    prim.flow t s l ≤ lineCap net spec upper t l := h.2.2.2.2.1 s l
theorem IsPeriodLowerPrimalFeasible.neg_flow_le
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) (l : L) :
    -prim.flow t s l ≤ lineCap net spec upper t l := h.2.2.2.2.2.1 s l
theorem IsPeriodLowerPrimalFeasible.angle_bounds
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) (b : B) :
    -net.maxAngle b ≤ prim.angle t s b ∧ prim.angle t s b ≤ net.maxAngle b :=
  h.2.2.2.2.2.2.1 s b
theorem IsPeriodLowerPrimalFeasible.angle_refBus
    (h : IsPeriodLowerPrimalFeasible net spec market upper prim t) (s : S) :
    prim.angle t s net.refBus = 0 := h.2.2.2.2.2.2.2 s

end

/-- Full-horizon lower-level primal feasibility: `IsPeriodLowerPrimalFeasible` at every `t`. -/
def IsLowerPrimalFeasible (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) : Prop :=
  ∀ t : Fin T, IsPeriodLowerPrimalFeasible net spec market upper prim t
lemma isLowerPrimalFeasible_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) :
    IsLowerPrimalFeasible net spec market upper prim =
      (∀ t : Fin T, IsPeriodLowerPrimalFeasible net spec market upper prim t) := rfl
@[simp, grind =] lemma isLowerPrimalFeasible_iff {net : TransmissionNetwork B L}
    {spec : ExpansionSpec L J} {market : WholesaleMarket ΩG ΩD}
    {upper : UpperDecision (Fin T) L J} {prim : LowerPrimal L ΩG ΩD} :
    IsLowerPrimalFeasible net spec market upper prim ↔
      ∀ t : Fin T, IsPeriodLowerPrimalFeasible net spec market upper prim t := Iff.rfl
theorem IsLowerPrimalFeasible.period {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
    {market : WholesaleMarket ΩG ΩD} {upper : UpperDecision (Fin T) L J}
    {prim : LowerPrimal L ΩG ΩD} (h : IsLowerPrimalFeasible net spec market upper prim)
    (t : Fin T) : IsPeriodLowerPrimalFeasible net spec market upper prim t := h t

end PrimalFeasibility
section DualFeasibility
variable [Fintype B] [Fintype L]

/-- Repaired lower-level dual feasibility at planning period `t`: dual stationarity conditions
(with `net.susceptance l` inside line sums and `xiMax - xiMin` included at `net.refBus`) together
with dual multiplier nonnegativity. -/
def IsPeriodLowerDualFeasible (net : TransmissionNetwork B L) (market : WholesaleMarket ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) : Prop :=
  (∀ s b (k : ΩG t s b), -dual.pi t s b + dual.phiGMax t s b k - dual.phiGMin t s b k =
    -market.genCost t s b k) ∧
  (∀ s b (k : ΩD t s b), dual.pi t s b + dual.phiDMax t s b k - dual.phiDMin t s b k =
    market.demBid t s b k) ∧
  (∀ s l, (∑ b, net.sendMat l b * dual.pi t s b) - (∑ b, net.recvMat l b * dual.pi t s b) +
    dual.gamma t s l + dual.muMax t s l - dual.muMin t s l = 0) ∧
  (∀ s b, b ≠ net.refBus → -(∑ l, net.susceptance l * net.sendMat l b * dual.gamma t s l) +
    (∑ l, net.susceptance l * net.recvMat l b * dual.gamma t s l) +
    dual.xiMax t s b - dual.xiMin t s b = 0) ∧
  (∀ s, -(∑ l, net.susceptance l * net.sendMat l net.refBus * dual.gamma t s l) +
    (∑ l, net.susceptance l * net.recvMat l net.refBus * dual.gamma t s l) +
    dual.xiMax t s net.refBus - dual.xiMin t s net.refBus + dual.chi t s = 0) ∧
  (∀ s b (k : ΩG t s b), 0 ≤ dual.phiGMin t s b k ∧ 0 ≤ dual.phiGMax t s b k) ∧
  (∀ s b (k : ΩD t s b), 0 ≤ dual.phiDMin t s b k ∧ 0 ≤ dual.phiDMax t s b k) ∧
  (∀ s l, 0 ≤ dual.muMin t s l ∧ 0 ≤ dual.muMax t s l) ∧
  (∀ s b, 0 ≤ dual.xiMin t s b ∧ 0 ≤ dual.xiMax t s b)
lemma isPeriodLowerDualFeasible_def (net : TransmissionNetwork B L)
    (market : WholesaleMarket ΩG ΩD) (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    IsPeriodLowerDualFeasible net market dual t =
      ((∀ s b (k : ΩG t s b), -dual.pi t s b + dual.phiGMax t s b k - dual.phiGMin t s b k =
        -market.genCost t s b k) ∧
      (∀ s b (k : ΩD t s b), dual.pi t s b + dual.phiDMax t s b k - dual.phiDMin t s b k =
        market.demBid t s b k) ∧
      (∀ s l, (∑ b, net.sendMat l b * dual.pi t s b) - (∑ b, net.recvMat l b * dual.pi t s b) +
        dual.gamma t s l + dual.muMax t s l - dual.muMin t s l = 0) ∧
      (∀ s b, b ≠ net.refBus → -(∑ l, net.susceptance l * net.sendMat l b * dual.gamma t s l) +
        (∑ l, net.susceptance l * net.recvMat l b * dual.gamma t s l) +
        dual.xiMax t s b - dual.xiMin t s b = 0) ∧
      (∀ s, -(∑ l, net.susceptance l * net.sendMat l net.refBus * dual.gamma t s l) +
        (∑ l, net.susceptance l * net.recvMat l net.refBus * dual.gamma t s l) +
        dual.xiMax t s net.refBus - dual.xiMin t s net.refBus + dual.chi t s = 0) ∧
      (∀ s b (k : ΩG t s b), 0 ≤ dual.phiGMin t s b k ∧ 0 ≤ dual.phiGMax t s b k) ∧
      (∀ s b (k : ΩD t s b), 0 ≤ dual.phiDMin t s b k ∧ 0 ≤ dual.phiDMax t s b k) ∧
      (∀ s l, 0 ≤ dual.muMin t s l ∧ 0 ≤ dual.muMax t s l) ∧
      (∀ s b, 0 ≤ dual.xiMin t s b ∧ 0 ≤ dual.xiMax t s b)) := rfl

section
variable {net : TransmissionNetwork B L} {market : WholesaleMarket ΩG ΩD}
  {dual : LowerDual L ΩG ΩD} {t : Fin T}

@[simp, grind =] lemma isPeriodLowerDualFeasible_iff :
    IsPeriodLowerDualFeasible net market dual t ↔
      (∀ s b (k : ΩG t s b), -dual.pi t s b + dual.phiGMax t s b k - dual.phiGMin t s b k =
        -market.genCost t s b k) ∧
      (∀ s b (k : ΩD t s b), dual.pi t s b + dual.phiDMax t s b k - dual.phiDMin t s b k =
        market.demBid t s b k) ∧
      (∀ s l, (∑ b, net.sendMat l b * dual.pi t s b) - (∑ b, net.recvMat l b * dual.pi t s b) +
        dual.gamma t s l + dual.muMax t s l - dual.muMin t s l = 0) ∧
      (∀ s b, b ≠ net.refBus → -(∑ l, net.susceptance l * net.sendMat l b * dual.gamma t s l) +
        (∑ l, net.susceptance l * net.recvMat l b * dual.gamma t s l) +
        dual.xiMax t s b - dual.xiMin t s b = 0) ∧
      (∀ s, -(∑ l, net.susceptance l * net.sendMat l net.refBus * dual.gamma t s l) +
        (∑ l, net.susceptance l * net.recvMat l net.refBus * dual.gamma t s l) +
        dual.xiMax t s net.refBus - dual.xiMin t s net.refBus + dual.chi t s = 0) ∧
      (∀ s b (k : ΩG t s b), 0 ≤ dual.phiGMin t s b k ∧ 0 ≤ dual.phiGMax t s b k) ∧
      (∀ s b (k : ΩD t s b), 0 ≤ dual.phiDMin t s b k ∧ 0 ≤ dual.phiDMax t s b k) ∧
      (∀ s l, 0 ≤ dual.muMin t s l ∧ 0 ≤ dual.muMax t s l) ∧
      (∀ s b, 0 ≤ dual.xiMin t s b ∧ 0 ≤ dual.xiMax t s b) := Iff.rfl
theorem IsPeriodLowerDualFeasible.stat_gen (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) (k : ΩG t s b) :
    -dual.pi t s b + dual.phiGMax t s b k - dual.phiGMin t s b k = -market.genCost t s b k :=
  h.1 s b k
theorem IsPeriodLowerDualFeasible.stat_dem (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) (k : ΩD t s b) :
    dual.pi t s b + dual.phiDMax t s b k - dual.phiDMin t s b k = market.demBid t s b k :=
  h.2.1 s b k
theorem IsPeriodLowerDualFeasible.stat_flow (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (l : L) :
    (∑ b : B, net.sendMat l b * dual.pi t s b) - (∑ b : B, net.recvMat l b * dual.pi t s b) +
      dual.gamma t s l + dual.muMax t s l - dual.muMin t s l = 0 := h.2.2.1 s l
theorem IsPeriodLowerDualFeasible.stat_angle_ne
    (h : IsPeriodLowerDualFeasible net market dual t) (s : S) {b : B} (hb : b ≠ net.refBus) :
    -(∑ l : L, net.susceptance l * net.sendMat l b * dual.gamma t s l) +
      (∑ l : L, net.susceptance l * net.recvMat l b * dual.gamma t s l) +
      dual.xiMax t s b - dual.xiMin t s b = 0 := h.2.2.2.1 s b hb
theorem IsPeriodLowerDualFeasible.stat_angle_refBus
    (h : IsPeriodLowerDualFeasible net market dual t) (s : S) :
    -(∑ l : L, net.susceptance l * net.sendMat l net.refBus * dual.gamma t s l) +
      (∑ l : L, net.susceptance l * net.recvMat l net.refBus * dual.gamma t s l) +
      dual.xiMax t s net.refBus - dual.xiMin t s net.refBus + dual.chi t s = 0 := h.2.2.2.2.1 s
theorem IsPeriodLowerDualFeasible.phiGMin_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) (k : ΩG t s b) : 0 ≤ dual.phiGMin t s b k := (h.2.2.2.2.2.1 s b k).1
theorem IsPeriodLowerDualFeasible.phiGMax_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) (k : ΩG t s b) : 0 ≤ dual.phiGMax t s b k := (h.2.2.2.2.2.1 s b k).2
theorem IsPeriodLowerDualFeasible.phiDMin_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) (k : ΩD t s b) : 0 ≤ dual.phiDMin t s b k := (h.2.2.2.2.2.2.1 s b k).1
theorem IsPeriodLowerDualFeasible.phiDMax_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) (k : ΩD t s b) : 0 ≤ dual.phiDMax t s b k := (h.2.2.2.2.2.2.1 s b k).2
theorem IsPeriodLowerDualFeasible.muMin_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (l : L) : 0 ≤ dual.muMin t s l := (h.2.2.2.2.2.2.2.1 s l).1
theorem IsPeriodLowerDualFeasible.muMax_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (l : L) : 0 ≤ dual.muMax t s l := (h.2.2.2.2.2.2.2.1 s l).2
theorem IsPeriodLowerDualFeasible.xiMin_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) : 0 ≤ dual.xiMin t s b := (h.2.2.2.2.2.2.2.2 s b).1
theorem IsPeriodLowerDualFeasible.xiMax_nonneg (h : IsPeriodLowerDualFeasible net market dual t)
    (s : S) (b : B) : 0 ≤ dual.xiMax t s b := (h.2.2.2.2.2.2.2.2 s b).2

end

/-- Full-horizon lower-level dual feasibility: `IsPeriodLowerDualFeasible` at every `t`. -/
def IsLowerDualFeasible (net : TransmissionNetwork B L) (market : WholesaleMarket ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) : Prop :=
  ∀ t : Fin T, IsPeriodLowerDualFeasible net market dual t
lemma isLowerDualFeasible_def (net : TransmissionNetwork B L) (market : WholesaleMarket ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) :
    IsLowerDualFeasible net market dual =
      (∀ t : Fin T, IsPeriodLowerDualFeasible net market dual t) := rfl
@[simp, grind =] lemma isLowerDualFeasible_iff {net : TransmissionNetwork B L}
    {market : WholesaleMarket ΩG ΩD} {dual : LowerDual L ΩG ΩD} :
    IsLowerDualFeasible net market dual ↔
      ∀ t : Fin T, IsPeriodLowerDualFeasible net market dual t := Iff.rfl
theorem IsLowerDualFeasible.period {net : TransmissionNetwork B L}
    {market : WholesaleMarket ΩG ΩD} {dual : LowerDual L ΩG ΩD}
    (h : IsLowerDualFeasible net market dual) (t : Fin T) :
    IsPeriodLowerDualFeasible net market dual t := h t

end DualFeasibility
section PaperLiteralDualStationarity
variable [Fintype L]

/-- Paper-literal phase-angle dual stationarity equations with a scalar `B0` factored outside the
line sums and `xiMax - xiMin` omitted at `net.refBus`, capturing the literal form in Appendix A
for counterexample analysis. -/
def IsPaperLiteralDualStationarity (net : TransmissionNetwork B L) (B0 : ℝ)
    (dual : LowerDual L ΩG ΩD) : Prop :=
  (∀ t : Fin T, ∀ s : S, ∀ b : B, b ≠ net.refBus →
    -B0 * (∑ l : L, net.sendMat l b * dual.gamma t s l) +
      B0 * (∑ l : L, net.recvMat l b * dual.gamma t s l) +
      dual.xiMax t s b - dual.xiMin t s b = 0) ∧
  (∀ t : Fin T, ∀ s : S,
    -B0 * (∑ l : L, net.sendMat l net.refBus * dual.gamma t s l) +
      B0 * (∑ l : L, net.recvMat l net.refBus * dual.gamma t s l) + dual.chi t s = 0)
lemma isPaperLiteralDualStationarity_def (net : TransmissionNetwork B L) (B0 : ℝ)
    (dual : LowerDual L ΩG ΩD) :
    IsPaperLiteralDualStationarity net B0 dual =
      ((∀ t : Fin T, ∀ s : S, ∀ b : B, b ≠ net.refBus →
        -B0 * (∑ l : L, net.sendMat l b * dual.gamma t s l) +
          B0 * (∑ l : L, net.recvMat l b * dual.gamma t s l) +
          dual.xiMax t s b - dual.xiMin t s b = 0) ∧
      (∀ t : Fin T, ∀ s : S,
        -B0 * (∑ l : L, net.sendMat l net.refBus * dual.gamma t s l) +
          B0 * (∑ l : L, net.recvMat l net.refBus * dual.gamma t s l) + dual.chi t s = 0)) := rfl

section
variable {net : TransmissionNetwork B L} {B0 : ℝ} {dual : LowerDual L ΩG ΩD}

@[simp, grind =] lemma isPaperLiteralDualStationarity_iff :
    IsPaperLiteralDualStationarity net B0 dual ↔
      (∀ t : Fin T, ∀ s : S, ∀ b : B, b ≠ net.refBus →
        -B0 * (∑ l : L, net.sendMat l b * dual.gamma t s l) +
          B0 * (∑ l : L, net.recvMat l b * dual.gamma t s l) +
          dual.xiMax t s b - dual.xiMin t s b = 0) ∧
      (∀ t : Fin T, ∀ s : S,
        -B0 * (∑ l : L, net.sendMat l net.refBus * dual.gamma t s l) +
          B0 * (∑ l : L, net.recvMat l net.refBus * dual.gamma t s l) + dual.chi t s = 0) :=
  Iff.rfl
theorem IsPaperLiteralDualStationarity.stat_ne
    (h : IsPaperLiteralDualStationarity net B0 dual) (t : Fin T) (s : S) {b : B}
    (hb : b ≠ net.refBus) :
    -B0 * (∑ l : L, net.sendMat l b * dual.gamma t s l) +
      B0 * (∑ l : L, net.recvMat l b * dual.gamma t s l) +
      dual.xiMax t s b - dual.xiMin t s b = 0 := h.1 t s b hb
theorem IsPaperLiteralDualStationarity.stat_refBus
    (h : IsPaperLiteralDualStationarity net B0 dual) (t : Fin T) (s : S) :
    -B0 * (∑ l : L, net.sendMat l net.refBus * dual.gamma t s l) +
      B0 * (∑ l : L, net.recvMat l net.refBus * dual.gamma t s l) + dual.chi t s = 0 := h.2 t s

end
end PaperLiteralDualStationarity
end LowerFeasibility

/-! ### 4. Optimality, strong duality, bilevel, and single-level predicates -/
section OptimalityAndBilevel
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}
  [Fintype S] [Fintype B] [Fintype L] [Fintype J]
  [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Lower-level primal optimality at planning period `t` (maximizing `periodLowerPrimalObj`). -/
def IsPeriodLowerPrimalOptimal (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (t : Fin T) : Prop :=
  IsPeriodLowerPrimalFeasible net spec market upper prim t ∧
    ∀ prim', IsPeriodLowerPrimalFeasible net spec market upper prim' t →
      periodLowerPrimalObj market prim' t ≤ periodLowerPrimalObj market prim t

/-- Lower-level dual optimality at planning period `t` (minimizing `periodLowerDualObj`). -/
def IsPeriodLowerDualOptimal (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) : Prop :=
  IsPeriodLowerDualFeasible net market dual t ∧
    ∀ dual', IsPeriodLowerDualFeasible net market dual' t →
      periodLowerDualObj net spec market upper dual t ≤
        periodLowerDualObj net spec market upper dual' t

/-- Full-horizon lower-level primal optimality: `prim` is feasible and maximizes
`lowerPrimalObj` over all feasible primal decisions given `upper`. -/
def IsLowerPrimalOptimal (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) : Prop :=
  IsLowerPrimalFeasible net spec market upper prim ∧
    ∀ prim', IsLowerPrimalFeasible net spec market upper prim' →
      lowerPrimalObj market prim' ≤ lowerPrimalObj market prim

/-- Full-horizon lower-level dual optimality: `dual` is feasible and minimizes `lowerDualObj`
over all feasible dual decisions given `upper`. -/
def IsLowerDualOptimal (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) : Prop :=
  IsLowerDualFeasible net market dual ∧
    ∀ dual', IsLowerDualFeasible net market dual' →
      lowerDualObj net spec market upper dual ≤ lowerDualObj net spec market upper dual'

/-- Lower-level strong duality equation equating the primal and dual wholesale market clearing
objectives. -/
def IsLowerStrongDuality (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) : Prop :=
  lowerPrimalObj market prim = lowerDualObj net spec market upper dual

/-- Feasibility for the bilevel optimization problem: upper-level structural and incentive
constraints together with lower-level primal and dual optimality. -/
def IsBilevelFeasible [NeZero T] (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) : Prop :=
  IsUpperStructuralFeasible upper ∧ IsIncentiveFeasible spec market upper prim dual ∧
    IsLowerPrimalOptimal net spec market upper prim ∧ IsLowerDualOptimal net spec market upper dual

/-- Optimistic bilevel optimality: `(upper, prim, dual)` is bilevel feasible and maximizes
`transcoProfit` jointly over all bilevel-feasible triples `(upper', prim', dual')`. -/
def IsBilevelOptimal [NeZero T] (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) : Prop :=
  IsBilevelFeasible net spec market upper prim dual ∧
    ∀ upper' prim' dual', IsBilevelFeasible net spec market upper' prim' dual' →
      transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual

/-- Feasibility for the single-level KKT/strong-duality reformulation: upper-level structural and
incentive constraints, lower-level primal and dual feasibility, and lower-level strong duality. -/
def IsSingleLevelFeasible [NeZero T] (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) : Prop :=
  IsUpperStructuralFeasible upper ∧ IsIncentiveFeasible spec market upper prim dual ∧
    IsLowerPrimalFeasible net spec market upper prim ∧ IsLowerDualFeasible net market dual ∧
    IsLowerStrongDuality net spec market upper prim dual

/-- Optimality for the single-level KKT/strong-duality reformulation maximizing `transcoProfit`. -/
def IsSingleLevelOptimal [NeZero T] (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) : Prop :=
  IsSingleLevelFeasible net spec market upper prim dual ∧
    ∀ upper' prim' dual', IsSingleLevelFeasible net spec market upper' prim' dual' →
      transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual

section OptimalityLemmas
variable {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
  {market : WholesaleMarket ΩG ΩD} {upper upper' : UpperDecision (Fin T) L J}
  {prim prim' : LowerPrimal L ΩG ΩD} {dual dual' : LowerDual L ΩG ΩD} {t : Fin T}

lemma isPeriodLowerPrimalOptimal_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (t : Fin T) :
    IsPeriodLowerPrimalOptimal net spec market upper prim t =
      (IsPeriodLowerPrimalFeasible net spec market upper prim t ∧
        ∀ prim', IsPeriodLowerPrimalFeasible net spec market upper prim' t →
          periodLowerPrimalObj market prim' t ≤ periodLowerPrimalObj market prim t) := rfl
@[simp, grind =] lemma isPeriodLowerPrimalOptimal_iff :
    IsPeriodLowerPrimalOptimal net spec market upper prim t ↔
      IsPeriodLowerPrimalFeasible net spec market upper prim t ∧
        ∀ prim', IsPeriodLowerPrimalFeasible net spec market upper prim' t →
          periodLowerPrimalObj market prim' t ≤ periodLowerPrimalObj market prim t := Iff.rfl
theorem IsPeriodLowerPrimalOptimal.feasible
    (h : IsPeriodLowerPrimalOptimal net spec market upper prim t) :
    IsPeriodLowerPrimalFeasible net spec market upper prim t := h.1
theorem IsPeriodLowerPrimalOptimal.le (h : IsPeriodLowerPrimalOptimal net spec market upper prim t)
    (h' : IsPeriodLowerPrimalFeasible net spec market upper prim' t) :
    periodLowerPrimalObj market prim' t ≤ periodLowerPrimalObj market prim t := h.2 prim' h'
lemma isPeriodLowerDualOptimal_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    IsPeriodLowerDualOptimal net spec market upper dual t =
      (IsPeriodLowerDualFeasible net market dual t ∧
        ∀ dual', IsPeriodLowerDualFeasible net market dual' t →
          periodLowerDualObj net spec market upper dual t ≤
            periodLowerDualObj net spec market upper dual' t) := rfl
@[simp, grind =] lemma isPeriodLowerDualOptimal_iff :
    IsPeriodLowerDualOptimal net spec market upper dual t ↔
      IsPeriodLowerDualFeasible net market dual t ∧
        ∀ dual', IsPeriodLowerDualFeasible net market dual' t →
          periodLowerDualObj net spec market upper dual t ≤
            periodLowerDualObj net spec market upper dual' t := Iff.rfl
theorem IsPeriodLowerDualOptimal.feasible
    (h : IsPeriodLowerDualOptimal net spec market upper dual t) :
    IsPeriodLowerDualFeasible net market dual t := h.1
theorem IsPeriodLowerDualOptimal.le (h : IsPeriodLowerDualOptimal net spec market upper dual t)
    (h' : IsPeriodLowerDualFeasible net market dual' t) :
    periodLowerDualObj net spec market upper dual t ≤
      periodLowerDualObj net spec market upper dual' t := h.2 dual' h'
lemma isLowerPrimalOptimal_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) :
    IsLowerPrimalOptimal net spec market upper prim =
      (IsLowerPrimalFeasible net spec market upper prim ∧
        ∀ prim', IsLowerPrimalFeasible net spec market upper prim' →
          lowerPrimalObj market prim' ≤ lowerPrimalObj market prim) := rfl
@[simp, grind =] lemma isLowerPrimalOptimal_iff :
    IsLowerPrimalOptimal net spec market upper prim ↔
      IsLowerPrimalFeasible net spec market upper prim ∧
        ∀ prim', IsLowerPrimalFeasible net spec market upper prim' →
          lowerPrimalObj market prim' ≤ lowerPrimalObj market prim := Iff.rfl
theorem IsLowerPrimalOptimal.feasible (h : IsLowerPrimalOptimal net spec market upper prim) :
    IsLowerPrimalFeasible net spec market upper prim := h.1
theorem IsLowerPrimalOptimal.le (h : IsLowerPrimalOptimal net spec market upper prim)
    (h' : IsLowerPrimalFeasible net spec market upper prim') :
    lowerPrimalObj market prim' ≤ lowerPrimalObj market prim := h.2 prim' h'
lemma isLowerDualOptimal_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) :
    IsLowerDualOptimal net spec market upper dual =
      (IsLowerDualFeasible net market dual ∧
        ∀ dual', IsLowerDualFeasible net market dual' →
          lowerDualObj net spec market upper dual ≤ lowerDualObj net spec market upper dual') := rfl
@[simp, grind =] lemma isLowerDualOptimal_iff :
    IsLowerDualOptimal net spec market upper dual ↔
      IsLowerDualFeasible net market dual ∧
        ∀ dual', IsLowerDualFeasible net market dual' →
          lowerDualObj net spec market upper dual ≤ lowerDualObj net spec market upper dual' :=
  Iff.rfl
theorem IsLowerDualOptimal.feasible (h : IsLowerDualOptimal net spec market upper dual) :
    IsLowerDualFeasible net market dual := h.1
theorem IsLowerDualOptimal.le (h : IsLowerDualOptimal net spec market upper dual)
    (h' : IsLowerDualFeasible net market dual') :
    lowerDualObj net spec market upper dual ≤ lowerDualObj net spec market upper dual' :=
  h.2 dual' h'
lemma isLowerStrongDuality_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) :
    IsLowerStrongDuality net spec market upper prim dual =
      (lowerPrimalObj market prim = lowerDualObj net spec market upper dual) := rfl
@[simp, grind =] lemma isLowerStrongDuality_iff :
    IsLowerStrongDuality net spec market upper prim dual ↔
      lowerPrimalObj market prim = lowerDualObj net spec market upper dual := Iff.rfl

variable [NeZero T]

lemma isBilevelFeasible_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) :
    IsBilevelFeasible net spec market upper prim dual =
      (IsUpperStructuralFeasible upper ∧ IsIncentiveFeasible spec market upper prim dual ∧
        IsLowerPrimalOptimal net spec market upper prim ∧
        IsLowerDualOptimal net spec market upper dual) := rfl
@[grind =] lemma isBilevelFeasible_iff :
    IsBilevelFeasible net spec market upper prim dual ↔
      IsUpperStructuralFeasible upper ∧ IsIncentiveFeasible spec market upper prim dual ∧
        IsLowerPrimalOptimal net spec market upper prim ∧
        IsLowerDualOptimal net spec market upper dual := Iff.rfl
theorem IsBilevelFeasible.upperStructural (h : IsBilevelFeasible net spec market upper prim dual) :
    IsUpperStructuralFeasible upper := h.1
theorem IsBilevelFeasible.incentive (h : IsBilevelFeasible net spec market upper prim dual) :
    IsIncentiveFeasible spec market upper prim dual := h.2.1
theorem IsBilevelFeasible.lowerPrimalOptimal
    (h : IsBilevelFeasible net spec market upper prim dual) :
    IsLowerPrimalOptimal net spec market upper prim := h.2.2.1
theorem IsBilevelFeasible.lowerDualOptimal (h : IsBilevelFeasible net spec market upper prim dual) :
    IsLowerDualOptimal net spec market upper dual := h.2.2.2
lemma isBilevelOptimal_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) :
    IsBilevelOptimal net spec market upper prim dual =
      (IsBilevelFeasible net spec market upper prim dual ∧
        ∀ upper' prim' dual', IsBilevelFeasible net spec market upper' prim' dual' →
          transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual) := rfl
@[grind =] lemma isBilevelOptimal_iff :
    IsBilevelOptimal net spec market upper prim dual ↔
      IsBilevelFeasible net spec market upper prim dual ∧
        ∀ upper' prim' dual', IsBilevelFeasible net spec market upper' prim' dual' →
          transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual := Iff.rfl
theorem IsBilevelOptimal.feasible (h : IsBilevelOptimal net spec market upper prim dual) :
    IsBilevelFeasible net spec market upper prim dual := h.1
theorem IsBilevelOptimal.le (h : IsBilevelOptimal net spec market upper prim dual)
    (h' : IsBilevelFeasible net spec market upper' prim' dual') :
    transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual :=
  h.2 upper' prim' dual' h'
lemma isSingleLevelFeasible_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) :
    IsSingleLevelFeasible net spec market upper prim dual =
      (IsUpperStructuralFeasible upper ∧ IsIncentiveFeasible spec market upper prim dual ∧
        IsLowerPrimalFeasible net spec market upper prim ∧ IsLowerDualFeasible net market dual ∧
        IsLowerStrongDuality net spec market upper prim dual) := rfl
@[grind =] lemma isSingleLevelFeasible_iff :
    IsSingleLevelFeasible net spec market upper prim dual ↔
      IsUpperStructuralFeasible upper ∧ IsIncentiveFeasible spec market upper prim dual ∧
        IsLowerPrimalFeasible net spec market upper prim ∧ IsLowerDualFeasible net market dual ∧
        IsLowerStrongDuality net spec market upper prim dual := Iff.rfl
theorem IsSingleLevelFeasible.upperStructural
    (h : IsSingleLevelFeasible net spec market upper prim dual) :
    IsUpperStructuralFeasible upper := h.1
theorem IsSingleLevelFeasible.incentive
    (h : IsSingleLevelFeasible net spec market upper prim dual) :
    IsIncentiveFeasible spec market upper prim dual := h.2.1
theorem IsSingleLevelFeasible.lowerPrimalFeasible
    (h : IsSingleLevelFeasible net spec market upper prim dual) :
    IsLowerPrimalFeasible net spec market upper prim := h.2.2.1
theorem IsSingleLevelFeasible.lowerDualFeasible
    (h : IsSingleLevelFeasible net spec market upper prim dual) :
    IsLowerDualFeasible net market dual := h.2.2.2.1
theorem IsSingleLevelFeasible.strongDuality
    (h : IsSingleLevelFeasible net spec market upper prim dual) :
    IsLowerStrongDuality net spec market upper prim dual := h.2.2.2.2
lemma isSingleLevelOptimal_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD) :
    IsSingleLevelOptimal net spec market upper prim dual =
      (IsSingleLevelFeasible net spec market upper prim dual ∧
        ∀ upper' prim' dual', IsSingleLevelFeasible net spec market upper' prim' dual' →
          transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual) := rfl
@[grind =] lemma isSingleLevelOptimal_iff :
    IsSingleLevelOptimal net spec market upper prim dual ↔
      IsSingleLevelFeasible net spec market upper prim dual ∧
        ∀ upper' prim' dual', IsSingleLevelFeasible net spec market upper' prim' dual' →
          transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual := Iff.rfl
theorem IsSingleLevelOptimal.feasible (h : IsSingleLevelOptimal net spec market upper prim dual) :
    IsSingleLevelFeasible net spec market upper prim dual := h.1
theorem IsSingleLevelOptimal.le (h : IsSingleLevelOptimal net spec market upper prim dual)
    (h' : IsSingleLevelFeasible net spec market upper' prim' dual') :
    transcoProfit spec upper' prim' dual' ≤ transcoProfit spec upper prim dual :=
  h.2 upper' prim' dual' h'

end OptimalityLemmas
end OptimalityAndBilevel

/-! ### 5. Big-M linearization and final MILP formulation -/
section BigMAndMILP
variable {T : ℕ} {S B L J : Type*} {ΩG ΩD : Fin T → S → B → Type*}

/-- Big-$M$ linearization inequalities for `yMax ≈ bF * muMax` and `yMin ≈ bF * muMin` across
all `tHat ≤ t`, operational periods `s`, lines `l`, and lumpy expansion options `j`. -/
def IsBigMFeasible (M : ℝ) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) (aux : BigMAux (Fin T) S L J) : Prop :=
  ∀ tHat t : Fin T, tHat ≤ t → ∀ s : S, ∀ l : L, ∀ j : J,
    0 ≤ aux.yMax tHat t s l j ∧ aux.yMax tHat t s l j ≤ M * upper.bF tHat l j ∧
    0 ≤ dual.muMax t s l - aux.yMax tHat t s l j ∧
    dual.muMax t s l - aux.yMax tHat t s l j ≤ M * (1 - upper.bF tHat l j) ∧
    0 ≤ aux.yMin tHat t s l j ∧ aux.yMin tHat t s l j ≤ M * upper.bF tHat l j ∧
    0 ≤ dual.muMin t s l - aux.yMin tHat t s l j ∧
    dual.muMin t s l - aux.yMin tHat t s l j ≤ M * (1 - upper.bF tHat l j)
lemma isBigMFeasible_def (M : ℝ) (upper : UpperDecision (Fin T) L J)
    (dual : LowerDual L ΩG ΩD) (aux : BigMAux (Fin T) S L J) :
    IsBigMFeasible M upper dual aux =
      (∀ tHat t : Fin T, tHat ≤ t → ∀ s : S, ∀ l : L, ∀ j : J,
        0 ≤ aux.yMax tHat t s l j ∧ aux.yMax tHat t s l j ≤ M * upper.bF tHat l j ∧
        0 ≤ dual.muMax t s l - aux.yMax tHat t s l j ∧
        dual.muMax t s l - aux.yMax tHat t s l j ≤ M * (1 - upper.bF tHat l j) ∧
        0 ≤ aux.yMin tHat t s l j ∧ aux.yMin tHat t s l j ≤ M * upper.bF tHat l j ∧
        0 ≤ dual.muMin t s l - aux.yMin tHat t s l j ∧
        dual.muMin t s l - aux.yMin tHat t s l j ≤ M * (1 - upper.bF tHat l j)) := rfl

section
variable {M : ℝ} {upper : UpperDecision (Fin T) L J}
  {dual : LowerDual L ΩG ΩD} {aux : BigMAux (Fin T) S L J}

@[simp, grind =] lemma isBigMFeasible_iff :
    IsBigMFeasible M upper dual aux ↔
      ∀ tHat t : Fin T, tHat ≤ t → ∀ s : S, ∀ l : L, ∀ j : J,
        0 ≤ aux.yMax tHat t s l j ∧ aux.yMax tHat t s l j ≤ M * upper.bF tHat l j ∧
        0 ≤ dual.muMax t s l - aux.yMax tHat t s l j ∧
        dual.muMax t s l - aux.yMax tHat t s l j ≤ M * (1 - upper.bF tHat l j) ∧
        0 ≤ aux.yMin tHat t s l j ∧ aux.yMin tHat t s l j ≤ M * upper.bF tHat l j ∧
        0 ≤ dual.muMin t s l - aux.yMin tHat t s l j ∧
        dual.muMin t s l - aux.yMin tHat t s l j ≤ M * (1 - upper.bF tHat l j) := Iff.rfl
theorem IsBigMFeasible.yMax_nonneg (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    0 ≤ aux.yMax tHat t s l j := (h tHat t ht s l j).1
theorem IsBigMFeasible.yMax_le (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    aux.yMax tHat t s l j ≤ M * upper.bF tHat l j := (h tHat t ht s l j).2.1
theorem IsBigMFeasible.muMax_sub_yMax_nonneg (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    0 ≤ dual.muMax t s l - aux.yMax tHat t s l j := (h tHat t ht s l j).2.2.1
theorem IsBigMFeasible.muMax_sub_yMax_le (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    dual.muMax t s l - aux.yMax tHat t s l j ≤ M * (1 - upper.bF tHat l j) :=
  (h tHat t ht s l j).2.2.2.1
theorem IsBigMFeasible.yMin_nonneg (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    0 ≤ aux.yMin tHat t s l j := (h tHat t ht s l j).2.2.2.2.1
theorem IsBigMFeasible.yMin_le (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    aux.yMin tHat t s l j ≤ M * upper.bF tHat l j := (h tHat t ht s l j).2.2.2.2.2.1
theorem IsBigMFeasible.muMin_sub_yMin_nonneg (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    0 ≤ dual.muMin t s l - aux.yMin tHat t s l j := (h tHat t ht s l j).2.2.2.2.2.2.1
theorem IsBigMFeasible.muMin_sub_yMin_le (h : IsBigMFeasible M upper dual aux)
    {tHat t : Fin T} (ht : tHat ≤ t) (s : S) (l : L) (j : J) :
    dual.muMin t s l - aux.yMin tHat t s l j ≤ M * (1 - upper.bF tHat l j) :=
  (h tHat t ht s l j).2.2.2.2.2.2.2

end
section MILPRHSAndObj
variable [Fintype S] [Fintype B] [∀ t s b, Fintype (ΩG t s b)] [∀ t s b, Fintype (ΩD t s b)]

/-- Linearized right-hand side for the surplus sum `S_t^L + S_t^G` in planning period `t`,
with the operational-period subscript `s` restored on the generator terms. -/
def milpSurplusSumRHS (market : WholesaleMarket ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) : ℝ :=
  ∑ s : S, ∑ b : B,
    ((∑ k : ΩD t s b,
        (dual.phiDMax t s b k * market.demMax t s b k -
          dual.phiDMin t s b k * market.demMin t s b k)) +
      (∑ k : ΩG t s b,
        (dual.phiGMax t s b k * market.genMax t s b k -
          dual.phiGMin t s b k * market.genMin t s b k)))
lemma milpSurplusSumRHS_def (market : WholesaleMarket ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) (t : Fin T) :
    milpSurplusSumRHS market dual t = ∑ s : S, ∑ b : B,
      ((∑ k : ΩD t s b,
          (dual.phiDMax t s b k * market.demMax t s b k -
            dual.phiDMin t s b k * market.demMin t s b k)) +
        (∑ k : ΩG t s b,
          (dual.phiGMax t s b k * market.genMax t s b k -
            dual.phiGMin t s b k * market.genMin t s b k))) := rfl

variable [Fintype L] [Fintype J]

/-- Linearized dual-objective right-hand side for the MILP strong-duality constraint, with the bus
subscript `b` on `net.maxAngle b` and auxiliary Big-$M$ variables `yMax + yMin`. -/
def milpStrongDualityRHS (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (dual : LowerDual L ΩG ΩD)
    (aux : BigMAux (Fin T) S L J) : ℝ :=
  (∑ t : Fin T, ∑ s : S,
    ((∑ b : B, ∑ k : ΩG t s b,
        (dual.phiGMax t s b k * market.genMax t s b k -
          dual.phiGMin t s b k * market.genMin t s b k)) +
      (∑ b : B, ∑ k : ΩD t s b,
        (dual.phiDMax t s b k * market.demMax t s b k -
          dual.phiDMin t s b k * market.demMin t s b k)) +
      (∑ l : L, net.baseCap l * (dual.muMax t s l + dual.muMin t s l)) +
      (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b)))) +
    ∑ t : Fin T with 0 < t.val, ∑ tHat : Fin T with tHat ≤ t, ∑ s : S, ∑ l : L, ∑ j : J,
      spec.lumpyCap l j * (aux.yMax tHat t s l j + aux.yMin tHat t s l j)
lemma milpStrongDualityRHS_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (dual : LowerDual L ΩG ΩD)
    (aux : BigMAux (Fin T) S L J) :
    milpStrongDualityRHS net spec market dual aux =
      (∑ t : Fin T, ∑ s : S,
        ((∑ b : B, ∑ k : ΩG t s b,
            (dual.phiGMax t s b k * market.genMax t s b k -
              dual.phiGMin t s b k * market.genMin t s b k)) +
          (∑ b : B, ∑ k : ΩD t s b,
            (dual.phiDMax t s b k * market.demMax t s b k -
              dual.phiDMin t s b k * market.demMin t s b k)) +
          (∑ l : L, net.baseCap l * (dual.muMax t s l + dual.muMin t s l)) +
          (∑ b : B, net.maxAngle b * (dual.xiMax t s b + dual.xiMin t s b)))) +
        ∑ t : Fin T with 0 < t.val, ∑ tHat : Fin T with tHat ≤ t, ∑ s : S, ∑ l : L, ∑ j : J,
          spec.lumpyCap l j * (aux.yMax tHat t s l j + aux.yMin tHat t s l j) := rfl

/-- Linearized MILP objective function representing discounted Transco profit after removing
bilinear price-quantity products via KKT stationarity and complementarity. -/
noncomputable def milpObj (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) : ℝ :=
  ∑ t : Fin T, discountFactor spec.discountRate t *
    (spec.scaleFactor * ∑ s : S, ∑ b : B, ∑ k : ΩD t s b,
      (market.demBid t s b k * prim.dem t s b k -
        dual.phiDMax t s b k * market.demMax t s b k +
        dual.phiDMin t s b k * market.demMin t s b k) -
      spec.scaleFactor * ∑ s : S, ∑ b : B, ∑ k : ΩG t s b,
        (market.genCost t s b k * prim.gen t s b k +
          dual.phiGMax t s b k * market.genMax t s b k -
          dual.phiGMin t s b k * market.genMin t s b k) +
      upper.phi t - expansionCost spec upper t)
lemma milpObj_def (spec : ExpansionSpec L J) (market : WholesaleMarket ΩG ΩD)
    (upper : UpperDecision (Fin T) L J) (prim : LowerPrimal L ΩG ΩD)
    (dual : LowerDual L ΩG ΩD) :
    milpObj spec market upper prim dual = ∑ t : Fin T, discountFactor spec.discountRate t *
      (spec.scaleFactor * ∑ s : S, ∑ b : B, ∑ k : ΩD t s b,
        (market.demBid t s b k * prim.dem t s b k -
          dual.phiDMax t s b k * market.demMax t s b k +
          dual.phiDMin t s b k * market.demMin t s b k) -
        spec.scaleFactor * ∑ s : S, ∑ b : B, ∑ k : ΩG t s b,
          (market.genCost t s b k * prim.gen t s b k +
            dual.phiGMax t s b k * market.genMax t s b k -
            dual.phiGMin t s b k * market.genMin t s b k) +
        upper.phi t - expansionCost spec upper t) := rfl

/-- Feasibility predicate for the final MILP problem. -/
def IsMILPFeasible [NeZero T] (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (M : ℝ) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD)
    (aux : BigMAux (Fin T) S L J) : Prop :=
  IsUpperStructuralFeasible upper ∧
    (∀ t : Fin T, upper.surplusL t + upper.surplusG t = milpSurplusSumRHS market dual t) ∧
    (∀ t : Fin T, 0 < t.val →
      upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
        spec.kappa * spec.scaleFactor * (upper.surplusL t -
          upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
          upper.surplusG t -
          upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩)) ∧
    IsLowerPrimalFeasible net spec market upper prim ∧ IsLowerDualFeasible net market dual ∧
    lowerPrimalObj market prim = milpStrongDualityRHS net spec market dual aux ∧
    IsBigMFeasible M upper dual aux

/-- Optimality predicate for the final MILP problem maximizing `milpObj`. -/
def IsMILPOptimal [NeZero T] (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (M : ℝ) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD)
    (aux : BigMAux (Fin T) S L J) : Prop :=
  IsMILPFeasible net spec market M upper prim dual aux ∧
    ∀ upper' prim' dual' aux', IsMILPFeasible net spec market M upper' prim' dual' aux' →
      milpObj spec market upper' prim' dual' ≤ milpObj spec market upper prim dual

section MILPLemmas
variable [NeZero T] {net : TransmissionNetwork B L} {spec : ExpansionSpec L J}
  {market : WholesaleMarket ΩG ΩD} {M : ℝ}
  {upper upper' : UpperDecision (Fin T) L J} {prim prim' : LowerPrimal L ΩG ΩD}
  {dual dual' : LowerDual L ΩG ΩD} {aux aux' : BigMAux (Fin T) S L J}

lemma isMILPFeasible_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (M : ℝ) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD)
    (aux : BigMAux (Fin T) S L J) :
    IsMILPFeasible net spec market M upper prim dual aux =
      (IsUpperStructuralFeasible upper ∧
        (∀ t : Fin T, upper.surplusL t + upper.surplusG t = milpSurplusSumRHS market dual t) ∧
        (∀ t : Fin T, 0 < t.val →
          upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
            spec.kappa * spec.scaleFactor * (upper.surplusL t -
              upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
              upper.surplusG t -
              upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩)) ∧
        IsLowerPrimalFeasible net spec market upper prim ∧ IsLowerDualFeasible net market dual ∧
        lowerPrimalObj market prim = milpStrongDualityRHS net spec market dual aux ∧
        IsBigMFeasible M upper dual aux) := rfl
@[grind =] lemma isMILPFeasible_iff :
    IsMILPFeasible net spec market M upper prim dual aux ↔
      IsUpperStructuralFeasible upper ∧
        (∀ t : Fin T, upper.surplusL t + upper.surplusG t = milpSurplusSumRHS market dual t) ∧
        (∀ t : Fin T, 0 < t.val →
          upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
            spec.kappa * spec.scaleFactor * (upper.surplusL t -
              upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
              upper.surplusG t -
              upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩)) ∧
        IsLowerPrimalFeasible net spec market upper prim ∧ IsLowerDualFeasible net market dual ∧
        lowerPrimalObj market prim = milpStrongDualityRHS net spec market dual aux ∧
        IsBigMFeasible M upper dual aux := Iff.rfl
theorem IsMILPFeasible.upperStructural (h : IsMILPFeasible net spec market M upper prim dual aux) :
    IsUpperStructuralFeasible upper := h.1
theorem IsMILPFeasible.surplusSum (h : IsMILPFeasible net spec market M upper prim dual aux)
    (t : Fin T) : upper.surplusL t + upper.surplusG t = milpSurplusSumRHS market dual t := h.2.1 t
theorem IsMILPFeasible.phi_step (h : IsMILPFeasible net spec market M upper prim dual aux)
    {t : Fin T} (ht : 0 < t.val) :
    upper.phi t - upper.phi ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ =
      spec.kappa * spec.scaleFactor * (upper.surplusL t -
        upper.surplusL ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ +
        upper.surplusG t -
        upper.surplusG ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩) := h.2.2.1 t ht

/-- MILP incentive-fee recurrence stated for any adjacent period pair `tPrev.val + 1 = t.val`. -/
theorem IsMILPFeasible.phi_step_of_succ
    (h : IsMILPFeasible net spec market M upper prim dual aux) {tPrev t : Fin T}
    (hs : tPrev.val + 1 = t.val) :
    upper.phi t - upper.phi tPrev = spec.kappa * spec.scaleFactor *
      (upper.surplusL t - upper.surplusL tPrev + upper.surplusG t - upper.surplusG tPrev) := by
  have ht : 0 < t.val := by omega
  have hprev : (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩ : Fin T) = tPrev :=
    Fin.ext (by simp [← hs])
  simpa [hprev] using h.phi_step ht

theorem IsMILPFeasible.lowerPrimalFeasible
    (h : IsMILPFeasible net spec market M upper prim dual aux) :
    IsLowerPrimalFeasible net spec market upper prim := h.2.2.2.1
theorem IsMILPFeasible.lowerDualFeasible
    (h : IsMILPFeasible net spec market M upper prim dual aux) :
    IsLowerDualFeasible net market dual := h.2.2.2.2.1
theorem IsMILPFeasible.strongDuality (h : IsMILPFeasible net spec market M upper prim dual aux) :
    lowerPrimalObj market prim = milpStrongDualityRHS net spec market dual aux := h.2.2.2.2.2.1
theorem IsMILPFeasible.bigM (h : IsMILPFeasible net spec market M upper prim dual aux) :
    IsBigMFeasible M upper dual aux := h.2.2.2.2.2.2
lemma isMILPOptimal_def (net : TransmissionNetwork B L) (spec : ExpansionSpec L J)
    (market : WholesaleMarket ΩG ΩD) (M : ℝ) (upper : UpperDecision (Fin T) L J)
    (prim : LowerPrimal L ΩG ΩD) (dual : LowerDual L ΩG ΩD)
    (aux : BigMAux (Fin T) S L J) :
    IsMILPOptimal net spec market M upper prim dual aux =
      (IsMILPFeasible net spec market M upper prim dual aux ∧
        ∀ upper' prim' dual' aux', IsMILPFeasible net spec market M upper' prim' dual' aux' →
          milpObj spec market upper' prim' dual' ≤ milpObj spec market upper prim dual) := rfl
@[grind =] lemma isMILPOptimal_iff :
    IsMILPOptimal net spec market M upper prim dual aux ↔
      IsMILPFeasible net spec market M upper prim dual aux ∧
        ∀ upper' prim' dual' aux', IsMILPFeasible net spec market M upper' prim' dual' aux' →
          milpObj spec market upper' prim' dual' ≤ milpObj spec market upper prim dual := Iff.rfl
theorem IsMILPOptimal.feasible (h : IsMILPOptimal net spec market M upper prim dual aux) :
    IsMILPFeasible net spec market M upper prim dual aux := h.1
theorem IsMILPOptimal.le (h : IsMILPOptimal net spec market M upper prim dual aux)
    (h' : IsMILPFeasible net spec market M upper' prim' dual' aux') :
    milpObj spec market upper' prim' dual' ≤ milpObj spec market upper prim dual :=
  h.2 upper' prim' dual' aux' h'

end MILPLemmas
end MILPRHSAndObj
end BigMAndMILP
end Papers.arxiv_2401_03556
