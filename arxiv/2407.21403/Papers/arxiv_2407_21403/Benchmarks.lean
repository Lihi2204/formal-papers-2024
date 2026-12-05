module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Vieira Fernandes, Nicolas Christin,
   Soummya Kar, "Peer-to-Peer (P2P) Electricity Markets for Low Voltage Networks",
   arXiv:2407.21403, https://arxiv.org/abs/2407.21403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21403.DualityAndRelaxation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Benchmarks, Complementary-Slackness Certificates, and Extreme-Volume Witnesses

Non-vacuity witnesses, end-to-end two-stage auction-to-clearance verification, explicit primal/dual
complementary-slackness optimality certificates, strict LP-versus-binary integrality-gap separation,
and concrete verification of the hour-11 $10^2$ extreme-scaling curtailment phenomenon reported in
Section 5 (`tab:extreme_44`) of `arXiv:2407.21403`.

## Main declarations

- **Concrete 4-bus radial distribution benchmark**: `fourBusGrid`, `fourBusBuys`, `fourBusSells`,
  `fourBusDoubleAuction_trades`, `fourBusDoubleAuction_totalQuantity`, `fourBusMarket`,
  `fourBusOptSchedule`, `fourBusMarket_optimal_witness` (end-to-end Stage-1 auction to Stage-2 LP
  and binary optimal schedule on `Fin 4`, achieving volume `7`).
- **Hour-11 extreme $10^2$ scaling witness (`tab:extreme_44`)**: `extremeBaselineMarket`,
  `extremeScaledMarket`, `extremeScaledLPOptSchedule`, `extremeScaledDualWitness`,
  `extremeScaledMarket_lp_optimal_witness` (proving exact partial execution `x = 0.534 < 1`,
  `P_{i_{\mathrm{ref}}} = -7.223 < 0`, strict LP-vs-binary integrality gap `0 < 64.946`, and
  binary rejection `x = 0` via `exec_eq_zero_of_binary_of_genMargin_lt_scaled_quantity` and
  explicit LP dual certificates).
- **Line-capacity congestion and phase-angle saturation witness**: `congestedThreeBusGrid`,
  `congestedThreeBusMarket`, `congestedThreeBusLPOptSchedule`, `congestedThreeBusDualWitness`,
  `congestedThreeBusMarket_lp_optimal_witness` (showing LP optimum `5` with `x = 5/8 < 1` strictly
  exceeds binary optimum `0`, certified by a dual line-capacity shadow-price witness).
- **Two-stage auction ordering separation on a common radial grid**: `orderSepGrid`,
  `orderSepMarketAsc`, `orderSepMarketOpt`, `orderSep_lp_optimal_separation` (`1 < 2`).
- **P2P load-fulfillment metric**: `p2pLoadShare`, `p2pLoadShare_nonneg`,
  `p2pLoadShare_le_one`, and `fourBusMarket_p2pLoadShare`.

## Source correspondence

- `methods.tex` and `implementation.tex`: radial LV network
  topology, double-auction ordering, and
  continuous LP relaxation of binary trade variables.
- `results.tex` and `tables/tab-extreme-24.tex`: extreme $10^2$ scaling partial execution (`x_0
  = 0.534`,
  `P_{i_{\mathrm{ref}}} = -7.223`), slack import behavior, and
  percentage of non-slack load fulfilled via P2P (`p2pLoadShare`).

## Formalization Notes

See `DoubleAuction` and `MarketFormulation` for the two compiled-source statement discrepancies.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2407_21403

private lemma p2pDual_sum_eq_sum_single {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    [DecidableEq T] (mkt : P2PMarket V T) (r₀ : P2PLPRow V T mkt.grid.slackBus) (w : ℝ)
    (z : P2PLPVar V T) :
    ((p2pLPMatrix mkt)ᵀ *ᵥ (fun r ↦ if r = r₀ then w else 0)) z =
      p2pLPMatrixRow mkt r₀ z * w := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [hr]) (by simp)).trans ?_
  simp [p2pLPMatrix_def, mul_comm]

/-! ### 1. End-to-End 4-Bus Radial Distribution Network Benchmark -/

section FourBusRadialBenchmark

/-- Four-bus radial tree (`0 — 1`, `0 — 2`, `1 — 3`) with slack bus `0`, susceptance `40` on
each branch, line capacity `6`, and slack limit `20`. -/
noncomputable def fourBusGrid : P2PGrid (Fin 4) :=
  P2PGrid.ofBranches (![0, 0, 1] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)
    (fun _ ↦ (40 : ℝ)) (fun _ _ ↦ 6) 0 20

private lemma fourBusGrid_susceptance (i j : Fin 4) :
    fourBusGrid.susceptance i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
          (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 40 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [fourBusGrid, P2PGrid.ofBranches_susceptance_eq_sum, Fin.sum_univ_three]

/-- Buy orders for the 4-bus radial benchmark: bus `1` bids `5` for `3` units and bus `2` bids `7`
for `4` units. -/
def fourBusBuys : List (BuyOrder (Fin 4)) :=
  [ { bus := 1, orderId := 1, bidPrice := 5, quantity := 3 },
    { bus := 2, orderId := 2, bidPrice := 7, quantity := 4 } ]

/-- Sell orders for the 4-bus radial benchmark: bus `3` asks `4` for `5` units and bus `1` asks `6`
for `2` units. -/
def fourBusSells : List (SellOrder (Fin 4)) :=
  [ { bus := 3, orderId := 1, askPrice := 4, quantity := 5 },
    { bus := 1, orderId := 2, askPrice := 6, quantity := 2 } ]

private lemma sortBuysAsc_fourBus :
    sortBuysAsc fourBusBuys = fourBusBuys := by
  rw [sortBuysAsc_def, fourBusBuys, List.mergeSort_pair]
  exact ite_eq_left (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortSellsDesc_fourBus :
    sortSellsDesc fourBusSells =
      [ { bus := 1, orderId := 2, askPrice := 6, quantity := 2 },
        { bus := 3, orderId := 1, askPrice := 4, quantity := 5 } ] := by
  rw [sortSellsDesc_def, fourBusSells, List.mergeSort_pair]
  exact ite_eq_right (by simp only [decide_eq_true_eq]; norm_num)

/-- Stage-1 double auction on `(fourBusBuys, fourBusSells)` generates three trades totaling `7`
units: `(3 -> 1, qty 3)`, `(1 -> 2, qty 2)`, and `(3 -> 2, qty 2)`. -/
theorem fourBusDoubleAuction_trades :
    (runDoubleAuction fourBusBuys fourBusSells).trades =
      [ { sellerBus := 3, sellerId := 1, buyerBus := 1, buyerId := 1, quantity := 3 },
        { sellerBus := 1, sellerId := 2, buyerBus := 2, buyerId := 2, quantity := 2 },
        { sellerBus := 3, sellerId := 1, buyerBus := 2, buyerId := 2, quantity := 2 } ] := by
  rw [runDoubleAuction_def, sortBuysAsc_fourBus, sortSellsDesc_fourBus]
  dsimp only [fourBusBuys]
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only
  have h53 : (5 : ℝ) - 3 = 2 := by norm_num
  rw [h53, matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_match (by norm_num) (by norm_num) (by norm_num)]
  have hmin1 : min (4 : ℝ) 2 = 2 := by norm_num
  have h42 : (4 : ℝ) - 2 = 2 := by norm_num
  simp only [hmin1, h42]
  rw [matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp

/-- Stage-1 matched quantity on the 4-bus radial benchmark equals `7`. -/
theorem fourBusDoubleAuction_totalQuantity :
    (runDoubleAuction fourBusBuys fourBusSells).totalQuantity = 7 := by
  rw [runDoubleAuction_totalQuantity, fourBusDoubleAuction_trades]
  norm_num [totalTradeQty_cons, totalTradeQty_nil]

/-- Stage-2 P2P market directly induced by `marketOfDoubleAuction` on `fourBusGrid`:
bus `3` has generation headroom `5`, bus `1` has generation headroom `2` and load headroom `3`,
and bus `2` has load headroom `4`. -/
noncomputable def fourBusMarket :
    P2PMarket (Fin 4) (Fin (runDoubleAuction fourBusBuys fourBusSells).trades.length) :=
  marketOfDoubleAuction fourBusGrid fourBusBuys fourBusSells
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![0, 2, 0, 5] (fun _ ↦ 0) ![0, 3, 4, 0]

/-- Optimal LP-relaxed and binary schedule directly on `fourBusMarket`: executes all `3`
auction trades (`x = 1`), with balanced radial DC flows (`|θ_i - θ_j| ≤ 13/40 ≤ π/6`) and
zero slack mismatch. -/
noncomputable def fourBusOptSchedule :
    P2PSchedule (Fin 4) (Fin (runDoubleAuction fourBusBuys fourBusSells).trades.length) where
  exec := fun _ ↦ 1
  angle := ![0, 1 / 10, -1 / 10, 9 / 40]
  slackPower := 0

private lemma fourBusGrid_lineCap_and_angle :
    fourBusGrid.IsLineCapBounded fourBusOptSchedule.angle ∧
      IsAllPairAngleBounded fourBusOptSchedule.angle := by
  constructor
  · intro i j
    rw [P2PGrid.lineFlow_apply]
    have hline : ∀ a b, fourBusGrid.lineCap a b = 6 := fun _ _ ↦ rfl
    rw [hline, fourBusGrid_susceptance]
    fin_cases i <;> fin_cases j <;> simp [fourBusOptSchedule] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [fourBusOptSchedule, angleLimit_def] <;> linarith [Real.pi_gt_three]

/-- End-to-end two-stage witness on `fourBusMarket`: `fourBusOptSchedule` is simultaneously
LP-optimal and binary-optimal, clearing the entire Stage-1 double-auction volume `7`. -/
theorem fourBusMarket_optimal_witness :
    fourBusMarket.IsP2POptimal fourBusOptSchedule ∧
      fourBusMarket.IsBinaryP2POptimal fourBusOptSchedule ∧
      fourBusMarket.tradeVolume fourBusOptSchedule.exec =
        (runDoubleAuction fourBusBuys fourBusSells).totalQuantity ∧
      fourBusMarket.tradeVolume fourBusOptSchedule.exec = 7 := by
  have ⟨hcap, hang⟩ := fourBusGrid_lineCap_and_angle
  have hlen : (runDoubleAuction fourBusBuys fourBusSells).trades.length = 3 := by
    rw [fourBusDoubleAuction_trades]; rfl
  have htrade0 : ((runDoubleAuction fourBusBuys fourBusSells).trades.get
      ⟨0, hlen ▸ by omega⟩) =
      { sellerBus := 3, sellerId := 1, buyerBus := 1, buyerId := 1, quantity := 3 } := by
    simp [fourBusDoubleAuction_trades]
  have htrade1 : ((runDoubleAuction fourBusBuys fourBusSells).trades.get
      ⟨1, hlen ▸ by omega⟩) =
      { sellerBus := 1, sellerId := 2, buyerBus := 2, buyerId := 2, quantity := 2 } := by
    simp [fourBusDoubleAuction_trades]
  have htrade2 : ((runDoubleAuction fourBusBuys fourBusSells).trades.get
      ⟨2, hlen ▸ by omega⟩) =
      { sellerBus := 3, sellerId := 1, buyerBus := 2, buyerId := 2, quantity := 2 } := by
    simp [fourBusDoubleAuction_trades]
  have hsum_eq : ∀ f : Fin (runDoubleAuction fourBusBuys fourBusSells).trades.length → ℝ,
      (∑ k, f k) = f ⟨0, hlen ▸ by omega⟩ + f ⟨1, hlen ▸ by omega⟩ +
        f ⟨2, hlen ▸ by omega⟩ := fun f ↦ by
    have heq : (Finset.univ :
        Finset (Fin (runDoubleAuction fourBusBuys fourBusSells).trades.length)) =
        {⟨0, hlen ▸ by omega⟩, ⟨1, hlen ▸ by omega⟩, ⟨2, hlen ▸ by omega⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [heq, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hadjGen : ∀ i : Fin 4, fourBusMarket.adjustedGen fourBusOptSchedule.exec i =
      match i with | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 5 := fun i ↦ by
    rw [P2PMarket.adjustedGen_apply, hsum_eq]
    simp only [fourBusMarket, marketOfDoubleAuction_def, marketOfAuction_baseGen,
      marketOfAuction_trades, contractOfTrade_seller, contractOfTrade_quantity,
      fourBusOptSchedule, htrade0, htrade1, htrade2]
    fin_cases i <;> norm_num
  have hadjLoad : ∀ i : Fin 4, fourBusMarket.adjustedLoad fourBusOptSchedule.exec i =
      match i with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 0 := fun i ↦ by
    rw [P2PMarket.adjustedLoad_apply, hsum_eq]
    simp only [fourBusMarket, marketOfDoubleAuction_def, marketOfAuction_baseLoad,
      marketOfAuction_trades, contractOfTrade_buyer, contractOfTrade_quantity,
      fourBusOptSchedule, htrade0, htrade1, htrade2]
    fin_cases i <;> norm_num
  have hslackBus : fourBusMarket.grid.slackBus = 0 := rfl
  have hbal : fourBusMarket.IsNodalBalanced fourBusOptSchedule.exec fourBusOptSchedule.angle := by
    intro i hi
    fin_cases i
    · exact absurd rfl (hslackBus ▸ hi)
    all_goals
      rw [P2PMarket.netInjection_apply, hadjGen, hadjLoad, P2PGrid.nodalDCFlow_apply,
        Fin.sum_univ_four]
      simp [fourBusGrid_susceptance, fourBusMarket, marketOfDoubleAuction_def, fourBusOptSchedule]
      norm_num
  have hslack : fourBusMarket.IsSlackFeasible fourBusOptSchedule := by
    have huniv : (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} := by decide
    refine ⟨by simp [fourBusOptSchedule, hslackBus], ?_,
      by simp [fourBusOptSchedule, fourBusMarket, marketOfDoubleAuction_def, fourBusGrid]⟩
    rw [P2PMarket.computedSlackPower_apply, hslackBus, huniv, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : fourBusMarket.netInjection fourBusOptSchedule.exec 1 = -1 := by
      rw [P2PMarket.netInjection_apply, hadjGen, hadjLoad]; norm_num
    have h2 : fourBusMarket.netInjection fourBusOptSchedule.exec 2 = -4 := by
      rw [P2PMarket.netInjection_apply, hadjGen, hadjLoad]; norm_num
    have h3 : fourBusMarket.netInjection fourBusOptSchedule.exec 3 = 5 := by
      rw [P2PMarket.netInjection_apply, hadjGen, hadjLoad]; norm_num
    rw [h1, h2, h3]
    simp only [fourBusOptSchedule]
    norm_num
  have hbin : fourBusMarket.IsBinaryP2PFeasible fourBusOptSchedule := by
    refine ⟨fun _ ↦ Or.inr rfl, ?_, ?_, hbal, hcap, hang, hslack⟩
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBus ▸ hi)
      · rw [hadjGen]; simp [fourBusMarket, marketOfDoubleAuction_def]
      · rw [hadjGen]; simp [fourBusMarket, marketOfDoubleAuction_def]
      · rw [hadjGen]; simp [fourBusMarket, marketOfDoubleAuction_def]
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBus ▸ hi)
      · rw [hadjLoad]; simp [fourBusMarket, marketOfDoubleAuction_def]
      · rw [hadjLoad]; simp [fourBusMarket, marketOfDoubleAuction_def]
      · rw [hadjLoad]; simp [fourBusMarket, marketOfDoubleAuction_def]
  have hvol : fourBusMarket.tradeVolume fourBusOptSchedule.exec = 7 := by
    have h1 : fourBusOptSchedule.exec = fun _ ↦ 1 := rfl
    rw [h1, fourBusMarket, tradeVolume_ones_eq_doubleAuction, fourBusDoubleAuction_totalQuantity]
  have hopt_lp : fourBusMarket.IsP2POptimal fourBusOptSchedule := by
    refine ⟨hbin.isP2PFeasible, fun sched' hs' ↦ ?_⟩
    have hle := tradeVolume_le_doubleAuction_totalQuantity fourBusGrid fourBusBuys fourBusSells
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![0, 2, 0, 5] (fun _ ↦ 0) ![0, 3, 4, 0] sched' hs'.1
    rw [fourBusDoubleAuction_totalQuantity] at hle
    exact hle.trans_eq hvol.symm
  exact ⟨hopt_lp, P2PMarket.isBinaryP2POptimal_of_isP2POptimal hopt_lp hbin.1,
    hvol.trans fourBusDoubleAuction_totalQuantity.symm, hvol⟩

end FourBusRadialBenchmark

/-! ### 2. Extreme-Volume $10^2$ Scaling Witness (`tab:extreme_44`, Hour 11, Seller 0 / Bus 16) -/

section ExtremeScalingWitness

/-- Exact radial 3-bus equivalent for the Hour-11 Seller-0 (Bus 16) extreme-scaling entry of
`tab:extreme_44`: slack bus `0` (`P^{\mathrm{ref\,max}} = 20`) connected to seller bus `1`
(Bus 16) with baseline trade quantity `q_0 = 64.946 / 53.4 = 1.2162172...` (`10^2`-scaled
quantity `121.62172... = 64.946 / 0.534`), generation margin `g^{\max}_1 - g^0_1 = 64.946`,
and remaining network net-load deficit `72.169` absorbed at the slack bus (`72.169 - 64.946 =
7.223`, yielding `P_{i_{\mathrm{ref}}} = -7.223`). -/
noncomputable def extremeGrid : P2PGrid (Fin 3) :=
  P2PGrid.ofBranches (![0, 0] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3)
    (fun _ ↦ (500 : ℝ)) (fun _ _ ↦ 100) 0 20

private lemma extremeGrid_susceptance (i j : Fin 3) :
    extremeGrid.susceptance i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
        then 500 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [extremeGrid, P2PGrid.ofBranches_susceptance_eq_sum, Fin.sum_univ_two]

/-- Baseline market before applying the `10^2` extreme scaling factor: proposed trade `0`
delivers `q_0 = 64.946 / 53.4` kWh from bus `1` (Seller 0 / Bus 16) to slack bus `0`, while
non-slack bus `2` carries aggregate net deficit `72.169` kWh. -/
noncomputable def extremeBaselineMarket : P2PMarket (Fin 3) (Fin 1) where
  grid := extremeGrid
  trades := fun _ ↦ ⟨1, 0, 64946 / 53400⟩
  baseGen := fun _ ↦ 0
  baseLoad := ![0, 0, 72169 / 1000]
  genMin := fun _ ↦ 0
  genMax := ![0, 64946 / 1000, 0]
  loadMin := ![0, 0, 72169 / 1000]
  loadMax := ![0, 0, 72169 / 1000]

/-- `10^2`-scaled market `extremeBaselineMarket.scaleTrades 100`, matching the Hour-11 extreme
scenario (`10^2 ×` baseline quantity `64.946 / 53.4`, scaled `121.62172...` kWh) from
`tab:extreme_44`. -/
noncomputable def extremeScaledMarket : P2PMarket (Fin 3) (Fin 1) :=
  extremeBaselineMarket.scaleTrades 100

/-- LP-optimal schedule for `extremeScaledMarket`: executes `x_0 = 0.534` (`534 / 1000`),
delivering `64.946` kWh of P2P power at Seller 0 and leaving slack import `P_{i_{\mathrm{ref}}} =
-7.223` (`-7223 / 1000`). -/
noncomputable def extremeScaledLPOptSchedule : P2PSchedule (Fin 3) (Fin 1) where
  exec := fun _ ↦ 534 / 1000
  angle := ![0, 64946 / 500000, -72169 / 500000]
  slackPower := -7223 / 1000

/-- Dual LP witness certifying optimality of `extremeScaledLPOptSchedule` via complementary
slackness: the active seller generation upper bound `genUpper 1` receives shadow price
`y = 1`. -/
noncomputable def extremeScaledDualWitness :
    P2PLPRow (Fin 3) (Fin 1) 0 → ℝ :=
  fun r ↦ if r = .genUpper ⟨1, by decide⟩ then 1 else 0

private lemma extremeGrid_lineCap_and_angle :
    extremeGrid.IsLineCapBounded extremeScaledLPOptSchedule.angle ∧
      IsAllPairAngleBounded extremeScaledLPOptSchedule.angle := by
  constructor
  · intro i j
    rw [P2PGrid.lineFlow_apply]
    have hline : ∀ a b, extremeGrid.lineCap a b = 100 := fun _ _ ↦ rfl
    rw [hline, extremeGrid_susceptance]
    fin_cases i <;> fin_cases j <;> simp [extremeScaledLPOptSchedule] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [extremeScaledLPOptSchedule, angleLimit_def] <;> linarith [Real.pi_gt_three]

/-- **Hour-11 $10^2$ extreme-scaling LP optimality & binary separation witness (`tab:extreme_44`)**:
1. `extremeScaledLPOptSchedule` is globally LP-optimal on `extremeScaledMarket` (certified via
   `isP2POptimal_of_complementary_slackness` with `extremeScaledDualWitness`), executing
   `x_0 = 0.534 < 1` for trade power `64.946` kWh and slack import `P_{i_{\mathrm{ref}}} = -7.223`.
2. Every binary feasible schedule for `extremeScaledMarket` is forced to reject the trade
   (`sched.exec 0 = 0`, volume `0 < 64.946`), demonstrating why the LP relaxation (`x_t ∈ [0, 1]`)
   is essential under extreme scaling. -/
theorem extremeScaledMarket_lp_optimal_witness :
    extremeScaledMarket.IsP2POptimal extremeScaledLPOptSchedule ∧
      extremeScaledLPOptSchedule.exec 0 = 534 / 1000 ∧
      extremeScaledLPOptSchedule.exec 0 < 1 ∧
      extremeScaledMarket.tradeVolume extremeScaledLPOptSchedule.exec = 64946 / 1000 ∧
      extremeScaledLPOptSchedule.slackPower = -7223 / 1000 ∧
      (∀ sched : P2PSchedule (Fin 3) (Fin 1),
        extremeScaledMarket.IsBinaryP2PFeasible sched →
        sched.exec 0 = 0 ∧ extremeScaledMarket.tradeVolume sched.exec = 0) := by
  have ⟨hcap, hang⟩ := extremeGrid_lineCap_and_angle
  have hgen_adj : ∀ (x : Fin 1 → ℝ) (i : Fin 3),
      extremeScaledMarket.adjustedGen x i = match i with
        | 0 => 0
        | 1 => x 0 * (100 * (64946 / 53400))
        | 2 => 0 := fun x i ↦ by
    rw [P2PMarket.adjustedGen_apply, Fin.sum_univ_one]
    fin_cases i <;>
      simp [extremeScaledMarket, extremeBaselineMarket]
  have hload_adj : ∀ (x : Fin 1 → ℝ) (i : Fin 3),
      extremeScaledMarket.adjustedLoad x i = match i with
        | 0 => x 0 * (100 * (64946 / 53400))
        | 1 => 0
        | 2 => 72169 / 1000 := fun x i ↦ by
    rw [P2PMarket.adjustedLoad_apply, Fin.sum_univ_one]
    fin_cases i <;>
      simp [extremeScaledMarket, extremeBaselineMarket]
  have hslackBus : extremeScaledMarket.grid.slackBus = 0 := rfl
  have hbal : extremeScaledMarket.IsNodalBalanced extremeScaledLPOptSchedule.exec
      extremeScaledLPOptSchedule.angle := by
    intro i hi
    fin_cases i
    · exact absurd rfl (hslackBus ▸ hi)
    all_goals
      rw [P2PMarket.netInjection_apply, hgen_adj, hload_adj, P2PGrid.nodalDCFlow_apply,
        Fin.sum_univ_three]
      simp [extremeGrid_susceptance, extremeScaledMarket, extremeBaselineMarket,
        extremeScaledLPOptSchedule]
      norm_num
  have hslack : extremeScaledMarket.IsSlackFeasible extremeScaledLPOptSchedule := by
    have huniv : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    refine ⟨by simp [extremeScaledLPOptSchedule, hslackBus], ?_,
      by simp [extremeScaledLPOptSchedule, extremeScaledMarket, extremeBaselineMarket, extremeGrid]
         norm_num⟩
    rw [P2PMarket.computedSlackPower_apply, hslackBus, huniv, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h1 :
        extremeScaledMarket.netInjection extremeScaledLPOptSchedule.exec 1 = 64946 / 1000 := by
      rw [P2PMarket.netInjection_apply, hgen_adj, hload_adj]; simp [extremeScaledLPOptSchedule]
      norm_num
    have h2 :
        extremeScaledMarket.netInjection extremeScaledLPOptSchedule.exec 2 = -(72169 / 1000) := by
      rw [P2PMarket.netInjection_apply, hgen_adj, hload_adj]; norm_num
    rw [h1, h2]
    simp [extremeScaledLPOptSchedule]; norm_num
  have hfeas : extremeScaledMarket.IsP2PFeasible extremeScaledLPOptSchedule := by
    refine ⟨fun _ ↦ ⟨by norm_num [extremeScaledLPOptSchedule],
        by norm_num [extremeScaledLPOptSchedule]⟩,
      ?_, ?_, hbal, hcap, hang, hslack⟩
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBus ▸ hi)
      · rw [hgen_adj]; simp [extremeScaledMarket, extremeBaselineMarket, extremeScaledLPOptSchedule]
        norm_num
      · rw [hgen_adj]; simp [extremeScaledMarket, extremeBaselineMarket]
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBus ▸ hi)
      · rw [hload_adj]; simp [extremeScaledMarket, extremeBaselineMarket]
      · rw [hload_adj]; simp [extremeScaledMarket, extremeBaselineMarket]
  let r0 : P2PLPRow (Fin 3) (Fin 1) extremeScaledMarket.grid.slackBus :=
    .genUpper ⟨1, by simp [extremeScaledMarket, extremeBaselineMarket, extremeGrid]⟩
  have hdual_eq : extremeScaledDualWitness = fun r ↦ if r = r0 then (1 : ℝ) else 0 := rfl
  have hD : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (p2pLPMatrix extremeScaledMarket) (p2pLPCost extremeScaledMarket)
      extremeScaledDualWitness := by
    refine ⟨?_, fun r ↦ by rw [hdual_eq]; dsimp only; split_ifs <;> norm_num⟩
    ext z
    rw [hdual_eq, p2pDual_sum_eq_sum_single extremeScaledMarket r0 1 z]
    rcases z with t | v | u
    · fin_cases t
      dsimp only [r0]
      rw [p2pLPMatrixRow_genUpper_inl, p2pLPCost_inl]
      simp [extremeScaledMarket, extremeBaselineMarket]
    · fin_cases v <;>
        simp [r0, p2pLPMatrixRow_genUpper_inr, p2pLPCost_inr_inl]
    · simp [r0, p2pLPMatrixRow_genUpper_inr]
  have hcs : ∀ r, ((p2pLPMatrix extremeScaledMarket *ᵥ
      scheduleEquivVec (Fin 3) (Fin 1) extremeScaledLPOptSchedule) r -
      p2pLPRhs extremeScaledMarket r) * extremeScaledDualWitness r = 0 := by
    intro r
    rw [hdual_eq]
    by_cases hr : r = r0
    · subst hr
      have hgen1 : (p2pLPMatrix extremeScaledMarket *ᵥ
          scheduleEquivVec (Fin 3) (Fin 1) extremeScaledLPOptSchedule) r0 =
          p2pLPRhs extremeScaledMarket r0 := by
        have hrow : ∀ z, p2pLPMatrix extremeScaledMarket r0 z =
            match z with
            | .inl _ => -(100 * (64946 / 53400))
            | .inr _ => 0 := fun z ↦ by
          rw [p2pLPMatrix_def]
          rcases z with t | u
          · change p2pLPMatrixRow extremeScaledMarket r0 (.inl t) = -(100 * (64946 / 53400))
            dsimp only [r0]
            rw [p2pLPMatrixRow_genUpper_inl]
            simp [extremeScaledMarket, extremeBaselineMarket]
          · change p2pLPMatrixRow extremeScaledMarket r0 (.inr u) = 0
            exact p2pLPMatrixRow_genUpper_inr extremeScaledMarket ⟨1, _⟩ u
        have hmul : (p2pLPMatrix extremeScaledMarket *ᵥ
            scheduleEquivVec (Fin 3) (Fin 1) extremeScaledLPOptSchedule) r0 =
            extremeScaledMarket.baseGen 1 -
              extremeScaledMarket.adjustedGen extremeScaledLPOptSchedule.exec 1 := by
          change ∑ z : P2PLPVar (Fin 3) (Fin 1), p2pLPMatrix extremeScaledMarket r0 z *
              scheduleEquivVec (Fin 3) (Fin 1) extremeScaledLPOptSchedule z =
            extremeScaledMarket.baseGen 1 -
              extremeScaledMarket.adjustedGen extremeScaledLPOptSchedule.exec 1
          simp_rw [hrow]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
            Fintype.sum_unique, hgen_adj]
          simp only [scheduleEquivVec_apply_inl, scheduleEquivVec_apply_inr_inl,
            zero_mul, add_zero, extremeScaledMarket, extremeBaselineMarket,
            P2PMarket.scaleTrades_baseGen, extremeScaledLPOptSchedule]
          norm_num
        rw [hmul, show p2pLPRhs extremeScaledMarket r0 =
          extremeScaledMarket.baseGen 1 - extremeScaledMarket.genMax 1 from
            p2pLPRhs_genUpper extremeScaledMarket ⟨1, _⟩]
        simp [extremeScaledMarket, extremeBaselineMarket, extremeScaledLPOptSchedule]
        norm_num
      simp [hgen1]
    · simp [hr]
  have hopt := isP2POptimal_of_complementary_slackness extremeScaledMarket hfeas hD hcs
  have hvol : extremeScaledMarket.tradeVolume extremeScaledLPOptSchedule.exec = 64946 / 1000 := by
    simp [P2PMarket.tradeVolume_apply, extremeScaledMarket, extremeBaselineMarket,
      extremeScaledLPOptSchedule]
    norm_num
  refine ⟨hopt, rfl, by norm_num [extremeScaledLPOptSchedule], hvol, rfl, fun sched hbin ↦ ?_⟩
  have h0 := exec_eq_zero_of_binary_of_genMargin_lt_scaled_quantity (α := 100)
    (mkt := extremeBaselineMarket) (t := 0) (by norm_num)
    (fun _ ↦ by simp [extremeBaselineMarket]; norm_num)
    hbin (by simp [extremeBaselineMarket])
    (by simp [extremeBaselineMarket, extremeGrid])
    (by simp [extremeBaselineMarket]; norm_num)
  exact ⟨h0, by simp [P2PMarket.tradeVolume_apply, h0]⟩

end ExtremeScalingWitness

/-! ### 3. Line-Capacity Congestion Separation & Complementary-Slackness Witness -/

section CongestionWitness

/-- Three-bus radial network (`0 — 1`, `0 — 2`) with slack bus `0`, line susceptance `20`,
tight line limit `5` on branch `(0, 1)`, and slack limit `10`. -/
noncomputable def congestedThreeBusGrid : P2PGrid (Fin 3) :=
  P2PGrid.ofBranches (![0, 0] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3)
    (fun _ ↦ (20 : ℝ)) (fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 5 else 10) 0 10

private lemma congestedThreeBusGrid_susceptance (i j : Fin 3) :
    congestedThreeBusGrid.susceptance i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
        then 20 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [congestedThreeBusGrid, P2PGrid.ofBranches_susceptance_eq_sum, Fin.sum_univ_two]

/-- Single proposed trade (`0` from bus `1` to bus `2` of quantity `8`) whose full execution
exceeds the `(0, 1)` line capacity `5` (`8 > 5`), creating a strict LP-vs-binary integrality gap:
binary trades achieve `0`, while LP relaxation attains `5` (`x = 5/8`). -/
noncomputable def congestedThreeBusMarket : P2PMarket (Fin 3) (Fin 1) where
  grid := congestedThreeBusGrid
  trades := fun _ ↦ ⟨1, 2, 8⟩
  baseGen := fun _ ↦ 0
  baseLoad := fun _ ↦ 0
  genMin := fun _ ↦ 0
  genMax := ![0, 10, 0]
  loadMin := fun _ ↦ 0
  loadMax := ![0, 0, 10]

/-- LP-optimal fractional schedule for `congestedThreeBusMarket`, partially executing `x = 5/8`
(volume `5`) at the exact `(0, 1)` line congestion limit `B_{01}(\theta_0 - \theta_1) = -5`, with
all phase-angle differences `≤ 1/2 < π/6`. -/
noncomputable def congestedThreeBusLPOptSchedule : P2PSchedule (Fin 3) (Fin 1) where
  exec := fun _ ↦ 5 / 8
  angle := ![0, 1 / 4, -1 / 4]
  slackPower := 0

/-- Dual LP witness certifying optimality of `congestedThreeBusLPOptSchedule`: places unit shadow
price on nodal power balance at bus `1` (downward, `balanceLe 1`) and unit shadow price on the
lower line-capacity constraint `lineLower 0 1` (`B_{01}(\theta_0 - \theta_1) ≥ -5`). -/
noncomputable def congestedThreeBusDualWitness :
    P2PLPRow (Fin 3) (Fin 1) 0 → ℝ :=
  fun r ↦ (if r = .balanceLe ⟨1, by decide⟩ then 1 else 0) +
    (if r = .lineLower 0 1 then 1 else 0)

private lemma congestedThreeBusGrid_lineCap_and_angle :
    congestedThreeBusGrid.IsLineCapBounded congestedThreeBusLPOptSchedule.angle ∧
      IsAllPairAngleBounded congestedThreeBusLPOptSchedule.angle := by
  constructor
  · intro i j
    rw [P2PGrid.lineFlow_apply]
    have hline : ∀ a b, congestedThreeBusGrid.lineCap a b =
        if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 5 else 10 := fun _ _ ↦ rfl
    rw [hline, congestedThreeBusGrid_susceptance]
    fin_cases i <;> fin_cases j <;> simp [congestedThreeBusLPOptSchedule] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [congestedThreeBusLPOptSchedule, angleLimit_def] <;> linarith [Real.pi_gt_three]

/-- **Line-congestion integrality-gap and complementary-slackness witness**:
1. `congestedThreeBusLPOptSchedule` is globally LP-optimal on `congestedThreeBusMarket`
   (certified via `isP2POptimal_of_dualFeasible_eq` with `congestedThreeBusDualWitness`),
   achieving volume `5` at partial execution `x = 5 / 8 < 1`.
2. Every binary feasible schedule for `congestedThreeBusMarket` must set `sched.exec 0 = 0`,
   giving binary maximum `0 < 5`. -/
theorem congestedThreeBusMarket_lp_optimal_witness :
    congestedThreeBusMarket.IsP2POptimal congestedThreeBusLPOptSchedule ∧
      congestedThreeBusLPOptSchedule.exec 0 = 5 / 8 ∧
      congestedThreeBusMarket.tradeVolume congestedThreeBusLPOptSchedule.exec = 5 ∧
      (∀ sched : P2PSchedule (Fin 3) (Fin 1),
        congestedThreeBusMarket.IsBinaryP2PFeasible sched →
        sched.exec 0 = 0 ∧ congestedThreeBusMarket.tradeVolume sched.exec = 0) := by
  have ⟨hcap, hang⟩ := congestedThreeBusGrid_lineCap_and_angle
  have hadjGen : ∀ (x : Fin 1 → ℝ) (i : Fin 3),
      congestedThreeBusMarket.adjustedGen x i = match i with
        | 0 => 0
        | 1 => 8 * x 0
        | 2 => 0 := fun x i ↦ by
    rw [P2PMarket.adjustedGen_apply, Fin.sum_univ_one]
    fin_cases i <;> simp [congestedThreeBusMarket]; ring
  have hadjLoad : ∀ (x : Fin 1 → ℝ) (i : Fin 3),
      congestedThreeBusMarket.adjustedLoad x i = match i with
        | 0 => 0
        | 1 => 0
        | 2 => 8 * x 0 := fun x i ↦ by
    rw [P2PMarket.adjustedLoad_apply, Fin.sum_univ_one]
    fin_cases i <;> simp [congestedThreeBusMarket]; ring
  have hslackBus : congestedThreeBusMarket.grid.slackBus = 0 := rfl
  have hbal : congestedThreeBusMarket.IsNodalBalanced congestedThreeBusLPOptSchedule.exec
      congestedThreeBusLPOptSchedule.angle := by
    intro i hi
    fin_cases i
    · exact absurd rfl (hslackBus ▸ hi)
    all_goals
      rw [P2PMarket.netInjection_apply, hadjGen, hadjLoad, P2PGrid.nodalDCFlow_apply,
        Fin.sum_univ_three]
      simp [congestedThreeBusGrid_susceptance, congestedThreeBusMarket,
        congestedThreeBusLPOptSchedule]
      norm_num
  have hslack : congestedThreeBusMarket.IsSlackFeasible congestedThreeBusLPOptSchedule := by
    have huniv : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
    refine ⟨by simp [congestedThreeBusLPOptSchedule, hslackBus], ?_,
      by simp [congestedThreeBusLPOptSchedule, congestedThreeBusMarket, congestedThreeBusGrid]⟩
    rw [P2PMarket.computedSlackPower_apply, hslackBus, huniv, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h1 : congestedThreeBusMarket.netInjection congestedThreeBusLPOptSchedule.exec 1 = 5 := by
      rw [P2PMarket.netInjection_apply, hadjGen, hadjLoad]; simp [congestedThreeBusLPOptSchedule]
      norm_num
    have h2 : congestedThreeBusMarket.netInjection congestedThreeBusLPOptSchedule.exec 2 = -5 := by
      rw [P2PMarket.netInjection_apply, hadjGen, hadjLoad]; simp [congestedThreeBusLPOptSchedule]
      norm_num
    rw [h1, h2]
    simp [congestedThreeBusLPOptSchedule]
  have hfeas : congestedThreeBusMarket.IsP2PFeasible congestedThreeBusLPOptSchedule := by
    refine ⟨fun _ ↦ ⟨by norm_num [congestedThreeBusLPOptSchedule],
        by norm_num [congestedThreeBusLPOptSchedule]⟩,
      ?_, ?_, hbal, hcap, hang, hslack⟩
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBus ▸ hi)
      · rw [hadjGen]; simp [congestedThreeBusMarket, congestedThreeBusLPOptSchedule]; norm_num
      · rw [hadjGen]; simp [congestedThreeBusMarket]
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBus ▸ hi)
      · rw [hadjLoad]; simp [congestedThreeBusMarket]
      · rw [hadjLoad]; simp [congestedThreeBusMarket, congestedThreeBusLPOptSchedule]; norm_num
  let r1 : P2PLPRow (Fin 3) (Fin 1) congestedThreeBusMarket.grid.slackBus :=
    .balanceLe ⟨1, by simp [congestedThreeBusMarket, congestedThreeBusGrid]⟩
  let r3 : P2PLPRow (Fin 3) (Fin 1) congestedThreeBusMarket.grid.slackBus := .lineLower 0 1
  have h_eq : congestedThreeBusDualWitness =
      fun r ↦ (if r = r1 then (1 : ℝ) else 0) + (if r = r3 then 1 else 0) := rfl
  have hne13 : r1 ≠ r3 := by
    intro h; have := congrArg (fun x ↦ match x with | .balanceLe _ => (0 : ℕ) | _ => 1) h
    simp [r1, r3] at this
  have hD : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (p2pLPMatrix congestedThreeBusMarket) (p2pLPCost congestedThreeBusMarket)
      congestedThreeBusDualWitness := by
    refine ⟨?_, fun r ↦ by rw [h_eq]; dsimp only; positivity⟩
    ext z
    change ∑ r : P2PLPRow (Fin 3) (Fin 1) congestedThreeBusMarket.grid.slackBus,
        (p2pLPMatrix congestedThreeBusMarket)ᵀ z r * congestedThreeBusDualWitness r =
      p2pLPCost congestedThreeBusMarket z
    have hsum : ∀ r ∈ (Finset.univ : Finset (P2PLPRow (Fin 3) (Fin 1)
          congestedThreeBusMarket.grid.slackBus)),
        (p2pLPMatrix congestedThreeBusMarket)ᵀ z r * congestedThreeBusDualWitness r =
        (if r = r1 then p2pLPMatrixRow congestedThreeBusMarket r1 z else 0) +
        (if r = r3 then p2pLPMatrixRow congestedThreeBusMarket r3 z else 0) := fun r _ ↦ by
      rw [h_eq]
      dsimp only
      by_cases h1 : r = r1
      · subst h1; simp [p2pLPMatrix_def, hne13]
      · by_cases h3 : r = r3
        · subst h3; simp [p2pLPMatrix_def, h1]
        · simp [h1, h3]
    rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases z with t | v | u
    · fin_cases t
      simp [r1, r3, congestedThreeBusMarket]
    · fin_cases v
      · simp [r1, r3, congestedThreeBusGrid_susceptance, congestedThreeBusMarket]
      · simp [r1, r3, congestedThreeBusGrid_susceptance, congestedThreeBusMarket]
      · simp [r1, r3, congestedThreeBusGrid_susceptance, congestedThreeBusMarket]
    · simp [r1, r3]
  have hrhs_dot : p2pLPRhs congestedThreeBusMarket ⬝ᵥ congestedThreeBusDualWitness = -5 := by
    change ∑ r : P2PLPRow (Fin 3) (Fin 1) congestedThreeBusMarket.grid.slackBus,
        p2pLPRhs congestedThreeBusMarket r * congestedThreeBusDualWitness r = -5
    have hsum : ∀ r ∈ (Finset.univ : Finset (P2PLPRow (Fin 3) (Fin 1)
          congestedThreeBusMarket.grid.slackBus)),
        p2pLPRhs congestedThreeBusMarket r * congestedThreeBusDualWitness r =
        (if r = r1 then p2pLPRhs congestedThreeBusMarket r1 else 0) +
        (if r = r3 then p2pLPRhs congestedThreeBusMarket r3 else 0) := fun r _ ↦ by
      rw [h_eq]
      dsimp only
      by_cases h1 : r = r1
      · subst h1; simp [hne13]
      · by_cases h3 : r = r3
        · subst h3; simp [h1]
        · simp [h1, h3]
    rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show p2pLPRhs congestedThreeBusMarket r1 =
        congestedThreeBusMarket.baseGen 1 - congestedThreeBusMarket.baseLoad 1 from
      p2pLPRhs_balanceLe congestedThreeBusMarket _,
      show p2pLPRhs congestedThreeBusMarket r3 = -congestedThreeBusMarket.grid.lineCap 0 1 from
      p2pLPRhs_lineLower congestedThreeBusMarket 0 1]
    simp [congestedThreeBusMarket, congestedThreeBusGrid, P2PGrid.ofBranches_lineCap]
  have hvol : congestedThreeBusMarket.tradeVolume congestedThreeBusLPOptSchedule.exec = 5 := by
    simp [P2PMarket.tradeVolume_apply, congestedThreeBusMarket, congestedThreeBusLPOptSchedule]
  have hopt := isP2POptimal_of_dualFeasible_eq congestedThreeBusMarket hfeas hD
    (by rw [hvol, hrhs_dot]; norm_num)
  refine ⟨hopt, rfl, hvol, fun sched hbin ↦ ?_⟩
  have hwd := p2p_weak_duality congestedThreeBusMarket hbin.isP2PFeasible hD
  rw [hrhs_dot] at hwd
  have htv : congestedThreeBusMarket.tradeVolume sched.exec = 8 * sched.exec 0 := by
    simp [P2PMarket.tradeVolume_apply, congestedThreeBusMarket]; ring
  rw [htv] at hwd
  rcases hbin.1 0 with h0 | h1
  · exact ⟨h0, by simp [h0]⟩
  · linarith

end CongestionWitness

/-! ### 4. Two-Stage Ordering Separation Witness on a Common Grid -/

section OrderingSeparation

/-- 4-bus star network (`0 — 1`, `0 — 2`, `0 — 3`) where `runDoubleAuction` and
`runDoubleAuctionOptimalOrder` produce markets with strictly different LP-optimal volumes
(`1 < 2`). -/
noncomputable def orderSepGrid : P2PGrid (Fin 4) :=
  P2PGrid.ofBranches (![0, 0, 0] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)
    (fun _ ↦ (10 : ℝ)) (fun _ _ ↦ 5) 0 10

private lemma orderSepGrid_susceptance (i j : Fin 4) :
    orderSepGrid.susceptance i j =
      if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 10 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [orderSepGrid, P2PGrid.ofBranches_susceptance_eq_sum, Fin.sum_univ_three]

/-- Buy orders on `Fin 4` matching the sorting-direction counterexample: bus `0` bids `3` for `1`
unit and bus `1` bids `5` for `1` unit. -/
def orderSepBuys : List (BuyOrder (Fin 4)) :=
  [ { bus := 0, orderId := 0, bidPrice := 3, quantity := 1 },
    { bus := 1, orderId := 1, bidPrice := 5, quantity := 1 } ]

/-- Sell orders on `Fin 4` matching the sorting-direction counterexample: bus `2` asks `4` for `1`
unit and bus `3` asks `2` for `1` unit. -/
def orderSepSells : List (SellOrder (Fin 4)) :=
  [ { bus := 2, orderId := 2, askPrice := 4, quantity := 1 },
    { bus := 3, orderId := 3, askPrice := 2, quantity := 1 } ]

private lemma sortBuysAsc_orderSep :
    sortBuysAsc orderSepBuys = orderSepBuys := by
  rw [sortBuysAsc_def, orderSepBuys, List.mergeSort_pair]
  exact ite_eq_left (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortSellsDesc_orderSep :
    sortSellsDesc orderSepSells = orderSepSells := by
  rw [sortSellsDesc_def, orderSepSells, List.mergeSort_pair]
  exact ite_eq_left (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortBuysDesc_orderSep :
    sortBuysDesc orderSepBuys =
      [ { bus := 1, orderId := 1, bidPrice := 5, quantity := 1 },
        { bus := 0, orderId := 0, bidPrice := 3, quantity := 1 } ] := by
  rw [sortBuysDesc_def, orderSepBuys, List.mergeSort_pair]
  exact ite_eq_right (by simp only [decide_eq_true_eq]; norm_num)

private lemma sortSellsAsc_orderSep :
    sortSellsAsc orderSepSells =
      [ { bus := 3, orderId := 3, askPrice := 2, quantity := 1 },
        { bus := 2, orderId := 2, askPrice := 4, quantity := 1 } ] := by
  rw [sortSellsAsc_def, orderSepSells, List.mergeSort_pair]
  exact ite_eq_right (by simp only [decide_eq_true_eq]; norm_num)

/-- Two-stage market induced by `runDoubleAuction orderSepBuys orderSepSells` on `orderSepGrid`. -/
noncomputable def orderSepMarketAsc :
    P2PMarket (Fin 4) (Fin (runDoubleAuction orderSepBuys orderSepSells).trades.length) :=
  marketOfDoubleAuction orderSepGrid orderSepBuys orderSepSells
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 1, 1] (fun _ ↦ 0) ![1, 1, 0, 0]

/-- Two-stage market induced by `runDoubleAuctionOptimalOrder orderSepBuys orderSepSells` on
`orderSepGrid`. -/
noncomputable def orderSepMarketOpt :
    P2PMarket (Fin 4)
      (Fin (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).trades.length) :=
  marketOfDoubleAuctionOptimalOrder orderSepGrid orderSepBuys orderSepSells
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 1, 1] (fun _ ↦ 0) ![1, 1, 0, 0]

private theorem orderSepAsc_trades :
    (runDoubleAuction orderSepBuys orderSepSells).trades =
      [ { sellerBus := 3, sellerId := 3, buyerBus := 0, buyerId := 0, quantity := 1 },
        { sellerBus := 2, sellerId := 2, buyerBus := 1, buyerId := 1, quantity := 1 } ] := by
  rw [runDoubleAuction_def, sortBuysAsc_orderSep, sortSellsDesc_orderSep]
  dsimp only [orderSepBuys, orderSepSells]
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp

private theorem orderSepOpt_trades :
    (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).trades =
      [ { sellerBus := 3, sellerId := 3, buyerBus := 1, buyerId := 1, quantity := 1 } ] := by
  rw [runDoubleAuctionOptimalOrder_def, sortBuysDesc_orderSep, sortSellsAsc_orderSep]
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_break_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  dsimp only
  rw [matchOrdersAux_cons_trades,
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num),
    matchBuyOrder_cons_of_pos_of_not_match (by norm_num) (by norm_num)]
  simp

/-- Full-execution schedule for `orderSepMarketAsc`, clearing `2` units (`3 -> 0` and `2 -> 1`),
with slack power `1` (`0` buys `1` unit; net non-slack injection `2 - 1 = 1`). -/
noncomputable def orderSepAscOptSchedule :
    P2PSchedule (Fin 4) (Fin (runDoubleAuction orderSepBuys orderSepSells).trades.length) where
  exec := fun _ ↦ 1
  angle := ![0, -1 / 10, 1 / 10, 1 / 10]
  slackPower := 1

/-- Full-execution schedule for `orderSepMarketOpt`, clearing `1` unit (`3 -> 1`). -/
noncomputable def orderSepOptOptSchedule :
    P2PSchedule (Fin 4)
      (Fin (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).trades.length) where
  exec := fun _ ↦ 1
  angle := ![0, -1 / 10, 0, 1 / 10]
  slackPower := 0

/-- Two-stage separation witness: both `orderSepMarketAsc` and `orderSepMarketOpt` admit full
LP- and binary-optimal schedules on the same grid and order books, yet their Stage-2 LP-optimal
volumes strictly differ (`1 < 2`) solely due to Stage-1 sorting direction. -/
theorem orderSep_lp_optimal_separation :
    orderSepMarketAsc.IsP2POptimal orderSepAscOptSchedule ∧
      orderSepMarketOpt.IsP2POptimal orderSepOptOptSchedule ∧
      orderSepMarketOpt.tradeVolume orderSepOptOptSchedule.exec <
        orderSepMarketAsc.tradeVolume orderSepAscOptSchedule.exec := by
  have hlenA : (runDoubleAuction orderSepBuys orderSepSells).trades.length = 2 := by
    rw [orderSepAsc_trades]; rfl
  have hlenO : (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).trades.length = 1 := by
    rw [orderSepOpt_trades]; rfl
  have hTA0 : (runDoubleAuction orderSepBuys orderSepSells).trades.get ⟨0, hlenA ▸ by omega⟩ =
      { sellerBus := 3, sellerId := 3, buyerBus := 0, buyerId := 0, quantity := 1 } := by
    simp [orderSepAsc_trades]
  have hTA1 : (runDoubleAuction orderSepBuys orderSepSells).trades.get ⟨1, hlenA ▸ by omega⟩ =
      { sellerBus := 2, sellerId := 2, buyerBus := 1, buyerId := 1, quantity := 1 } := by
    simp [orderSepAsc_trades]
  have hTO0 : (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).trades.get
      ⟨0, hlenO ▸ by omega⟩ =
      { sellerBus := 3, sellerId := 3, buyerBus := 1, buyerId := 1, quantity := 1 } := by
    simp [orderSepOpt_trades]
  have hsumA : ∀ f : Fin (runDoubleAuction orderSepBuys orderSepSells).trades.length → ℝ,
      (∑ k, f k) = f ⟨0, hlenA ▸ by omega⟩ + f ⟨1, hlenA ▸ by omega⟩ := fun f ↦ by
    have heq : (Finset.univ :
        Finset (Fin (runDoubleAuction orderSepBuys orderSepSells).trades.length)) =
        {⟨0, hlenA ▸ by omega⟩, ⟨1, hlenA ▸ by omega⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [heq, Finset.sum_insert (by simp), Finset.sum_singleton]
  have hsumO : ∀ f :
      Fin (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).trades.length → ℝ,
      (∑ k, f k) = f ⟨0, hlenO ▸ by omega⟩ := fun f ↦ by
    have heq : (Finset.univ :
        Finset (Fin (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).trades.length)) =
        {⟨0, hlenO ▸ by omega⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [heq, Finset.sum_singleton]
  have hgenA : ∀ i : Fin 4, orderSepMarketAsc.adjustedGen orderSepAscOptSchedule.exec i =
      match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 := fun i ↦ by
    rw [P2PMarket.adjustedGen_apply, hsumA]
    simp only [orderSepMarketAsc, marketOfDoubleAuction_def, marketOfAuction_baseGen,
      marketOfAuction_trades, contractOfTrade_seller, contractOfTrade_quantity,
      orderSepAscOptSchedule, hTA0, hTA1]
    fin_cases i <;> norm_num
  have hloadA : ∀ i : Fin 4, orderSepMarketAsc.adjustedLoad orderSepAscOptSchedule.exec i =
      match i with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 := fun i ↦ by
    rw [P2PMarket.adjustedLoad_apply, hsumA]
    simp only [orderSepMarketAsc, marketOfDoubleAuction_def, marketOfAuction_baseLoad,
      marketOfAuction_trades, contractOfTrade_buyer, contractOfTrade_quantity,
      orderSepAscOptSchedule, hTA0, hTA1]
    fin_cases i <;> norm_num
  have hslackBusA : orderSepMarketAsc.grid.slackBus = 0 := rfl
  have hfeasA : orderSepMarketAsc.IsP2PFeasible orderSepAscOptSchedule := by
    have huniv : (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} := by decide
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBusA ▸ hi)
      · rw [hgenA]; simp [orderSepMarketAsc, marketOfDoubleAuction_def]
      · rw [hgenA]; simp [orderSepMarketAsc, marketOfDoubleAuction_def]
      · rw [hgenA]; simp [orderSepMarketAsc, marketOfDoubleAuction_def]
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBusA ▸ hi)
      · rw [hloadA]; simp [orderSepMarketAsc, marketOfDoubleAuction_def]
      · rw [hloadA]; simp [orderSepMarketAsc, marketOfDoubleAuction_def]
      · rw [hloadA]; simp [orderSepMarketAsc, marketOfDoubleAuction_def]
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBusA ▸ hi)
      · rw [P2PMarket.netInjection_apply, hgenA, hloadA, P2PGrid.nodalDCFlow_apply,
          Fin.sum_univ_four]
        simp [orderSepGrid_susceptance, orderSepMarketAsc, marketOfDoubleAuction_def,
          orderSepAscOptSchedule]
        norm_num
      · rw [P2PMarket.netInjection_apply, hgenA, hloadA, P2PGrid.nodalDCFlow_apply,
          Fin.sum_univ_four]
        simp [orderSepGrid_susceptance, orderSepMarketAsc, marketOfDoubleAuction_def,
          orderSepAscOptSchedule]
      · rw [P2PMarket.netInjection_apply, hgenA, hloadA, P2PGrid.nodalDCFlow_apply,
          Fin.sum_univ_four]
        simp [orderSepGrid_susceptance, orderSepMarketAsc, marketOfDoubleAuction_def,
          orderSepAscOptSchedule]
    · intro i j
      rw [P2PGrid.lineFlow_apply]
      have hgridA : orderSepMarketAsc.grid = orderSepGrid := rfl
      have hline : ∀ a b, orderSepGrid.lineCap a b = 5 := fun _ _ ↦ rfl
      rw [hgridA, hline, orderSepGrid_susceptance]
      fin_cases i <;> fin_cases j <;> simp [orderSepAscOptSchedule] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [orderSepAscOptSchedule, angleLimit_def] <;> linarith [Real.pi_gt_three]
    · refine ⟨by simp [orderSepAscOptSchedule, hslackBusA], ?_,
        by simp [orderSepAscOptSchedule, orderSepMarketAsc, marketOfDoubleAuction_def,
          orderSepGrid]⟩
      rw [P2PMarket.computedSlackPower_apply, hslackBusA, huniv, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h1 : orderSepMarketAsc.netInjection orderSepAscOptSchedule.exec 1 = -1 := by
        rw [P2PMarket.netInjection_apply, hgenA, hloadA]; norm_num
      have h2 : orderSepMarketAsc.netInjection orderSepAscOptSchedule.exec 2 = 1 := by
        rw [P2PMarket.netInjection_apply, hgenA, hloadA]; norm_num
      have h3 : orderSepMarketAsc.netInjection orderSepAscOptSchedule.exec 3 = 1 := by
        rw [P2PMarket.netInjection_apply, hgenA, hloadA]; norm_num
      rw [h1, h2, h3]
      simp [orderSepAscOptSchedule]
  have hgenO : ∀ i : Fin 4, orderSepMarketOpt.adjustedGen orderSepOptOptSchedule.exec i =
      match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 := fun i ↦ by
    rw [P2PMarket.adjustedGen_apply, hsumO]
    simp only [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def, marketOfAuction_baseGen,
      marketOfAuction_trades, contractOfTrade_seller, contractOfTrade_quantity,
      orderSepOptOptSchedule, hTO0]
    fin_cases i <;> norm_num
  have hloadO : ∀ i : Fin 4, orderSepMarketOpt.adjustedLoad orderSepOptOptSchedule.exec i =
      match i with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 := fun i ↦ by
    rw [P2PMarket.adjustedLoad_apply, hsumO]
    simp only [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def, marketOfAuction_baseLoad,
      marketOfAuction_trades, contractOfTrade_buyer, contractOfTrade_quantity,
      orderSepOptOptSchedule, hTO0]
    fin_cases i <;> norm_num
  have hslackBusO : orderSepMarketOpt.grid.slackBus = 0 := rfl
  have hfeasO : orderSepMarketOpt.IsP2PFeasible orderSepOptOptSchedule := by
    have huniv : (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} := by decide
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBusO ▸ hi)
      · rw [hgenO]; simp [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def]
      · rw [hgenO]; simp [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def]
      · rw [hgenO]; simp [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def]
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBusO ▸ hi)
      · rw [hloadO]; simp [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def]
      · rw [hloadO]; simp [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def]
      · rw [hloadO]; simp [orderSepMarketOpt, marketOfDoubleAuctionOptimalOrder_def]
    · intro i hi; fin_cases i
      · exact absurd rfl (hslackBusO ▸ hi)
      · rw [P2PMarket.netInjection_apply, hgenO, hloadO, P2PGrid.nodalDCFlow_apply,
          Fin.sum_univ_four]
        simp [orderSepGrid_susceptance, orderSepMarketOpt,
          marketOfDoubleAuctionOptimalOrder_def, orderSepOptOptSchedule]
        norm_num
      · rw [P2PMarket.netInjection_apply, hgenO, hloadO, P2PGrid.nodalDCFlow_apply,
          Fin.sum_univ_four]
        simp [orderSepGrid_susceptance, orderSepMarketOpt,
          marketOfDoubleAuctionOptimalOrder_def, orderSepOptOptSchedule]
      · rw [P2PMarket.netInjection_apply, hgenO, hloadO, P2PGrid.nodalDCFlow_apply,
          Fin.sum_univ_four]
        simp [orderSepGrid_susceptance, orderSepMarketOpt,
          marketOfDoubleAuctionOptimalOrder_def, orderSepOptOptSchedule]
    · intro i j
      rw [P2PGrid.lineFlow_apply]
      have hgridO : orderSepMarketOpt.grid = orderSepGrid := rfl
      have hline : ∀ a b, orderSepGrid.lineCap a b = 5 := fun _ _ ↦ rfl
      rw [hgridO, hline, orderSepGrid_susceptance]
      fin_cases i <;> fin_cases j <;> simp [orderSepOptOptSchedule] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [orderSepOptOptSchedule, angleLimit_def] <;> linarith [Real.pi_gt_three]
    · refine ⟨by simp [orderSepOptOptSchedule, hslackBusO], ?_,
        by simp [orderSepOptOptSchedule, orderSepMarketOpt,
          marketOfDoubleAuctionOptimalOrder_def, orderSepGrid]⟩
      rw [P2PMarket.computedSlackPower_apply, hslackBusO, huniv, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h1 : orderSepMarketOpt.netInjection orderSepOptOptSchedule.exec 1 = -1 := by
        rw [P2PMarket.netInjection_apply, hgenO, hloadO]; norm_num
      have h2 : orderSepMarketOpt.netInjection orderSepOptOptSchedule.exec 2 = 0 := by
        rw [P2PMarket.netInjection_apply, hgenO, hloadO]; norm_num
      have h3 : orderSepMarketOpt.netInjection orderSepOptOptSchedule.exec 3 = 1 := by
        rw [P2PMarket.netInjection_apply, hgenO, hloadO]; norm_num
      rw [h1, h2, h3]
      simp [orderSepOptOptSchedule]
  have hvolA : orderSepMarketAsc.tradeVolume orderSepAscOptSchedule.exec = 2 := by
    have h1 : orderSepAscOptSchedule.exec = fun _ ↦ 1 := rfl
    rw [h1, orderSepMarketAsc, tradeVolume_ones_eq_doubleAuction, runDoubleAuction_totalQuantity,
      orderSepAsc_trades]
    norm_num [totalTradeQty_cons, totalTradeQty_nil]
  have hvolO : orderSepMarketOpt.tradeVolume orderSepOptOptSchedule.exec = 1 := by
    have h1 : orderSepOptOptSchedule.exec = fun _ ↦ 1 := rfl
    rw [h1, orderSepMarketOpt, tradeVolume_ones_eq_doubleAuctionOptimalOrder,
      runDoubleAuctionOptimalOrder_totalQuantity, orderSepOpt_trades]
    norm_num [totalTradeQty_cons, totalTradeQty_nil]
  refine ⟨⟨hfeasA, fun s hs ↦ ?_⟩, ⟨hfeasO, fun s hs ↦ ?_⟩, by rw [hvolA, hvolO]; norm_num⟩
  · have hle := tradeVolume_le_doubleAuction_totalQuantity orderSepGrid orderSepBuys orderSepSells
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 1, 1] (fun _ ↦ 0) ![1, 1, 0, 0] s hs.1
    have htot : (runDoubleAuction orderSepBuys orderSepSells).totalQuantity = 2 := by
      rw [runDoubleAuction_totalQuantity, orderSepAsc_trades]
      norm_num [totalTradeQty_cons, totalTradeQty_nil]
    rw [htot] at hle
    exact hle.trans_eq hvolA.symm
  · have hle := tradeVolume_le_doubleAuctionOptimalOrder_totalQuantity orderSepGrid orderSepBuys
      orderSepSells (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![0, 0, 1, 1] (fun _ ↦ 0) ![1, 1, 0, 0]
      s hs.1
    have htot : (runDoubleAuctionOptimalOrder orderSepBuys orderSepSells).totalQuantity = 1 := by
      rw [runDoubleAuctionOptimalOrder_totalQuantity, orderSepOpt_trades]
      norm_num [totalTradeQty_cons, totalTradeQty_nil]
    rw [htot] at hle
    exact hle.trans_eq hvolO.symm

end OrderingSeparation

/-! ### 5. P2P Load-Fulfillment Share Metric (`% Load Fulfilled w/ P2P`, `results.tex`) -/

section LoadShare

/-- Fraction of non-slack trade-adjusted load fulfilled by P2P trading (`tradeVolume x /
∑_{i ≠ slackBus} adjustedLoad x i`), corresponding to the `% Load Fulfilled w/ P2P` metric
(multiplied by `100`) in Section 5 (`results.tex`). -/
noncomputable def P2PMarket.p2pLoadShare {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) : ℝ :=
  mkt.tradeVolume x / ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedLoad x i

theorem P2PMarket.p2pLoadShare_def {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) :
    mkt.p2pLoadShare x =
      mkt.tradeVolume x / ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedLoad x i := rfl

/-- When execution fractions, proposed trade quantities, and non-slack baseline loads are
nonnegative, the P2P load-fulfillment share is nonnegative. -/
theorem p2pLoadShare_nonneg {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) {x : T → ℝ}
    (hx : ∀ t : T, 0 ≤ x t) (hq : ∀ t : T, 0 ≤ (mkt.trades t).quantity)
    (hload : ∀ i : V, i ≠ mkt.grid.slackBus → 0 ≤ mkt.baseLoad i) :
    0 ≤ mkt.p2pLoadShare x := by
  rw [P2PMarket.p2pLoadShare_def]
  refine div_nonneg ?_ ?_
  · rw [P2PMarket.tradeVolume_apply]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hx t) (hq t)
  · refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [P2PMarket.adjustedLoad_apply]
    exact add_nonneg (hload i (Finset.mem_erase.mp hi).1)
      (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact mul_nonneg (hx t) (hq t); exact le_rfl])

/-- Under nonnegative non-slack baseline loads, non-slack P2P buyers, and strictly positive
total non-slack adjusted load, the P2P load-fulfillment share is at most `1`. -/
theorem p2pLoadShare_le_one {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) {x : T → ℝ}
    (hbuyer : ∀ t : T, (mkt.trades t).buyer ≠ mkt.grid.slackBus)
    (hload : ∀ i : V, i ≠ mkt.grid.slackBus → 0 ≤ mkt.baseLoad i)
    (hpos : 0 < ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedLoad x i) :
    mkt.p2pLoadShare x ≤ 1 := by
  rw [P2PMarket.p2pLoadShare_def, div_le_one hpos]
  have hsum_erase : (∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedLoad x i) =
      (∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.baseLoad i) + mkt.tradeVolume x := by
    simp_rw [P2PMarket.adjustedLoad_apply, Finset.sum_add_distrib, P2PMarket.tradeVolume_apply]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single (mkt.trades t).buyer
      (fun i _ hi ↦ by simp [Ne.symm hi])
      (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hbuyer t, Finset.mem_univ _⟩)))]
    simp
  rw [hsum_erase]
  have hbase_nn : 0 ≤ ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.baseLoad i :=
    Finset.sum_nonneg fun i hi ↦ hload i (Finset.mem_erase.mp hi).1
  linarith

/-- On `fourBusMarket`, `fourBusOptSchedule` achieves `100%` P2P load fulfillment
(`p2pLoadShare = 1`). -/
theorem fourBusMarket_p2pLoadShare :
    fourBusMarket.p2pLoadShare fourBusOptSchedule.exec = 1 := by
  have hlen : (runDoubleAuction fourBusBuys fourBusSells).trades.length = 3 := by
    rw [fourBusDoubleAuction_trades]; rfl
  have hsum_eq : ∀ f : Fin (runDoubleAuction fourBusBuys fourBusSells).trades.length → ℝ,
      (∑ k, f k) = f ⟨0, hlen ▸ by omega⟩ + f ⟨1, hlen ▸ by omega⟩ +
        f ⟨2, hlen ▸ by omega⟩ := fun f ↦ by
    have heq : (Finset.univ :
        Finset (Fin (runDoubleAuction fourBusBuys fourBusSells).trades.length)) =
        {⟨0, hlen ▸ by omega⟩, ⟨1, hlen ▸ by omega⟩, ⟨2, hlen ▸ by omega⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [heq, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have htrade0 : ((runDoubleAuction fourBusBuys fourBusSells).trades.get ⟨0, hlen ▸ by omega⟩) =
      { sellerBus := 3, sellerId := 1, buyerBus := 1, buyerId := 1, quantity := 3 } := by
    simp [fourBusDoubleAuction_trades]
  have htrade1 : ((runDoubleAuction fourBusBuys fourBusSells).trades.get ⟨1, hlen ▸ by omega⟩) =
      { sellerBus := 1, sellerId := 2, buyerBus := 2, buyerId := 2, quantity := 2 } := by
    simp [fourBusDoubleAuction_trades]
  have htrade2 : ((runDoubleAuction fourBusBuys fourBusSells).trades.get ⟨2, hlen ▸ by omega⟩) =
      { sellerBus := 3, sellerId := 1, buyerBus := 2, buyerId := 2, quantity := 2 } := by
    simp [fourBusDoubleAuction_trades]
  have huniv : (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} := by decide
  have hslack : fourBusMarket.grid.slackBus = 0 := rfl
  have hvol : fourBusMarket.tradeVolume fourBusOptSchedule.exec = 7 :=
    fourBusMarket_optimal_witness.2.2.2
  have hloadSum :
      (∑ i ∈ Finset.univ.erase fourBusMarket.grid.slackBus,
        fourBusMarket.adjustedLoad fourBusOptSchedule.exec i) = 7 := by
    rw [hslack, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp_rw [P2PMarket.adjustedLoad_apply, hsum_eq]
    simp only [fourBusMarket, marketOfDoubleAuction_def, marketOfAuction_baseLoad,
      marketOfAuction_trades, contractOfTrade_buyer, contractOfTrade_quantity,
      fourBusOptSchedule, htrade0, htrade1, htrade2]
    norm_num
  rw [P2PMarket.p2pLoadShare_def, hvol, hloadSum, div_self (by norm_num)]

end LoadShare

end Papers.arxiv_2407_21403
