module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Joshua L. Pulsipher, Yixin
   Ye, Kyle Harshbarger, Scott Bury, Carl D. Laird, Ignacio E. Grossmann, "Optimal Reactive
   Operation of General Topology Supply Chain and Manufacturing Networks under Disruptions",
   arXiv:2412.08046, https://arxiv.org/abs/2412.08046. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08046.Network
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Base Multiperiod MILP Reactive Supply Chain Operation Model

Formalizes the base multiperiod MILP formulation of `arXiv:2412.08046v1` Section 3:

- Shipping lead-time balance and horizon-boundary equations (`eq:delay`, `eq:delays`), together
  with time-invariant arc transit conservation and a generalized summation-based delay balance
  supporting time-varying delays.
- Warehouse and plant inventory mass balances (`eq:warehouse_bal`, `eq:plant_bal_simple`), customer
  satisfied demand (`eq:demand`), and supplier purchase totals (`eq:buy`).
- Initial state fixing (`eq:initial_state`, `eq:fixing_to_zero`) and hard terminal inventory
  recovery (`eq:final_time`).
- Order management GDP disjunction (`eq:unmet_disjunction`) and its exact MILP reformulation
  (`eq:unmet_mip`), cumulative unmet-demand telescoping, and optimal zero-order non-cancellation.
- Facility inventory capacity bounds (`eq:inv_bound_upper`, `eq:inv_bound_lower_hard`), box bounds
  (`eq:bounds`), profit-maximization objective (`eq:obj`), global network mass conservation, and
  MILP optimum attainment via compactness of binary slices.

## Source correspondence

- `sections/base_model.tex`: Equations `\eqref{eq:delay}` through
  `\eqref{eq:bounds}`.

## Formalization Notes

- Under time-varying shipping delays `τ_{mat}` (discussed in `disruptions.tex`), Equations
  `\eqref{eq:delay}` and `\eqref{eq:delay2}` do not conserve mass and can become inconsistent;
  `IsShipDelayRepaired` provides the exact arrival-sum formulation, proven equivalent to
  `IsShipDelay` when `τ_{mat}` is time-invariant. See `ScenarioAndErrata.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2412_08046

section BaseConstraints

variable {N A M R : Type*} {T : ℕ}

/-! ### Balance, initial, terminal, and order-management constraints -/

/-- Shipping lead-time coupling (`eq:delay`) and horizon-boundary disabling constraints
(`eq:delay1`, `eq:delay2`). -/
def IsShipDelay (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    ∀ h : t.val + par.shipDelay a m t ≤ T,
      s.fIn a m t = s.fOut a m ⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le h⟩) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    T < t.val + par.shipDelay a m t → s.fIn a m t = 0) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    t.val < par.shipDelay a m t → s.fOut a m t = 0)

/-- Generalized arrival-sum shipping delay balance supporting arbitrary time-varying lead times
`τ_{mat}`: each arrival `F^{Out}_{mau}` equals the sum of all inflows arriving at period `u`. -/
def IsShipDelayRepaired (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    T < t.val + par.shipDelay a m t → s.fIn a m t = 0) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ u : Fin (T + 1),
    s.fOut a m u =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + par.shipDelay a m t = u.val),
        s.fIn a m t)

/-- For time-invariant shipping delays `τ_{mat} = τ`, `IsShipDelay` and `IsShipDelayRepaired`
are equivalent. -/
theorem isShipDelay_iff_isShipDelayRepaired_of_const (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T)
    (hconst : ∀ a : A, ∀ m ∈ net.arcMat a, ∃ τ : ℕ, ∀ t : Fin (T + 1), par.shipDelay a m t = τ) :
    IsShipDelay net par s ↔ IsShipDelayRepaired net par s := by
  classical
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun a m hm u ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hconst a m hm
    by_cases hu : u.val < τ
    · have hemp : Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + par.shipDelay a m t = u.val) =
          ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [hτ t]
        omega
      rw [hemp, Finset.sum_empty]
      exact h3 a m hm u (by rw [hτ u]; exact hu)
    · have hle : τ ≤ u.val := Nat.le_of_not_lt hu
      let t₀ : Fin (T + 1) := ⟨u.val - τ, by omega⟩
      have hsing : Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + par.shipDelay a m t = u.val) =
          {t₀} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hτ t]
        dsimp [t₀]
        omega
      rw [hsing, Finset.sum_singleton]
      have hbd : t₀.val + par.shipDelay a m t₀ ≤ T := by
        rw [hτ t₀]; dsimp [t₀]; omega
      have hEq := h1 a m hm t₀ hbd
      have huEq : (⟨t₀.val + par.shipDelay a m t₀, Nat.lt_succ_of_le hbd⟩ : Fin (T + 1)) = u := by
        ext; dsimp [t₀]; rw [hτ t₀]; omega
      rw [huEq] at hEq
      exact hEq.symm
  · rintro ⟨h2, hsum⟩
    refine ⟨fun a m hm t ht ↦ ?_, h2, fun a m hm t ht ↦ ?_⟩
    · obtain ⟨τ, hτ⟩ := hconst a m hm
      let u : Fin (T + 1) := ⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le ht⟩
      have hsing :
          Finset.univ.filter (fun t' : Fin (T + 1) ↦ t'.val + par.shipDelay a m t' = u.val) =
            {t} := by
        ext t'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hτ t']
        have htu : u.val = t.val + τ := by simp [u, hτ t]
        rw [htu]
        omega
      have hu := hsum a m hm u
      rw [hsing, Finset.sum_singleton] at hu
      exact hu.symm
    · obtain ⟨τ, hτ⟩ := hconst a m hm
      have hemp :
          Finset.univ.filter (fun t' : Fin (T + 1) ↦ t'.val + par.shipDelay a m t' = t.val) =
            ∅ := by
        ext t'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [hτ t']
        rw [hτ t] at ht
        omega
      have hu := hsum a m hm t
      rw [hemp, Finset.sum_empty] at hu
      exact hu

/-- Under `IsShipDelayRepaired`, total inflow across the horizon equals total outflow on every
eligible arc-material pair `(a, m)`, even for time-varying shipping delays. -/
theorem sum_fIn_eq_sum_fOut_of_repaired {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hs : IsShipDelayRepaired net par s) {a : A} {m : M} (hm : m ∈ net.arcMat a) :
    ∑ t : Fin (T + 1), s.fIn a m t = ∑ u : Fin (T + 1), s.fOut a m u := by
  classical
  have hL : ∑ t : Fin (T + 1), s.fIn a m t =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + par.shipDelay a m t ≤ T),
        s.fIn a m t := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (T + 1)))
      (fun t : Fin (T + 1) ↦ t.val + par.shipDelay a m t ≤ T)]
    have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦
        ¬ t.val + par.shipDelay a m t ≤ T), s.fIn a m t = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_filter] at ht
      exact hs.1 a m hm t (Nat.lt_of_not_le ht.2)
    rw [hzero, add_zero]
  have hR : ∑ u : Fin (T + 1), s.fOut a m u =
      ∑ u : Fin (T + 1), ∑ t ∈ Finset.univ.filter
        (fun t : Fin (T + 1) ↦ t.val + par.shipDelay a m t = u.val), s.fIn a m t :=
    Finset.sum_congr rfl fun u _ ↦ hs.2 a m hm u
  rw [hL, hR]
  symm
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + par.shipDelay a m t ≤ T))
    (t := (Finset.univ : Finset (Fin (T + 1))))
    (g := fun t : Fin (T + 1) ↦
      if h : t.val + par.shipDelay a m t ≤ T then ⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le h⟩
      else 0)
    (fun _ _ ↦ Finset.mem_univ _) (f := fun t ↦ s.fIn a m t)
  refine Eq.trans ?_ hfiber
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht
    have hle : t.val + par.shipDelay a m t ≤ T := by omega
    rw [dite_eq_left hle]
    exact ⟨hle, Fin.ext ht⟩
  · rintro ⟨hle, heq⟩
    rw [dite_eq_left hle] at heq
    exact congrArg Fin.val heq

/-- Under `IsShipDelay` and time-invariant delays, total inflow equals total outflow on every
eligible arc-material pair. -/
theorem sum_fIn_eq_sum_fOut_of_const {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hs : IsShipDelay net par s)
    (hconst : ∀ a : A, ∀ m ∈ net.arcMat a, ∃ τ : ℕ, ∀ t : Fin (T + 1), par.shipDelay a m t = τ)
    {a : A} {m : M} (hm : m ∈ net.arcMat a) :
    ∑ t : Fin (T + 1), s.fIn a m t = ∑ u : Fin (T + 1), s.fOut a m u :=
  sum_fIn_eq_sum_fOut_of_repaired
    ((isShipDelay_iff_isShipDelayRepaired_of_const net par s hconst).mp hs) hm

/-- Warehouse inventory mass balance (`eq:warehouse_bal`) for `t > 0`. -/
def IsWarehouseBal [Fintype A] [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ w : N, net.isWarehouse w → ∀ m ∈ net.nodeMat w, ∀ t : Fin (T + 1),
    (ht : 0 < t.val) →
      s.inv w m t =
        s.inv w m ⟨t.val - 1, by omega⟩ +
          (∑ a ∈ net.inArcs w, if m ∈ net.arcMat a then s.fOut a m t else 0) -
          (∑ a ∈ net.outArcs w, if m ∈ net.arcMat a then s.fIn a m t else 0)

/-- Instantaneous plant inventory mass balance (`eq:plant_bal_simple`) for `t > 0`. -/
def IsPlantBal [Fintype A] [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ p : N, net.isPlant p → ∀ m ∈ net.nodeMat p, ∀ t : Fin (T + 1),
    (ht : 0 < t.val) →
      s.inv p m t =
        s.inv p m ⟨t.val - 1, by omega⟩ +
          (∑ a ∈ net.inArcs p, if m ∈ net.arcMat a then s.fOut a m t else 0) -
          (∑ a ∈ net.outArcs p, if m ∈ net.arcMat a then s.fIn a m t else 0) +
          ∑ r ∈ net.recipes p, net.bom r m * s.prod p r t

/-- Customer satisfied demand balance (`eq:demand`). -/
def IsDemandBal [Fintype A] [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    s.dem c m t = ∑ a ∈ net.inArcs c, if m ∈ net.arcMat a then s.fOut a m t else 0

/-- Supplier purchase balance (`eq:buy`). -/
def IsBuyBal [Fintype A] [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ sup : N, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    s.buy sup m t = ∑ a ∈ net.outArcs sup, if m ∈ net.arcMat a then s.fIn a m t else 0

/-- Initial state fixing at `t = 0` (`eq:initial_state`, `eq:fixing_to_zero`). -/
def IsInitialState (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  (∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, s.inv n m 0 = par.invInit n m) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, s.fIn a m 0 = par.fInInit a m) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, s.fOut a m 0 = par.fOutInit a m) ∧
  (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, s.prod p r 0 = par.prodInit p r) ∧
  (∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, s.dem c m 0 = par.demInit c m) ∧
  (∀ sup : N, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, s.buy sup m 0 = par.buyInit sup m)

/-- Hard terminal inventory recovery constraint at `t = T = |T|` (`eq:final_time`). -/
def IsTerminalRecovery (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
    s.inv n m (Fin.last T) = par.invInit n m

/-- Previous-period unmet demand `U_{mc,t-1}` (with boundary `par.unmetPrevInit c m` at `t = 0`). -/
def prevUnmet (par : BaseParams N A M R T) (s : BaseSchedule N A M R T)
    (c : N) (m : M) (t : Fin (T + 1)) : ℝ :=
  if ht : 0 < t.val then s.unmet c m ⟨t.val - 1, by omega⟩ else par.unmetPrevInit c m

lemma prevUnmet_zero (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) (c : N) (m : M) :
    prevUnmet par s c m 0 = par.unmetPrevInit c m := by
  simp [prevUnmet]

lemma prevUnmet_succ (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) (c : N) (m : M)
    {k : ℕ} (hk : k + 1 < T + 1) :
    prevUnmet par s c m ⟨k + 1, hk⟩ = s.unmet c m ⟨k, by omega⟩ := by
  simp [prevUnmet]

/-- GDP disjunctive order-management constraint (`eq:unmet_disjunction`): if order `(c, m, t)` is
canceled (`Y_{mct} = true`), `δ_{mct}` is omitted from the unmet-demand balance; otherwise
`δ_{mct}` is added. -/
def IsUnmetDisjunctive (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (Y : N → M → Fin (T + 1) → Bool) : Prop :=
  ∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    if Y c m t then
      s.unmet c m t = prevUnmet par s c m t - s.dem c m t
    else
      s.unmet c m t = prevUnmet par s c m t - s.dem c m t + par.order c m t

/-- MILP reformulation of the order-management disjunction (`eq:unmet_mip`). -/
def IsUnmetMilp (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    s.unmet c m t =
      prevUnmet par s c m t - s.dem c m t + par.order c m t * (1 - s.cancel c m t)

/-- Exact equivalence between the GDP order-management disjunction (`eq:unmet_disjunction`) and its
MILP reformulation (`eq:unmet_mip`) under `y_{mct} = 𝟙{Y_{mct}}`. -/
theorem isUnmetDisjunctive_iff_isUnmetMilp (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T)
    (Y : N → M → Fin (T + 1) → Bool)
    (hY : ∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
      s.cancel c m t = boolIndicator (Y c m t)) :
    IsUnmetDisjunctive net par s Y ↔ IsUnmetMilp net par s := by
  refine forall₅_congr fun c hc m hm t ↦ ?_
  rw [hY c hc m hm t]
  cases Y c m t <;> simp [boolIndicator_true, boolIndicator_false]

/-- Cumulative unmet-demand conservation across the full horizon: final unmet demand minus
initial carry-in equals total non-canceled orders minus total delivered demand. -/
theorem cum_unmet_telescope {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hu : IsUnmetMilp net par s) {c : N} (hc : net.isCustomer c) {m : M} (hm : m ∈ net.nodeMat c) :
    s.unmet c m (Fin.last T) - par.unmetPrevInit c m =
      (∑ t : Fin (T + 1), par.order c m t * (1 - s.cancel c m t)) -
        ∑ t : Fin (T + 1), s.dem c m t := by
  have hstep : ∀ k : ℕ, (hk : k < T + 1) →
      s.unmet c m ⟨k, hk⟩ - par.unmetPrevInit c m =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val ≤ k),
          (par.order c m t * (1 - s.cancel c m t) - s.dem c m t) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hsing : Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val ≤ 0) = {(0 : Fin (T + 1))} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.val_zero]
        omega
      rw [hsing, Finset.sum_singleton]
      have h0 := hu c hc m hm 0
      rw [prevUnmet_zero] at h0
      change s.unmet c m 0 - par.unmetPrevInit c m = _
      linarith
    | succ k ih =>
      intro hk
      have hk' : k < T + 1 := Nat.lt_of_succ_lt hk
      let sPrev := Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val ≤ k)
      let sCurr := Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val ≤ k + 1)
      have hnot : (⟨k + 1, hk⟩ : Fin (T + 1)) ∉ sPrev := by
        simp [sPrev]
      have hset : sCurr = insert ⟨k + 1, hk⟩ sPrev := by
        ext t; simp only [sCurr, sPrev, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff]; omega
      have hsucc := hu c hc m hm ⟨k + 1, hk⟩
      rw [prevUnmet_succ par s c m hk] at hsucc
      have hprev := ih hk'
      change s.unmet c m ⟨k + 1, hk⟩ - par.unmetPrevInit c m =
        ∑ t ∈ sCurr, (par.order c m t * (1 - s.cancel c m t) - s.dem c m t)
      rw [hset, Finset.sum_insert hnot]
      linarith
  have hT := hstep T (Nat.lt_succ_self T)
  have huniv : Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val ≤ T) = Finset.univ := by
    ext t; simp [Nat.lt_succ_iff.mp t.isLt]
  rw [huniv, Finset.sum_sub_distrib] at hT
  exact hT

/-- Variable nonnegativity and upper bounds (`eq:bounds`, including `unmet` bounds). -/
def IsVarBounds (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    0 ≤ s.fIn a m t ∧ s.fIn a m t ≤ par.flowUpper a m t) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    0 ≤ s.fOut a m t ∧ s.fOut a m t ≤ par.flowUpper a m t) ∧
  (∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
    0 ≤ s.inv n m t ∧ s.inv n m t ≤ par.invUpper n m t) ∧
  (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
    0 ≤ s.prod p r t ∧ s.prod p r t ≤ par.prodUpper p r t) ∧
  (∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    0 ≤ s.dem c m t ∧ s.dem c m t ≤ par.demUpper c m t) ∧
  (∀ sup : N, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    0 ≤ s.buy sup m t ∧ s.buy sup m t ≤ par.buyUpper sup m t) ∧
  (∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    0 ≤ s.unmet c m t ∧ s.unmet c m t ≤ par.unmetUpper c m t)

/-- Integrality constraint `y_{mct} ∈ {0, 1}` on cancellation variables. -/
def IsBinaryCancel (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T) : Prop :=
  ∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    Optimization.IsBinary (s.cancel c m t)

/-- Unit-box LP relaxation `[0, 1]` on cancellation variables. -/
def IsRelaxedCancel (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T) : Prop :=
  ∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    0 ≤ s.cancel c m t ∧ s.cancel c m t ≤ 1

lemma IsBinaryCancel.isRelaxedCancel {net : SupplyChainNetwork N A M R}
    {s : BaseSchedule N A M R T} (h : IsBinaryCancel net s) : IsRelaxedCancel net s :=
  fun c hc m hm t ↦ ⟨(h c hc m hm t).nonneg, (h c hc m hm t).le_one⟩

/-- Shared facility volumetric upper bound (`eq:inv_bound_upper`). -/
def IsAggregateInvUpper (net : SupplyChainNetwork N A M R)
    (invTotalUpper : N → Fin (T + 1) → ℝ) (s : BaseSchedule N A M R T) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ t : Fin (T + 1),
    (∑ m ∈ net.nodeMat n, s.inv n m t) ≤ invTotalUpper n t

/-- Componentwise inventory upper bounds imply the shared facility volumetric bound when the
sum of per-material capacities is at most `invTotalUpper`. -/
theorem isAggregateInvUpper_of_isVarBounds {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {invTotalUpper : N → Fin (T + 1) → ℝ}
    {s : BaseSchedule N A M R T} (hvb : IsVarBounds net par s)
    (hcap : ∀ n : N, net.isStorageNode n → ∀ t : Fin (T + 1),
      (∑ m ∈ net.nodeMat n, par.invUpper n m t) ≤ invTotalUpper n t) :
    IsAggregateInvUpper net invTotalUpper s :=
  fun n hn t ↦
    (Finset.sum_le_sum fun m hm ↦ (hvb.2.2.1 n hn m hm t).2).trans (hcap n hn t)

/-- Hard buffer-stock lower bound (`eq:inv_bound_lower_hard`): `I^L_{mnt} ≤ I_{mnt}`. -/
def IsInvLowerHard (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
    par.invLower n m t ≤ s.inv n m t

/-- Core base-model constraints (without hard terminal recovery or hard inventory lower bound,
shared by extensions that relax either constraint). -/
def IsBaseCoreFeasible [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  IsShipDelay net par s ∧
  IsWarehouseBal net s ∧
  IsPlantBal net s ∧
  IsDemandBal net s ∧
  IsBuyBal net s ∧
  IsInitialState net par s ∧
  IsUnmetMilp net par s ∧
  IsVarBounds net par s ∧
  IsBinaryCancel net s

/-- Full base-model feasibility (`eq:delay`–`eq:final_time`, `eq:unmet_mip`,
`eq:inv_bound_lower_hard`, `eq:bounds`). -/
def IsBaseFeasible [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  IsBaseCoreFeasible net par s ∧ IsTerminalRecovery net par s ∧ IsInvLowerHard net par s

/-- Continuous LP relaxation of the base model (`y_{mct} ∈ [0, 1]`). -/
def IsBaseLPRelaxFeasible [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  IsShipDelay net par s ∧
  IsWarehouseBal net s ∧
  IsPlantBal net s ∧
  IsDemandBal net s ∧
  IsBuyBal net s ∧
  IsInitialState net par s ∧
  IsUnmetMilp net par s ∧
  IsVarBounds net par s ∧
  IsRelaxedCancel net s ∧
  IsTerminalRecovery net par s ∧
  IsInvLowerHard net par s

theorem IsBaseFeasible.isBaseLPRelaxFeasible [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (h : IsBaseFeasible net par s) : IsBaseLPRelaxFeasible net par s :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1,
    h.1.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.isRelaxedCancel, h.2.1, h.2.2⟩

/-! ### Base objective function and optimality -/

/-- Base MILP profit objective (`eq:obj`). -/
def baseProfit [Fintype N] [Fintype A] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) : ℝ :=
  ∑ t : Fin (T + 1),
    ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
        (par.priceDem c m t * s.dem c m t - par.costUnmet c m t * s.unmet c m t -
          par.costCancel c m t * s.cancel c m t)) -
      (∑ a : A, ∑ m ∈ net.arcMat a, par.costFlow a m t * s.fOut a m t) -
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, par.costBuy sup m t * s.buy sup m t) -
      (∑ p ∈ net.plants, ∑ r ∈ net.recipes p, par.costProd p r t * s.prod p r t) -
      (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, par.costInv n m t * s.inv n m t))

lemma baseProfit_def [Fintype N] [Fintype A] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) :
    baseProfit net par s =
      ∑ t : Fin (T + 1),
        ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
            (par.priceDem c m t * s.dem c m t - par.costUnmet c m t * s.unmet c m t -
              par.costCancel c m t * s.cancel c m t)) -
          (∑ a : A, ∑ m ∈ net.arcMat a, par.costFlow a m t * s.fOut a m t) -
          (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, par.costBuy sup m t * s.buy sup m t) -
          (∑ p ∈ net.plants, ∑ r ∈ net.recipes p, par.costProd p r t * s.prod p r t) -
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, par.costInv n m t * s.inv n m t)) :=
  rfl

/-- Global MILP optimality for the base model. -/
def IsBaseOptimal [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  IsBaseFeasible net par s ∧
    ∀ s', IsBaseFeasible net par s' → baseProfit net par s' ≤ baseProfit net par s

/-- LP relaxation provides an upper bound on the base MILP profit. -/
theorem baseProfit_le_lpRelax [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {sMIP sLP : BaseSchedule N A M R T}
    (hMIP : IsBaseFeasible net par sMIP)
    (hLPMax : ∀ s', IsBaseLPRelaxFeasible net par s' →
      baseProfit net par s' ≤ baseProfit net par sLP) :
    baseProfit net par sMIP ≤ baseProfit net par sLP :=
  hLPMax sMIP hMIP.isBaseLPRelaxFeasible

/-- When `δ_{mct} = 0`, flipping `y_{mct}` to `0` preserves feasibility and strictly increases
profit whenever `λ^δ_{mct} > 0` and `y_{mct} = 1`; hence any optimal schedule satisfies
`y_{mct} = 0` at zero-order slots. -/
theorem cancel_eq_zero_of_order_eq_zero_optimal [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hopt : IsBaseOptimal net par s)
    {c₀ : N} (hc₀ : net.isCustomer c₀) {m₀ : M} (hm₀ : m₀ ∈ net.nodeMat c₀)
    {t₀ : Fin (T + 1)} (hord : par.order c₀ m₀ t₀ = 0)
    (hcost : 0 < par.costCancel c₀ m₀ t₀) :
    s.cancel c₀ m₀ t₀ = 0 := by
  classical
  have hbin := hopt.1.1.2.2.2.2.2.2.2.2 c₀ hc₀ m₀ hm₀ t₀
  rcases (Optimization.isBinary_iff _).mp hbin with h0 | h1
  · exact h0
  · exfalso
    let s' : BaseSchedule N A M R T :=
      { s with cancel := fun c m t ↦ if c = c₀ ∧ m = m₀ ∧ t = t₀ then 0 else s.cancel c m t }
    have hfeas' : IsBaseFeasible net par s' := by
      rcases hopt.1 with ⟨⟨hsd, hwb, hpb, hdb, hbb, his, hum, hvb, hbc⟩, htr, hil⟩
      refine ⟨⟨hsd, hwb, hpb, hdb, hbb, his, ?_, hvb, ?_⟩, htr, hil⟩
      · intro c hc m hm t
        dsimp [s']
        by_cases h : c = c₀ ∧ m = m₀ ∧ t = t₀
        · rcases h with ⟨rfl, rfl, rfl⟩
          simp [prevUnmet, hord, hum c hc m hm t]
        · simpa [prevUnmet, h] using hum c hc m hm t
      · intro c hc m hm t
        dsimp [s']
        split_ifs
        · exact Optimization.isBinary_zero
        · exact hbc c hc m hm t
    have hle := hopt.2 s' hfeas'
    have hc₀_mem : c₀ ∈ net.customers := net.mem_customers_iff.mpr hc₀
    have hdiff : baseProfit net par s' - baseProfit net par s = par.costCancel c₀ m₀ t₀ := by
      dsimp [baseProfit, s']
      simp only [← Finset.sum_sub_distrib]
      have hterm : ∀ t : Fin (T + 1),
          ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
              (par.priceDem c m t * s.dem c m t - par.costUnmet c m t * s.unmet c m t -
                par.costCancel c m t * (if c = c₀ ∧ m = m₀ ∧ t = t₀ then 0 else s.cancel c m t))) -
            (∑ a : A, ∑ m ∈ net.arcMat a, par.costFlow a m t * s.fOut a m t) -
            (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, par.costBuy sup m t * s.buy sup m t) -
            (∑ p ∈ net.plants, ∑ r ∈ net.recipes p, par.costProd p r t * s.prod p r t) -
            (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, par.costInv n m t * s.inv n m t)) -
          ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
              (par.priceDem c m t * s.dem c m t - par.costUnmet c m t * s.unmet c m t -
                par.costCancel c m t * s.cancel c m t)) -
            (∑ a : A, ∑ m ∈ net.arcMat a, par.costFlow a m t * s.fOut a m t) -
            (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, par.costBuy sup m t * s.buy sup m t) -
            (∑ p ∈ net.plants, ∑ r ∈ net.recipes p, par.costProd p r t * s.prod p r t) -
            (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, par.costInv n m t * s.inv n m t)) =
          if t = t₀ then par.costCancel c₀ m₀ t₀ else 0 := by
        intro t
        have hcancel_sum :
            (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
              (par.priceDem c m t * s.dem c m t - par.costUnmet c m t * s.unmet c m t -
                par.costCancel c m t * (if c = c₀ ∧ m = m₀ ∧ t = t₀ then 0 else s.cancel c m t))) -
            (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
              (par.priceDem c m t * s.dem c m t - par.costUnmet c m t * s.unmet c m t -
                par.costCancel c m t * s.cancel c m t)) =
            if t = t₀ then par.costCancel c₀ m₀ t₀ else 0 := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [← Finset.sum_sub_distrib]
          by_cases ht : t = t₀
          · subst ht
            rw [ite_eq_left rfl]
            rw [Finset.sum_eq_single c₀]
            · rw [Finset.sum_eq_single m₀]
              · simp [h1]
              · intro m _ hmne; simp [hmne]
              · intro hnot; exact absurd hm₀ hnot
            · intro c _ hcne; refine Finset.sum_eq_zero fun m _ ↦ by simp [hcne]
            · intro hnot; exact absurd hc₀_mem hnot
          · rw [ite_eq_right fun h ↦ absurd h ht]
            refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [ht]
        linarith
      simp_rw [hterm]
      simp
    linarith

/-! ### Global network mass conservation -/

/-- Terminal-node condition: suppliers only emit arcs and customers only receive arcs. -/
def IsTerminalFlowDirection [Fintype A] [DecidableEq N]
    (net : SupplyChainNetwork N A M R) : Prop :=
  (∀ sup : N, net.isSupplier sup → net.inArcs sup = ∅) ∧
  (∀ c : N, net.isCustomer c → net.outArcs c = ∅)

/-- Global multi-period mass conservation theorem: under arc-material consistency, mass-balanced
plant recipes, terminal flow directions, zero initial pre-planned transit flows, and arc transit
conservation, total customer demand delivered across the horizon equals total supplier material
purchased whenever initial and terminal storage inventories match. -/
theorem total_mass_balance [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hcons : IsArcMatConsistent net)
    (hbalR : IsMassBalancedRecipe net)
    (hdir : IsTerminalFlowDirection net)
    (hwb : IsWarehouseBal net s)
    (hpb : IsPlantBal net s)
    (hdb : IsDemandBal net s)
    (hbb : IsBuyBal net s)
    (his : IsInitialState net par s)
    (htr : IsTerminalRecovery net par s)
    (hinit0 : ∀ a : A, ∀ m ∈ net.arcMat a, par.fInInit a m = 0 ∧ par.fOutInit a m = 0)
    (htransit : ∀ a : A, ∀ m ∈ net.arcMat a,
      ∑ t : Fin (T + 1), s.fIn a m t = ∑ t : Fin (T + 1), s.fOut a m t) :
    (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, ∑ t : Fin (T + 1), s.dem c m t) =
      ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, ∑ t : Fin (T + 1), s.buy sup m t := by
  classical
  -- Step 1: for each storage node n and m ∈ M_n, inventory change telescopes over t > 0.
  have hinv_tel : ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        (s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩) = 0 := by
    intro n hn m hm
    have hstep : ∀ k : ℕ, (hk : k < T + 1) →
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ k),
          (s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩) =
        s.inv n m ⟨k, hk⟩ - s.inv n m 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hemp : Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ 0) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [hemp, Finset.sum_empty]
        change (0 : ℝ) = s.inv n m 0 - s.inv n m 0
        ring
      | succ k ih =>
        intro hk
        have hk' : k < T + 1 := Nat.lt_of_succ_lt hk
        let sPrev := Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ k)
        let sCurr := Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ k + 1)
        have hnot : (⟨k + 1, hk⟩ : Fin (T + 1)) ∉ sPrev := by simp [sPrev]
        have hset : sCurr = insert ⟨k + 1, hk⟩ sPrev := by
          ext t; simp only [sCurr, sPrev, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff]; omega
        change ∑ t ∈ sCurr, _ = _
        rw [hset, Finset.sum_insert hnot, ih hk']
        dsimp
        ring
    have hT := hstep T (Nat.lt_succ_self T)
    have hfilt : Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ T) =
        Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Nat.lt_succ_iff.mp t.isLt
      omega
    have hlast : (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1)) = Fin.last T := rfl
    rw [hfilt, hlast] at hT
    rw [hT, htr n hn m hm, his.1 n hn m hm, sub_self]
  -- Step 2: sum over storage nodes and materials.
  have hstorage_zero :
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        ((∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) = 0 := by
    have hpt : ∀ n ∈ net.storageNodes, ∀ m ∈ net.nodeMat n,
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
            (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) +
        (if hp : net.isPlant n then
          ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
            ∑ r ∈ net.recipes n, net.bom r m * s.prod n r t
         else 0) = 0 := by
      intro n hn m hm
      rw [net.mem_storageNodes_iff, net.isStorageNode_iff] at hn
      rcases hn with hp | hw
      · rw [dite_eq_left hp]
        calc
          (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
                (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0))) +
            (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ∑ r ∈ net.recipes n, net.bom r m * s.prod n r t)
              = ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
                  (s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun t ht ↦ ?_
                linarith [hpb n hp m hm t (Finset.mem_filter.mp ht).2]
          _ = 0 := hinv_tel n ((net.isStorageNode_iff n).mpr (Or.inl hp)) m hm
      · have hnp : ¬ net.isPlant n := by
          simp only [SupplyChainNetwork.isPlant_iff, SupplyChainNetwork.isWarehouse_iff] at hw ⊢
          rw [hw]; decide
        rw [dite_eq_right hnp, add_zero]
        calc
          (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
                (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)))
              = ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
                  (s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩) := by
                refine Finset.sum_congr rfl fun t ht ↦ ?_
                linarith [hwb n hw m hm t (Finset.mem_filter.mp ht).2]
          _ = 0 := hinv_tel n ((net.isStorageNode_iff n).mpr (Or.inr hw)) m hm
    have hsum_zero :
        ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
          ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
            ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
              (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) = 0 := by
      have hcombined :
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
                (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) +
            (if hp : net.isPlant n then
              ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
                ∑ r ∈ net.recipes n, net.bom r m * s.prod n r t
             else 0)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ hpt n hn m hm
      have hprod_zero :
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            (if hp : net.isPlant n then
              ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
                ∑ r ∈ net.recipes n, net.bom r m * s.prod n r t
             else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        by_cases hp : net.isPlant n
        · simp only [dite_eq_left hp]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [← Finset.sum_mul, hbalR n hp r hr, zero_mul]
        · simp only [dite_eq_right hp, Finset.sum_const_zero]
      have hsplit_c :
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
                (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) +
            (if hp : net.isPlant n then
              ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
                ∑ r ∈ net.recipes n, net.bom r m * s.prod n r t
             else 0)) =
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
                (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0))) +
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            (if hp : net.isPlant n then
              ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
                ∑ r ∈ net.recipes n, net.bom r m * s.prod n r t
             else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_add_distrib
      linarith
    have hswap : ∀ f : N → M → Fin (T + 1) → ℝ,
        (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
          ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), f n m t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, f n m t := by
      intro f
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
    have hsum1 :
        (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
          ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
            ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
              (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0))) =
        (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
        (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0) := by
      have hinner : ∀ n ∈ net.storageNodes, ∀ m ∈ net.nodeMat n,
          ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
            ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
              (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) =
          (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
            ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
          (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
            ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0) :=
        fun _ _ _ _ ↦ by rw [Finset.sum_sub_distrib]
      have h1 :
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ((∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
                (∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0))) =
          ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ((∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
            (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) :=
        Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ hinner n hn m hm
      have h2 :
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ((∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
            (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0))) =
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
              ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_sub_distrib]
      rw [h1, h2,
        hswap (fun n m t ↦ ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0),
        hswap (fun n m t ↦ ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)]
    rw [hsum1, ← Finset.sum_sub_distrib] at hsum_zero
    exact hsum_zero
  -- Step 3: relate node inflow/outflow sums on storageNodes to customer demand & supplier buy.
  have hflow_in_eq : ∀ t : Fin (T + 1),
      (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) +
      (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t) =
      ∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t := by
    intro t
    have hdem_node : ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t =
        ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
          ∑ a ∈ net.inArcs c, if m ∈ net.arcMat a then s.fOut a m t else 0 := by
      refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      exact hdb c (net.mem_customers_iff.mp hc) m hm t
    rw [hdem_node]
    have hnode_arc : ∀ n : N,
        (∑ m ∈ net.nodeMat n, ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) =
        ∑ a ∈ net.inArcs n, ∑ m ∈ net.arcMat a, s.fOut a m t := by
      intro n
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.sum_ite_mem, Finset.inter_comm]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hm
      have hdst : net.dst a = n := (net.mem_inArcs_iff).mp ha
      rw [← hdst]
      exact (hcons a m hm).2
    have htot := net.sum_inArcs_eq_sum_univ (fun a ↦ ∑ m ∈ net.arcMat a, s.fOut a m t)
    rw [net.sum_node_partition] at htot
    have hsup0 : ∑ sup ∈ net.suppliers, ∑ a ∈ net.inArcs sup,
        ∑ m ∈ net.arcMat a, s.fOut a m t = 0 :=
      Finset.sum_eq_zero fun sup hsup ↦ by
        rw [hdir.1 sup (net.mem_suppliers_iff.mp hsup), Finset.sum_empty]
    rw [hsup0, zero_add, ← net.sum_storageNodes_eq_plants_add_warehouses] at htot
    rw [← htot]
    simp_rw [hnode_arc]
  have hflow_out_eq : ∀ t : Fin (T + 1),
      (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0) +
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t) =
      ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t := by
    intro t
    have hbuy_node : ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t =
        ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup,
          ∑ a ∈ net.outArcs sup, if m ∈ net.arcMat a then s.fIn a m t else 0 := by
      refine Finset.sum_congr rfl fun sup hsup ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      exact hbb sup (net.mem_suppliers_iff.mp hsup) m hm t
    rw [hbuy_node]
    have hnode_arc : ∀ n : N,
        (∑ m ∈ net.nodeMat n, ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0) =
        ∑ a ∈ net.outArcs n, ∑ m ∈ net.arcMat a, s.fIn a m t := by
      intro n
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.sum_ite_mem, Finset.inter_comm]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hm
      have hsrc : net.src a = n := (net.mem_outArcs_iff).mp ha
      rw [← hsrc]
      exact (hcons a m hm).1
    have htot := net.sum_outArcs_eq_sum_univ (fun a ↦ ∑ m ∈ net.arcMat a, s.fIn a m t)
    rw [net.sum_node_partition] at htot
    have hc0 : ∑ c ∈ net.customers, ∑ a ∈ net.outArcs c,
        ∑ m ∈ net.arcMat a, s.fIn a m t = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        rw [hdir.2 c (net.mem_customers_iff.mp hc), Finset.sum_empty]
    rw [add_assoc (∑ sup ∈ net.suppliers, _), ← net.sum_storageNodes_eq_plants_add_warehouses,
      hc0, add_zero] at htot
    rw [← htot]
    simp_rw [hnode_arc]
    rw [add_comm]
  -- Step 4: combine t = 0 and t > 0 with total arc transit conservation.
  have hall_transit :
      (∑ t : Fin (T + 1), ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t) =
      ∑ t : Fin (T + 1), ∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t := by
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ (htransit a m hm)
  have h0_in : ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m 0 = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun m hm ↦ by
      rw [his.2.1 a m hm, (hinit0 a m hm).1]
  have h0_out : ∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m 0 = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun m hm ↦ by
      rw [his.2.2.1 a m hm, (hinit0 a m hm).2]
  have hdem0 : ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m 0 = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    rw [hdb c (net.mem_customers_iff.mp hc) m hm 0]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hma : m ∈ net.arcMat a
    · simp only [hma, ↓reduceIte, his.2.2.1 a m hma, (hinit0 a m hma).2]
    · simp [hma]
  have hbuy0 : ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m 0 = 0 := by
    refine Finset.sum_eq_zero fun sup hsup ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    rw [hbb sup (net.mem_suppliers_iff.mp hsup) m hm 0]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hma : m ∈ net.arcMat a
    · simp only [hma, ↓reduceIte, his.2.1 a m hma, (hinit0 a m hma).1]
    · simp [hma]
  have hsplit_t : ∀ f : Fin (T + 1) → ℝ,
      ∑ t : Fin (T + 1), f t =
        f 0 + ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), f t := by
    intro f
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (T + 1)))
      (fun t : Fin (T + 1) ↦ t = 0) f
    have hzero_set : Finset.univ.filter (fun t : Fin (T + 1) ↦ t = 0) = {(0 : Fin (T + 1))} := by
      ext t; simp
    have hpos_set : Finset.univ.filter (fun t : Fin (T + 1) ↦ ¬ t = 0) =
        Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
      omega
    rw [hzero_set, Finset.sum_singleton, hpos_set] at hsplit
    exact hsplit.symm
  have hdem_swap :
      (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, ∑ t : Fin (T + 1), s.dem c m t) =
      ∑ t : Fin (T + 1), ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  have hbuy_swap :
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, ∑ t : Fin (T + 1), s.buy sup m t) =
      ∑ t : Fin (T + 1), ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sup _ ↦ Finset.sum_comm
  rw [hdem_swap, hbuy_swap]
  have hfilt_diff :
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t) -
          (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        ((∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t) -
          (∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t)) := by
    have hstep_eq : ∀ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t) -
          (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t)) -
        ((∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t) -
          (∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t)) =
        -((∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
          (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
            ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)) := by
      intro t _
      linarith [hflow_in_eq t, hflow_out_eq t]
    have hdiff_zero :
        (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t) -
            (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t))) -
        (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          ((∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t) -
            (∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t))) = 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hstep_eq, Finset.sum_neg_distrib,
        hstorage_zero, neg_zero]
    linarith
  have hpos_arc :
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        ((∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t) -
          (∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := hsplit_t (fun t ↦ ∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t)
    have h2 := hsplit_t (fun t ↦ ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t)
    linarith [hall_transit, h0_in, h0_out]
  rw [hpos_arc] at hfilt_diff
  rw [Finset.sum_sub_distrib] at hfilt_diff
  have h3 := hsplit_t (fun t ↦ ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t)
  have h4 := hsplit_t (fun t ↦ ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t)
  linarith [hdem0, hbuy0]

end BaseConstraints

/-! ### Existence of an optimal base MILP schedule via compactness -/

section Attainment

variable {N A M R : Type*} {T : ℕ}

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isClosed_forall {ι : Sort*} {X : Type*} [TopologicalSpace X] {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  have heq : {x : X | ∀ i, P i x} = ⋂ i, {x : X | P i x} := by ext x; simp
  rw [heq]
  exact isClosed_iInter h

private lemma isClosed_imp {p : Prop} {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (h : p → IsClosed {x | P x}) : IsClosed {x | p → P x} := by
  by_cases hp : p
  · have heq : {x : X | p → P x} = {x | P x} := by ext x; simp [hp]
    rw [heq]; exact h hp
  · have heq : {x : X | p → P x} = Set.univ := by ext x; simp [hp]
    rw [heq]; exact isClosed_univ

/-- Canonical zero-padded representative of a schedule outside active node/arc sets. -/
private noncomputable def zeroOutside (net : SupplyChainNetwork N A M R)
    (s : BaseSchedule N A M R T) : BaseSchedule N A M R T := by
  classical
  exact
    { fIn := fun a m t ↦ if m ∈ net.arcMat a then s.fIn a m t else 0
      fOut := fun a m t ↦ if m ∈ net.arcMat a then s.fOut a m t else 0
      prod := fun p r t ↦ if net.isPlant p ∧ r ∈ net.recipes p then s.prod p r t else 0
      inv := fun n m t ↦ if net.isStorageNode n ∧ m ∈ net.nodeMat n then s.inv n m t else 0
      buy := fun sup m t ↦ if net.isSupplier sup ∧ m ∈ net.nodeMat sup then s.buy sup m t else 0
      dem := fun c m t ↦ if net.isCustomer c ∧ m ∈ net.nodeMat c then s.dem c m t else 0
      unmet := fun c m t ↦ if net.isCustomer c ∧ m ∈ net.nodeMat c then s.unmet c m t else 0
      cancel := fun c m t ↦ if net.isCustomer c ∧ m ∈ net.nodeMat c then s.cancel c m t else 0 }

private lemma isZeroOutside {N A M R : Type*} {T : ℕ}
    (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T) :
    (∀ a m t, m ∉ net.arcMat a → (zeroOutside net s).fIn a m t = 0 ∧
      (zeroOutside net s).fOut a m t = 0) ∧
    (∀ p r t, ¬ (net.isPlant p ∧ r ∈ net.recipes p) → (zeroOutside net s).prod p r t = 0) ∧
    (∀ n m t, ¬ (net.isStorageNode n ∧ m ∈ net.nodeMat n) → (zeroOutside net s).inv n m t = 0) ∧
    (∀ sup m t, ¬ (net.isSupplier sup ∧ m ∈ net.nodeMat sup) →
      (zeroOutside net s).buy sup m t = 0) ∧
    (∀ c m t, ¬ (net.isCustomer c ∧ m ∈ net.nodeMat c) →
      (zeroOutside net s).dem c m t = 0 ∧ (zeroOutside net s).unmet c m t = 0 ∧
        (zeroOutside net s).cancel c m t = 0) := by
  classical
  refine ⟨fun a m t hm ↦ ⟨by simp [zeroOutside, hm], by simp [zeroOutside, hm]⟩,
    fun p r t hp ↦ ?_, fun n m t hn ↦ ?_, fun sup m t hsup ↦ ?_, fun c m t hc ↦ ?_⟩
  · dsimp [zeroOutside]; exact ite_eq_right fun h ↦ absurd h hp
  · dsimp [zeroOutside]; exact ite_eq_right fun h ↦ absurd h hn
  · dsimp [zeroOutside]; exact ite_eq_right fun h ↦ absurd h hsup
  · dsimp [zeroOutside]
    exact ⟨ite_eq_right fun h ↦ absurd h hc, ite_eq_right fun h ↦ absurd h hc,
      ite_eq_right fun h ↦ absurd h hc⟩

private lemma isBaseFeasible_zeroOutside [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    {s : BaseSchedule N A M R T} (hs : IsBaseFeasible net par s) :
    IsBaseFeasible net par (zeroOutside net s) := by
  classical
  rcases hs with ⟨⟨hsd, hwb, hpb, hdb, hbb, his, hum, hvb, hbc⟩, htr, hil⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun a m hm t ht ↦ ?_, fun a m hm t ht ↦ ?_, fun a m hm t ht ↦ ?_⟩
    · simpa [zeroOutside, hm] using hsd.1 a m hm t ht
    · simpa [zeroOutside, hm] using hsd.2.1 a m hm t ht
    · simpa [zeroOutside, hm] using hsd.2.2 a m hm t ht
  · intro w hw m hm t ht
    have hsn : net.isStorageNode w := (net.isStorageNode_iff w).mpr (Or.inr hw)
    have h0 := hwb w hw m hm t ht
    dsimp [zeroOutside]
    simp only [hsn, hm, and_self, ↓reduceIte]
    rw [h0]
    congr 1; · congr 1; · exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
    · exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
  · intro p hp m hm t ht
    have hsn : net.isStorageNode p := (net.isStorageNode_iff p).mpr (Or.inl hp)
    have h0 := hpb p hp m hm t ht
    dsimp [zeroOutside]
    simp only [hsn, hm, and_self, ↓reduceIte]
    rw [h0]
    congr 1
    · congr 1
      · congr 1; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
      · exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
    · exact Finset.sum_congr rfl fun r hr ↦ by
        have hpr : net.isPlant p ∧ r ∈ net.recipes p := ⟨hp, hr⟩
        rw [ite_eq_left hpr]
  · intro c hc m hm t
    dsimp [zeroOutside]
    simp only [hc, hm, and_self, ↓reduceIte]
    rw [hdb c hc m hm t]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
  · intro sup hsup m hm t
    dsimp [zeroOutside]
    simp only [hsup, hm, and_self, ↓reduceIte]
    rw [hbb sup hsup m hm t]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
  · refine ⟨fun n hn m hm ↦ ?_, fun a m hm ↦ ?_, fun a m hm ↦ ?_, fun p hp r hr ↦ ?_,
      fun c hc m hm ↦ ?_, fun sup hsup m hm ↦ ?_⟩
    · dsimp [zeroOutside]; simp only [hn, hm, and_self, ↓reduceIte]; exact his.1 n hn m hm
    · simpa [zeroOutside, hm] using his.2.1 a m hm
    · simpa [zeroOutside, hm] using his.2.2.1 a m hm
    · dsimp [zeroOutside]; simp only [hp, hr, and_self, ↓reduceIte]
      exact his.2.2.2.1 p hp r hr
    · dsimp [zeroOutside]; simp only [hc, hm, and_self, ↓reduceIte]
      exact his.2.2.2.2.1 c hc m hm
    · dsimp [zeroOutside]; simp only [hsup, hm, and_self, ↓reduceIte]
      exact his.2.2.2.2.2 sup hsup m hm
  · intro c hc m hm t
    have h0 := hum c hc m hm t
    dsimp [zeroOutside]
    simp only [hc, hm, and_self, ↓reduceIte]
    by_cases ht : 0 < t.val
    · simp only [prevUnmet, ht, ↓reduceDIte, hc, hm, and_self, ↓reduceIte] at h0 ⊢
      exact h0
    · simpa [prevUnmet, ht] using h0
  · refine ⟨fun a m hm t ↦ by simpa [zeroOutside, hm] using hvb.1 a m hm t,
      fun a m hm t ↦ by simpa [zeroOutside, hm] using hvb.2.1 a m hm t,
      fun n hn m hm t ↦ ?_, fun p hp r hr t ↦ ?_, fun c hc m hm t ↦ ?_,
      fun sup hsup m hm t ↦ ?_, fun c hc m hm t ↦ ?_⟩
    · dsimp [zeroOutside]; simp only [hn, hm, and_self, ↓reduceIte]; exact hvb.2.2.1 n hn m hm t
    · dsimp [zeroOutside]; simp only [hp, hr, and_self, ↓reduceIte]
      exact hvb.2.2.2.1 p hp r hr t
    · dsimp [zeroOutside]; simp only [hc, hm, and_self, ↓reduceIte]
      exact hvb.2.2.2.2.1 c hc m hm t
    · dsimp [zeroOutside]; simp only [hsup, hm, and_self, ↓reduceIte]
      exact hvb.2.2.2.2.2.1 sup hsup m hm t
    · dsimp [zeroOutside]; simp only [hc, hm, and_self, ↓reduceIte]
      exact hvb.2.2.2.2.2.2 c hc m hm t
  · intro c hc m hm t
    dsimp [zeroOutside]; simp only [hc, hm, and_self, ↓reduceIte]; exact hbc c hc m hm t
  · intro n hn m hm
    dsimp [zeroOutside]; simp only [hn, hm, and_self, ↓reduceIte]; exact htr n hn m hm
  · intro n hn m hm t
    dsimp [zeroOutside]; simp only [hn, hm, and_self, ↓reduceIte]; exact hil n hn m hm t

private lemma baseProfit_zeroOutside [Fintype N] [Fintype A]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) :
    baseProfit net par (zeroOutside net s) = baseProfit net par s := by
  classical
  dsimp [baseProfit, zeroOutside]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          have hcr : net.isCustomer c := net.mem_customers_iff.mp hc
          simp only [hcr, hm, and_self, ↓reduceIte]
        · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          simp only [hm, ↓reduceIte]
      · refine Finset.sum_congr rfl fun sup hsup ↦ Finset.sum_congr rfl fun m hm ↦ ?_
        have hsr : net.isSupplier sup := net.mem_suppliers_iff.mp hsup
        simp only [hsr, hm, and_self, ↓reduceIte]
    · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hpr : net.isPlant p := net.mem_plants_iff.mp hp
      simp only [hpr, hr, and_self, ↓reduceIte]
  · refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    have hsn : net.isStorageNode n := net.mem_storageNodes_iff.mp hn
    simp only [hsn, hm, and_self, ↓reduceIte]

/-- Flattened finite-dimensional Euclidean coordinate representation of `BaseSchedule`. -/
private abbrev ScheduleVec (N A M R : Type*) (T : ℕ) :=
  (A → M → Fin (T + 1) → ℝ) ×
  (A → M → Fin (T + 1) → ℝ) ×
  (N → R → Fin (T + 1) → ℝ) ×
  (N → M → Fin (T + 1) → ℝ) ×
  (N → M → Fin (T + 1) → ℝ) ×
  (N → M → Fin (T + 1) → ℝ) ×
  (N → M → Fin (T + 1) → ℝ) ×
  (N → M → Fin (T + 1) → ℝ)

private def scheduleEquiv (N A M R : Type*) (T : ℕ) :
    BaseSchedule N A M R T ≃ ScheduleVec N A M R T where
  toFun s := (s.fIn, s.fOut, s.prod, s.inv, s.buy, s.dem, s.unmet, s.cancel)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1,
    v.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attainment of global MILP optimality for the base model: whenever the feasible region is
nonempty on a finite supply chain network and finite horizon, there exists a globally optimal
schedule. -/
theorem exists_isBaseOptimal_of_feasible [Fintype N] [Fintype A] [Finite M] [Finite R]
    [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T)
    (hne : ∃ s₀ : BaseSchedule N A M R T, IsBaseFeasible net par s₀) :
    ∃ sStar : BaseSchedule N A M R T, IsBaseOptimal net par sStar := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite R
  let e := scheduleEquiv N A M R T
  let objVec : ScheduleVec N A M R T → ℝ := fun v ↦ baseProfit net par (e.symm v)
  let Z : Set (ScheduleVec N A M R T) :=
    {v |
      (∀ a m t, m ∉ net.arcMat a → v.1 a m t = 0 ∧ v.2.1 a m t = 0) ∧
      (∀ p r t, ¬ (net.isPlant p ∧ r ∈ net.recipes p) → v.2.2.1 p r t = 0) ∧
      (∀ n m t, ¬ (net.isStorageNode n ∧ m ∈ net.nodeMat n) → v.2.2.2.1 n m t = 0) ∧
      (∀ sup m t, ¬ (net.isSupplier sup ∧ m ∈ net.nodeMat sup) → v.2.2.2.2.1 sup m t = 0) ∧
      (∀ c m t, ¬ (net.isCustomer c ∧ m ∈ net.nodeMat c) →
        v.2.2.2.2.2.1 c m t = 0 ∧ v.2.2.2.2.2.2.1 c m t = 0 ∧ v.2.2.2.2.2.2.2 c m t = 0)}
  let F : Set (ScheduleVec N A M R T) := {v | IsBaseFeasible net par (e.symm v)} ∩ Z
  -- First show `F` is contained in a compact product box.
  let B : Set (ScheduleVec N A M R T) :=
    (Set.pi Set.univ fun a ↦ Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦
      Set.Icc (0 : ℝ) (max 0 (par.flowUpper a m t))) ×ˢ
    (Set.pi Set.univ fun a ↦ Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦
      Set.Icc (0 : ℝ) (max 0 (par.flowUpper a m t))) ×ˢ
    (Set.pi Set.univ fun p ↦ Set.pi Set.univ fun r ↦ Set.pi Set.univ fun t ↦
      Set.Icc (0 : ℝ) (max 0 (par.prodUpper p r t))) ×ˢ
    (Set.pi Set.univ fun n ↦ Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦
      Set.Icc (0 : ℝ) (max 0 (par.invUpper n m t))) ×ˢ
    (Set.pi Set.univ fun sup ↦ Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦
      Set.Icc (0 : ℝ) (max 0 (par.buyUpper sup m t))) ×ˢ
    (Set.pi Set.univ fun c ↦ Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦
      Set.Icc (0 : ℝ) (max 0 (par.demUpper c m t))) ×ˢ
    (Set.pi Set.univ fun c ↦ Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦
      Set.Icc (0 : ℝ) (max 0 (par.unmetUpper c m t))) ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦
      Set.Icc (0 : ℝ) 1)
  have hB_compact : IsCompact B := by
    refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    refine IsCompact.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hFB : F ⊆ B := by
    rintro v ⟨hfeas, hz⟩
    have hvb := hfeas.1.2.2.2.2.2.2.2.1
    have hbc := hfeas.1.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a _ m _ t _
      by_cases hm : m ∈ net.arcMat a
      · have hb := hvb.1 a m hm t
        exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
      · have h0 := (hz.1 a m t hm).1
        rw [h0]; exact ⟨le_rfl, le_max_left _ _⟩
    · intro a _ m _ t _
      by_cases hm : m ∈ net.arcMat a
      · have hb := hvb.2.1 a m hm t
        exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
      · have h0 := (hz.1 a m t hm).2
        rw [h0]; exact ⟨le_rfl, le_max_left _ _⟩
    · intro p _ r _ t _
      by_cases hp : net.isPlant p ∧ r ∈ net.recipes p
      · have hb := hvb.2.2.2.1 p hp.1 r hp.2 t
        exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
      · have h0 := hz.2.1 p r t hp
        rw [h0]; exact ⟨le_rfl, le_max_left _ _⟩
    · intro n _ m _ t _
      by_cases hn : net.isStorageNode n ∧ m ∈ net.nodeMat n
      · have hb := hvb.2.2.1 n hn.1 m hn.2 t
        exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
      · have h0 := hz.2.2.1 n m t hn
        rw [h0]; exact ⟨le_rfl, le_max_left _ _⟩
    · intro sup _ m _ t _
      by_cases hs : net.isSupplier sup ∧ m ∈ net.nodeMat sup
      · have hb := hvb.2.2.2.2.2.1 sup hs.1 m hs.2 t
        exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
      · have h0 := hz.2.2.2.1 sup m t hs
        rw [h0]; exact ⟨le_rfl, le_max_left _ _⟩
    · intro c _ m _ t _
      by_cases hc : net.isCustomer c ∧ m ∈ net.nodeMat c
      · have hb := hvb.2.2.2.2.1 c hc.1 m hc.2 t
        exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
      · have h0 := (hz.2.2.2.2 c m t hc).1
        rw [h0]; exact ⟨le_rfl, le_max_left _ _⟩
    · intro c _ m _ t _
      by_cases hc : net.isCustomer c ∧ m ∈ net.nodeMat c
      · have hb := hvb.2.2.2.2.2.2 c hc.1 m hc.2 t
        exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
      · have h0 := (hz.2.2.2.2 c m t hc).2.1
        rw [h0]; exact ⟨le_rfl, le_max_left _ _⟩
    · intro c _ m _ t _
      by_cases hc : net.isCustomer c ∧ m ∈ net.nodeMat c
      · have hb := hbc c hc.1 m hc.2 t
        exact ⟨hb.nonneg, hb.le_one⟩
      · have h0 := (hz.2.2.2.2 c m t hc).2.2
        rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  -- Next prove `F` is closed by writing every constraint as closed equalities / inequalities.
  have hc1 : ∀ a m t, Continuous (fun v : ScheduleVec N A M R T ↦ v.1 a m t) := fun a m t ↦
    (continuous_apply t).comp ((continuous_apply m).comp ((continuous_apply a).comp continuous_fst))
  have hc2 : ∀ a m t, Continuous (fun v : ScheduleVec N A M R T ↦ v.2.1 a m t) := fun a m t ↦
    (continuous_apply t).comp ((continuous_apply m).comp
      ((continuous_apply a).comp (continuous_fst.comp continuous_snd)))
  have hc3 : ∀ p r t, Continuous (fun v : ScheduleVec N A M R T ↦ v.2.2.1 p r t) := fun p r t ↦
    (continuous_apply t).comp ((continuous_apply r).comp ((continuous_apply p).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hc4 : ∀ n m t, Continuous (fun v : ScheduleVec N A M R T ↦ v.2.2.2.1 n m t) := fun n m t ↦
    (continuous_apply t).comp ((continuous_apply m).comp ((continuous_apply n).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have hc5 : ∀ sup m t, Continuous (fun v : ScheduleVec N A M R T ↦ v.2.2.2.2.1 sup m t) :=
    fun sup m t ↦ (continuous_apply t).comp ((continuous_apply m).comp ((continuous_apply sup).comp
      (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  have hc6 : ∀ c m t, Continuous (fun v : ScheduleVec N A M R T ↦ v.2.2.2.2.2.1 c m t) :=
    fun c m t ↦ (continuous_apply t).comp ((continuous_apply m).comp ((continuous_apply c).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
  have hc7 : ∀ c m t, Continuous (fun v : ScheduleVec N A M R T ↦ v.2.2.2.2.2.2.1 c m t) :=
    fun c m t ↦ (continuous_apply t).comp ((continuous_apply m).comp ((continuous_apply c).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))))))
  have hc8 : ∀ c m t, Continuous (fun v : ScheduleVec N A M R T ↦ v.2.2.2.2.2.2.2 c m t) :=
    fun c m t ↦ (continuous_apply t).comp ((continuous_apply m).comp ((continuous_apply c).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))))))
  have hF_closed : IsClosed F := by
    refine IsClosed.inter ?_ ?_
    · -- Closedness of `IsBaseFeasible`
      refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
      · refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
          (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))))))
        · -- IsShipDelay
          refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
          · refine isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_imp fun _ ↦
              isClosed_forall fun t ↦ isClosed_forall fun h ↦ ?_
            exact isClosed_eq (hc1 a m t)
              (hc2 a m ⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le h⟩)
          · exact isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_imp fun _ ↦
              isClosed_forall fun t ↦ isClosed_imp fun _ ↦ isClosed_eq (hc1 a m t) continuous_const
          · exact isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_imp fun _ ↦
              isClosed_forall fun t ↦ isClosed_imp fun _ ↦ isClosed_eq (hc2 a m t) continuous_const
        · -- IsWarehouseBal
          refine isClosed_forall fun w ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
            isClosed_imp fun _ ↦ isClosed_forall fun t ↦ isClosed_forall fun ht ↦ ?_
          refine isClosed_eq (hc4 w m t)
            (Continuous.sub (Continuous.add (hc4 w m ⟨t.val - 1, by omega⟩) ?_) ?_)
          · refine continuous_finset_sum_real _ fun a _ ↦ ?_
            split_ifs
            · exact hc2 a m t
            · exact continuous_const
          · refine continuous_finset_sum_real _ fun a _ ↦ ?_
            split_ifs
            · exact hc1 a m t
            · exact continuous_const
        · -- IsPlantBal
          refine isClosed_forall fun p ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
            isClosed_imp fun _ ↦ isClosed_forall fun t ↦ isClosed_forall fun ht ↦ ?_
          refine isClosed_eq (hc4 p m t) (Continuous.add
            (Continuous.sub (Continuous.add (hc4 p m ⟨t.val - 1, by omega⟩) ?_) ?_) ?_)
          · refine continuous_finset_sum_real _ fun a _ ↦ ?_
            split_ifs
            · exact hc2 a m t
            · exact continuous_const
          · refine continuous_finset_sum_real _ fun a _ ↦ ?_
            split_ifs
            · exact hc1 a m t
            · exact continuous_const
          · exact continuous_finset_sum_real _ fun r _ ↦ continuous_const.mul (hc3 p r t)
        · -- IsDemandBal
          refine isClosed_forall fun c ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
            isClosed_imp fun _ ↦ isClosed_forall fun t ↦ isClosed_eq (hc6 c m t) ?_
          refine continuous_finset_sum_real _ fun a _ ↦ ?_
          split_ifs
          · exact hc2 a m t
          · exact continuous_const
        · -- IsBuyBal
          refine isClosed_forall fun sup ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
            isClosed_imp fun _ ↦ isClosed_forall fun t ↦ isClosed_eq (hc5 sup m t) ?_
          refine continuous_finset_sum_real _ fun a _ ↦ ?_
          split_ifs
          · exact hc1 a m t
          · exact continuous_const
        · -- IsInitialState
          refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
            (IsClosed.and ?_ (IsClosed.and ?_ ?_))))
          · exact isClosed_forall fun n ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
              isClosed_imp fun _ ↦ isClosed_eq (hc4 n m 0) continuous_const
          · exact isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_imp fun _ ↦
              isClosed_eq (hc1 a m 0) continuous_const
          · exact isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_imp fun _ ↦
              isClosed_eq (hc2 a m 0) continuous_const
          · exact isClosed_forall fun p ↦ isClosed_imp fun _ ↦ isClosed_forall fun r ↦
              isClosed_imp fun _ ↦ isClosed_eq (hc3 p r 0) continuous_const
          · exact isClosed_forall fun c ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
              isClosed_imp fun _ ↦ isClosed_eq (hc6 c m 0) continuous_const
          · exact isClosed_forall fun sup ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
              isClosed_imp fun _ ↦ isClosed_eq (hc5 sup m 0) continuous_const
        · -- IsUnmetMilp
          refine isClosed_forall fun c ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
            isClosed_imp fun _ ↦ isClosed_forall fun t ↦ isClosed_eq (hc7 c m t) ?_
          refine Continuous.add (Continuous.sub ?_ (hc6 c m t))
            (continuous_const.mul (continuous_const.sub (hc8 c m t)))
          by_cases ht : 0 < t.val
          · have hcont : Continuous fun v : ScheduleVec N A M R T ↦
                prevUnmet par (e.symm v) c m t := by
              have hfun : (fun v : ScheduleVec N A M R T ↦ prevUnmet par (e.symm v) c m t) =
                  fun v ↦ v.2.2.2.2.2.2.1 c m ⟨t.val - 1, by omega⟩ := by
                funext v; simp [prevUnmet, ht, e, scheduleEquiv]
              rw [hfun]
              exact hc7 c m ⟨t.val - 1, by omega⟩
            exact hcont
          · have hcont : Continuous fun v : ScheduleVec N A M R T ↦
                prevUnmet par (e.symm v) c m t := by
              have hfun : (fun v : ScheduleVec N A M R T ↦ prevUnmet par (e.symm v) c m t) =
                  fun _ ↦ par.unmetPrevInit c m := by
                funext v; simp [prevUnmet, ht]
              rw [hfun]
              exact continuous_const
            exact hcont
        · -- IsVarBounds
          refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
            (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))))
          · exact isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_imp fun _ ↦
              isClosed_forall fun t ↦ (isClosed_le continuous_const (hc1 a m t)).and
                (isClosed_le (hc1 a m t) continuous_const)
          · exact isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_imp fun _ ↦
              isClosed_forall fun t ↦ (isClosed_le continuous_const (hc2 a m t)).and
                (isClosed_le (hc2 a m t) continuous_const)
          · exact isClosed_forall fun n ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
              isClosed_imp fun _ ↦ isClosed_forall fun t ↦
                (isClosed_le continuous_const (hc4 n m t)).and
                  (isClosed_le (hc4 n m t) continuous_const)
          · exact isClosed_forall fun p ↦ isClosed_imp fun _ ↦ isClosed_forall fun r ↦
              isClosed_imp fun _ ↦ isClosed_forall fun t ↦
                (isClosed_le continuous_const (hc3 p r t)).and
                  (isClosed_le (hc3 p r t) continuous_const)
          · exact isClosed_forall fun c ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
              isClosed_imp fun _ ↦ isClosed_forall fun t ↦
                (isClosed_le continuous_const (hc6 c m t)).and
                  (isClosed_le (hc6 c m t) continuous_const)
          · exact isClosed_forall fun sup ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
              isClosed_imp fun _ ↦ isClosed_forall fun t ↦
                (isClosed_le continuous_const (hc5 sup m t)).and
                  (isClosed_le (hc5 sup m t) continuous_const)
          · exact isClosed_forall fun c ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
              isClosed_imp fun _ ↦ isClosed_forall fun t ↦
                (isClosed_le continuous_const (hc7 c m t)).and
                  (isClosed_le (hc7 c m t) continuous_const)
        · -- IsBinaryCancel
          refine isClosed_forall fun c ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
            isClosed_imp fun _ ↦ isClosed_forall fun t ↦ ?_
          have hset : {v : ScheduleVec N A M R T | Optimization.IsBinary (v.2.2.2.2.2.2.2 c m t)} =
              {v | v.2.2.2.2.2.2.2 c m t = 0} ∪ {v | v.2.2.2.2.2.2.2 c m t = 1} := by
            ext v; simp [Optimization.isBinary_iff]
          change IsClosed
            {v : ScheduleVec N A M R T | Optimization.IsBinary (v.2.2.2.2.2.2.2 c m t)}
          rw [hset]
          exact IsClosed.union (isClosed_eq (hc8 c m t) continuous_const)
            (isClosed_eq (hc8 c m t) continuous_const)
      · exact isClosed_forall fun n ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
          isClosed_imp fun _ ↦ isClosed_eq (hc4 n m (Fin.last T)) continuous_const
      · exact isClosed_forall fun n ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
          isClosed_imp fun _ ↦ isClosed_forall fun t ↦
            isClosed_le continuous_const (hc4 n m t)
    · -- Closedness of Z
      refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))
      · exact isClosed_forall fun a ↦ isClosed_forall fun m ↦ isClosed_forall fun t ↦
          isClosed_imp fun _ ↦ (isClosed_eq (hc1 a m t) continuous_const).and
            (isClosed_eq (hc2 a m t) continuous_const)
      · exact isClosed_forall fun p ↦ isClosed_forall fun r ↦ isClosed_forall fun t ↦
          isClosed_imp fun _ ↦ isClosed_eq (hc3 p r t) continuous_const
      · exact isClosed_forall fun n ↦ isClosed_forall fun m ↦ isClosed_forall fun t ↦
          isClosed_imp fun _ ↦ isClosed_eq (hc4 n m t) continuous_const
      · exact isClosed_forall fun sup ↦ isClosed_forall fun m ↦ isClosed_forall fun t ↦
          isClosed_imp fun _ ↦ isClosed_eq (hc5 sup m t) continuous_const
      · exact isClosed_forall fun c ↦ isClosed_forall fun m ↦ isClosed_forall fun t ↦
          isClosed_imp fun _ ↦ (isClosed_eq (hc6 c m t) continuous_const).and
            ((isClosed_eq (hc7 c m t) continuous_const).and
              (isClosed_eq (hc8 c m t) continuous_const))
  have hF_compact : IsCompact F := hB_compact.of_isClosed_subset hF_closed hFB
  have hobj_cont : Continuous objVec := by
    refine continuous_finset_sum_real _ fun t _ ↦ ?_
    refine Continuous.sub (Continuous.sub (Continuous.sub (Continuous.sub ?_ ?_) ?_) ?_) ?_
    · refine continuous_finset_sum_real _ fun c _ ↦ continuous_finset_sum_real _ fun m _ ↦ ?_
      exact Continuous.sub (Continuous.sub (continuous_const.mul (hc6 c m t))
        (continuous_const.mul (hc7 c m t))) (continuous_const.mul (hc8 c m t))
    · refine continuous_finset_sum_real _ fun a _ ↦ continuous_finset_sum_real _ fun m _ ↦
        continuous_const.mul (hc2 a m t)
    · refine continuous_finset_sum_real _ fun sup _ ↦ continuous_finset_sum_real _ fun m _ ↦
        continuous_const.mul (hc5 sup m t)
    · refine continuous_finset_sum_real _ fun p _ ↦ continuous_finset_sum_real _ fun r _ ↦
        continuous_const.mul (hc3 p r t)
    · refine continuous_finset_sum_real _ fun n _ ↦ continuous_finset_sum_real _ fun m _ ↦
        continuous_const.mul (hc4 n m t)
  obtain ⟨s₀, hs₀⟩ := hne
  have hF_ne : F.Nonempty :=
    ⟨e (zeroOutside net s₀), isBaseFeasible_zeroOutside net par hs₀, isZeroOutside net s₀⟩
  obtain ⟨vStar, hvStarF, hvStarMax⟩ := hF_compact.exists_isMaxOn hF_ne hobj_cont.continuousOn
  refine ⟨e.symm vStar, hvStarF.1, fun s' hs' ↦ ?_⟩
  have hv' : e (zeroOutside net s') ∈ F :=
    ⟨isBaseFeasible_zeroOutside net par hs', isZeroOutside net s'⟩
  have hle := hvStarMax hv'
  dsimp [objVec] at hle
  rw [Equiv.symm_apply_apply, baseProfit_zeroOutside] at hle
  exact hle

end Attainment

end Papers.arxiv_2412_08046
