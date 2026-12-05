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

public import Papers.arxiv_2412_08046.BaseModel
public import PaperLib.Optimization.PiecewiseLinear.SymmetricEpigraph
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Modeling Extensions and the 48-Model Reactive Operation Family

Formalizes all five modeling extensions of `arXiv:2412.08046v1` Section 3.6 and their
48-combination family studied in Section 6.2:

- **Production Across Time Periods (PATP, `\eqref{eq:production_delays}`,
  `\eqref{eq:plant_bal_delays}`)**: `IsProdDelay`, generalized arrival-sum `IsProdDelayRepaired`,
  `IsPlantBalDelay`, reduction to `IsPlantBal` when `τ^P = 0`, and global mass conservation.
- **Fixed Transportation Cost and Minimum Shipment (FTC, `\eqref{eq:fixed_disjunction}`,
  `\eqref{eq:fixed_mip}`, `\eqref{eq:fixed_cost_term}`)**: `IsFixedFlowDisjunctive`,
  `IsFixedFlowMilp`, equivalence under `x = boolIndicator X`, and `fixedTransportCost`.
- **Service Level Agreements (SLA, `\eqref{eq:sla1_disjunction}`–`\eqref{eq:sla_reformulations}`)**:
  `IsSlaSingleDisjunctive` ↔ `IsSlaSingleMilp`, `IsSlaWindowDisjunctive`, verbatim
  `IsSlaWindowMilp`, and repaired `IsSlaWindowMilpRepaired` ↔ `IsSlaWindowDisjunctive`.
- **Final Inventory Deviation (FID, `\eqref{eq:deviation_abs}`–`\eqref{eq:deviation_obj}`)**:
  `IsFidDeviation` via `Optimization.IsSymmLinearEpigraph`, equivalence to `|I^0 - I_T| ≤ Dev`,
  KKT exactness via `Optimization.IsSymmLinearEpigraphKKT.eq_linearAbs_of_pos`, and extension from
  core base schedules.
- **Negative Inventory Deviation (NID, `\eqref{eq:invdev_disjunction}`–`\eqref{eq:underpass_obj}`)**
  : `IsNegInvDisjunctive` ↔ `IsNegInvMilp` (reflected displaced ReLU MILP), exact `min` formula,
  and `totalNegDeviation`.
- **Unified 48-model family**: `SlaMode`, `ExtensionFlags`
  (`Fintype.card ExtensionFlags = 48`), `IsExtFeasible`, `IsExtLPRelaxFeasible`, `extProfit`,
  `IsExtOptimal`, embedding of `IsBaseFeasible`, LP relaxation bound, extension comparisons, and
  global optimality attainment via compactness.

## Source correspondence

- `sections/extensions.tex`: Equations `\eqref{eq:production_delays}`
  through `\eqref{eq:underpass_obj}`.
- `sections/results.tex`: Section 6.2,
  48-model factorial family.

## Formalization Notes

- Under time-varying production durations `τ^P_{prt}`, `\eqref{eq:production_delays}` can lose mass
  conservation just like shipping delays; `IsProdDelayRepaired` gives the exact arrival-sum form.
- For time-window SLAs (`\tau^{SLA}_{mst} > 0`), `\eqref{eq:sla2_reformulation}` forces the whole
  window sum to vanish when `w_{mst} = 0`, whereas `\eqref{eq:sla2_disjunction}` only disables
  `B_{mst} = 0`; `IsSlaWindowMilpRepaired` corrects the reformulation.
-/

@[expose] public section

namespace Papers.arxiv_2412_08046
section ExtensionCarriers
/-- Additional parameters for the five modeling extensions: PATP recipe durations `τ^P_{prt}`,
FTC minimum shipment bounds `F^L_{mat}` and fixed shipping costs `λ^{Ffix}_{mat}`, SLA minimum
purchase quantities `B^{SLA}_{mst}` and contract windows `τ^{SLA}_{mst}`, FID terminal deviation
penalties `λ^{Dev}_{mn}`, and NID threshold violation penalties `λ^K_{mnt}`. -/
structure ExtParams (N A M R : Type*) (T : ℕ) where
  /-- Production execution duration `τ^P_{prt}` when starting recipe `r` at plant `p` at `t`. -/
  prodDelay : N → R → Fin (T + 1) → ℕ
  /-- Minimum shipping quantity `F^L_{mat}` when arc flow is active. -/
  flowLower : A → M → Fin (T + 1) → ℝ
  /-- Fixed transportation cost `λ^{Ffix}_{mat}` incurred when `x_{mat} = 1`. -/
  costFlowFix : A → M → Fin (T + 1) → ℝ
  /-- Minimum SLA purchase quantity `B^{SLA}_{mst}`. -/
  buySla : N → M → Fin (T + 1) → ℝ
  /-- SLA time-window duration `τ^{SLA}_{mst}`. -/
  slaWindow : N → M → Fin (T + 1) → ℕ
  /-- Terminal inventory deviation penalty `λ^{Dev}_{mn}`. -/
  costDev : N → M → ℝ
  /-- Negative inventory deviation penalty `λ^K_{mnt}` (applied to nonpositive `K_{mnt}`). -/
  costNegDev : N → M → Fin (T + 1) → ℝ
/-- Additional continuous and binary decision variables for the five modeling extensions. -/
@[ext] structure ExtSchedule (N A M R : Type*) (T : ℕ) where
  /-- Recipe production quantity `P^{In}_{prt}` initiated at plant `p` at period `t`. -/
  pIn : N → R → Fin (T + 1) → ℝ
  /-- Recipe production quantity `P^{Out}_{prt}` completed at plant `p` at period `t`. -/
  pOut : N → R → Fin (T + 1) → ℝ
  /-- Binary flow activation indicator `x_{mat} ∈ {0, 1}` for FTC. -/
  flowActive : A → M → Fin (T + 1) → ℝ
  /-- Binary SLA execution indicator `w_{mst} ∈ {0, 1}`. -/
  slaActive : N → M → Fin (T + 1) → ℝ
  /-- Epigraph variable `Deviation_{mn}` bounding `|I^0_{mn} - I_{mnT}|` for FID. -/
  dev : N → M → ℝ
  /-- Negative inventory deviation `K_{mnt} ≤ 0` below `I^L_{mnt}` for NID. -/
  negDev : N → M → Fin (T + 1) → ℝ
  /-- Binary violation indicator `z_{mnt} ∈ {0, 1}` for NID. -/
  negDevActive : N → M → Fin (T + 1) → ℝ
end ExtensionCarriers
/-! ### Production Across Time Periods (PATP) -/
section PatpExtension
variable {N A M R : Type*} {T : ℕ}
/-- Production lead-time coupling and horizon-boundary disabling constraints for PATP. -/
def IsProdDelay (net : SupplyChainNetwork N A M R) (ep : ExtParams N A M R T)
    (es : ExtSchedule N A M R T) : Prop :=
  (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
    ∀ h : t.val + ep.prodDelay p r t ≤ T,
      es.pIn p r t = es.pOut p r ⟨t.val + ep.prodDelay p r t, Nat.lt_succ_of_le h⟩) ∧
  (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
    T < t.val + ep.prodDelay p r t → es.pIn p r t = 0) ∧
  (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
    t.val < ep.prodDelay p r t → es.pOut p r t = 0)
/-- Arrival-sum production delay balance supporting time-varying durations `τ^P_{prt}`. -/
def IsProdDelayRepaired (net : SupplyChainNetwork N A M R) (ep : ExtParams N A M R T)
    (es : ExtSchedule N A M R T) : Prop :=
  (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
    T < t.val + ep.prodDelay p r t → es.pIn p r t = 0) ∧
  (∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ u : Fin (T + 1),
    es.pOut p r u =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + ep.prodDelay p r t = u.val),
        es.pIn p r t)
/-- For time-invariant delays `τ^P_{prt} = τ`, `IsProdDelay` and `IsProdDelayRepaired` agree. -/
theorem isProdDelay_iff_isProdDelayRepaired_of_const (net : SupplyChainNetwork N A M R)
    (ep : ExtParams N A M R T) (es : ExtSchedule N A M R T)
    (hconst : ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p,
      ∃ τ : ℕ, ∀ t : Fin (T + 1), ep.prodDelay p r t = τ) :
    IsProdDelay net ep es ↔ IsProdDelayRepaired net ep es := by
  classical
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨h2, fun p hp r hr u ↦ ?_⟩; obtain ⟨τ, hτ⟩ := hconst p hp r hr
    by_cases hu : u.val < τ
    · rw [show Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + ep.prodDelay p r t = u.val) = ∅
          from by ext t; simp [hτ t]; omega, Finset.sum_empty]
      exact h3 p hp r hr u (by rw [hτ u]; exact hu)
    · let t₀ : Fin (T + 1) := ⟨u.val - τ, by omega⟩
      have hbd : t₀.val + ep.prodDelay p r t₀ ≤ T := by rw [hτ t₀]; dsimp [t₀]; omega
      rw [show Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + ep.prodDelay p r t = u.val) = {t₀}
          from by ext t; simp [Fin.ext_iff, hτ t, t₀]; omega, Finset.sum_singleton,
        ← show (⟨t₀.val + ep.prodDelay p r t₀, Nat.lt_succ_of_le hbd⟩ : Fin (T + 1)) = u from
          Fin.ext (by dsimp [t₀]; rw [hτ t₀]; omega), h1 p hp r hr t₀ hbd]
  · rintro ⟨h2, hsum⟩; refine ⟨fun p hp r hr t ht ↦ ?_, h2, fun p hp r hr t ht ↦ ?_⟩
    · obtain ⟨τ, hτ⟩ := hconst p hp r hr
      have hu := hsum p hp r hr ⟨t.val + ep.prodDelay p r t, Nat.lt_succ_of_le ht⟩
      rw [show Finset.univ.filter (fun t' : Fin (T + 1) ↦ t'.val + ep.prodDelay p r t' =
            t.val + ep.prodDelay p r t) = {t} from by
          ext t'; simp [Fin.ext_iff, hτ t', hτ t], Finset.sum_singleton] at hu
      exact hu.symm
    · obtain ⟨τ, hτ⟩ := hconst p hp r hr; have hu := hsum p hp r hr t
      rw [show Finset.univ.filter (fun t' : Fin (T + 1) ↦ t'.val + ep.prodDelay p r t' = t.val) =
          ∅ from by ext t'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; rw [hτ t']; rw [hτ t] at ht; omega,
        Finset.sum_empty] at hu; exact hu
/-- Under `IsProdDelayRepaired`, total initiated production equals total completed production. -/
theorem sum_pIn_eq_sum_pOut_of_repaired {net : SupplyChainNetwork N A M R}
    {ep : ExtParams N A M R T} {es : ExtSchedule N A M R T}
    (hs : IsProdDelayRepaired net ep es) {p : N} (hp : net.isPlant p) {r : R}
    (hr : r ∈ net.recipes p) :
    ∑ t : Fin (T + 1), es.pIn p r t = ∑ u : Fin (T + 1), es.pOut p r u := by
  classical
  have hL : ∑ t : Fin (T + 1), es.pIn p r t = ∑ t ∈ Finset.univ.filter
      (fun t : Fin (T + 1) ↦ t.val + ep.prodDelay p r t ≤ T), es.pIn p r t := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (T + 1)))
        (fun t : Fin (T + 1) ↦ t.val + ep.prodDelay p r t ≤ T),
      Finset.sum_eq_zero (fun t ht ↦
        hs.1 p hp r hr t (Nat.lt_of_not_le (Finset.mem_filter.mp ht).2)), add_zero]
  rw [hL, Finset.sum_congr rfl fun u _ ↦ hs.2 p hp r hr u]; symm
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun t : Fin (T + 1) ↦ t.val + ep.prodDelay p r t ≤ T))
    (t := (Finset.univ : Finset (Fin (T + 1))))
    (g := fun t : Fin (T + 1) ↦ if h : t.val + ep.prodDelay p r t ≤ T then
      ⟨t.val + ep.prodDelay p r t, Nat.lt_succ_of_le h⟩ else 0)
    (fun _ _ ↦ Finset.mem_univ _) (f := fun t ↦ es.pIn p r t))
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ht ↦ by
      have hle : t.val + ep.prodDelay p r t ≤ T := by omega
      rw [dite_eq_left hle]; exact ⟨hle, Fin.ext ht⟩,
    fun ⟨hle, heq⟩ ↦ by rw [dite_eq_left hle] at heq; exact congrArg Fin.val heq⟩
/-- Under `IsProdDelay` and time-invariant durations, total `P^{In}` equals total `P^{Out}`. -/
theorem sum_pIn_eq_sum_pOut_of_const {net : SupplyChainNetwork N A M R}
    {ep : ExtParams N A M R T} {es : ExtSchedule N A M R T}
    (hs : IsProdDelay net ep es) (hconst : ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p,
      ∃ τ : ℕ, ∀ t : Fin (T + 1), ep.prodDelay p r t = τ)
    {p : N} (hp : net.isPlant p) {r : R} (hr : r ∈ net.recipes p) :
    ∑ t : Fin (T + 1), es.pIn p r t = ∑ u : Fin (T + 1), es.pOut p r u :=
  sum_pIn_eq_sum_pOut_of_repaired
    ((isProdDelay_iff_isProdDelayRepaired_of_const net ep es hconst).mp hs) hp hr
/-- Time-dependent plant inventory balance (`φ > 0` uses `P^{Out}`, `φ < 0` uses `P^{In}`). -/
noncomputable def IsPlantBalDelay [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) : Prop :=
  ∀ p : N, net.isPlant p → ∀ m ∈ net.nodeMat p, ∀ t : Fin (T + 1), 0 < t.val →
    s.inv p m t = s.inv p m ⟨t.val - 1, by omega⟩ +
      (∑ a ∈ net.inArcs p, if m ∈ net.arcMat a then s.fOut a m t else 0) -
      (∑ a ∈ net.outArcs p, if m ∈ net.arcMat a then s.fIn a m t else 0) +
      (∑ r ∈ net.recipes p, if 0 < net.bom r m then net.bom r m * es.pOut p r t else 0) +
      (∑ r ∈ net.recipes p, if net.bom r m < 0 then net.bom r m * es.pIn p r t else 0)
/-- Nonnegativity and capacity upper bounds on PATP production variables `P^{In}` and `P^{Out}`. -/
def IsProdDelayBounds (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (es : ExtSchedule N A M R T) : Prop :=
  ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
    (0 ≤ es.pIn p r t ∧ es.pIn p r t ≤ par.prodUpper p r t) ∧
    (0 ≤ es.pOut p r t ∧ es.pOut p r t ≤ par.prodUpper p r t)
/-- Initial PATP production fixing at `t = 0`: `P^{In}_{pr0} = P^0_{pr}`. -/
def IsProdDelayInitialState (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (es : ExtSchedule N A M R T) : Prop :=
  ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, es.pIn p r 0 = par.prodInit p r
private lemma bom_pos_neg_split (c : ℝ) :
    (if 0 < c then c else 0) + (if c < 0 then c else 0) = c := by
  by_cases h1 : 0 < c <;> by_cases h2 : c < 0 <;> simp [h1, h2] <;> linarith
/-- When production delays vanish (`τ^P = 0`) and `P^{In} = P^{Out} = P`, `IsPlantBalDelay`
reduces to `IsPlantBal`. -/
theorem isPlantBalDelay_iff_isPlantBal_of_zero_delay [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) (hzero : ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p,
      ∀ t : Fin (T + 1), ep.prodDelay p r t = 0) (hdelay : IsProdDelay net ep es)
    (heq : ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
      es.pIn p r t = s.prod p r t) :
    IsPlantBalDelay net s es ↔ IsPlantBal net s := by
  have hout p (hp : net.isPlant p) r (hr : r ∈ net.recipes p) (t : Fin (T + 1)) :
      es.pOut p r t = s.prod p r t := by
    have hle : t.val + ep.prodDelay p r t ≤ T := by
      rw [hzero p hp r hr t, add_zero]; exact Nat.lt_succ_iff.mp t.isLt
    rw [← heq p hp r hr t, hdelay.1 p hp r hr t hle, show
      (⟨t.val + ep.prodDelay p r t, Nat.lt_succ_of_le hle⟩ : Fin (T + 1)) = t from by
        ext; simp [hzero p hp r hr t]]
  have hsum p (hp : net.isPlant p) (m : M) (t : Fin (T + 1)) :
      (∑ r ∈ net.recipes p, if 0 < net.bom r m then net.bom r m * es.pOut p r t else 0) +
      (∑ r ∈ net.recipes p, if net.bom r m < 0 then net.bom r m * es.pIn p r t else 0) =
      ∑ r ∈ net.recipes p, net.bom r m * s.prod p r t := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hout p hp r hr t, heq p hp r hr t]
    by_cases h1 : 0 < net.bom r m <;> by_cases h2 : net.bom r m < 0 <;> simp [h1, h2]
    · linarith
    · simp [show net.bom r m = 0 by linarith]
  refine ⟨fun h p hp m hm t ht ↦ ?_, fun h p hp m hm t ht ↦ ?_⟩ <;>
    linarith [h p hp m hm t ht, hsum p hp m t]
/-- Global multi-period mass conservation with PATP (`total_mass_balance_patp`). -/
theorem total_mass_balance_patp [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    {es : ExtSchedule N A M R T} (hcons : IsArcMatConsistent net) (hbalR : IsMassBalancedRecipe net)
    (hdir : IsTerminalFlowDirection net) (hwb : IsWarehouseBal net s)
    (hpb : IsPlantBalDelay net s es) (hdb : IsDemandBal net s) (hbb : IsBuyBal net s)
    (his_inv : ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, s.inv n m 0 = par.invInit n m)
    (his_fIn : ∀ a : A, ∀ m ∈ net.arcMat a, s.fIn a m 0 = 0)
    (his_fOut : ∀ a : A, ∀ m ∈ net.arcMat a, s.fOut a m 0 = 0)
    (his_pIn : ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, es.pIn p r 0 = 0)
    (his_pOut : ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, es.pOut p r 0 = 0)
    (htr : IsTerminalRecovery net par s)
    (htransit : ∀ a : A, ∀ m ∈ net.arcMat a,
      ∑ t : Fin (T + 1), s.fIn a m t = ∑ t : Fin (T + 1), s.fOut a m t)
    (hprodTransit : ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p,
      ∑ t : Fin (T + 1), es.pIn p r t = ∑ t : Fin (T + 1), es.pOut p r t) :
    (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, ∑ t : Fin (T + 1), s.dem c m t) =
      ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, ∑ t : Fin (T + 1), s.buy sup m t := by
  classical
  let posT : Finset (Fin (T + 1)) := Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val)
  have hsplit_t (f : Fin (T + 1) → ℝ) : ∑ t : Fin (T + 1), f t = f 0 + ∑ t ∈ posT, f t := by
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (T + 1))) (· = 0) f
    rw [show Finset.univ.filter (fun t : Fin (T + 1) ↦ t = 0) = {0} from by ext t; simp,
      Finset.sum_singleton, show Finset.univ.filter (fun t : Fin (T + 1) ↦ ¬ t = 0) = posT from by
        ext t; simp only [posT, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
          Fin.val_zero]; omega] at hs; exact hs.symm
  have hprod_pos_eq p (hp : net.isPlant p) r (hr : r ∈ net.recipes p) :
      ∑ t ∈ posT, es.pIn p r t = ∑ t ∈ posT, es.pOut p r t := by
    linarith [hsplit_t (es.pIn p r), hsplit_t (es.pOut p r),
      hprodTransit p hp r hr, his_pIn p hp r hr, his_pOut p hp r hr]
  have hinv_tel n (hn : net.isStorageNode n) m (hm : m ∈ net.nodeMat n) :
      ∑ t ∈ posT, (s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩) = 0 := by
    have hstep (k : ℕ) (hk : k < T + 1) : ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦
        0 < t.val ∧ t.val ≤ k), (s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩) =
        s.inv n m ⟨k, hk⟩ - s.inv n m 0 := by
      induction k with
      | zero => rw [show Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ 0) = ∅
          from by ext t; simp; omega, Finset.sum_empty]; change (0 : ℝ) = _; simp
      | succ k ih =>
        let sP := Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ k)
        change ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ k + 1), _ = _
        rw [show Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ sP from by ext t; simp only [sP, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Fin.ext_iff]; omega,
          Finset.sum_insert (by simp [sP]), ih (Nat.lt_of_succ_lt hk)]; dsimp; ring
    rw [← show Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val ∧ t.val ≤ T) = posT from by
        ext t; simp [posT, Nat.le_of_lt_succ t.isLt], hstep T (Nat.lt_succ_self T),
      show (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1)) = Fin.last T from rfl,
      htr n hn m hm, his_inv n hn m hm, sub_self]
  let netFlow n m t := (∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
    ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0
  let plantProd n m t :=
    (∑ r ∈ net.recipes n, if 0 < net.bom r m then net.bom r m * es.pOut n r t else 0) +
      ∑ r ∈ net.recipes n, if net.bom r m < 0 then net.bom r m * es.pIn n r t else 0
  have hstorage_zero : ∑ t ∈ posT, ((∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) -
      ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0) = 0 := by
    have hcomb : (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, ∑ t ∈ posT, netFlow n m t) +
        ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
          (if net.isPlant n then ∑ t ∈ posT, plantProd n m t else 0) = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun m hm ↦ ?_
      by_cases hp : net.isPlant n
      · rw [ite_eq_left hp, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun t ht ↦ show
            netFlow n m t + plantProd n m t = s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩ from by
            linarith [hpb n hp m hm t (Finset.mem_filter.mp ht).2]]
        exact hinv_tel n ((net.isStorageNode_iff n).mpr (Or.inl hp)) m hm
      · have hw :=
          Or.resolve_left ((net.isStorageNode_iff n).mp (net.mem_storageNodes_iff.mp hn)) hp
        rw [ite_eq_right hp, add_zero, Finset.sum_congr rfl fun t ht ↦ show netFlow n m t =
            s.inv n m t - s.inv n m ⟨t.val - 1, by omega⟩ from by
            linarith [hwb n hw m hm t (Finset.mem_filter.mp ht).2]]
        exact hinv_tel n (net.mem_storageNodes_iff.mp hn) m hm
    have hc (P : Prop) [Decidable P] (a : ℝ) (f : Fin (T + 1) → ℝ) :
        (∑ t ∈ posT, if P then a * f t else 0) = (if P then a else 0) * ∑ t ∈ posT, f t := by
      by_cases h : P <;> simp [h, ← Finset.mul_sum]
    have hprod_zero : ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        (if net.isPlant n then ∑ t ∈ posT, plantProd n m t else 0) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        by_cases hp : net.isPlant n
        · simp only [hp, ↓reduceIte]; rw [Finset.sum_congr rfl fun m _ ↦ show ∑ t ∈ posT,
              plantProd n m t = ∑ r ∈ net.recipes n, net.bom r m * ∑ t ∈ posT, es.pOut n r t from by
            simp only [plantProd, Finset.sum_add_distrib]
            rw [Finset.sum_comm, Finset.sum_comm (s := posT), ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r hr ↦ by
              rw [hc, hc, hprod_pos_eq n hp r hr, ← add_mul, bom_pos_neg_split], Finset.sum_comm]
          exact Finset.sum_eq_zero fun r hr ↦ by rw [← Finset.sum_mul, hbalR n hp r hr, zero_mul]
        · simp only [ite_eq_right (fun h ↦ absurd h hp), Finset.sum_const_zero]
    have hswap (f : N → M → Fin (T + 1) → ℝ) :
        (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, ∑ t ∈ posT, f n m t) =
        ∑ t ∈ posT, ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, f n m t := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simpa [netFlow, Finset.sum_sub_distrib, hswap] using
      (by linarith : ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, ∑ t ∈ posT, netFlow n m t = 0)
  have hna (A' : N → Finset A) (f : A → M → ℝ)
      (hf : ∀ n a m, a ∈ A' n → m ∈ net.arcMat a → m ∈ net.nodeMat n) (n : N) :
      (∑ m ∈ net.nodeMat n, ∑ a ∈ A' n, if m ∈ net.arcMat a then f a m else 0) =
      ∑ a ∈ A' n, ∑ m ∈ net.arcMat a, f a m := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    exact Finset.sum_congr (by
      ext m; simp only [Finset.mem_inter, and_iff_left_iff_imp]; exact hf n a m ha) fun _ _ ↦ rfl
  have hflow_in_eq (t : Fin (T + 1)) : (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        ∑ a ∈ net.inArcs n, if m ∈ net.arcMat a then s.fOut a m t else 0) +
      (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t) =
      ∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t := by
    have htot := net.sum_inArcs_eq_sum_univ (fun a ↦ ∑ m ∈ net.arcMat a, s.fOut a m t)
    rw [net.sum_node_partition, Finset.sum_eq_zero (fun sup hsup ↦ by
        rw [hdir.1 sup (net.mem_suppliers_iff.mp hsup), Finset.sum_empty]),
      zero_add, ← net.sum_storageNodes_eq_plants_add_warehouses] at htot
    rw [Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun m hm ↦
      hdb c (net.mem_customers_iff.mp hc) m hm t, ← htot]
    simp_rw [hna net.inArcs (fun a m ↦ s.fOut a m t)
      (fun _ a m ha hm ↦ by rw [← (net.mem_inArcs_iff).mp ha]; exact (hcons a m hm).2)]
  have hflow_out_eq (t : Fin (T + 1)) : (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0) +
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t) =
      ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t := by
    have htot := net.sum_outArcs_eq_sum_univ (fun a ↦ ∑ m ∈ net.arcMat a, s.fIn a m t)
    have hc0 : ∑ c ∈ net.customers, ∑ a ∈ net.outArcs c, ∑ m ∈ net.arcMat a, s.fIn a m t = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by rw [hdir.2 c (net.mem_customers_iff.mp hc), Finset.sum_empty]
    rw [net.sum_node_partition, add_assoc (∑ sup ∈ net.suppliers, _),
      ← net.sum_storageNodes_eq_plants_add_warehouses, hc0, add_zero] at htot
    rw [Finset.sum_congr rfl fun sup hsup ↦ Finset.sum_congr rfl fun m hm ↦
      hbb sup (net.mem_suppliers_iff.mp hsup) m hm t, ← htot]
    simp_rw [hna net.outArcs (fun a m ↦ s.fIn a m t)
      (fun _ a m ha hm ↦ by rw [← (net.mem_outArcs_iff).mp ha]; exact (hcons a m hm).1)]
    rw [add_comm]
  have hall_tr : (∑ t : Fin (T + 1), ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t) =
      ∑ t : Fin (T + 1), ∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t := by
    rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (htransit a)
  have hfilt : ∑ t ∈ posT, ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t) -
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t)) = 0 := by
    rw [Finset.sum_congr rfl (fun t _ ↦ by linarith [hflow_in_eq t, hflow_out_eq t] : ∀ t ∈ posT,
        (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t) -
          (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t) =
        ((∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t) - ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t) -
        ((∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, ∑ a ∈ net.inArcs n,
            if m ∈ net.arcMat a then s.fOut a m t else 0) - ∑ n ∈ net.storageNodes,
          ∑ m ∈ net.nodeMat n, ∑ a ∈ net.outArcs n, if m ∈ net.arcMat a then s.fIn a m t else 0)),
      Finset.sum_sub_distrib, hstorage_zero, sub_zero, Finset.sum_sub_distrib]
    linarith [hsplit_t (fun t ↦ ∑ a : A, ∑ m ∈ net.arcMat a, s.fOut a m t),
      hsplit_t (fun t ↦ ∑ a : A, ∑ m ∈ net.arcMat a, s.fIn a m t), hall_tr,
      Finset.sum_eq_zero (fun a (_ : a ∈ Finset.univ) ↦ Finset.sum_eq_zero (his_fIn a)),
      Finset.sum_eq_zero (fun a (_ : a ∈ Finset.univ) ↦ Finset.sum_eq_zero (his_fOut a))]
  have hsw (s₀ : Finset N) (f : N → M → Fin (T + 1) → ℝ) :
      (∑ x ∈ s₀, ∑ m ∈ net.nodeMat x, ∑ t : Fin (T + 1), f x m t) =
      ∑ t : Fin (T + 1), ∑ x ∈ s₀, ∑ m ∈ net.nodeMat x, f x m t := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hdem0 : ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m 0 = 0 :=
    Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun m hm ↦ by
      rw [hdb c (net.mem_customers_iff.mp hc) m hm 0]
      exact Finset.sum_eq_zero fun a _ ↦ by by_cases h : m ∈ net.arcMat a <;> simp [h, his_fOut]
  have hbuy0 : ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m 0 = 0 :=
    Finset.sum_eq_zero fun sup hs ↦ Finset.sum_eq_zero fun m hm ↦ by
      rw [hbb sup (net.mem_suppliers_iff.mp hs) m hm 0]
      exact Finset.sum_eq_zero fun a _ ↦ by by_cases h : m ∈ net.arcMat a <;> simp [h, his_fIn]
  rw [Finset.sum_sub_distrib] at hfilt; rw [hsw, hsw]
  linarith [hsplit_t (fun t ↦ ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.dem c m t),
    hsplit_t (fun t ↦ ∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, s.buy sup m t), hdem0, hbuy0]
end PatpExtension

/-! ### Fixed Transportation Cost (FTC) and Minimum Shipment Amount -/
section FtcExtension
variable {N A M R : Type*} {T : ℕ}
/-- GDP disjunctive constraint for arc flow activation and minimum shipment amount. -/
def IsFixedFlowDisjunctive (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (X : A → M → Fin (T + 1) → Bool) : Prop :=
  ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    if X a m t then ep.flowLower a m t ≤ s.fIn a m t ∧ s.fIn a m t ≤ par.flowUpper a m t
    else s.fIn a m t = 0
/-- MILP reformulation `F^L_{mat} x_{mat} ≤ F^{In}_{mat} ≤ F^U_{mat} x_{mat}`. -/
def IsFixedFlowMilp (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    ep.flowLower a m t * es.flowActive a m t ≤ s.fIn a m t ∧
      s.fIn a m t ≤ par.flowUpper a m t * es.flowActive a m t
/-- Equivalence between GDP fixed-flow disjunction and its MILP reformulation (`x = 𝟙{X}`). -/
theorem isFixedFlowDisjunctive_iff_isFixedFlowMilp (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) (X : A → M → Fin (T + 1) → Bool)
    (hX : ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
      es.flowActive a m t = boolIndicator (X a m t)) :
    IsFixedFlowDisjunctive net par ep s X ↔ IsFixedFlowMilp net par ep s es := by
  refine forall₄_congr fun a m hm t ↦ ?_; rw [hX a m hm t]
  cases X a m t <;> simp [boolIndicator_true, boolIndicator_false, le_antisymm_iff, and_comm]
/-- Integrality `x_{mat} ∈ {0, 1}` on FTC flow activation indicators. -/
def IsBinaryFlowActive (net : SupplyChainNetwork N A M R) (es : ExtSchedule N A M R T) : Prop :=
  ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1), Optimization.IsBinary (es.flowActive a m t)
/-- Unit-box LP relaxation `x_{mat} ∈ [0, 1]` on FTC flow activation indicators. -/
def IsRelaxedFlowActive (net : SupplyChainNetwork N A M R) (es : ExtSchedule N A M R T) : Prop :=
  ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1), 0 ≤ es.flowActive a m t ∧ es.flowActive a m t ≤ 1
lemma IsBinaryFlowActive.isRelaxedFlowActive {net : SupplyChainNetwork N A M R}
    {es : ExtSchedule N A M R T} (h : IsBinaryFlowActive net es) : IsRelaxedFlowActive net es :=
  fun a m hm t ↦ ⟨(h a m hm t).nonneg, (h a m hm t).le_one⟩
/-- Total fixed transportation cost subtracted from the objective in the FTC extension. -/
def fixedTransportCost [Fintype A] (net : SupplyChainNetwork N A M R)
    (ep : ExtParams N A M R T) (es : ExtSchedule N A M R T) : ℝ :=
  ∑ t : Fin (T + 1), ∑ a : A, ∑ m ∈ net.arcMat a, ep.costFlowFix a m t * es.flowActive a m t
/-- Fixed transportation cost is nonnegative when fixed charges and indicators are nonnegative. -/
theorem fixedTransportCost_nonneg [Fintype A] {net : SupplyChainNetwork N A M R}
    {ep : ExtParams N A M R T} {es : ExtSchedule N A M R T}
    (hcost : ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1), 0 ≤ ep.costFlowFix a m t)
    (hact : ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1), 0 ≤ es.flowActive a m t) :
    0 ≤ fixedTransportCost net ep es :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hcost a m hm t) (hact a m hm t)
end FtcExtension
/-! ### Service Level Agreements (SLA) -/
section SlaExtension
variable {N A M R : Type*} {T : ℕ}
/-- Finset of horizon periods `[t, t + τ^{SLA}_{mst}] ∩ Fin (T + 1)` covered by an SLA window. -/
def slaWindowFinset (ep : ExtParams N A M R T) (sup : N) (m : M) (t : Fin (T + 1)) :
    Finset (Fin (T + 1)) :=
  Finset.univ.filter fun t' : Fin (T + 1) ↦ t.val ≤ t'.val ∧ t'.val ≤ t.val + ep.slaWindow sup m t
lemma slaWindowFinset_def (ep : ExtParams N A M R T) (u : N) (m : M) (t : Fin (T + 1)) :
    slaWindowFinset ep u m t = Finset.univ.filter fun t' ↦
      t.val ≤ t'.val ∧ t'.val ≤ t.val + ep.slaWindow u m t := rfl
/-- Cumulative purchase `∑_{t'=t}^{t+τ^{SLA}_{mst}} B_{mst'}` over an SLA contract window. -/
def slaWindowSum (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T) (sup : N) (m : M)
    (t : Fin (T + 1)) : ℝ := ∑ t' ∈ slaWindowFinset ep sup m t, s.buy sup m t'
lemma slaWindowSum_def (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T) (u : N) (m : M)
    (t : Fin (T + 1)) : slaWindowSum ep s u m t = ∑ t' ∈ slaWindowFinset ep u m t, s.buy u m t' :=
  rfl
/-- Tight Big-`M` constant `∑_{t'=t}^{t+τ^{SLA}_{mst}} B^U_{mst'} - B^U_{mst}`. -/
def slaWindowBigM (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (sup : N) (m : M)
    (t : Fin (T + 1)) : ℝ :=
  (∑ t' ∈ slaWindowFinset ep sup m t, par.buyUpper sup m t') - par.buyUpper sup m t
lemma slaWindowBigM_def (p : BaseParams N A M R T) (ep : ExtParams N A M R T) (u : N) (m : M)
    (t : Fin (T + 1)) : slaWindowBigM p ep u m t =
      (∑ t' ∈ slaWindowFinset ep u m t, p.buyUpper u m t') - p.buyUpper u m t := rfl
/-- GDP disjunctive single-period SLA constraint on `s ∈ S^{SLA}`. -/
def IsSlaSingleDisjunctive (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (W : N → M → Fin (T + 1) → Bool) : Prop :=
  ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    if W sup m t then ep.buySla sup m t ≤ s.buy sup m t ∧ s.buy sup m t ≤ par.buyUpper sup m t
    else s.buy sup m t = 0
/-- MILP reformulation `B^{SLA}_{mst} w_{mst} ≤ B_{mst} ≤ B^U_{mst} w_{mst}`. -/
def IsSlaSingleMilp (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    ep.buySla sup m t * es.slaActive sup m t ≤ s.buy sup m t ∧
      s.buy sup m t ≤ par.buyUpper sup m t * es.slaActive sup m t
/-- Equivalence between single-period SLA disjunction and its MILP (`w_{mst} = 𝟙{W_{mst}}`). -/
theorem isSlaSingleDisjunctive_iff_isSlaSingleMilp (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) (W : N → M → Fin (T + 1) → Bool)
    (hW : ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
      es.slaActive sup m t = boolIndicator (W sup m t)) :
    IsSlaSingleDisjunctive net par ep s W ↔ IsSlaSingleMilp net par ep s es := by
  refine forall₅_congr fun sup hsup m hm t ↦ ?_; rw [hW sup hsup m hm t]
  cases W sup m t <;> simp [boolIndicator_true, boolIndicator_false, le_antisymm_iff, and_comm]
/-- GDP disjunctive time-window SLA constraint (`t + τ^{SLA} ≤ T`). -/
def IsSlaWindowDisjunctive (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (W : N → M → Fin (T + 1) → Bool) : Prop :=
  ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    t.val + ep.slaWindow sup m t ≤ T → if W sup m t then ep.buySla sup m t ≤
      slaWindowSum ep s sup m t ∧ slaWindowSum ep s sup m t ≤ par.buyUpper sup m t
    else s.buy sup m t = 0
/-- Verbatim time-window SLA MILP reformulation from the source. -/
def IsSlaWindowMilp (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    t.val + ep.slaWindow sup m t ≤ T →
      ep.buySla sup m t * es.slaActive sup m t ≤ slaWindowSum ep s sup m t ∧
        slaWindowSum ep s sup m t ≤ par.buyUpper sup m t * es.slaActive sup m t
/-- Repaired time-window SLA MILP reformulation matching `IsSlaWindowDisjunctive`. -/
def IsSlaWindowMilpRepaired (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (ep : ExtParams N A M R T) (Mbig : N → M → Fin (T + 1) → ℝ) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) : Prop :=
  ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    t.val + ep.slaWindow sup m t ≤ T →
      s.buy sup m t ≤ par.buyUpper sup m t * es.slaActive sup m t ∧
      ep.buySla sup m t * es.slaActive sup m t ≤ slaWindowSum ep s sup m t ∧
      slaWindowSum ep s sup m t ≤ par.buyUpper sup m t + Mbig sup m t * (1 - es.slaActive sup m t)
/-- Under `B_{mst'} ≤ B^U_{mst'}`, `slaWindowBigM par ep` bounds excess over `B^U_{mst}`. -/
theorem slaWindowBigM_sufficient {par : BaseParams N A M R T} {ep : ExtParams N A M R T}
    {s : BaseSchedule N A M R T} {sup : N} {m : M} {t : Fin (T + 1)}
    (hb : ∀ t' : Fin (T + 1), s.buy sup m t' ≤ par.buyUpper sup m t') :
    slaWindowSum ep s sup m t ≤ par.buyUpper sup m t + slaWindowBigM par ep sup m t := by
  have hsum : slaWindowSum ep s sup m t ≤
      ∑ t' ∈ slaWindowFinset ep sup m t, par.buyUpper sup m t' :=
    Finset.sum_le_sum fun t' _ ↦ hb t'
  dsimp [slaWindowBigM]; linarith
/-- Exact equivalence between `IsSlaWindowDisjunctive` and `IsSlaWindowMilpRepaired` under
`0 ≤ B_{mst} ≤ B^U_{mst}`, Big-`M` excess bounds, and `w_{mst} = 𝟙{W_{mst}}`. -/
theorem isSlaWindowDisjunctive_iff_isSlaWindowMilpRepaired (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (Mbig : N → M → Fin (T + 1) → ℝ)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) (W : N → M → Fin (T + 1) → Bool)
    (hnonneg : ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
      0 ≤ s.buy sup m t)
    (hub : ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
      s.buy sup m t ≤ par.buyUpper sup m t)
    (hM : ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
      t.val + ep.slaWindow sup m t ≤ T →
        slaWindowSum ep s sup m t ≤ par.buyUpper sup m t + Mbig sup m t)
    (hW : ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
      es.slaActive sup m t = boolIndicator (W sup m t)) :
    IsSlaWindowDisjunctive net par ep s W ↔ IsSlaWindowMilpRepaired net par ep Mbig s es := by
  refine forall₅_congr fun sup hsup m hm t ↦ forall_congr' fun ht ↦ ?_; rw [hW sup hsup m hm t]
  have h0 := hnonneg sup hsup m hm t; have hU := hub sup hsup m hm t
  have hsum0 : 0 ≤ slaWindowSum ep s sup m t :=
    Finset.sum_nonneg fun t' _ ↦ hnonneg sup hsup m hm t'
  have hM' := hM sup hsup m hm t ht; cases W sup m t
  · simp only [boolIndicator_false, mul_zero, sub_zero, mul_one, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h ↦ by rw [h]; exact ⟨le_rfl, hsum0, hM'⟩, fun ⟨hle0, _⟩ ↦ le_antisymm hle0 h0⟩
  · simp only [boolIndicator_true, mul_one, sub_self, mul_zero, add_zero, ↓reduceIte]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hU, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
/-- When `τ^{SLA}_{mst} = 0`, `IsSlaWindowMilpRepaired` reduces to `IsSlaSingleMilp`. -/
theorem isSlaWindowMilpRepaired_zero_iff_isSlaSingleMilp (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) (hzero : ∀ sup : N, net.isSlaSupplier sup →
      ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1), ep.slaWindow sup m t = 0)
    (hub : ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
      s.buy sup m t ≤ par.buyUpper sup m t) :
    IsSlaWindowMilpRepaired net par ep (slaWindowBigM par ep) s es ↔
      IsSlaSingleMilp net par ep s es := by
  have hfin sup (hsup : net.isSlaSupplier sup) m (hm : m ∈ net.nodeMat sup) (t : Fin (T + 1)) :
      slaWindowFinset ep sup m t = {t} := by
    ext t'; simp only [slaWindowFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]; rw [hzero sup hsup m hm t]; omega
  refine forall₅_congr fun sup hsup m hm t ↦ ?_
  have ht : t.val + ep.slaWindow sup m t ≤ T := by
    rw [hzero sup hsup m hm t, add_zero]; exact Nat.lt_succ_iff.mp t.isLt
  have hsum : slaWindowSum ep s sup m t = s.buy sup m t := by
    simp [slaWindowSum, hfin sup hsup m hm t]
  have hM0 : slaWindowBigM par ep sup m t = 0 := by simp [slaWindowBigM, hfin sup hsup m hm t]
  have hU := hub sup hsup m hm t; simp only [ht, forall_true_left, hsum, hM0, zero_mul, add_zero]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, hU⟩⟩
/-- Integrality `w_{mst} ∈ {0, 1}` on SLA execution indicators. -/
def IsBinarySla (net : SupplyChainNetwork N A M R) (es : ExtSchedule N A M R T) : Prop :=
  ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    Optimization.IsBinary (es.slaActive sup m t)
/-- Unit-box LP relaxation `w_{mst} ∈ [0, 1]` on SLA execution indicators. -/
def IsRelaxedSla (net : SupplyChainNetwork N A M R) (es : ExtSchedule N A M R T) : Prop :=
  ∀ sup : N, net.isSlaSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    0 ≤ es.slaActive sup m t ∧ es.slaActive sup m t ≤ 1
lemma IsBinarySla.isRelaxedSla {net : SupplyChainNetwork N A M R} {es : ExtSchedule N A M R T}
    (h : IsBinarySla net es) : IsRelaxedSla net es :=
  fun sup hsup m hm t ↦ ⟨(h sup hsup m hm t).nonneg, (h sup hsup m hm t).le_one⟩
end SlaExtension

/-! ### Final Inventory Deviation (FID) -/
section FidExtension
variable {N A M R : Type*} {T : ℕ}
/-- Linear epigraph formulation of final inventory deviation (`Deviation_{mn}` bounding
`|I^0_{mn} - I_{mnT}|`) replacing hard terminal inventory recovery. -/
def IsFidDeviation (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
    Optimization.IsSymmLinearEpigraph 1 0 (par.invInit n m - s.inv n m (Fin.last T)) (es.dev n m)
/-- Exact equivalence between `IsFidDeviation` and `|I^0_{mn} - I_{mnT}| ≤ Deviation_{mn}`. -/
theorem isFidDeviation_iff_abs_le (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) :
    IsFidDeviation net par s es ↔ ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
      |par.invInit n m - s.inv n m (Fin.last T)| ≤ es.dev n m := by
  refine forall₄_congr fun n _ m _ ↦ ?_
  rw [Optimization.isSymmLinearEpigraph_iff_linearAbs_le zero_le_one,
    Optimization.linearAbs_def, one_mul, add_zero]
/-- Positive-price KKT exactness for FID: when `0 < λ^{Dev}_{mn}` and `(μ₁, μ₂)` satisfy KKT
optimality for the linear epigraph, `Deviation_{mn} = |I^0_{mn} - I_{mnT}|`. -/
theorem isFidDeviation_kkt_exact {par : BaseParams N A M R T} {ep : ExtParams N A M R T}
    {s : BaseSchedule N A M R T} {es : ExtSchedule N A M R T} {n : N} {m : M} {μ₁ μ₂ : ℝ}
    (hcost : 0 < ep.costDev n m) (hkkt : Optimization.IsSymmLinearEpigraphKKT 1 0
      (par.invInit n m - s.inv n m (Fin.last T)) (es.dev n m) (ep.costDev n m) μ₁ μ₂) :
    es.dev n m = |par.invInit n m - s.inv n m (Fin.last T)| := by
  simpa [Optimization.linearAbs_def] using (hkkt.eq_linearAbs_of_pos hcost zero_le_one).1
/-- Total FID deviation penalty subtracted from the objective function. -/
def totalFidDeviation [Fintype N] (net : SupplyChainNetwork N A M R)
    (ep : ExtParams N A M R T) (es : ExtSchedule N A M R T) : ℝ :=
  ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, ep.costDev n m * es.dev n m
/-- Total FID penalty is nonnegative when `λ^{Dev}_{mn} ≥ 0` and `IsFidDeviation` holds. -/
theorem totalFidDeviation_nonneg [Fintype N] {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {ep : ExtParams N A M R T} {s : BaseSchedule N A M R T}
    {es : ExtSchedule N A M R T}
    (hcost : ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, 0 ≤ ep.costDev n m)
    (hfid : IsFidDeviation net par s es) : 0 ≤ totalFidDeviation net ep es :=
  Finset.sum_nonneg fun n hn ↦ Finset.sum_nonneg fun m hm ↦ mul_nonneg
    (hcost n (net.mem_storageNodes_iff.mp hn) m hm)
    ((abs_nonneg _).trans ((isFidDeviation_iff_abs_le net par s es).mp hfid n
      (net.mem_storageNodes_iff.mp hn) m hm))
end FidExtension
/-! ### Negative Inventory Deviation (NID) -/
section NidExtension
variable {N A M R : Type*} {T : ℕ}
/-- GDP disjunction for negative inventory deviation below `I^L_{mnt}`. -/
def IsNegInvDisjunctive (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) (Z : N → M → Fin (T + 1) → Bool) :
    Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
    if Z n m t then
      s.inv n m t - par.invLower n m t ≤ 0 ∧ es.negDev n m t = s.inv n m t - par.invLower n m t
    else 0 ≤ s.inv n m t - par.invLower n m t ∧ es.negDev n m t = 0
/-- Reflected displaced ReLU MILP reformulation for negative inventory deviation `K_{mnt}`. -/
def IsNegInvMilp (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
    es.negDev n m t ≤ s.inv n m t - par.invLower n m t ∧
    s.inv n m t - par.invLower n m t +
      (par.invLower n m t - par.invUpper n m t) * (1 - es.negDevActive n m t) ≤ es.negDev n m t ∧
    -par.invLower n m t * es.negDevActive n m t ≤ es.negDev n m t ∧ es.negDev n m t ≤ 0
/-- Exact equivalence between NID disjunction and MILP under `0 ≤ I ≤ I^U` and `z = 𝟙{Z}`. -/
theorem isNegInvDisjunctive_iff_isNegInvMilp (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T)
    (Z : N → M → Fin (T + 1) → Bool) (hbounds : ∀ n : N, net.isStorageNode n →
      ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1), 0 ≤ s.inv n m t ∧ s.inv n m t ≤ par.invUpper n m t)
    (hZ : ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
      es.negDevActive n m t = boolIndicator (Z n m t)) :
    IsNegInvDisjunctive net par s es Z ↔ IsNegInvMilp net par s es := by
  refine forall₅_congr fun n hn m hm t ↦ ?_; rw [hZ n hn m hm t]
  have ⟨h0, hU⟩ := hbounds n hn m hm t; cases Z n m t
  · simp only [boolIndicator_false, sub_zero, mul_one, mul_zero, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨hle, h0eq⟩ ↦ by rw [h0eq]; exact ⟨hle, by linarith, le_rfl, le_rfl⟩,
      fun ⟨h1, _, h3, h4⟩ ↦ by have h0eq := le_antisymm h4 h3; rw [h0eq] at h1 ⊢; exact ⟨h1, rfl⟩⟩
  · simp only [boolIndicator_true, sub_self, mul_zero, add_zero, mul_one, ↓reduceIte]
    exact ⟨fun ⟨hle, heq⟩ ↦ by rw [heq]; exact ⟨le_rfl, le_rfl, by linarith, hle⟩,
      fun ⟨h1, h2, _, h4⟩ ↦ by have heq := le_antisymm h1 h2; rw [heq] at h4 ⊢; exact ⟨h4, rfl⟩⟩
/-- Under `IsNegInvMilp`, bounds, and binary `z`, `K_{mnt} = min (I_{mnt} - I^L_{mnt}) 0`. -/
theorem negDev_eq_min_sub_zero {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {es : ExtSchedule N A M R T} (hnid : IsNegInvMilp net par s es)
    (hbounds : ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
      0 ≤ s.inv n m t ∧ s.inv n m t ≤ par.invUpper n m t)
    (hbin : ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
      Optimization.IsBinary (es.negDevActive n m t))
    {n : N} (hn : net.isStorageNode n) {m : M} (hm : m ∈ net.nodeMat n) (t : Fin (T + 1)) :
    es.negDev n m t = min (s.inv n m t - par.invLower n m t) 0 := by
  have ⟨h1, h2, h3, h4⟩ := hnid n hn m hm t; have ⟨_, _⟩ := hbounds n hn m hm t
  rcases (Optimization.isBinary_iff _).mp (hbin n hn m hm t) with hz0 | hz1
  · rw [hz0, mul_zero] at h3; rw [le_antisymm h4 h3] at h1 ⊢; exact (min_eq_right h1).symm
  · rw [hz1, sub_self, mul_zero, add_zero] at h2; rw [le_antisymm h1 h2] at h4 ⊢
    exact (min_eq_left h4).symm
/-- Integrality `z_{mnt} ∈ {0, 1}` on NID threshold-violation indicators. -/
def IsBinaryNegDev (net : SupplyChainNetwork N A M R) (es : ExtSchedule N A M R T) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
    Optimization.IsBinary (es.negDevActive n m t)
/-- Unit-box LP relaxation `z_{mnt} ∈ [0, 1]` on NID threshold-violation indicators. -/
def IsRelaxedNegDev (net : SupplyChainNetwork N A M R) (es : ExtSchedule N A M R T) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
    0 ≤ es.negDevActive n m t ∧ es.negDevActive n m t ≤ 1
lemma IsBinaryNegDev.isRelaxedNegDev {net : SupplyChainNetwork N A M R}
    {es : ExtSchedule N A M R T} (h : IsBinaryNegDev net es) : IsRelaxedNegDev net es :=
  fun n hn m hm t ↦ ⟨(h n hn m hm t).nonneg, (h n hn m hm t).le_one⟩
/-- Total negative inventory deviation term `+ ∑ λ^K_{mnt} K_{mnt}` added to objective. -/
def totalNegDeviation [Fintype N] (net : SupplyChainNetwork N A M R)
    (ep : ExtParams N A M R T) (es : ExtSchedule N A M R T) : ℝ :=
  ∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, ∑ t : Fin (T + 1),
    ep.costNegDev n m t * es.negDev n m t
/-- Because `K_{mnt} ≤ 0`, `totalNegDeviation` is nonpositive whenever `λ^K_{mnt} ≥ 0`. -/
theorem totalNegDeviation_nonpos [Fintype N] {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {ep : ExtParams N A M R T} {s : BaseSchedule N A M R T}
    {es : ExtSchedule N A M R T} (hcost : ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
      ∀ t : Fin (T + 1), 0 ≤ ep.costNegDev n m t) (hnid : IsNegInvMilp net par s es) :
    totalNegDeviation net ep es ≤ 0 :=
  Finset.sum_nonpos fun n hn ↦ Finset.sum_nonpos fun m hm ↦ Finset.sum_nonpos fun t _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hcost n (net.mem_storageNodes_iff.mp hn) m hm t)
      (hnid n (net.mem_storageNodes_iff.mp hn) m hm t).2.2.2
end NidExtension
/-! ### Unified 48-Model Family -/
section Unified48Models
/-- Service level agreement mode in the 48-model family (`none`, `single`, or `window`). -/
inductive SlaMode where | none | single | window deriving DecidableEq, Repr
/-- Explicit equivalence `SlaMode ≃ Fin 3`. -/
def slaModeEquivFin3 : SlaMode ≃ Fin 3 where
  toFun | .none => 0 | .single => 1 | .window => 2
  invFun | ⟨0, _⟩ => .none | ⟨1, _⟩ => .single | ⟨2, _⟩ => .window
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl
instance : Fintype SlaMode := Fintype.ofEquiv (Fin 3) slaModeEquivFin3.symm
@[simp] theorem card_slaMode : Fintype.card SlaMode = 3 := by
  rw [Fintype.card_congr slaModeEquivFin3, Fintype.card_fin]
/-- Configuration flags indexing all 48 model variants (`2 * 2 * 3 * 2 * 2 = 48`). -/
@[ext] structure ExtensionFlags where
  /-- Production across time periods enabled. -/ patp : Bool
  /-- Fixed transportation cost and minimum shipment enabled. -/ ftc : Bool
  /-- Service level agreement mode (`none`, `single`, or `window`). -/ sla : SlaMode
  /-- Final inventory deviation (soft terminal recovery) enabled. -/ fid : Bool
  /-- Negative inventory deviation (soft buffer stock bound) enabled. -/ nid : Bool
  deriving DecidableEq, Repr
instance : Inhabited ExtensionFlags := ⟨⟨false, false, .none, false, false⟩⟩
/-- Explicit equivalence `ExtensionFlags ≃ Bool × Bool × SlaMode × Bool × Bool`. -/
def extensionFlagsEquiv : ExtensionFlags ≃ Bool × Bool × SlaMode × Bool × Bool where
  toFun f := (f.patp, f.ftc, f.sla, f.fid, f.nid)
  invFun v := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype ExtensionFlags :=
  Fintype.ofEquiv (Bool × Bool × SlaMode × Bool × Bool) extensionFlagsEquiv.symm
/-- The factorial combination of extensions yields exactly `48` distinct model variants. -/
theorem card_extensionFlags : Fintype.card ExtensionFlags = 48 := by
  rw [Fintype.card_congr extensionFlagsEquiv]
  simp [Fintype.card_prod, Fintype.card_bool, card_slaMode]
variable {N A M R : Type*} {T : ℕ}

/-- Variable bounds shared by both instantaneous-production and PATP models. -/
def IsCommonVarBounds (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    0 ≤ s.fIn a m t ∧ s.fIn a m t ≤ par.flowUpper a m t) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    0 ≤ s.fOut a m t ∧ s.fOut a m t ≤ par.flowUpper a m t) ∧
  (∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t : Fin (T + 1),
    0 ≤ s.inv n m t ∧ s.inv n m t ≤ par.invUpper n m t) ∧
  (∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    0 ≤ s.dem c m t ∧ s.dem c m t ≤ par.demUpper c m t) ∧
  (∀ sup : N, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t : Fin (T + 1),
    0 ≤ s.buy sup m t ∧ s.buy sup m t ≤ par.buyUpper sup m t) ∧
  (∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t : Fin (T + 1),
    0 ≤ s.unmet c m t ∧ s.unmet c m t ≤ par.unmetUpper c m t)

/-- Instantaneous recipe production bounds `0 ≤ P_{prt} ≤ P^U_{prt}`. -/
def IsProdBounds (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t : Fin (T + 1),
    0 ≤ s.prod p r t ∧ s.prod p r t ≤ par.prodUpper p r t

theorem isVarBounds_iff (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) :
    IsVarBounds net par s ↔ IsCommonVarBounds net par s ∧ IsProdBounds net par s :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨⟨a, b, c, e, f, g⟩, d⟩,
   fun ⟨⟨a, b, c, e, f, g⟩, d⟩ ↦ ⟨a, b, c, d, e, f, g⟩⟩

/-- Initial state fixing shared across instantaneous-production and PATP models. -/
def IsCommonInitialState (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  (∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, s.inv n m 0 = par.invInit n m) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, s.fIn a m 0 = par.fInInit a m) ∧
  (∀ a : A, ∀ m ∈ net.arcMat a, s.fOut a m 0 = par.fOutInit a m) ∧
  (∀ c : N, net.isCustomer c → ∀ m ∈ net.nodeMat c, s.dem c m 0 = par.demInit c m) ∧
  (∀ sup : N, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, s.buy sup m 0 = par.buyInit sup m)

/-- Initial instantaneous recipe production fixing `P_{pr0} = P^0_{pr}`. -/
def IsProdInitialState (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) : Prop :=
  ∀ p : N, net.isPlant p → ∀ r ∈ net.recipes p, s.prod p r 0 = par.prodInit p r

theorem isInitialState_iff (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) :
    IsInitialState net par s ↔ IsCommonInitialState net par s ∧ IsProdInitialState net par s :=
  ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨⟨a, b, c, e, f⟩, d⟩,
   fun ⟨⟨a, b, c, e, f⟩, d⟩ ↦ ⟨a, b, c, d, e, f⟩⟩

/-- Core base constraints shared by all 48 MILP and LP-relaxation model variants. -/
def IsExtSharedCore [Fintype A] [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) : Prop :=
  IsShipDelay net par s ∧ IsWarehouseBal net s ∧ IsDemandBal net s ∧ IsBuyBal net s ∧
  IsCommonInitialState net par s ∧ IsUnmetMilp net par s ∧ IsCommonVarBounds net par s

/-- Unified MILP feasibility predicate for any configuration `flags : ExtensionFlags`. -/
def IsExtFeasible [Fintype A] [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (flags : ExtensionFlags)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  IsExtSharedCore net par s ∧ IsBinaryCancel net s ∧
  (if flags.patp then IsPlantBalDelay net s es ∧ IsProdDelay net ep es ∧
      IsProdDelayBounds net par es ∧ IsProdDelayInitialState net par es
   else IsPlantBal net s ∧ IsProdBounds net par s ∧ IsProdInitialState net par s) ∧
  (if flags.ftc then IsFixedFlowMilp net par ep s es ∧ IsBinaryFlowActive net es else True) ∧
  (match flags.sla with
    | .none => True
    | .single => IsSlaSingleMilp net par ep s es ∧ IsBinarySla net es
    | .window =>
        IsSlaWindowMilpRepaired net par ep (slaWindowBigM par ep) s es ∧ IsBinarySla net es) ∧
  (if flags.fid then IsFidDeviation net par s es else IsTerminalRecovery net par s) ∧
  (if flags.nid then IsNegInvMilp net par s es ∧ IsBinaryNegDev net es
   else IsInvLowerHard net par s)

/-- Unified LP relaxation feasibility predicate (relaxing all binary variables to `[0, 1]`). -/
def IsExtLPRelaxFeasible [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) (ep : ExtParams N A M R T)
    (flags : ExtensionFlags) (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  IsExtSharedCore net par s ∧ IsRelaxedCancel net s ∧
  (if flags.patp then IsPlantBalDelay net s es ∧ IsProdDelay net ep es ∧
      IsProdDelayBounds net par es ∧ IsProdDelayInitialState net par es
   else IsPlantBal net s ∧ IsProdBounds net par s ∧ IsProdInitialState net par s) ∧
  (if flags.ftc then IsFixedFlowMilp net par ep s es ∧ IsRelaxedFlowActive net es else True) ∧
  (match flags.sla with
    | .none => True
    | .single => IsSlaSingleMilp net par ep s es ∧ IsRelaxedSla net es
    | .window =>
        IsSlaWindowMilpRepaired net par ep (slaWindowBigM par ep) s es ∧ IsRelaxedSla net es) ∧
  (if flags.fid then IsFidDeviation net par s es else IsTerminalRecovery net par s) ∧
  (if flags.nid then IsNegInvMilp net par s es ∧ IsRelaxedNegDev net es
   else IsInvLowerHard net par s)

/-- Every MILP-feasible extended schedule is LP-relaxation feasible. -/
theorem IsExtFeasible.isExtLPRelaxFeasible [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {ep : ExtParams N A M R T}
    {flags : ExtensionFlags} {s : BaseSchedule N A M R T} {es : ExtSchedule N A M R T}
    (h : IsExtFeasible net par ep flags s es) : IsExtLPRelaxFeasible net par ep flags s es := by
  rcases h with ⟨hcore, hbin, hpatp, hftc, hsla, hfid, hnid⟩
  refine ⟨hcore, hbin.isRelaxedCancel, hpatp, ?_, ?_, hfid, ?_⟩
  · cases h : flags.ftc <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hftc ⊢
    exact ⟨hftc.1, hftc.2.isRelaxedFlowActive⟩
  · cases h : flags.sla <;> simp only [h] at hsla ⊢ <;> exact ⟨hsla.1, hsla.2.isRelaxedSla⟩
  · cases h : flags.nid <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hnid ⊢
    · exact hnid
    · exact ⟨hnid.1, hnid.2.isRelaxedNegDev⟩
/-- Unified profit objective for any configuration `flags : ExtensionFlags`. -/
def extProfit [Fintype N] [Fintype A] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (flags : ExtensionFlags)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : ℝ :=
  ∑ t : Fin (T + 1),
    ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, (par.priceDem c m t * s.dem c m t -
        par.costUnmet c m t * s.unmet c m t - par.costCancel c m t * s.cancel c m t)) -
      (∑ a : A, ∑ m ∈ net.arcMat a, par.costFlow a m t * s.fOut a m t) -
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, par.costBuy sup m t * s.buy sup m t) -
      (∑ p ∈ net.plants, ∑ r ∈ net.recipes p,
        par.costProd p r t * (if flags.patp then es.pIn p r t else s.prod p r t)) -
      (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, par.costInv n m t * s.inv n m t)) -
    (if flags.ftc then fixedTransportCost net ep es else 0) -
    (if flags.fid then totalFidDeviation net ep es else 0) +
    (if flags.nid then totalNegDeviation net ep es else 0)
/-- Global MILP optimality for any configuration `flags : ExtensionFlags`. -/
def IsExtOptimal [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) (ep : ExtParams N A M R T)
    (flags : ExtensionFlags) (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) : Prop :=
  IsExtFeasible net par ep flags s es ∧ ∀ s' es', IsExtFeasible net par ep flags s' es' →
    extProfit net par ep flags s' es' ≤ extProfit net par ep flags s es
/-- LP relaxation provides an upper bound on MILP profit for every configuration in the family. -/
theorem extProfit_le_lpRelax [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {ep : ExtParams N A M R T}
    {flags : ExtensionFlags} {sMIP sLP : BaseSchedule N A M R T}
    {esMIP esLP : ExtSchedule N A M R T} (hMIP : IsExtFeasible net par ep flags sMIP esMIP)
    (hLPMax : ∀ s' es', IsExtLPRelaxFeasible net par ep flags s' es' →
      extProfit net par ep flags s' es' ≤ extProfit net par ep flags sLP esLP) :
    extProfit net par ep flags sMIP esMIP ≤ extProfit net par ep flags sLP esLP :=
  hLPMax sMIP esMIP hMIP.isExtLPRelaxFeasible
/-- Base feasibility is identical to unified feasibility when all extensions are off (`default`). -/
theorem isBaseFeasible_iff_isExtFeasible_default [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) (ep : ExtParams N A M R T)
    (s : BaseSchedule N A M R T) (es : ExtSchedule N A M R T) :
    IsBaseFeasible net par s ↔ IsExtFeasible net par ep default s es := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, htr, hlow⟩
    have hi := (isInitialState_iff net par s).mp h6
    have hv := (isVarBounds_iff net par s).mp h8
    exact ⟨⟨h1, h2, h4, h5, hi.1, h7, hv.1⟩, h9, ⟨h3, hv.2, hi.2⟩, trivial, trivial, htr, hlow⟩
  · rintro ⟨⟨h1, h2, h4, h5, h6, h7, h8⟩, h9, hpatp, _, _, htr, hlow⟩
    rcases (by exact hpatp : IsPlantBal net s ∧ IsProdBounds net par s ∧
      IsProdInitialState net par s) with ⟨h3, hv2, hi2⟩
    exact ⟨⟨h1, h2, h3, h4, h5, (isInitialState_iff net par s).mpr ⟨h6, hi2⟩, h7,
      (isVarBounds_iff net par s).mpr ⟨h8, hv2⟩, h9⟩, htr, hlow⟩
/-- When all extensions are off (`default`), `extProfit` equals `baseProfit`. -/
theorem extProfit_default [Fintype N] [Fintype A] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) : extProfit net par ep default s es = baseProfit net par s := by
  dsimp [extProfit, default]; simp only [sub_zero, add_zero]; rfl
private def zeroExtSched (N A M R : Type*) (T : ℕ) : ExtSchedule N A M R T :=
  ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ _ ↦ 0,
    fun _ _ _ ↦ 0⟩
/-- Every base-feasible schedule embeds into the FID-enabled model with zero terminal deviation. -/
theorem exists_fid_feasible_of_base [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} (ep : ExtParams N A M R T)
    {s : BaseSchedule N A M R T} (hb : IsBaseFeasible net par s) :
    ∃ es : ExtSchedule N A M R T,
      IsExtFeasible net par ep { (default : ExtensionFlags) with fid := true } s es ∧
        extProfit net par ep { (default : ExtensionFlags) with fid := true } s es =
          baseProfit net par s := by
  let es := zeroExtSched N A M R T
  refine ⟨es, ?_, by rw [← extProfit_default net par ep s es]; simp [extProfit, totalFidDeviation,
    es, zeroExtSched, default]⟩
  rcases (isBaseFeasible_iff_isExtFeasible_default net par ep s es).mp hb with
    ⟨h1, h2, h3, h4, h5, _, h7⟩
  refine ⟨h1, h2, h3, h4, h5, ?_, h7⟩; simp only [↓reduceIte]; rw [isFidDeviation_iff_abs_le]
  exact fun n hn m hm ↦ by
    rw [hb.2.1 n hn m hm, sub_self, abs_zero]; dsimp [es, zeroExtSched]; exact le_rfl
/-- Every core-feasible base schedule satisfying `IsInvLowerHard` extends to an FID-feasible
schedule with exact deviation `|I^0_{mn} - I_{mnT}|`, without requiring `IsTerminalRecovery`. -/
theorem exists_isFidDeviation_of_baseCore [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} (ep : ExtParams N A M R T)
    {s : BaseSchedule N A M R T} (hcore : IsBaseCoreFeasible net par s)
    (hlow : IsInvLowerHard net par s) :
    ∃ es : ExtSchedule N A M R T,
      IsExtFeasible net par ep { (default : ExtensionFlags) with fid := true } s es ∧
        IsFidDeviation net par s es ∧
        ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
          es.dev n m = |par.invInit n m - s.inv n m (Fin.last T)| := by
  let es : ExtSchedule N A M R T :=
    { zeroExtSched N A M R T with dev := fun n m ↦ |par.invInit n m - s.inv n m (Fin.last T)| }
  have hi := (isInitialState_iff net par s).mp hcore.2.2.2.2.2.1
  have hv := (isVarBounds_iff net par s).mp hcore.2.2.2.2.2.2.2.1
  have hfid : IsFidDeviation net par s es :=
    (isFidDeviation_iff_abs_le _ _ _ _).mpr fun _ _ _ _ ↦ le_rfl
  exact ⟨es, ⟨⟨hcore.1, hcore.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1, hi.1, hcore.2.2.2.2.2.2.1,
    hv.1⟩, hcore.2.2.2.2.2.2.2.2, ⟨hcore.2.2.1, hv.2, hi.2⟩, trivial, trivial, hfid, hlow⟩,
    hfid, fun _ _ _ _ ↦ rfl⟩
/-- Every base-feasible schedule embeds into the NID-enabled model with zero negative deviation. -/
theorem exists_nid_feasible_of_base [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} (ep : ExtParams N A M R T)
    {s : BaseSchedule N A M R T} (hb : IsBaseFeasible net par s) :
    ∃ es : ExtSchedule N A M R T,
      IsExtFeasible net par ep { (default : ExtensionFlags) with nid := true } s es ∧
        extProfit net par ep { (default : ExtensionFlags) with nid := true } s es =
          baseProfit net par s := by
  let es := zeroExtSched N A M R T
  refine ⟨es, ?_, by rw [← extProfit_default net par ep s es]; simp [extProfit, totalNegDeviation,
    es, zeroExtSched, default]⟩
  rcases (isBaseFeasible_iff_isExtFeasible_default net par ep s es).mp hb with
    ⟨h1, h2, h3, h4, h5, h6, _⟩
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩; simp only [↓reduceIte]
  refine ⟨fun n hn m hm t ↦ ?_, fun _ _ _ _ _ ↦ Optimization.isBinary_zero⟩
  have hlow := hb.2.2 n hn m hm t; have hup := (hb.1.2.2.2.2.2.2.2.1.2.2.1 n hn m hm t).2
  dsimp [es, zeroExtSched]; exact ⟨by linarith, by linarith, by simp, le_rfl⟩
/-- Any FTC-feasible schedule projects to a base-feasible schedule with `extProfit ≤ baseProfit`
whenever fixed transportation costs `λ^{Ffix}_{mat}` are nonnegative. -/
theorem ftc_to_base [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {ep : ExtParams N A M R T}
    {s : BaseSchedule N A M R T} {es : ExtSchedule N A M R T}
    (hftc : IsExtFeasible net par ep { (default : ExtensionFlags) with ftc := true } s es)
    (hcost : ∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1), 0 ≤ ep.costFlowFix a m t) :
    IsBaseFeasible net par s ∧
      extProfit net par ep { (default : ExtensionFlags) with ftc := true } s es ≤
        baseProfit net par s := by
  refine ⟨(isBaseFeasible_iff_isExtFeasible_default net par ep s es).mpr
    ⟨hftc.1, hftc.2.1, hftc.2.2.1, trivial, hftc.2.2.2.2.1, hftc.2.2.2.2.2.1, hftc.2.2.2.2.2.2⟩,
    ?_⟩
  have hfix := fixedTransportCost_nonneg hcost fun a m hm t ↦ (hftc.2.2.2.1.2 a m hm t).nonneg
  have hprof : extProfit net par ep { (default : ExtensionFlags) with ftc := true } s es =
      baseProfit net par s - fixedTransportCost net ep es := by
    rw [← extProfit_default net par ep s es]; simp [extProfit, default]
  linarith
/-- Any SLA-feasible schedule projects to a base-feasible schedule with equal profit. -/
theorem sla_to_base [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {ep : ExtParams N A M R T}
    {mode : SlaMode} {s : BaseSchedule N A M R T} {es : ExtSchedule N A M R T}
    (hsla : IsExtFeasible net par ep { (default : ExtensionFlags) with sla := mode } s es) :
    IsBaseFeasible net par s ∧
      extProfit net par ep { (default : ExtensionFlags) with sla := mode } s es =
        baseProfit net par s :=
  ⟨(isBaseFeasible_iff_isExtFeasible_default net par ep s es).mpr
      ⟨hsla.1, hsla.2.1, hsla.2.2.1, hsla.2.2.2.1, trivial, hsla.2.2.2.2.2.1, hsla.2.2.2.2.2.2⟩,
    by rw [← extProfit_default net par ep s es]; simp [extProfit, default]⟩

/-! ### Existence of an optimal unified MILP schedule via compactness -/

private lemma csum {ι X : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (by simp)).add (ih fun b hb ↦ hf b (by simp [hb]))
private lemma cite {P : Prop} [Decidable P] {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ if P then f x else 0 := by
  by_cases h : P <;> simp [h, hf, continuous_const]
private lemma isClosed_forall {ι : Sort*} {X : Type*} [TopologicalSpace X] {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [show {x : X | ∀ i, P i x} = ⋂ i, {x : X | P i x} from by ext x; simp]; exact isClosed_iInter h
private lemma isClosed_imp {p : Prop} {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (h : p → IsClosed {x | P x}) : IsClosed {x | p → P x} := by
  by_cases hp : p
  · rw [show {x : X | p → P x} = {x | P x} from by ext x; simp [hp]]; exact h hp
  · rw [show {x : X | p → P x} = Set.univ from by ext x; simp [hp]]; exact isClosed_univ
private lemma isClosed_fa3 {α β γ X : Type*} [TopologicalSpace X] {P : α → Prop} {Q : α → β → Prop}
    {R : α → β → γ → X → Prop} (h : ∀ a b c, P a → Q a b → IsClosed {x | R a b c x}) :
    IsClosed {x | ∀ a, P a → ∀ b, Q a b → ∀ c, R a b c x} :=
  isClosed_forall fun a ↦ isClosed_imp fun _ ↦ isClosed_forall fun b ↦ isClosed_imp fun _ ↦
    isClosed_forall fun c ↦ h a b c ‹_› ‹_›
private lemma isClosed_fa3' {α β γ X : Type*} [TopologicalSpace X] {Q : α → β → Prop}
    {R : α → β → γ → X → Prop} (h : ∀ a b c, Q a b → IsClosed {x | R a b c x}) :
    IsClosed {x | ∀ a b, Q a b → ∀ c, R a b c x} :=
  isClosed_forall fun a ↦ isClosed_forall fun b ↦ isClosed_imp fun hb ↦
    isClosed_forall fun c ↦ h a b c hb
private lemma isClosed_bin {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    IsClosed {x | Optimization.IsBinary (f x)} := by
  rw [show {x | Optimization.IsBinary (f x)} = {x | f x = 0} ∪ {x | f x = 1} from by
    ext x; simp [Optimization.isBinary_iff]]
  exact (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)
private lemma isClosed_box0 {α β γ X : Type*} [TopologicalSpace X] {P : α → Prop} {Q : α → β → Prop}
    (hi : α → β → γ → ℝ) {f : α → β → γ → X → ℝ} (hf : ∀ a b c, Continuous (f a b c)) :
    IsClosed {x | ∀ a, P a → ∀ b, Q a b → ∀ c, 0 ≤ f a b c x ∧ f a b c x ≤ hi a b c} :=
  isClosed_fa3 fun a b c _ _ ↦
    (isClosed_le continuous_const (hf a b c)).and (isClosed_le (hf a b c) continuous_const)
private lemma isClosed_init {α β X : Type*} [TopologicalSpace X] {P : α → Prop} {Q : α → β → Prop}
    (v₀ : α → β → ℝ) {f : α → β → X → ℝ} (hf : ∀ a b, Continuous (f a b)) :
    IsClosed {x | ∀ a, P a → ∀ b, Q a b → f a b x = v₀ a b} :=
  isClosed_forall fun a ↦ isClosed_imp fun _ ↦ isClosed_forall fun b ↦ isClosed_imp fun _ ↦
    isClosed_eq (hf a b) continuous_const
private lemma isClosed_init' {α β X : Type*} [TopologicalSpace X] {Q : α → β → Prop}
    (v₀ : α → β → ℝ) {f : α → β → X → ℝ} (hf : ∀ a b, Continuous (f a b)) :
    IsClosed {x | ∀ a b, Q a b → f a b x = v₀ a b} :=
  isClosed_forall fun a ↦ isClosed_forall fun b ↦ isClosed_imp fun _ ↦
    isClosed_eq (hf a b) continuous_const
private lemma isCompact_pi4 {ι₀ ι₁ ι₂ ι₃ : Type*} (lo hi : ι₀ → ι₁ → ι₂ → ι₃ → ℝ) :
    IsCompact (Set.pi Set.univ fun i₀ ↦ Set.pi Set.univ fun i₁ ↦
      Set.pi Set.univ fun i₂ ↦ Set.pi Set.univ fun i₃ ↦
        Set.Icc (lo i₀ i₁ i₂ i₃) (hi i₀ i₁ i₂ i₃)) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc
private def pack3 {α : Type*} (x0 x1 x2 : α) (i : Fin 3) : α :=
  if i.1 = 0 then x0 else if i.1 = 1 then x1 else x2
private def pack8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 : α) (i : Fin 8) : α :=
  if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2 else if i.1 = 3 then x3
  else if i.1 = 4 then x4 else if i.1 = 5 then x5 else if i.1 = 6 then x6 else x7
private abbrev PairVec (N A M R : Type*) (T : ℕ) := (Fin 3 → A → M → Fin (T + 1) → ℝ) ×
  (Fin 3 → N → R → Fin (T + 1) → ℝ) × (Fin 8 → N → M → Fin (T + 1) → ℝ) × (N → M → ℝ)
private def pairEquiv (N A M R : Type*) (T : ℕ) :
    BaseSchedule N A M R T × ExtSchedule N A M R T ≃ PairVec N A M R T where
  toFun p := (pack3 p.1.fIn p.1.fOut p.2.flowActive, pack3 p.1.prod p.2.pIn p.2.pOut, pack8
    p.1.inv p.1.buy p.1.dem p.1.unmet p.1.cancel p.2.slaActive p.2.negDev p.2.negDevActive, p.2.dev)
  invFun v := (⟨v.1 0, v.1 1, v.2.1 0, v.2.2.1 0, v.2.2.1 1, v.2.2.1 2, v.2.2.1 3, v.2.2.1 4⟩,
    ⟨v.2.1 1, v.2.1 2, v.1 2, v.2.2.1 5, v.2.2.2, v.2.2.1 6, v.2.2.1 7⟩)
  left_inv p := by rcases p with ⟨_, _⟩; rfl
  right_inv v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> (funext i; fin_cases i <;> rfl)
private noncomputable def zeroExt [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (flags : ExtensionFlags) (s : BaseSchedule N A M R T)
    (es : ExtSchedule N A M R T) : BaseSchedule N A M R T × ExtSchedule N A M R T := by
  classical
  exact (⟨fun a m t ↦ if m ∈ net.arcMat a then s.fIn a m t else 0,
      fun a m t ↦ if m ∈ net.arcMat a then s.fOut a m t else 0,
      fun p r t ↦ if !flags.patp ∧ net.isPlant p ∧ r ∈ net.recipes p then s.prod p r t else 0,
      fun n m t ↦ if net.isStorageNode n ∧ m ∈ net.nodeMat n then s.inv n m t else 0,
      fun sup m t ↦ if net.isSupplier sup ∧ m ∈ net.nodeMat sup then s.buy sup m t else 0,
      fun c m t ↦ if net.isCustomer c ∧ m ∈ net.nodeMat c then s.dem c m t else 0,
      fun c m t ↦ if net.isCustomer c ∧ m ∈ net.nodeMat c then s.unmet c m t else 0,
      fun c m t ↦ if net.isCustomer c ∧ m ∈ net.nodeMat c then s.cancel c m t else 0⟩,
    ⟨fun p r t ↦ if flags.patp ∧ net.isPlant p ∧ r ∈ net.recipes p then es.pIn p r t else 0,
      fun p r t ↦ if flags.patp ∧ net.isPlant p ∧ r ∈ net.recipes p then es.pOut p r t else 0,
      fun a m t ↦ if flags.ftc ∧ m ∈ net.arcMat a then es.flowActive a m t else 0,
      fun u m t ↦ if flags.sla ≠ .none ∧ net.isSlaSupplier u ∧ m ∈ net.nodeMat u then
        es.slaActive u m t else 0,
      fun n m ↦ if flags.fid ∧ net.isStorageNode n ∧ m ∈ net.nodeMat n then
        |par.invInit n m - s.inv n m (Fin.last T)| else 0,
      fun n m t ↦
        if flags.nid ∧ net.isStorageNode n ∧ m ∈ net.nodeMat n then es.negDev n m t else 0,
      fun n m t ↦ if flags.nid ∧ net.isStorageNode n ∧ m ∈ net.nodeMat n then
        es.negDevActive n m t else 0⟩)
private lemma isExtFeasible_zeroExt [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) (ep : ExtParams N A M R T)
    (flags : ExtensionFlags) {s : BaseSchedule N A M R T} {es : ExtSchedule N A M R T}
    (hs : IsExtFeasible net par ep flags s es) : IsExtFeasible net par ep flags
      (zeroExt net par flags s es).1 (zeroExt net par flags s es).2 := by
  classical
  let z := zeroExt net par flags s es
  have hfa a m t (h : m ∈ net.arcMat a) : z.1.fIn a m t = s.fIn a m t ∧
      z.1.fOut a m t = s.fOut a m t := by dsimp [z, zeroExt]; simp only [h, ↓reduceIte, and_self]
  have hinv n m t (h1 : net.isStorageNode n) (h2 : m ∈ net.nodeMat n) :
      z.1.inv n m t = s.inv n m t := by dsimp [z, zeroExt]; rw [ite_eq_left ⟨h1, h2⟩]
  have hbuy n m t (h1 : net.isSupplier n) (h2 : m ∈ net.nodeMat n) :
      z.1.buy n m t = s.buy n m t := by dsimp [z, zeroExt]; rw [ite_eq_left ⟨h1, h2⟩]
  have hcu c m t (h1 : net.isCustomer c) (h2 : m ∈ net.nodeMat c) : z.1.dem c m t = s.dem c m t ∧
      z.1.unmet c m t = s.unmet c m t ∧ z.1.cancel c m t = s.cancel c m t := by
    dsimp [z, zeroExt]; simp only [h1, h2, and_self, ↓reduceIte]
  have harcO (A' : Finset A) m t : (∑ a ∈ A', if m ∈ net.arcMat a then z.1.fOut a m t else 0) =
      ∑ a ∈ A', if m ∈ net.arcMat a then s.fOut a m t else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp [z, zeroExt]; split_ifs <;> simp_all
  have harcI (A' : Finset A) m t : (∑ a ∈ A', if m ∈ net.arcMat a then z.1.fIn a m t else 0) =
      ∑ a ∈ A', if m ∈ net.arcMat a then s.fIn a m t else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp [z, zeroExt]; split_ifs <;> simp_all
  rcases hs with ⟨⟨hsd, hwb, hdb, hbb, his, hum, hvb⟩, hbc, hpatp, hftc, hsla, hfid, hnid⟩
  refine ⟨⟨⟨fun a m hm t ht ↦ by rw [(hfa _ _ _ hm).1, (hfa _ _ _ hm).2]; exact hsd.1 a m hm t ht,
      fun a m hm t ht ↦ by rw [(hfa _ _ _ hm).1]; exact hsd.2.1 a m hm t ht,
      fun a m hm t ht ↦ by rw [(hfa _ _ _ hm).2]; exact hsd.2.2 a m hm t ht⟩,
    fun w hw m hm t ht ↦ by
      have hsn := (net.isStorageNode_iff w).mpr (Or.inr hw)
      rw [harcO, harcI, hinv _ _ _ hsn hm, hinv _ _ _ hsn hm]; exact hwb w hw m hm t ht,
    fun c hc m hm t ↦ by rw [harcO, (hcu _ _ _ hc hm).1]; exact hdb c hc m hm t,
    fun sup hs m hm t ↦ by rw [harcI, hbuy _ _ _ hs hm]; exact hbb sup hs m hm t,
    ⟨fun n hn m hm ↦ by rw [hinv _ _ _ hn hm]; exact his.1 n hn m hm,
      fun a m hm ↦ by rw [(hfa _ _ _ hm).1]; exact his.2.1 a m hm,
      fun a m hm ↦ by rw [(hfa _ _ _ hm).2]; exact his.2.2.1 a m hm,
      fun c hc m hm ↦ by rw [(hcu _ _ _ hc hm).1]; exact his.2.2.2.1 c hc m hm,
      fun sup hs m hm ↦ by rw [hbuy _ _ _ hs hm]; exact his.2.2.2.2 sup hs m hm⟩,
    fun c hc m hm t ↦ by
      have h0 := hum c hc m hm t
      rw [(hcu _ _ _ hc hm).2.1, (hcu _ _ _ hc hm).1, (hcu _ _ _ hc hm).2.2]
      rcases t with ⟨_ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin (T + 1)) = 0 from rfl, prevUnmet_zero] at h0 ⊢; exact h0
      · rw [prevUnmet_succ] at h0 ⊢; rw [(hcu _ _ _ hc hm).2.1]; exact h0,
    ⟨fun a m hm t ↦ by rw [(hfa _ _ _ hm).1]; exact hvb.1 a m hm t,
      fun a m hm t ↦ by rw [(hfa _ _ _ hm).2]; exact hvb.2.1 a m hm t,
      fun n hn m hm t ↦ by rw [hinv _ _ _ hn hm]; exact hvb.2.2.1 n hn m hm t,
      fun c hc m hm t ↦ by rw [(hcu _ _ _ hc hm).1]; exact hvb.2.2.2.1 c hc m hm t,
      fun sup hs m hm t ↦ by rw [hbuy _ _ _ hs hm]; exact hvb.2.2.2.2.1 sup hs m hm t,
      fun c hc m hm t ↦ by rw [(hcu _ _ _ hc hm).2.1]; exact hvb.2.2.2.2.2 c hc m hm t⟩⟩,
    fun c hc m hm t ↦ by rw [(hcu _ _ _ hc hm).2.2]; exact hbc c hc m hm t, ?_, ?_, ?_, ?_, ?_⟩
  · cases hp : flags.patp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hpatp ⊢
    · have hpr p r t (h1 : net.isPlant p) (h2 : r ∈ net.recipes p) :
          z.1.prod p r t = s.prod p r t := by
        dsimp [z, zeroExt]; simp only [hp, Bool.not_false, h1, h2, and_self, ↓reduceIte]
      exact ⟨fun p hpl m hm t ht ↦ by
          have hsn := (net.isStorageNode_iff p).mpr (Or.inl hpl)
          rw [harcO, harcI, hinv _ _ _ hsn hm, hinv _ _ _ hsn hm, hpatp.1 p hpl m hm t ht]
          exact congrArg _ (Finset.sum_congr rfl fun r hr ↦ by rw [hpr _ _ _ hpl hr]),
        fun p hpl r hr t ↦ by rw [hpr _ _ _ hpl hr]; exact hpatp.2.1 p hpl r hr t,
        fun p hpl r hr ↦ by rw [hpr _ _ _ hpl hr]; exact hpatp.2.2 p hpl r hr⟩
    · have hpIO p r t (h1 : net.isPlant p) (h2 : r ∈ net.recipes p) :
          z.2.pIn p r t = es.pIn p r t ∧ z.2.pOut p r t = es.pOut p r t := by
        dsimp [z, zeroExt]; simp only [hp, h1, h2, and_self, ↓reduceIte]
      exact ⟨fun p hpl m hm t ht ↦ by
          have hsn := (net.isStorageNode_iff p).mpr (Or.inl hpl)
          have hio (P : R → Prop) [DecidablePred P] (f g : R → ℝ)
              (hf : ∀ r ∈ net.recipes p, f r = g r) : (∑ r ∈ net.recipes p, if P r then
                net.bom r m * f r else 0) = ∑ r ∈ net.recipes p, if P r then
                net.bom r m * g r else 0 := Finset.sum_congr rfl fun r hr ↦ by
            by_cases h0 : P r <;> simp [h0, hf r hr]
          rw [harcO, harcI, hinv _ _ _ hsn hm, hinv _ _ _ hsn hm,
            hio _ _ _ (fun _ hr ↦ (hpIO _ _ _ hpl hr).2),
            hio _ _ _ (fun _ hr ↦ (hpIO _ _ _ hpl hr).1)]; exact hpatp.1 p hpl m hm t ht,
        ⟨fun p hpl r hr t hb ↦ by
            rw [(hpIO _ _ _ hpl hr).1, (hpIO _ _ _ hpl hr).2]; exact hpatp.2.1.1 p hpl r hr t hb,
         fun p hpl r hr t hb ↦ by rw [(hpIO _ _ _ hpl hr).1]; exact hpatp.2.1.2.1 p hpl r hr t hb,
         fun p hpl r hr t hb ↦ by rw [(hpIO _ _ _ hpl hr).2]; exact hpatp.2.1.2.2 p hpl r hr t hb⟩,
        fun p hpl r hr t ↦ by
          rw [(hpIO _ _ _ hpl hr).1, (hpIO _ _ _ hpl hr).2]; exact hpatp.2.2.1 p hpl r hr t,
        fun p hpl r hr ↦ by rw [(hpIO _ _ _ hpl hr).1]; exact hpatp.2.2.2 p hpl r hr⟩
  · cases hf : flags.ftc
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [hf, ↓reduceIte] at hftc ⊢
      have hfA a m t (hm : m ∈ net.arcMat a) : z.2.flowActive a m t = es.flowActive a m t := by
        dsimp [z, zeroExt]; rw [ite_eq_left ⟨hf, hm⟩]
      exact ⟨fun a m hm t ↦ by rw [hfA _ _ _ hm, (hfa _ _ _ hm).1]; exact hftc.1 a m hm t,
        fun a m hm t ↦ by rw [hfA _ _ _ hm]; exact hftc.2 a m hm t⟩
  · have hsA (hne : flags.sla ≠ .none) sup m t (h1 : net.isSlaSupplier sup)
        (h2 : m ∈ net.nodeMat sup) : z.2.slaActive sup m t = es.slaActive sup m t := by
      dsimp [z, zeroExt]; rw [ite_eq_left ⟨hne, h1, h2⟩]
    cases hs : flags.sla
    · trivial
    · simp only [hs] at hsla ⊢; have hne : flags.sla ≠ .none := by rw [hs]; decide
      exact ⟨fun u hu m hm t ↦ by
          rw [hsA hne _ _ _ hu hm, hbuy _ _ _ hu.1 hm]; exact hsla.1 u hu m hm t,
        fun u hu m hm t ↦ by rw [hsA hne _ _ _ hu hm]; exact hsla.2 u hu m hm t⟩
    · simp only [hs] at hsla ⊢; have hne : flags.sla ≠ .none := by rw [hs]; decide
      exact ⟨fun u hu m hm t ht ↦ by
          rw [show slaWindowSum ep z.1 u m t = slaWindowSum ep s u m t from
              Finset.sum_congr rfl fun _ _ ↦ hbuy _ _ _ hu.1 hm,
            hbuy _ _ _ hu.1 hm, hsA hne _ _ _ hu hm]; exact hsla.1 u hu m hm t ht,
        fun u hu m hm t ↦ by rw [hsA hne _ _ _ hu hm]; exact hsla.2 u hu m hm t⟩
  · cases hfid_f : flags.fid <;> simp only [hfid_f, Bool.false_eq_true, ↓reduceIte] at hfid ⊢
    · exact fun n hn m hm ↦ by rw [hinv _ _ _ hn hm]; exact hfid n hn m hm
    · rw [isFidDeviation_iff_abs_le]; exact fun n hn m hm ↦ by
        rw [hinv _ _ _ hn hm]; dsimp [z, zeroExt]; rw [ite_eq_left ⟨hfid_f, hn, hm⟩]
  · cases hnid_f : flags.nid <;> simp only [hnid_f, Bool.false_eq_true, ↓reduceIte] at hnid ⊢
    · exact fun n hn m hm t ↦ by rw [hinv _ _ _ hn hm]; exact hnid n hn m hm t
    · have hnDA n m t (h1 : net.isStorageNode n) (h2 : m ∈ net.nodeMat n) :
          z.2.negDev n m t = es.negDev n m t ∧ z.2.negDevActive n m t = es.negDevActive n m t := by
        dsimp [z, zeroExt]; simp only [hnid_f, h1, h2, and_self, ↓reduceIte]
      exact ⟨fun n hn m hm t ↦ by
          rw [(hnDA _ _ _ hn hm).1, (hnDA _ _ _ hn hm).2, hinv _ _ _ hn hm]
          exact hnid.1 n hn m hm t,
        fun n hn m hm t ↦ by rw [(hnDA _ _ _ hn hm).2]; exact hnid.2 n hn m hm t⟩
private lemma extProfit_le_zeroExt [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) (ep : ExtParams N A M R T)
    (flags : ExtensionFlags) {s : BaseSchedule N A M R T} {es : ExtSchedule N A M R T}
    (hs : IsExtFeasible net par ep flags s es) (hDevNonneg : flags.fid = true →
      ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, 0 ≤ ep.costDev n m) :
    extProfit net par ep flags s es ≤ extProfit net par ep flags
      (zeroExt net par flags s es).1 (zeroExt net par flags s es).2 := by
  classical
  let s0 := (zeroExt net par flags s es).1; let es0 := (zeroExt net par flags s es).2
  dsimp only [extProfit]; refine add_le_add (sub_le_sub (sub_le_sub (le_of_eq ?_) ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun t _ ↦ congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun m hm ↦ by
          dsimp [s0, zeroExt]; simp only [net.mem_customers_iff.mp hc, hm, and_self, ↓reduceIte])
        (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m hm ↦ by
          dsimp [s0, zeroExt]; rw [ite_eq_left hm]))
        (Finset.sum_congr rfl fun sup hsup ↦ Finset.sum_congr rfl fun m hm ↦ by
          dsimp [s0, zeroExt]; rw [ite_eq_left ⟨net.mem_suppliers_iff.mp hsup, hm⟩]))
        (Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun r hr ↦ by
          cases hp_f : flags.patp <;> dsimp [s0, es0, zeroExt] <;> simp only [hp_f, Bool.not_false,
            net.mem_plants_iff.mp hp, hr, and_self, ↓reduceIte]))
      (Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ by
        dsimp [s0, zeroExt]; rw [ite_eq_left ⟨net.mem_storageNodes_iff.mp hn, hm⟩]).symm
  · cases h : flags.ftc <;> simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ hm ↦ by dsimp [es0, zeroExt]; rw [ite_eq_left ⟨h, hm⟩])
  · cases h : flags.fid <;> simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
    have hdev := hs.2.2.2.2.2.1; simp only [h, ↓reduceIte, isFidDeviation_iff_abs_le] at hdev
    refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun m hm ↦ ?_
    have hsn := net.mem_storageNodes_iff.mp hn; dsimp [es0, zeroExt]; rw [ite_eq_left ⟨h, hsn, hm⟩]
    exact mul_le_mul_of_nonneg_left (hdev n hsn m hm) (hDevNonneg h n hsn m hm)
  · cases h : flags.nid <;> simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
    exact le_of_eq (Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        dsimp [es0, zeroExt]; rw [ite_eq_left ⟨h, net.mem_storageNodes_iff.mp hn, hm⟩])

/-- Attainment of global MILP optimality for every model in the 48-configuration extension
family: whenever the feasible region is nonempty on a finite supply chain network and finite
horizon (and FID deviation penalties `λ^{Dev}_{mn}` are nonnegative when FID is active), there
exists a globally optimal schedule pair `(s^*, es^*)`. -/
theorem exists_isExtOptimal_of_feasible [Fintype N] [Fintype A] [Finite M] [Finite R]
    [DecidableEq N] [DecidableEq M] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (ep : ExtParams N A M R T) (flags : ExtensionFlags)
    (hDevNonneg : flags.fid = true →
      ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, 0 ≤ ep.costDev n m)
    (hne : ∃ s₀ : BaseSchedule N A M R T, ∃ es₀ : ExtSchedule N A M R T,
      IsExtFeasible net par ep flags s₀ es₀) :
    ∃ sStar : BaseSchedule N A M R T, ∃ esStar : ExtSchedule N A M R T,
      IsExtOptimal net par ep flags sStar esStar := by
  classical
  let _ := Fintype.ofFinite M; let _ := Fintype.ofFinite R; let e := pairEquiv N A M R T
  let objVec (v : PairVec N A M R T) : ℝ := extProfit net par ep flags (e.symm v).1 (e.symm v).2
  let zVec (v : PairVec N A M R T) : PairVec N A M R T :=
    e (zeroExt net par flags (e.symm v).1 (e.symm v).2)
  let F : Set (PairVec N A M R T) :=
    {v | IsExtFeasible net par ep flags (e.symm v).1 (e.symm v).2} ∩ {v | zVec v = v}
  let hi1 := pack3 (fun a m t ↦ max 0 (par.flowUpper a m t))
    (fun a m t ↦ max 0 (par.flowUpper a m t)) (fun _ _ _ ↦ 1)
  let lo3 := pack8 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun n m t ↦ min 0 (-par.invLower n m t)) (fun _ _ _ ↦ 0)
  let hi3 := pack8 (fun n m t ↦ max 0 (par.invUpper n m t))
    (fun sup m t ↦ max 0 (par.buyUpper sup m t)) (fun c m t ↦ max 0 (par.demUpper c m t))
    (fun c m t ↦ max 0 (par.unmetUpper c m t)) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 1)
  let B : Set (PairVec N A M R T) := (Set.pi Set.univ fun i ↦ Set.pi Set.univ fun a ↦
      Set.pi Set.univ fun m ↦ Set.pi Set.univ fun t ↦ Set.Icc (0 : ℝ) (hi1 i a m t)) ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun p ↦ Set.pi Set.univ fun r ↦
      Set.pi Set.univ fun t ↦ Set.Icc (0 : ℝ) (max 0 (par.prodUpper p r t))) ×ˢ
    (Set.pi Set.univ fun i ↦ Set.pi Set.univ fun n ↦ Set.pi Set.univ fun m ↦
      Set.pi Set.univ fun t ↦ Set.Icc (lo3 i n m t) (hi3 i n m t)) ×ˢ
    (Set.pi Set.univ fun n ↦ Set.pi Set.univ fun m ↦
      Set.Icc (0 : ℝ) (|par.invInit n m| + max 0 (par.invUpper n m (Fin.last T))))
  have hB_compact : IsCompact B := (isCompact_pi4 (fun _ _ _ _ ↦ 0) hi1).prod
    ((isCompact_pi4 (fun _ _ _ _ ↦ 0) (fun _ p r t ↦ max 0 (par.prodUpper p r t))).prod
      ((isCompact_pi4 lo3 hi3).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  have hFB : F ⊆ B := by
    let bx (P : Prop) {x u : ℝ} (h : P → 0 ≤ x ∧ x ≤ u) (hz : ¬ P → x = 0) :
        0 ≤ x ∧ x ≤ max 0 u := by
      by_cases hp : P
      · exact ⟨(h hp).1, (h hp).2.trans (le_max_right _ _)⟩
      · rw [hz hp]; exact ⟨le_rfl, le_max_left _ _⟩
    let bn (P : Prop) {x : ℝ} (h : P → Optimization.IsBinary x) (hz : ¬ P → x = 0) :
        0 ≤ x ∧ x ≤ 1 := by
      by_cases hp : P
      · exact ⟨(h hp).nonneg, (h hp).le_one⟩
      · rw [hz hp]; exact ⟨le_rfl, zero_le_one⟩
    rintro v ⟨⟨⟨_, _, _, _, _, _, hvb⟩, hbc, hpatp, hftc, hsla, _, hnid⟩, hz⟩
    have h1z i a m t := congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst hz) i) a) m) t
    have h2z i p r t :=
      congrFun (congrFun (congrFun (congrFun (congrArg (fun x ↦ x.2.1) hz) i) p) r) t
    have h3z i n m t :=
      congrFun (congrFun (congrFun (congrFun (congrArg (fun x ↦ x.2.2.1) hz) i) n) m) t
    have h4z n m := congrFun (congrFun (congrArg (fun x ↦ x.2.2.2) hz) n) m
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i _ a _ m _ t _; fin_cases i <;> dsimp [hi1, pack3]
      · exact bx _ (fun h ↦ hvb.1 a m h t) fun hn ↦ (h1z 0 a m t).symm.trans (ite_eq_right hn)
      · exact bx _ (fun h ↦ hvb.2.1 a m h t) fun hn ↦ (h1z 1 a m t).symm.trans (ite_eq_right hn)
      · exact bn (flags.ftc ∧ m ∈ net.arcMat a)
          (fun ha ↦ by simp only [ha.1, ↓reduceIte] at hftc; exact hftc.2 a m ha.2 t)
          fun hn ↦ (h1z 2 a m t).symm.trans (ite_eq_right hn)
    · intro i _ p _ r _ t _; fin_cases i <;> dsimp
      · exact bx (!flags.patp ∧ net.isPlant p ∧ r ∈ net.recipes p) (fun hp ↦ by
            simp only [(by simpa using hp.1 : flags.patp = false), Bool.false_eq_true, ↓reduceIte]
              at hpatp; exact hpatp.2.1 p hp.2.1 r hp.2.2 t)
          fun hn ↦ (h2z 0 p r t).symm.trans (ite_eq_right hn)
      · exact bx (flags.patp ∧ net.isPlant p ∧ r ∈ net.recipes p) (fun hp ↦ by
            simp only [hp.1, ↓reduceIte] at hpatp; exact (hpatp.2.2.1 p hp.2.1 r hp.2.2 t).1)
          fun hn ↦ (h2z 1 p r t).symm.trans (ite_eq_right hn)
      · exact bx (flags.patp ∧ net.isPlant p ∧ r ∈ net.recipes p) (fun hp ↦ by
            simp only [hp.1, ↓reduceIte] at hpatp; exact (hpatp.2.2.1 p hp.2.1 r hp.2.2 t).2)
          fun hn ↦ (h2z 2 p r t).symm.trans (ite_eq_right hn)
    · intro i _ n _ m _ t _; fin_cases i <;> dsimp [lo3, hi3, pack8]
      · exact bx _ (fun h ↦ hvb.2.2.1 n h.1 m h.2 t)
          fun hn ↦ (h3z 0 n m t).symm.trans (ite_eq_right hn)
      · exact bx _ (fun h ↦ hvb.2.2.2.2.1 n h.1 m h.2 t)
          fun hn ↦ (h3z 1 n m t).symm.trans (ite_eq_right hn)
      · exact bx _ (fun h ↦ hvb.2.2.2.1 n h.1 m h.2 t)
          fun hn ↦ (h3z 2 n m t).symm.trans (ite_eq_right hn)
      · exact bx _ (fun h ↦ hvb.2.2.2.2.2 n h.1 m h.2 t)
          fun hn ↦ (h3z 3 n m t).symm.trans (ite_eq_right hn)
      · exact bn _ (fun h ↦ hbc n h.1 m h.2 t) fun hn ↦ (h3z 4 n m t).symm.trans (ite_eq_right hn)
      · exact bn (flags.sla ≠ .none ∧ net.isSlaSupplier n ∧ m ∈ net.nodeMat n) (fun hs ↦ by
            cases h : flags.sla <;> simp only [h] at hsla <;>
              first | exact absurd h hs.1 | exact hsla.2 n hs.2.1 m hs.2.2 t)
          fun hn ↦ (h3z 5 n m t).symm.trans (ite_eq_right hn)
      · by_cases hn : flags.nid ∧ net.isStorageNode n ∧ m ∈ net.nodeMat n
        · simp only [hn.1, ↓reduceIte] at hnid
          have hg := hnid.1 n hn.2.1 m hn.2.2 t; have hz := hnid.2 n hn.2.1 m hn.2.2 t
          dsimp [e, pairEquiv] at hg hz; refine ⟨?_, hg.2.2.2⟩
          rcases (Optimization.isBinary_iff _).mp hz with h0 | h1
          · rw [h0, mul_zero] at hg; exact (min_le_left _ _).trans hg.2.2.1
          · rw [h1, mul_one] at hg; exact (min_le_right _ _).trans hg.2.2.1
        · rw [(h3z 6 n m t).symm.trans (ite_eq_right hn)]; exact ⟨min_le_left _ _, le_rfl⟩
      · exact bn (flags.nid ∧ net.isStorageNode n ∧ m ∈ net.nodeMat n) (fun hn ↦ by
            simp only [hn.1, ↓reduceIte] at hnid; exact hnid.2 n hn.2.1 m hn.2.2 t)
          fun hn ↦ (h3z 7 n m t).symm.trans (ite_eq_right hn)
    · intro n _ m _; by_cases hn : flags.fid ∧ net.isStorageNode n ∧ m ∈ net.nodeMat n
      · rw [(h4z n m).symm.trans (ite_eq_left hn)]
        have hi := hvb.2.2.1 n hn.2.1 m hn.2.2 (Fin.last T); dsimp [e, pairEquiv] at hi ⊢
        have hab : |v.2.2.1 0 n m (Fin.last T)| ≤ max 0 (par.invUpper n m (Fin.last T)) := by
          rw [abs_of_nonneg hi.1]; exact hi.2.trans (le_max_right _ _)
        exact ⟨abs_nonneg _, by linarith [abs_sub (par.invInit n m) (v.2.2.1 0 n m (Fin.last T))]⟩
      · rw [(h4z n m).symm.trans (ite_eq_right hn)]
        exact ⟨le_rfl, add_nonneg (abs_nonneg _) (le_max_left _ _)⟩
  have h1c i a m t : Continuous (fun v : PairVec N A M R T ↦ v.1 i a m t) :=
    (continuous_apply t).comp ((continuous_apply m).comp
      ((continuous_apply a).comp ((continuous_apply i).comp continuous_fst)))
  have h2c i p r t : Continuous (fun v : PairVec N A M R T ↦ v.2.1 i p r t) :=
    (continuous_apply t).comp ((continuous_apply r).comp
      ((continuous_apply p).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))
  have h3c i n m t : Continuous (fun v : PairVec N A M R T ↦ v.2.2.1 i n m t) :=
    (continuous_apply t).comp ((continuous_apply m).comp ((continuous_apply n).comp
      ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
  have h4c n m : Continuous (fun v : PairVec N A M R T ↦ v.2.2.2 n m) := (continuous_apply m).comp
    ((continuous_apply n).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hzVec_cont : Continuous zVec := Continuous.prodMk
    (continuous_pi fun i ↦ continuous_pi fun a ↦ continuous_pi fun m ↦ continuous_pi fun t ↦ by
      fin_cases i <;> dsimp [zVec, e, pairEquiv, zeroExt, pack3] <;> exact cite (h1c _ a m t))
    (Continuous.prodMk
      (continuous_pi fun i ↦ continuous_pi fun p ↦ continuous_pi fun r ↦ continuous_pi fun t ↦ by
        fin_cases i <;> dsimp [zVec, e, pairEquiv, zeroExt, pack3] <;> exact cite (h2c _ p r t))
      (Continuous.prodMk
        (continuous_pi fun i ↦ continuous_pi fun n ↦ continuous_pi fun m ↦ continuous_pi fun t ↦ by
          fin_cases i <;> dsimp [zVec, e, pairEquiv, zeroExt, pack8] <;> exact cite (h3c _ n m t))
        (continuous_pi fun n ↦ continuous_pi fun m ↦ by
          dsimp [zVec, e, pairEquiv, zeroExt]
          exact cite (Continuous.abs (continuous_const.sub (h3c 0 n m (Fin.last T)))))))
  have hF_closed : IsClosed F := by
    let k (c : ℝ) : Continuous (fun _ : PairVec N A M R T ↦ c) := continuous_const
    let cl {f g : PairVec N A M R T → ℝ} (hf : Continuous f) (hg : Continuous g) :=
      isClosed_le hf hg
    let ce {f g : PairVec N A M R T → ℝ} (hf : Continuous f) (hg : Continuous g) :=
      isClosed_eq hf hg
    let bn {f : PairVec N A M R T → ℝ} (hf : Continuous f) := isClosed_bin hf
    let fs (i : Fin 3) (A' : Finset A) m t := csum A' fun a _ ↦
      cite (P := m ∈ net.arcMat a) (h1c i a m t)
    refine IsClosed.inter (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
        (IsClosed.and ?_ (IsClosed.and ?_ ?_)))))) (isClosed_eq hzVec_cont continuous_id)
    · refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
          (IsClosed.and ?_ (IsClosed.and ?_ ?_)))))
      · exact (isClosed_fa3' fun a m t _ ↦ isClosed_forall fun h ↦ ce (h1c 0 a m t)
            (h1c 1 a m ⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le h⟩)).and
          ((isClosed_fa3' fun a m t _ ↦ isClosed_imp fun _ ↦ ce (h1c 0 a m t) (k 0)).and
            (isClosed_fa3' fun a m t _ ↦ isClosed_imp fun _ ↦ ce (h1c 1 a m t) (k 0)))
      · exact isClosed_fa3 fun w m t _ _ ↦ isClosed_forall fun ht ↦ ce (h3c 0 w m t)
          (((h3c 0 w m ⟨t.val - 1, by omega⟩).add (fs 1 (net.inArcs w) m t)).sub
            (fs 0 (net.outArcs w) m t))
      · exact isClosed_fa3 fun c m t _ _ ↦ ce (h3c 2 c m t) (fs 1 (net.inArcs c) m t)
      · exact isClosed_fa3 fun s' m t _ _ ↦ ce (h3c 1 s' m t) (fs 0 (net.outArcs s') m t)
      · exact (isClosed_init par.invInit (fun n m ↦ h3c 0 n m 0)).and
          ((isClosed_init' par.fInInit (fun a m ↦ h1c 0 a m 0)).and
            ((isClosed_init' par.fOutInit (fun a m ↦ h1c 1 a m 0)).and
              ((isClosed_init par.demInit (fun c m ↦ h3c 2 c m 0)).and
                (isClosed_init par.buyInit (fun sup m ↦ h3c 1 sup m 0)))))
      · refine isClosed_fa3 fun c m t _ _ ↦ ce (h3c 3 c m t)
          (Continuous.add (Continuous.sub ?_ (h3c 2 c m t)) ((k _).mul ((k _).sub (h3c 4 c m t))))
        rcases t with ⟨_ | k', hk⟩
        · rw [show (fun v : PairVec N A M R T ↦ prevUnmet par (e.symm v).1 c m ⟨0, hk⟩) =
            fun _ ↦ par.unmetPrevInit c m from by
              funext v; exact prevUnmet_zero par (e.symm v).1 c m]; exact k _
        · rw [show (fun v : PairVec N A M R T ↦ prevUnmet par (e.symm v).1 c m ⟨k' + 1, hk⟩) =
            fun v ↦ v.2.2.1 3 c m ⟨k', by omega⟩ from by
              funext v; exact prevUnmet_succ par (e.symm v).1 c m hk]
          exact h3c 3 c m ⟨k', by omega⟩
      · exact (isClosed_fa3' fun a m t _ ↦ (cl (k 0) (h1c 0 a m t)).and
            (cl (h1c 0 a m t) (k _))).and
          ((isClosed_fa3' fun a m t _ ↦ (cl (k 0) (h1c 1 a m t)).and (cl (h1c 1 a m t) (k _))).and
            ((isClosed_box0 par.invUpper (h3c 0)).and ((isClosed_box0 par.demUpper (h3c 2)).and
              ((isClosed_box0 par.buyUpper (h3c 1)).and (isClosed_box0 par.unmetUpper (h3c 3))))))
    · exact isClosed_fa3 fun c m t _ _ ↦ bn (h3c 4 c m t)
    · cases flags.patp <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (isClosed_fa3 fun p m t _ _ ↦ isClosed_forall fun ht ↦ ce (h3c 0 p m t)
            ((((h3c 0 p m ⟨t.val - 1, by omega⟩).add (fs 1 (net.inArcs p) m t)).sub
              (fs 0 (net.outArcs p) m t)).add (csum _ fun r _ ↦ (k _).mul (h2c 0 p r t)))).and
          ((isClosed_box0 par.prodUpper (h2c 0)).and
            (isClosed_init par.prodInit (fun p r ↦ h2c 0 p r 0)))
      · exact (isClosed_fa3 fun p m t _ _ ↦ isClosed_forall fun ht ↦ ce (h3c 0 p m t)
            (((((h3c 0 p m ⟨t.val - 1, by omega⟩).add (fs 1 (net.inArcs p) m t)).sub
              (fs 0 (net.outArcs p) m t)).add
              (csum _ fun r _ ↦ cite ((k _).mul (h2c 2 p r t)))).add
              (csum _ fun r _ ↦ cite ((k _).mul (h2c 1 p r t))))).and
          (((isClosed_fa3 fun p r t _ _ ↦ isClosed_forall fun h ↦ ce (h2c 1 p r t)
              (h2c 2 p r ⟨t.val + ep.prodDelay p r t, Nat.lt_succ_of_le h⟩)).and
            ((isClosed_fa3 fun p r t _ _ ↦ isClosed_imp fun _ ↦ ce (h2c 1 p r t) (k 0)).and
              (isClosed_fa3 fun p r t _ _ ↦ isClosed_imp fun _ ↦ ce (h2c 2 p r t) (k 0)))).and
            ((isClosed_fa3 fun p r t _ _ ↦ ((cl (k _) (h2c 1 p r t)).and
                (cl (h2c 1 p r t) (k _))).and
                ((cl (k _) (h2c 2 p r t)).and (cl (h2c 2 p r t) (k _)))).and
              (isClosed_init par.prodInit (fun p r ↦ h2c 1 p r 0))))
    · cases flags.ftc <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isClosed_univ
      · exact (isClosed_fa3' fun a m t _ ↦ (cl ((k _).mul (h1c 2 a m t)) (h1c 0 a m t)).and
            (cl (h1c 0 a m t) ((k _).mul (h1c 2 a m t)))).and
          (isClosed_fa3' fun a m t _ ↦ bn (h1c 2 a m t))
    · cases flags.sla
      · exact isClosed_univ
      · exact (isClosed_fa3 fun sup m t _ _ ↦ (cl ((k _).mul (h3c 5 sup m t)) (h3c 1 sup m t)).and
            (cl (h3c 1 sup m t) ((k _).mul (h3c 5 sup m t)))).and
          (isClosed_fa3 fun sup m t _ _ ↦ bn (h3c 5 sup m t))
      · exact (isClosed_fa3 fun sup m t _ _ ↦ isClosed_imp fun _ ↦
            (cl (h3c 1 sup m t) ((k _).mul (h3c 5 sup m t))).and
              ((cl ((k _).mul (h3c 5 sup m t)) (csum _ fun t' _ ↦ h3c 1 sup m t')).and
                (cl (csum _ fun t' _ ↦ h3c 1 sup m t')
                  ((k _).add ((k _).mul ((k _).sub (h3c 5 sup m t))))))).and
          (isClosed_fa3 fun sup m t _ _ ↦ bn (h3c 5 sup m t))
    · cases flags.fid <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isClosed_init (fun n m ↦ par.invInit n m) (fun n m ↦ h3c 0 n m (Fin.last T))
      · refine isClosed_forall fun n ↦ isClosed_imp fun _ ↦ isClosed_forall fun m ↦
          isClosed_imp fun _ ↦ ?_; simp only [Optimization.isSymmLinearEpigraph_iff]
        exact (cl (((k _).mul ((k _).sub (h3c 0 n m (Fin.last T)))).add (k _)) (h4c n m)).and
          (cl (((k _).mul ((k _).sub (h3c 0 n m (Fin.last T)))).add (k _)) (h4c n m))
    · cases flags.nid <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact isClosed_fa3 fun n m t _ _ ↦ cl (k _) (h3c 0 n m t)
      · exact (isClosed_fa3 fun n m t _ _ ↦ (cl (h3c 6 n m t) ((h3c 0 n m t).sub (k _))).and
            ((cl (((h3c 0 n m t).sub (k _)).add ((k _).mul ((k _).sub (h3c 7 n m t))))
                (h3c 6 n m t)).and
              ((cl ((k _).mul (h3c 7 n m t)) (h3c 6 n m t)).and (cl (h3c 6 n m t) (k _))))).and
          (isClosed_fa3 fun n m t _ _ ↦ bn (h3c 7 n m t))
  have hobj_cont : Continuous objVec := by
    let cm (c : ℝ) {f : PairVec N A M R T → ℝ} (hf : Continuous f) :
        Continuous (fun v : PairVec N A M R T ↦ c * f v) := continuous_const.mul hf
    refine Continuous.add (Continuous.sub (Continuous.sub ?_ ?_) ?_) ?_
    · refine csum _ fun t _ ↦ Continuous.sub (Continuous.sub (Continuous.sub
        (Continuous.sub ?_ ?_) ?_) ?_) ?_
      · exact csum _ fun c _ ↦ csum _ fun m _ ↦
          ((cm _ (h3c 2 c m t)).sub (cm _ (h3c 3 c m t))).sub (cm _ (h3c 4 c m t))
      · exact csum _ fun a _ ↦ csum _ fun m _ ↦ cm _ (h1c 1 a m t)
      · exact csum _ fun sup _ ↦ csum _ fun m _ ↦ cm _ (h3c 1 sup m t)
      · exact csum _ fun p _ ↦ csum _ fun r _ ↦ by
          by_cases h : flags.patp <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
          · exact cm _ (h2c 1 p r t)
          · exact cm _ (h2c 0 p r t)
      · exact csum _ fun n _ ↦ csum _ fun m _ ↦ cm _ (h3c 0 n m t)
    · exact cite (csum _ fun t _ ↦ csum _ fun a _ ↦ csum _ fun m _ ↦ cm _ (h1c 2 a m t))
    · exact cite (csum _ fun n _ ↦ csum _ fun m _ ↦ cm _ (h4c n m))
    · exact cite (csum _ fun n _ ↦ csum _ fun m _ ↦ csum _ fun t _ ↦ cm _ (h3c 6 n m t))
  have hmemZ s' es' :
      zVec (e (zeroExt net par flags s' es')) = e (zeroExt net par flags s' es') := by
    apply e.symm.injective; simp only [zVec, Equiv.symm_apply_apply]
    ext <;> dsimp [zeroExt] <;> split_ifs <;> simp_all
  have hzMem s' es' (h : IsExtFeasible net par ep flags s' es') :
      e (zeroExt net par flags s' es') ∈ F :=
    ⟨by simpa [e, Equiv.symm_apply_apply] using isExtFeasible_zeroExt net par ep flags h,
      hmemZ s' es'⟩
  obtain ⟨s₀, es₀, hs₀⟩ := hne
  obtain ⟨vStar, hvStarF, hvStarMax⟩ := (hB_compact.of_isClosed_subset hF_closed hFB).exists_isMaxOn
    ⟨e (zeroExt net par flags s₀ es₀), hzMem s₀ es₀ hs₀⟩ hobj_cont.continuousOn
  refine ⟨(e.symm vStar).1, (e.symm vStar).2, hvStarF.1, fun s' es' hs' ↦ ?_⟩
  have hle := hvStarMax (hzMem s' es' hs')
  dsimp [objVec] at hle; rw [Equiv.symm_apply_apply] at hle
  exact (extProfit_le_zeroExt net par ep flags hs' hDevNonneg).trans hle

end Unified48Models

end Papers.arxiv_2412_08046

