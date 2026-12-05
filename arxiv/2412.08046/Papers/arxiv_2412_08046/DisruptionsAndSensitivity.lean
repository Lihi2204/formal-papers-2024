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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disruption Modeling, Characterization, and Penalty Sensitivity

Formalizes `arXiv:2412.08046v1` Section 4 (`disruptions.tex`) and Sections 6.3–6.4 (`results.tex`):

- **Bound-tightening disruptions**: `IsBoundTightened`, immediate (`t₀ = 0`) vs. scheduled
  (`0 < t₀`) windowed disruptions (`IsWindowBoundTightened`, `IsImmediateDisruption`,
  `IsScheduledDisruption`), shutdown profiles (`IsShutdown`), feasibility inclusion, optimal-profit
  monotonicity across severities and durations, and shutdown flow/production forcing.
- **Lead-time disruptions**: `IsDelayIncreased`, horizon cutoff inflow zeroing, initial-window
  outflow zeroing, and feasibility preservation on alternative routes avoiding disrupted arcs.
- **Economic parameter perturbations**: `SamePhysicalParams`, affine `baseProfit` linearity in `λ`,
  monotone profit comparison, stability bounds, and convexity of optimal profit.
- **Forced fulfillment and FID recovery**: `IsForcedOrder`, cumulative and on-time delivery
  bounds, terminal-recovery infeasibility, and recovery via `Optimization.IsSymmLinearEpigraph`.
- **Penalty sensitivity**: `withUniformPenalties`, antitone and convex optimal profit over
  `[0, ∞) × [0, ∞)`, and zero-unmet / zero-cancellation plateau invariance theorems.

## Source correspondence

- `sections/disruptions.tex`: Section 4 (disruption modeling).
- `sections/results.tex`: Sections 6.3–6.4 (characterization and
  penalty sensitivity).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08046

section SharedParameterComparisons

variable {N A M R : Type*} {T : ℕ}

/-- Agreement of two parameter records on all non-upper-bound fields (orders, buffer stocks,
shipping delays, initial states, and all economic prices and costs). -/
def SameNonUpperParams (par₁ par₂ : BaseParams N A M R T) : Prop :=
  par₁.order = par₂.order ∧ par₁.bufferStock = par₂.bufferStock ∧
  par₁.bufferFrac = par₂.bufferFrac ∧ par₁.shipDelay = par₂.shipDelay ∧
  par₁.fInInit = par₂.fInInit ∧ par₁.fOutInit = par₂.fOutInit ∧ par₁.prodInit = par₂.prodInit ∧
  par₁.invInit = par₂.invInit ∧ par₁.buyInit = par₂.buyInit ∧ par₁.demInit = par₂.demInit ∧
  par₁.unmetPrevInit = par₂.unmetPrevInit ∧ par₁.priceDem = par₂.priceDem ∧
  par₁.costUnmet = par₂.costUnmet ∧ par₁.costCancel = par₂.costCancel ∧
  par₁.costFlow = par₂.costFlow ∧ par₁.costBuy = par₂.costBuy ∧ par₁.costProd = par₂.costProd ∧
  par₁.costInv = par₂.costInv

lemma sameNonUpperParams_def (par₁ par₂ : BaseParams N A M R T) :
    SameNonUpperParams par₁ par₂ =
      (par₁.order = par₂.order ∧ par₁.bufferStock = par₂.bufferStock ∧
        par₁.bufferFrac = par₂.bufferFrac ∧ par₁.shipDelay = par₂.shipDelay ∧
        par₁.fInInit = par₂.fInInit ∧ par₁.fOutInit = par₂.fOutInit ∧
        par₁.prodInit = par₂.prodInit ∧ par₁.invInit = par₂.invInit ∧
        par₁.buyInit = par₂.buyInit ∧ par₁.demInit = par₂.demInit ∧
        par₁.unmetPrevInit = par₂.unmetPrevInit ∧ par₁.priceDem = par₂.priceDem ∧
        par₁.costUnmet = par₂.costUnmet ∧ par₁.costCancel = par₂.costCancel ∧
        par₁.costFlow = par₂.costFlow ∧ par₁.costBuy = par₂.costBuy ∧
        par₁.costProd = par₂.costProd ∧ par₁.costInv = par₂.costInv) := rfl

@[simp, grind =]
lemma sameNonUpperParams_iff (par₁ par₂ : BaseParams N A M R T) :
    SameNonUpperParams par₁ par₂ ↔
      par₁.order = par₂.order ∧ par₁.bufferStock = par₂.bufferStock ∧
        par₁.bufferFrac = par₂.bufferFrac ∧ par₁.shipDelay = par₂.shipDelay ∧
        par₁.fInInit = par₂.fInInit ∧ par₁.fOutInit = par₂.fOutInit ∧
        par₁.prodInit = par₂.prodInit ∧ par₁.invInit = par₂.invInit ∧
        par₁.buyInit = par₂.buyInit ∧ par₁.demInit = par₂.demInit ∧
        par₁.unmetPrevInit = par₂.unmetPrevInit ∧ par₁.priceDem = par₂.priceDem ∧
        par₁.costUnmet = par₂.costUnmet ∧ par₁.costCancel = par₂.costCancel ∧
        par₁.costFlow = par₂.costFlow ∧ par₁.costBuy = par₂.costBuy ∧
        par₁.costProd = par₂.costProd ∧ par₁.costInv = par₂.costInv := Iff.rfl

theorem sameNonUpperParams_refl (par : BaseParams N A M R T) : SameNonUpperParams par par := by simp

theorem sameNonUpperParams_symm {par₁ par₂ : BaseParams N A M R T}
    (h : SameNonUpperParams par₁ par₂) : SameNonUpperParams par₂ par₁ :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm,
    h11.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h17.symm, h18.symm⟩

theorem sameNonUpperParams_trans {par₁ par₂ par₃ : BaseParams N A M R T}
    (h₁₂ : SameNonUpperParams par₁ par₂) (h₂₃ : SameNonUpperParams par₂ par₃) :
    SameNonUpperParams par₁ par₃ :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h₁₂
  let ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩ := h₂₃
  ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
    a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12,
    a13.trans b13, a14.trans b14, a15.trans b15, a16.trans b16, a17.trans b17, a18.trans b18⟩

/-- Optimal base MILP profit over feasible schedules, defaulting to `0` if infeasible. -/
noncomputable def optimalBaseProfit [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) : ℝ :=
  sSup {v : ℝ | ∃ s : BaseSchedule N A M R T, IsBaseFeasible net par s ∧ baseProfit net par s = v}

lemma optimalBaseProfit_def [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) :
    optimalBaseProfit net par = sSup {v : ℝ | ∃ s : BaseSchedule N A M R T,
      IsBaseFeasible net par s ∧ baseProfit net par s = v} := rfl

private lemma baseProfit_eq [Fintype N] [Fintype A] (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) :
    baseProfit net par s = ∑ t : Fin (T + 1), ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
        (par.priceDem c m t * s.dem c m t - par.costUnmet c m t * s.unmet c m t -
          par.costCancel c m t * s.cancel c m t)) -
      (∑ a : A, ∑ m ∈ net.arcMat a, par.costFlow a m t * s.fOut a m t) -
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup, par.costBuy sup m t * s.buy sup m t) -
      (∑ p ∈ net.plants, ∑ r ∈ net.recipes p, par.costProd p r t * s.prod p r t) -
      (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n, par.costInv n m t * s.inv n m t)) := rfl

private noncomputable def profitUpperBound [Fintype N] [Fintype A]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) : ℝ :=
  ∑ t : Fin (T + 1), ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
        (max 0 (par.priceDem c m t) * max 0 (par.demUpper c m t) +
          max 0 (-par.costUnmet c m t) * max 0 (par.unmetUpper c m t) +
          max 0 (-par.costCancel c m t))) +
      (∑ a : A, ∑ m ∈ net.arcMat a, max 0 (-par.costFlow a m t) * max 0 (par.flowUpper a m t)) +
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup,
        max 0 (-par.costBuy sup m t) * max 0 (par.buyUpper sup m t)) +
      (∑ p ∈ net.plants, ∑ r ∈ net.recipes p,
        max 0 (-par.costProd p r t) * max 0 (par.prodUpper p r t)) +
      (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        max 0 (-par.costInv n m t) * max 0 (par.invUpper n m t)))

private lemma neg_sum_mul_le_max {ι κ : Type*} (S : Finset ι) (T : ι → Finset κ)
    (c x u : ι → κ → ℝ) (hbd : ∀ i ∈ S, ∀ j ∈ T i, 0 ≤ x i j ∧ x i j ≤ u i j) :
    -(∑ i ∈ S, ∑ j ∈ T i, c i j * x i j) ≤
      ∑ i ∈ S, ∑ j ∈ T i, max 0 (-c i j) * max 0 (u i j) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_; rw [← neg_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_right 0 (-c i j)) (hbd i hi j hj).1).trans
    (mul_le_mul_of_nonneg_left ((hbd i hi j hj).2.trans (le_max_right 0 (u i j))) (le_max_left 0 _))

private lemma baseProfit_le_explicit_bound [Fintype N] [Fintype A]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    {s : BaseSchedule N A M R T} (hvb : IsVarBounds net par s) (hbc : IsBinaryCancel net s) :
    baseProfit net par s ≤ profitUpperBound net par := by
  have hmul : ∀ {a x u : ℝ}, 0 ≤ x → x ≤ u → a * x ≤ max 0 a * max 0 u := fun {a x u} hx hxu ↦
    (mul_le_mul_of_nonneg_right (le_max_right 0 a) hx).trans
      (mul_le_mul_of_nonneg_left (hxu.trans (le_max_right 0 u)) (le_max_left 0 a))
  simp only [baseProfit_eq, profitUpperBound]; refine Finset.sum_le_sum fun t _ ↦ ?_
  have h1 : ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, (par.priceDem c m t * s.dem c m t -
        par.costUnmet c m t * s.unmet c m t - par.costCancel c m t * s.cancel c m t) ≤
      ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, (max 0 (par.priceDem c m t) *
        max 0 (par.demUpper c m t) + max 0 (-par.costUnmet c m t) *
        max 0 (par.unmetUpper c m t) + max 0 (-par.costCancel c m t)) := by
    refine Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun m hm ↦ ?_
    have hcr := net.mem_customers_iff.mp hc
    have hC := hmul (hbc c hcr m hm t).nonneg (hbc c hcr m hm t).le_one
      (a := -par.costCancel c m t) (u := 1)
    rw [neg_mul, max_eq_right zero_le_one, mul_one] at hC
    linarith [hmul (hvb.2.2.2.2.1 c hcr m hm t).1 (hvb.2.2.2.2.1 c hcr m hm t).2
        (a := par.priceDem c m t),
      neg_mul (par.costUnmet c m t) (s.unmet c m t) ▸ hmul (hvb.2.2.2.2.2.2 c hcr m hm t).1
        (hvb.2.2.2.2.2.2 c hcr m hm t).2 (a := -par.costUnmet c m t)]
  linarith [h1, neg_sum_mul_le_max Finset.univ net.arcMat (fun a m ↦ par.costFlow a m t)
      (fun a m ↦ s.fOut a m t) (fun a m ↦ par.flowUpper a m t) (fun a _ m hm ↦ hvb.2.1 a m hm t),
    neg_sum_mul_le_max net.suppliers net.nodeMat (fun sup m ↦ par.costBuy sup m t)
      (fun sup m ↦ s.buy sup m t) (fun sup m ↦ par.buyUpper sup m t)
      (fun sup hsup m hm ↦ hvb.2.2.2.2.2.1 sup (net.mem_suppliers_iff.mp hsup) m hm t),
    neg_sum_mul_le_max net.plants net.recipes (fun p r ↦ par.costProd p r t)
      (fun p r ↦ s.prod p r t) (fun p r ↦ par.prodUpper p r t)
      (fun p hp r hr ↦ hvb.2.2.2.1 p (net.mem_plants_iff.mp hp) r hr t),
    neg_sum_mul_le_max net.storageNodes net.nodeMat (fun n m ↦ par.costInv n m t)
      (fun n m ↦ s.inv n m t) (fun n m ↦ par.invUpper n m t)
      (fun n hn m hm ↦ hvb.2.2.1 n (net.mem_storageNodes_iff.mp hn) m hm t)]

/-- The set of feasible objective values is always bounded above on `ℝ`. -/
theorem bddAbove_baseProfitSet [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) :
    BddAbove {v : ℝ | ∃ s : BaseSchedule N A M R T,
      IsBaseFeasible net par s ∧ baseProfit net par s = v} :=
  ⟨profitUpperBound net par, fun _ ⟨_, hs, hv⟩ ↦
    hv ▸ baseProfit_le_explicit_bound net par hs.1.2.2.2.2.2.2.2.1 hs.1.2.2.2.2.2.2.2.2⟩

theorem baseProfit_le_optimalBaseProfit [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hs : IsBaseFeasible net par s) :
    baseProfit net par s ≤ optimalBaseProfit net par :=
  le_csSup (bddAbove_baseProfitSet net par) ⟨s, hs, rfl⟩

theorem optimalBaseProfit_le [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {B : ℝ}
    (hne : ∃ s : BaseSchedule N A M R T, IsBaseFeasible net par s)
    (hle : ∀ s : BaseSchedule N A M R T, IsBaseFeasible net par s → baseProfit net par s ≤ B) :
    optimalBaseProfit net par ≤ B :=
  let ⟨s₀, hs₀⟩ := hne
  csSup_le ⟨baseProfit net par s₀, s₀, hs₀, rfl⟩ fun _ ⟨s, hs, hv⟩ ↦ hv ▸ hle s hs

theorem optimalBaseProfit_eq_of_isBaseOptimal [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hopt : IsBaseOptimal net par s) :
    optimalBaseProfit net par = baseProfit net par s :=
  le_antisymm (optimalBaseProfit_le ⟨s, hopt.1⟩ hopt.2) (baseProfit_le_optimalBaseProfit hopt.1)

theorem optimalBaseProfit_eq_zero_of_not_feasible [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (hnp : ¬ ∃ s : BaseSchedule N A M R T, IsBaseFeasible net par s) :
    optimalBaseProfit net par = 0 := by
  have hemp : {v : ℝ | ∃ s : BaseSchedule N A M R T,
      IsBaseFeasible net par s ∧ baseProfit net par s = v} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨s, hs, _⟩ ↦ hnp ⟨s, hs⟩
  simp [optimalBaseProfit, hemp]

end SharedParameterComparisons

/-! ### Bound-tightening disruptions, immediate vs. scheduled horizons, and shutdowns -/

section BoundTighteningDisruptions

variable {N A M R : Type*} {T : ℕ}

/-- Bound-tightening disruption specification (`parDisr` vs `parNom`): all six capacity upper
bounds of `parDisr` are pointwise tighter than (or equal to) those of `parNom` on active
network components, while all non-upper parameters remain identical. -/
def IsBoundTightened (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) : Prop :=
  (∀ a, ∀ m ∈ net.arcMat a, ∀ t, parDisr.flowUpper a m t ≤ parNom.flowUpper a m t) ∧
  (∀ p, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t,
    parDisr.prodUpper p r t ≤ parNom.prodUpper p r t) ∧
  (∀ n, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t,
    parDisr.invUpper n m t ≤ parNom.invUpper n m t) ∧
  (∀ sup, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t,
    parDisr.buyUpper sup m t ≤ parNom.buyUpper sup m t) ∧
  (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
    parDisr.demUpper c m t ≤ parNom.demUpper c m t) ∧
  (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
    parDisr.unmetUpper c m t ≤ parNom.unmetUpper c m t) ∧
  SameNonUpperParams parDisr parNom

lemma isBoundTightened_def (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) :
    IsBoundTightened net parDisr parNom =
      ((∀ a, ∀ m ∈ net.arcMat a, ∀ t, parDisr.flowUpper a m t ≤ parNom.flowUpper a m t) ∧
        (∀ p, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t,
          parDisr.prodUpper p r t ≤ parNom.prodUpper p r t) ∧
        (∀ n, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t,
          parDisr.invUpper n m t ≤ parNom.invUpper n m t) ∧
        (∀ sup, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t,
          parDisr.buyUpper sup m t ≤ parNom.buyUpper sup m t) ∧
        (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
          parDisr.demUpper c m t ≤ parNom.demUpper c m t) ∧
        (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
          parDisr.unmetUpper c m t ≤ parNom.unmetUpper c m t) ∧
        SameNonUpperParams parDisr parNom) := rfl

@[simp, grind =]
lemma isBoundTightened_iff (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) :
    IsBoundTightened net parDisr parNom ↔
      (∀ a, ∀ m ∈ net.arcMat a, ∀ t, parDisr.flowUpper a m t ≤ parNom.flowUpper a m t) ∧
        (∀ p, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t,
          parDisr.prodUpper p r t ≤ parNom.prodUpper p r t) ∧
        (∀ n, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t,
          parDisr.invUpper n m t ≤ parNom.invUpper n m t) ∧
        (∀ sup, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t,
          parDisr.buyUpper sup m t ≤ parNom.buyUpper sup m t) ∧
        (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
          parDisr.demUpper c m t ≤ parNom.demUpper c m t) ∧
        (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
          parDisr.unmetUpper c m t ≤ parNom.unmetUpper c m t) ∧
        SameNonUpperParams parDisr parNom := Iff.rfl

theorem isBoundTightened_refl (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) :
    IsBoundTightened net par par :=
  ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, sameNonUpperParams_refl par⟩

theorem isBoundTightened_trans {net : SupplyChainNetwork N A M R}
    {par₁ par₂ par₃ : BaseParams N A M R T}
    (h₁₂ : IsBoundTightened net par₁ par₂) (h₂₃ : IsBoundTightened net par₂ par₃) :
    IsBoundTightened net par₁ par₃ :=
  ⟨fun a m hm t ↦ (h₁₂.1 a m hm t).trans (h₂₃.1 a m hm t),
    fun p hp r hr t ↦ (h₁₂.2.1 p hp r hr t).trans (h₂₃.2.1 p hp r hr t),
    fun n hn m hm t ↦ (h₁₂.2.2.1 n hn m hm t).trans (h₂₃.2.2.1 n hn m hm t),
    fun sup hsup m hm t ↦ (h₁₂.2.2.2.1 sup hsup m hm t).trans (h₂₃.2.2.2.1 sup hsup m hm t),
    fun c hc m hm t ↦ (h₁₂.2.2.2.2.1 c hc m hm t).trans (h₂₃.2.2.2.2.1 c hc m hm t),
    fun c hc m hm t ↦ (h₁₂.2.2.2.2.2.1 c hc m hm t).trans (h₂₃.2.2.2.2.2.1 c hc m hm t),
    sameNonUpperParams_trans h₁₂.2.2.2.2.2.2 h₂₃.2.2.2.2.2.2⟩

/-- Bound-tightening disruption localized to `[t₀, t₁]`. -/
def IsWindowBoundTightened (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) (t₀ t₁ : Fin (T + 1)) : Prop :=
  t₀ ≤ t₁ ∧ IsBoundTightened net parDisr parNom ∧
    ∀ t : Fin (T + 1), t < t₀ ∨ t₁ < t →
      (∀ a, ∀ m ∈ net.arcMat a, parDisr.flowUpper a m t = parNom.flowUpper a m t) ∧
      (∀ p, net.isPlant p → ∀ r ∈ net.recipes p,
        parDisr.prodUpper p r t = parNom.prodUpper p r t) ∧
      (∀ n, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
        parDisr.invUpper n m t = parNom.invUpper n m t) ∧
      (∀ sup, net.isSupplier sup → ∀ m ∈ net.nodeMat sup,
        parDisr.buyUpper sup m t = parNom.buyUpper sup m t) ∧
      (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c,
        parDisr.demUpper c m t = parNom.demUpper c m t) ∧
      (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c,
        parDisr.unmetUpper c m t = parNom.unmetUpper c m t)

lemma isWindowBoundTightened_def (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) (t₀ t₁ : Fin (T + 1)) :
    IsWindowBoundTightened net parDisr parNom t₀ t₁ =
      (t₀ ≤ t₁ ∧ IsBoundTightened net parDisr parNom ∧
        ∀ t : Fin (T + 1), t < t₀ ∨ t₁ < t →
          (∀ a, ∀ m ∈ net.arcMat a, parDisr.flowUpper a m t = parNom.flowUpper a m t) ∧
          (∀ p, net.isPlant p → ∀ r ∈ net.recipes p,
            parDisr.prodUpper p r t = parNom.prodUpper p r t) ∧
          (∀ n, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
            parDisr.invUpper n m t = parNom.invUpper n m t) ∧
          (∀ sup, net.isSupplier sup → ∀ m ∈ net.nodeMat sup,
            parDisr.buyUpper sup m t = parNom.buyUpper sup m t) ∧
          (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c,
            parDisr.demUpper c m t = parNom.demUpper c m t) ∧
          (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c,
            parDisr.unmetUpper c m t = parNom.unmetUpper c m t)) := rfl

@[simp, grind =]
lemma isWindowBoundTightened_iff (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) (t₀ t₁ : Fin (T + 1)) :
    IsWindowBoundTightened net parDisr parNom t₀ t₁ ↔
      t₀ ≤ t₁ ∧ IsBoundTightened net parDisr parNom ∧
        ∀ t : Fin (T + 1), t < t₀ ∨ t₁ < t →
          (∀ a, ∀ m ∈ net.arcMat a, parDisr.flowUpper a m t = parNom.flowUpper a m t) ∧
          (∀ p, net.isPlant p → ∀ r ∈ net.recipes p,
            parDisr.prodUpper p r t = parNom.prodUpper p r t) ∧
          (∀ n, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
            parDisr.invUpper n m t = parNom.invUpper n m t) ∧
          (∀ sup, net.isSupplier sup → ∀ m ∈ net.nodeMat sup,
            parDisr.buyUpper sup m t = parNom.buyUpper sup m t) ∧
          (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c,
            parDisr.demUpper c m t = parNom.demUpper c m t) ∧
          (∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c,
            parDisr.unmetUpper c m t = parNom.unmetUpper c m t) := Iff.rfl

/-- Immediate (unplanned) disruption starting at `t₀ = 0`. -/
def IsImmediateDisruption (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) (t₀ t₁ : Fin (T + 1)) : Prop :=
  t₀ = 0 ∧ IsWindowBoundTightened net parDisr parNom t₀ t₁

lemma isImmediateDisruption_def (net : SupplyChainNetwork N A M R) (pD pN : BaseParams N A M R T)
    (t₀ t₁ : Fin (T + 1)) : IsImmediateDisruption net pD pN t₀ t₁ =
      (t₀ = 0 ∧ IsWindowBoundTightened net pD pN t₀ t₁) := rfl

@[simp, grind =]
lemma isImmediateDisruption_iff (net : SupplyChainNetwork N A M R) (pD pN : BaseParams N A M R T)
    (t₀ t₁ : Fin (T + 1)) : IsImmediateDisruption net pD pN t₀ t₁ ↔
      t₀ = 0 ∧ IsWindowBoundTightened net pD pN t₀ t₁ := Iff.rfl

/-- Scheduled (known-in-advance) disruption starting strictly after awareness (`0 < t₀`). -/
def IsScheduledDisruption (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) (t₀ t₁ : Fin (T + 1)) : Prop :=
  0 < t₀ ∧ IsWindowBoundTightened net parDisr parNom t₀ t₁

lemma isScheduledDisruption_def (net : SupplyChainNetwork N A M R) (pD pN : BaseParams N A M R T)
    (t₀ t₁ : Fin (T + 1)) : IsScheduledDisruption net pD pN t₀ t₁ =
      (0 < t₀ ∧ IsWindowBoundTightened net pD pN t₀ t₁) := rfl

@[simp, grind =]
lemma isScheduledDisruption_iff (net : SupplyChainNetwork N A M R) (pD pN : BaseParams N A M R T)
    (t₀ t₁ : Fin (T + 1)) : IsScheduledDisruption net pD pN t₀ t₁ ↔
      0 < t₀ ∧ IsWindowBoundTightened net pD pN t₀ t₁ := Iff.rfl

/-- Complete shutdown of a capacity profile `upper` on `[t₀, t₁]`. -/
def IsShutdown (upper : Fin (T + 1) → ℝ) (t₀ t₁ : Fin (T + 1)) : Prop :=
  t₀ ≤ t₁ ∧ ∀ t : Fin (T + 1), t ∈ Set.Icc t₀ t₁ → upper t = 0

lemma isShutdown_def (u : Fin (T + 1) → ℝ) (t₀ t₁ : Fin (T + 1)) :
    IsShutdown u t₀ t₁ = (t₀ ≤ t₁ ∧ ∀ t : Fin (T + 1), t ∈ Set.Icc t₀ t₁ → u t = 0) := rfl

@[simp, grind =]
lemma isShutdown_iff (u : Fin (T + 1) → ℝ) (t₀ t₁ : Fin (T + 1)) :
    IsShutdown u t₀ t₁ ↔ t₀ ≤ t₁ ∧ ∀ t : Fin (T + 1), t ∈ Set.Icc t₀ t₁ → u t = 0 := Iff.rfl

/-- Extending `[t₀, t₁]` to a superset `[t₀', t₁']` preserves windowed bound tightening. -/
theorem isWindowBoundTightened_mono_window {net : SupplyChainNetwork N A M R}
    {parDisr₂ parDisr₁ parNom : BaseParams N A M R T} {t₀ t₁ t₀' t₁' : Fin (T + 1)}
    (hw₁ : IsWindowBoundTightened net parDisr₁ parNom t₀ t₁)
    (hw₂ : IsWindowBoundTightened net parDisr₂ parDisr₁ t₀' t₁')
    (ht₀ : t₀' ≤ t₀) (ht₁ : t₁ ≤ t₁') : IsWindowBoundTightened net parDisr₂ parNom t₀' t₁' :=
  ⟨hw₂.1, isBoundTightened_trans hw₂.2.1 hw₁.2.1, fun t ht ↦
    let h₂ := hw₂.2.2 t ht
    let h₁ := hw₁.2.2 t (ht.elim (fun h ↦ Or.inl (lt_of_lt_of_le h ht₀))
      (fun h ↦ Or.inr (lt_of_le_of_lt ht₁ h)))
    ⟨fun a m hm ↦ (h₂.1 a m hm).trans (h₁.1 a m hm),
      fun p hp r hr ↦ (h₂.2.1 p hp r hr).trans (h₁.2.1 p hp r hr),
      fun n hn m hm ↦ (h₂.2.2.1 n hn m hm).trans (h₁.2.2.1 n hn m hm),
      fun sup hsup m hm ↦ (h₂.2.2.2.1 sup hsup m hm).trans (h₁.2.2.2.1 sup hsup m hm),
      fun c hc m hm ↦ (h₂.2.2.2.2.1 c hc m hm).trans (h₁.2.2.2.2.1 c hc m hm),
      fun c hc m hm ↦ (h₂.2.2.2.2.2 c hc m hm).trans (h₁.2.2.2.2.2 c hc m hm)⟩⟩

/-- Variable bounds under a bound-tightened disruption imply the nominal variable bounds. -/
theorem isVarBounds_of_boundTightened {net : SupplyChainNetwork N A M R}
    {parDisr parNom : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (htight : IsBoundTightened net parDisr parNom) (hvb : IsVarBounds net parDisr s) :
    IsVarBounds net parNom s :=
  ⟨fun a m hm t ↦ ⟨(hvb.1 a m hm t).1, (hvb.1 a m hm t).2.trans (htight.1 a m hm t)⟩,
    fun a m hm t ↦ ⟨(hvb.2.1 a m hm t).1, (hvb.2.1 a m hm t).2.trans (htight.1 a m hm t)⟩,
    fun n hn m hm t ↦ ⟨(hvb.2.2.1 n hn m hm t).1,
      (hvb.2.2.1 n hn m hm t).2.trans (htight.2.2.1 n hn m hm t)⟩,
    fun p hp r hr t ↦ ⟨(hvb.2.2.2.1 p hp r hr t).1,
      (hvb.2.2.2.1 p hp r hr t).2.trans (htight.2.1 p hp r hr t)⟩,
    fun c hc m hm t ↦ ⟨(hvb.2.2.2.2.1 c hc m hm t).1,
      (hvb.2.2.2.2.1 c hc m hm t).2.trans (htight.2.2.2.2.1 c hc m hm t)⟩,
    fun sup hsup m hm t ↦ ⟨(hvb.2.2.2.2.2.1 sup hsup m hm t).1,
      (hvb.2.2.2.2.2.1 sup hsup m hm t).2.trans (htight.2.2.2.1 sup hsup m hm t)⟩,
    fun c hc m hm t ↦ ⟨(hvb.2.2.2.2.2.2 c hc m hm t).1,
      (hvb.2.2.2.2.2.2 c hc m hm t).2.trans (htight.2.2.2.2.2.1 c hc m hm t)⟩⟩

private lemma isInitialState_of_eq {net : SupplyChainNetwork N A M R}
    {par₁ par₂ : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hfi : par₁.fInInit = par₂.fInInit) (hfo : par₁.fOutInit = par₂.fOutInit)
    (hpi : par₁.prodInit = par₂.prodInit) (hii : par₁.invInit = par₂.invInit)
    (hbi : par₁.buyInit = par₂.buyInit) (hdi : par₁.demInit = par₂.demInit)
    (his : IsInitialState net par₁ s) : IsInitialState net par₂ s :=
  ⟨fun n hn m hm ↦ hii ▸ his.1 n hn m hm, fun a m hm ↦ hfi ▸ his.2.1 a m hm,
    fun a m hm ↦ hfo ▸ his.2.2.1 a m hm, fun p hp r hr ↦ hpi ▸ his.2.2.2.1 p hp r hr,
    fun c hc m hm ↦ hdi ▸ his.2.2.2.2.1 c hc m hm,
    fun sup hsup m hm ↦ hbi ▸ his.2.2.2.2.2 sup hsup m hm⟩

private lemma isShipDelay_of_eq {net : SupplyChainNetwork N A M R}
    {par₁ par₂ : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hsd : par₁.shipDelay = par₂.shipDelay) (h : IsShipDelay net par₁ s) :
    IsShipDelay net par₂ s :=
  ⟨fun a m hm t ht ↦ (h.1 a m hm t (by rwa [hsd])).trans (by congr 2; simp [hsd]),
    fun a m hm t ht ↦ h.2.1 a m hm t (by rwa [hsd]),
    fun a m hm t ht ↦ h.2.2 a m hm t (by rwa [hsd])⟩

private lemma isUnmetMilp_of_eq {net : SupplyChainNetwork N A M R}
    {par₁ par₂ : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hord : par₁.order = par₂.order) (hupi : par₁.unmetPrevInit = par₂.unmetPrevInit)
    (hum : IsUnmetMilp net par₁ s) : IsUnmetMilp net par₂ s := fun c hc m hm t ↦ by
  have hp : prevUnmet par₂ s c m t = prevUnmet par₁ s c m t := by
    rcases Nat.eq_zero_or_pos t.val with h0 | hpos
    · rw [(Fin.ext h0 : t = 0), prevUnmet_zero, prevUnmet_zero, hupi]
    · have ht : t = ⟨t.val - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [ht, prevUnmet_succ, prevUnmet_succ]
  simpa [hp, hord] using hum c hc m hm t

/-- Feasibility inclusion under bound-tightening disruptions. -/
theorem isBaseFeasible_of_boundTightened [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {parDisr parNom : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (htight : IsBoundTightened net parDisr parNom)
    (hs : IsBaseFeasible net parDisr s) : IsBaseFeasible net parNom s :=
  let ⟨hord, hbs, hbf, hsd, hfi, hfo, hpi, hii, hbi, hdi, hupi, _⟩ := htight.2.2.2.2.2.2
  let ⟨⟨hsd', hwb, hpb, hdb, hbb, his, hum, hvb, hbc⟩, htr, hil⟩ := hs
  ⟨⟨isShipDelay_of_eq hsd hsd', hwb, hpb, hdb, hbb,
      isInitialState_of_eq hfi hfo hpi hii hbi hdi his, isUnmetMilp_of_eq hord hupi hum,
      isVarBounds_of_boundTightened htight hvb, hbc⟩,
    fun n hn m hm ↦ hii ▸ htr n hn m hm,
    fun n hn m hm t ↦ by simpa [BaseParams.invLower_def, hbf, hbs] using hil n hn m hm t⟩

/-- LP-relaxation feasibility inclusion under bound-tightening disruptions. -/
theorem isBaseLPRelaxFeasible_of_boundTightened [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {parDisr parNom : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (htight : IsBoundTightened net parDisr parNom)
    (hs : IsBaseLPRelaxFeasible net parDisr s) : IsBaseLPRelaxFeasible net parNom s :=
  let ⟨hord, hbs, hbf, hsd, hfi, hfo, hpi, hii, hbi, hdi, hupi, _⟩ := htight.2.2.2.2.2.2
  let ⟨hsd', hwb, hpb, hdb, hbb, his, hum, hvb, hrc, htr, hil⟩ := hs
  ⟨isShipDelay_of_eq hsd hsd', hwb, hpb, hdb, hbb,
    isInitialState_of_eq hfi hfo hpi hii hbi hdi his, isUnmetMilp_of_eq hord hupi hum,
    isVarBounds_of_boundTightened htight hvb, hrc,
    fun n hn m hm ↦ hii ▸ htr n hn m hm,
    fun n hn m hm t ↦ by simpa [BaseParams.invLower_def, hbf, hbs] using hil n hn m hm t⟩

/-- Bound tightening preserves the evaluation of `baseProfit` on any fixed schedule. -/
theorem baseProfit_eq_of_boundTightened [Fintype N] [Fintype A]
    {net : SupplyChainNetwork N A M R} {parDisr parNom : BaseParams N A M R T}
    (htight : IsBoundTightened net parDisr parNom) (s : BaseSchedule N A M R T) :
    baseProfit net parDisr s = baseProfit net parNom s := by
  rcases htight.2.2.2.2.2.2 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hpD, hcU, hcC, hcF, hcB, hcP, hcI⟩
  simp only [baseProfit_eq, hpD, hcU, hcC, hcF, hcB, hcP, hcI]

/-- Optimal disrupted profit is at most optimal nominal profit under bound tightening. -/
theorem baseProfit_le_of_boundTightened [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {parDisr parNom : BaseParams N A M R T}
    {sDisr sNom : BaseSchedule N A M R T} (htight : IsBoundTightened net parDisr parNom)
    (hfeas : IsBaseFeasible net parDisr sDisr) (hopt : IsBaseOptimal net parNom sNom) :
    baseProfit net parDisr sDisr ≤ baseProfit net parNom sNom :=
  (baseProfit_eq_of_boundTightened htight sDisr).trans_le
    (hopt.2 sDisr (isBaseFeasible_of_boundTightened htight hfeas))

/-- Monotonicity of optimal profit across nested disruption severities. -/
theorem optimalBaseProfit_le_of_boundTightened [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {parDisr parNom : BaseParams N A M R T}
    (htight : IsBoundTightened net parDisr parNom)
    (hne : ∃ s : BaseSchedule N A M R T, IsBaseFeasible net parDisr s) :
    optimalBaseProfit net parDisr ≤ optimalBaseProfit net parNom :=
  optimalBaseProfit_le hne fun s hs ↦ (baseProfit_eq_of_boundTightened htight s).trans_le
    (baseProfit_le_optimalBaseProfit (isBaseFeasible_of_boundTightened htight hs))

/-- A production shutdown on `[t₀, t₁]` forces `P_{prt} = 0` throughout the shutdown window. -/
theorem prod_eq_zero_of_shutdown {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {p : N} (hp : net.isPlant p) {r : R} (hr : r ∈ net.recipes p)
    {t₀ t₁ : Fin (T + 1)} (hshut : IsShutdown (par.prodUpper p r) t₀ t₁)
    (hvb : IsVarBounds net par s) {t : Fin (T + 1)} (ht : t ∈ Set.Icc t₀ t₁) :
    s.prod p r t = 0 :=
  have hb := hvb.2.2.2.1 p hp r hr t; le_antisymm (hshut.2 t ht ▸ hb.2) hb.1

/-- An arc shutdown on `[t₀, t₁]` forces `F^{In}_{mat} = 0` and `F^{Out}_{mat} = 0`. -/
theorem flow_eq_zero_of_shutdown {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {a : A} {m : M} (hm : m ∈ net.arcMat a)
    {t₀ t₁ : Fin (T + 1)} (hshut : IsShutdown (par.flowUpper a m) t₀ t₁)
    (hvb : IsVarBounds net par s) {t : Fin (T + 1)} (ht : t ∈ Set.Icc t₀ t₁) :
    s.fIn a m t = 0 ∧ s.fOut a m t = 0 :=
  let h1 := hvb.1 a m hm t; let h2 := hvb.2.1 a m hm t
  ⟨le_antisymm (hshut.2 t ht ▸ h1.2) h1.1, le_antisymm (hshut.2 t ht ▸ h2.2) h2.1⟩

/-- If an arc is shut down at `t + τ_{mat}`, shipping delay coupling forces `F^{In}_{mat} = 0`. -/
theorem fIn_eq_zero_of_arrival_shutdown {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    {a : A} {m : M} (hm : m ∈ net.arcMat a) {t₀ t₁ : Fin (T + 1)}
    (hshut : IsShutdown (par.flowUpper a m) t₀ t₁)
    (hsd : IsShipDelay net par s) (hvb : IsVarBounds net par s)
    {t : Fin (T + 1)} (htbd : t.val + par.shipDelay a m t ≤ T)
    (harr : (⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le htbd⟩ : Fin (T + 1)) ∈
      Set.Icc t₀ t₁) : s.fIn a m t = 0 := by
  rw [hsd.1 a m hm t htbd]; exact (flow_eq_zero_of_shutdown hm hshut hvb harr).2

end BoundTighteningDisruptions

/-! ### Lead-time disruptions and rerouting -/

section LeadTimeDisruptions

variable {N A M R : Type*} {T : ℕ}

/-- Lead-time disruption specification (`parDisr` vs `parNom`): shipping delays increase
(`τ_{nom} ≤ τ_{disr}`), while all other fields remain identical. -/
def IsDelayIncreased (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) : Prop :=
  (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
    parNom.shipDelay a m t ≤ parDisr.shipDelay a m t) ∧
  parDisr.order = parNom.order ∧ parDisr.bufferStock = parNom.bufferStock ∧
  parDisr.bufferFrac = parNom.bufferFrac ∧ parDisr.flowUpper = parNom.flowUpper ∧
  parDisr.prodUpper = parNom.prodUpper ∧ parDisr.invUpper = parNom.invUpper ∧
  parDisr.buyUpper = parNom.buyUpper ∧ parDisr.demUpper = parNom.demUpper ∧
  parDisr.unmetUpper = parNom.unmetUpper ∧ parDisr.fInInit = parNom.fInInit ∧
  parDisr.fOutInit = parNom.fOutInit ∧ parDisr.prodInit = parNom.prodInit ∧
  parDisr.invInit = parNom.invInit ∧ parDisr.buyInit = parNom.buyInit ∧
  parDisr.demInit = parNom.demInit ∧ parDisr.unmetPrevInit = parNom.unmetPrevInit ∧
  parDisr.priceDem = parNom.priceDem ∧ parDisr.costUnmet = parNom.costUnmet ∧
  parDisr.costCancel = parNom.costCancel ∧ parDisr.costFlow = parNom.costFlow ∧
  parDisr.costBuy = parNom.costBuy ∧ parDisr.costProd = parNom.costProd ∧
  parDisr.costInv = parNom.costInv

lemma isDelayIncreased_def (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) :
    IsDelayIncreased net parDisr parNom =
      ((∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
          parNom.shipDelay a m t ≤ parDisr.shipDelay a m t) ∧
        parDisr.order = parNom.order ∧ parDisr.bufferStock = parNom.bufferStock ∧
        parDisr.bufferFrac = parNom.bufferFrac ∧ parDisr.flowUpper = parNom.flowUpper ∧
        parDisr.prodUpper = parNom.prodUpper ∧ parDisr.invUpper = parNom.invUpper ∧
        parDisr.buyUpper = parNom.buyUpper ∧ parDisr.demUpper = parNom.demUpper ∧
        parDisr.unmetUpper = parNom.unmetUpper ∧ parDisr.fInInit = parNom.fInInit ∧
        parDisr.fOutInit = parNom.fOutInit ∧ parDisr.prodInit = parNom.prodInit ∧
        parDisr.invInit = parNom.invInit ∧ parDisr.buyInit = parNom.buyInit ∧
        parDisr.demInit = parNom.demInit ∧ parDisr.unmetPrevInit = parNom.unmetPrevInit ∧
        parDisr.priceDem = parNom.priceDem ∧ parDisr.costUnmet = parNom.costUnmet ∧
        parDisr.costCancel = parNom.costCancel ∧ parDisr.costFlow = parNom.costFlow ∧
        parDisr.costBuy = parNom.costBuy ∧ parDisr.costProd = parNom.costProd ∧
        parDisr.costInv = parNom.costInv) := rfl

@[simp, grind =]
lemma isDelayIncreased_iff (net : SupplyChainNetwork N A M R)
    (parDisr parNom : BaseParams N A M R T) :
    IsDelayIncreased net parDisr parNom ↔
      (∀ a : A, ∀ m ∈ net.arcMat a, ∀ t : Fin (T + 1),
          parNom.shipDelay a m t ≤ parDisr.shipDelay a m t) ∧
        parDisr.order = parNom.order ∧ parDisr.bufferStock = parNom.bufferStock ∧
        parDisr.bufferFrac = parNom.bufferFrac ∧ parDisr.flowUpper = parNom.flowUpper ∧
        parDisr.prodUpper = parNom.prodUpper ∧ parDisr.invUpper = parNom.invUpper ∧
        parDisr.buyUpper = parNom.buyUpper ∧ parDisr.demUpper = parNom.demUpper ∧
        parDisr.unmetUpper = parNom.unmetUpper ∧ parDisr.fInInit = parNom.fInInit ∧
        parDisr.fOutInit = parNom.fOutInit ∧ parDisr.prodInit = parNom.prodInit ∧
        parDisr.invInit = parNom.invInit ∧ parDisr.buyInit = parNom.buyInit ∧
        parDisr.demInit = parNom.demInit ∧ parDisr.unmetPrevInit = parNom.unmetPrevInit ∧
        parDisr.priceDem = parNom.priceDem ∧ parDisr.costUnmet = parNom.costUnmet ∧
        parDisr.costCancel = parNom.costCancel ∧ parDisr.costFlow = parNom.costFlow ∧
        parDisr.costBuy = parNom.costBuy ∧ parDisr.costProd = parNom.costProd ∧
        parDisr.costInv = parNom.costInv := Iff.rfl

/-- Horizon cutoff under lead-time increase: when `t + τ_{disr} > T`, `F^{In}_{mat} = 0`. -/
theorem fIn_eq_zero_of_delayIncreased_horizon_cutoff {net : SupplyChainNetwork N A M R}
    {parDisr : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hsd : IsShipDelay net parDisr s) {a : A} {m : M} (hm : m ∈ net.arcMat a)
    {t : Fin (T + 1)} (hcut : T < t.val + parDisr.shipDelay a m t) : s.fIn a m t = 0 :=
  hsd.2.1 a m hm t hcut

/-- Horizon cutoff under repaired arrival-sum shipping delay constraints. -/
theorem fIn_eq_zero_of_delayIncreased_repaired_cutoff {net : SupplyChainNetwork N A M R}
    {parDisr : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hsd : IsShipDelayRepaired net parDisr s) {a : A} {m : M} (hm : m ∈ net.arcMat a)
    {t : Fin (T + 1)} (hcut : T < t.val + parDisr.shipDelay a m t) : s.fIn a m t = 0 :=
  hsd.1 a m hm t hcut

/-- Early-horizon arrival disabling under increased lead time: if `t < τ_{disr}`, `F^{Out} = 0`. -/
theorem fOut_eq_zero_of_delayIncreased_initial {net : SupplyChainNetwork N A M R}
    {parDisr : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    (hsd : IsShipDelay net parDisr s) {a : A} {m : M} (hm : m ∈ net.arcMat a)
    {t : Fin (T + 1)} (hinit : t.val < parDisr.shipDelay a m t) : s.fOut a m t = 0 :=
  hsd.2.2 a m hm t hinit

/-- Alternative-routing feasibility preservation under lead-time disruptions. -/
theorem isBaseFeasible_of_delayIncreased_rerouted [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {parDisr parNom : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hdel : IsDelayIncreased net parDisr parNom)
    (hs : IsBaseFeasible net parNom s)
    (hzero : ∀ a : A, ∀ m ∈ net.arcMat a,
      (∃ t : Fin (T + 1), parDisr.shipDelay a m t ≠ parNom.shipDelay a m t) →
        ∀ t : Fin (T + 1), s.fIn a m t = 0 ∧ s.fOut a m t = 0) :
    IsBaseFeasible net parDisr s :=
  let ⟨_, hord, hbs, hbf, hfu, hpu, hiu, hbu, hdu, huu, hfi, hfo, hpi, hii, hbi, hdi, hupi, _⟩ :=
    hdel
  let ⟨⟨hsd, hwb, hpb, hdb, hbb, his, hum, hvb, hbc⟩, htr, hil⟩ := hs
  ⟨⟨⟨fun a m hm t ht ↦ by
        by_cases hsame : ∀ u : Fin (T + 1), parDisr.shipDelay a m u = parNom.shipDelay a m u
        · have hle : t.val + parNom.shipDelay a m t ≤ T := by rwa [← hsame t]
          exact (Fin.ext (by simp [hsame t]) : (⟨t.val + parDisr.shipDelay a m t,
            Nat.lt_succ_of_le ht⟩ : Fin (T + 1)) = ⟨t.val + parNom.shipDelay a m t,
            Nat.lt_succ_of_le hle⟩) ▸ hsd.1 a m hm t hle
        · push Not at hsame; rw [(hzero a m hm hsame t).1,
            (hzero a m hm hsame ⟨t.val + parDisr.shipDelay a m t, Nat.lt_succ_of_le ht⟩).2],
      fun a m hm t ht ↦ by
        by_cases hsame : ∀ u : Fin (T + 1), parDisr.shipDelay a m u = parNom.shipDelay a m u
        · exact hsd.2.1 a m hm t (by rwa [← hsame t])
        · push Not at hsame; exact (hzero a m hm hsame t).1,
      fun a m hm t ht ↦ by
        by_cases hsame : ∀ u : Fin (T + 1), parDisr.shipDelay a m u = parNom.shipDelay a m u
        · exact hsd.2.2 a m hm t (by rwa [← hsame t])
        · push Not at hsame; exact (hzero a m hm hsame t).2⟩,
      hwb, hpb, hdb, hbb, isInitialState_of_eq hfi.symm hfo.symm hpi.symm hii.symm hbi.symm
        hdi.symm his, isUnmetMilp_of_eq hord.symm hupi.symm hum,
      ⟨fun a m hm t ↦ hfu.symm ▸ hvb.1 a m hm t, fun a m hm t ↦ hfu.symm ▸ hvb.2.1 a m hm t,
        fun n hn m hm t ↦ hiu.symm ▸ hvb.2.2.1 n hn m hm t,
        fun p hp r hr t ↦ hpu.symm ▸ hvb.2.2.2.1 p hp r hr t,
        fun c hc m hm t ↦ hdu.symm ▸ hvb.2.2.2.2.1 c hc m hm t,
        fun sup hsup m hm t ↦ hbu.symm ▸ hvb.2.2.2.2.2.1 sup hsup m hm t,
        fun c hc m hm t ↦ huu.symm ▸ hvb.2.2.2.2.2.2 c hc m hm t⟩, hbc⟩,
    fun n hn m hm ↦ hii.symm ▸ htr n hn m hm,
    fun n hn m hm t ↦ by simpa [BaseParams.invLower_def, hbf, hbs] using hil n hn m hm t⟩

theorem baseProfit_eq_of_delayIncreased [Fintype N] [Fintype A]
    {net : SupplyChainNetwork N A M R} {parDisr parNom : BaseParams N A M R T}
    (hdel : IsDelayIncreased net parDisr parNom) (s : BaseSchedule N A M R T) :
    baseProfit net parDisr s = baseProfit net parNom s :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpD, hcU, hcC, hcF, hcB, hcP, hcI⟩ :=
    hdel
  by simp only [baseProfit_eq, hpD, hcU, hcC, hcF, hcB, hcP, hcI]

end LeadTimeDisruptions

/-! ### Economic parameter perturbations and linearity in `λ` -/

section EconomicDisruptions

variable {N A M R : Type*} {T : ℕ}

/-- Agreement of two parameter records on all physical, operational, bound, and initial-state
fields (everything except the seven economic price/cost parameters `λ`). -/
def SamePhysicalParams (par₁ par₂ : BaseParams N A M R T) : Prop :=
  par₁.order = par₂.order ∧ par₁.bufferStock = par₂.bufferStock ∧
  par₁.bufferFrac = par₂.bufferFrac ∧ par₁.shipDelay = par₂.shipDelay ∧
  par₁.flowUpper = par₂.flowUpper ∧ par₁.prodUpper = par₂.prodUpper ∧
  par₁.invUpper = par₂.invUpper ∧ par₁.buyUpper = par₂.buyUpper ∧
  par₁.demUpper = par₂.demUpper ∧ par₁.unmetUpper = par₂.unmetUpper ∧
  par₁.fInInit = par₂.fInInit ∧ par₁.fOutInit = par₂.fOutInit ∧ par₁.prodInit = par₂.prodInit ∧
  par₁.invInit = par₂.invInit ∧ par₁.buyInit = par₂.buyInit ∧ par₁.demInit = par₂.demInit ∧
  par₁.unmetPrevInit = par₂.unmetPrevInit

lemma samePhysicalParams_def (par₁ par₂ : BaseParams N A M R T) :
    SamePhysicalParams par₁ par₂ =
      (par₁.order = par₂.order ∧ par₁.bufferStock = par₂.bufferStock ∧
        par₁.bufferFrac = par₂.bufferFrac ∧ par₁.shipDelay = par₂.shipDelay ∧
        par₁.flowUpper = par₂.flowUpper ∧ par₁.prodUpper = par₂.prodUpper ∧
        par₁.invUpper = par₂.invUpper ∧ par₁.buyUpper = par₂.buyUpper ∧
        par₁.demUpper = par₂.demUpper ∧ par₁.unmetUpper = par₂.unmetUpper ∧
        par₁.fInInit = par₂.fInInit ∧ par₁.fOutInit = par₂.fOutInit ∧
        par₁.prodInit = par₂.prodInit ∧ par₁.invInit = par₂.invInit ∧
        par₁.buyInit = par₂.buyInit ∧ par₁.demInit = par₂.demInit ∧
        par₁.unmetPrevInit = par₂.unmetPrevInit) := rfl

@[simp, grind =]
lemma samePhysicalParams_iff (par₁ par₂ : BaseParams N A M R T) :
    SamePhysicalParams par₁ par₂ ↔
      par₁.order = par₂.order ∧ par₁.bufferStock = par₂.bufferStock ∧
        par₁.bufferFrac = par₂.bufferFrac ∧ par₁.shipDelay = par₂.shipDelay ∧
        par₁.flowUpper = par₂.flowUpper ∧ par₁.prodUpper = par₂.prodUpper ∧
        par₁.invUpper = par₂.invUpper ∧ par₁.buyUpper = par₂.buyUpper ∧
        par₁.demUpper = par₂.demUpper ∧ par₁.unmetUpper = par₂.unmetUpper ∧
        par₁.fInInit = par₂.fInInit ∧ par₁.fOutInit = par₂.fOutInit ∧
        par₁.prodInit = par₂.prodInit ∧ par₁.invInit = par₂.invInit ∧
        par₁.buyInit = par₂.buyInit ∧ par₁.demInit = par₂.demInit ∧
        par₁.unmetPrevInit = par₂.unmetPrevInit := Iff.rfl

theorem samePhysicalParams_refl (par : BaseParams N A M R T) : SamePhysicalParams par par := by
  simp

theorem samePhysicalParams_symm {par₁ par₂ : BaseParams N A M R T}
    (h : SamePhysicalParams par₁ par₂) : SamePhysicalParams par₂ par₁ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm,
    h11.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h17.symm⟩

private lemma isBaseFeasible_of_samePhysicalParams [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par₁ par₂ : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hphys : SamePhysicalParams par₁ par₂)
    (hs : IsBaseFeasible net par₁ s) : IsBaseFeasible net par₂ s :=
  let ⟨hord, hbs, hbf, hsd, hfu, hpu, hiu, hbu, hdu, huu, hfi, hfo, hpi, hii, hbi, hdi, hupi⟩ :=
    hphys
  let ⟨⟨hsd', hwb, hpb, hdb, hbb, his, hum, hvb, hbc⟩, htr, hil⟩ := hs
  ⟨⟨isShipDelay_of_eq hsd hsd', hwb, hpb, hdb, hbb,
      isInitialState_of_eq hfi hfo hpi hii hbi hdi his, isUnmetMilp_of_eq hord hupi hum,
      ⟨fun a m hm t ↦ hfu ▸ hvb.1 a m hm t, fun a m hm t ↦ hfu ▸ hvb.2.1 a m hm t,
        fun n hn m hm t ↦ hiu ▸ hvb.2.2.1 n hn m hm t,
        fun p hp r hr t ↦ hpu ▸ hvb.2.2.2.1 p hp r hr t,
        fun c hc m hm t ↦ hdu ▸ hvb.2.2.2.2.1 c hc m hm t,
        fun sup hsup m hm t ↦ hbu ▸ hvb.2.2.2.2.2.1 sup hsup m hm t,
        fun c hc m hm t ↦ huu ▸ hvb.2.2.2.2.2.2 c hc m hm t⟩, hbc⟩,
    fun n hn m hm ↦ hii ▸ htr n hn m hm,
    fun n hn m hm t ↦ by simpa [BaseParams.invLower_def, hbf, hbs] using hil n hn m hm t⟩

/-- Base feasibility is invariant under pure economic parameter changes. -/
theorem isBaseFeasible_iff_of_samePhysicalParams [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par₁ par₂ : BaseParams N A M R T}
    (s : BaseSchedule N A M R T) (hphys : SamePhysicalParams par₁ par₂) :
    IsBaseFeasible net par₁ s ↔ IsBaseFeasible net par₂ s :=
  ⟨isBaseFeasible_of_samePhysicalParams hphys,
    isBaseFeasible_of_samePhysicalParams (samePhysicalParams_symm hphys)⟩

/-- Linear combination of the seven economic parameter vectors `λ`, retaining physical data. -/
def linCombEconParams (a b : ℝ) (par₁ par₂ : BaseParams N A M R T) : BaseParams N A M R T :=
  { par₁ with
    priceDem := fun c m t ↦ a * par₁.priceDem c m t + b * par₂.priceDem c m t
    costUnmet := fun c m t ↦ a * par₁.costUnmet c m t + b * par₂.costUnmet c m t
    costCancel := fun c m t ↦ a * par₁.costCancel c m t + b * par₂.costCancel c m t
    costFlow := fun arc m t ↦ a * par₁.costFlow arc m t + b * par₂.costFlow arc m t
    costBuy := fun sup m t ↦ a * par₁.costBuy sup m t + b * par₂.costBuy sup m t
    costProd := fun p r t ↦ a * par₁.costProd p r t + b * par₂.costProd p r t
    costInv := fun n m t ↦ a * par₁.costInv n m t + b * par₂.costInv n m t }

theorem samePhysicalParams_linCombEconParams (a b : ℝ) (par₁ par₂ : BaseParams N A M R T) :
    SamePhysicalParams (linCombEconParams a b par₁ par₂) par₁ := by simp [linCombEconParams]

private lemma sum_linComb_eq {ι κ : Type*} (a b : ℝ) (S : Finset ι) (T : ι → Finset κ)
    (f g h : ι → κ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ T i, (a * f i j + b * g i j) * h i j) =
      a * (∑ i ∈ S, ∑ j ∈ T i, f i j * h i j) + b * (∑ i ∈ S, ∑ j ∈ T i, g i j * h i j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem baseProfit_linCombEconParams [Fintype N] [Fintype A]
    (net : SupplyChainNetwork N A M R) (a b : ℝ) (par₁ par₂ : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) :
    baseProfit net (linCombEconParams a b par₁ par₂) s =
      a * baseProfit net par₁ s + b * baseProfit net par₂ s := by
  simp only [baseProfit_eq, linCombEconParams, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
        ((a * par₁.priceDem c m t + b * par₂.priceDem c m t) * s.dem c m t -
          (a * par₁.costUnmet c m t + b * par₂.costUnmet c m t) * s.unmet c m t -
          (a * par₁.costCancel c m t + b * par₂.costCancel c m t) * s.cancel c m t)) =
      a * (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, (par₁.priceDem c m t * s.dem c m t -
          par₁.costUnmet c m t * s.unmet c m t - par₁.costCancel c m t * s.cancel c m t)) +
        b * (∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, (par₂.priceDem c m t * s.dem c m t -
          par₂.costUnmet c m t * s.unmet c m t - par₂.costCancel c m t * s.cancel c m t)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, sum_linComb_eq a b Finset.univ net.arcMat _ _ (fun arc m ↦ s.fOut arc m t),
    sum_linComb_eq a b net.suppliers net.nodeMat _ _ (fun sup m ↦ s.buy sup m t),
    sum_linComb_eq a b net.plants net.recipes _ _ (fun p r ↦ s.prod p r t),
    sum_linComb_eq a b net.storageNodes net.nodeMat _ _ (fun n m ↦ s.inv n m t)]; ring

/-- Profit comparison under monotone economic shifts. -/
theorem baseProfit_le_of_econMonotone [Fintype N] [Fintype A]
    {net : SupplyChainNetwork N A M R} {par₁ par₂ : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hvb : IsVarBounds net par₂ s) (hbc : IsBinaryCancel net s)
    (hpD : ∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
      par₂.priceDem c m t ≤ par₁.priceDem c m t)
    (hcU : ∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
      par₁.costUnmet c m t ≤ par₂.costUnmet c m t)
    (hcC : ∀ c, net.isCustomer c → ∀ m ∈ net.nodeMat c, ∀ t,
      par₁.costCancel c m t ≤ par₂.costCancel c m t)
    (hcF : ∀ arc : A, ∀ m ∈ net.arcMat arc, ∀ t, par₁.costFlow arc m t ≤ par₂.costFlow arc m t)
    (hcB : ∀ sup, net.isSupplier sup → ∀ m ∈ net.nodeMat sup, ∀ t,
      par₁.costBuy sup m t ≤ par₂.costBuy sup m t)
    (hcP : ∀ p, net.isPlant p → ∀ r ∈ net.recipes p, ∀ t,
      par₁.costProd p r t ≤ par₂.costProd p r t)
    (hcI : ∀ n, net.isStorageNode n → ∀ m ∈ net.nodeMat n, ∀ t,
      par₁.costInv n m t ≤ par₂.costInv n m t) :
    baseProfit net par₂ s ≤ baseProfit net par₁ s := by
  simp only [baseProfit_eq]; refine Finset.sum_le_sum fun t _ ↦ ?_
  have h1 : ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, (par₂.priceDem c m t * s.dem c m t -
        par₂.costUnmet c m t * s.unmet c m t - par₂.costCancel c m t * s.cancel c m t) ≤
      ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, (par₁.priceDem c m t * s.dem c m t -
        par₁.costUnmet c m t * s.unmet c m t - par₁.costCancel c m t * s.cancel c m t) := by
    refine Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun m hm ↦ ?_
    have hcr := net.mem_customers_iff.mp hc
    linarith [mul_le_mul_of_nonneg_right (hpD c hcr m hm t) (hvb.2.2.2.2.1 c hcr m hm t).1,
      mul_le_mul_of_nonneg_right (hcU c hcr m hm t) (hvb.2.2.2.2.2.2 c hcr m hm t).1,
      mul_le_mul_of_nonneg_right (hcC c hcr m hm t) (hbc c hcr m hm t).nonneg]
  linarith [h1, Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) ↦ Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_right (hcF a m hm t) (hvb.2.1 a m hm t).1),
    Finset.sum_le_sum (fun sup hsup ↦ Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
      (hcB sup (net.mem_suppliers_iff.mp hsup) m hm t)
      (hvb.2.2.2.2.2.1 sup (net.mem_suppliers_iff.mp hsup) m hm t).1),
    Finset.sum_le_sum (fun p hp ↦ Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
      (hcP p (net.mem_plants_iff.mp hp) r hr t)
      (hvb.2.2.2.1 p (net.mem_plants_iff.mp hp) r hr t).1),
    Finset.sum_le_sum (fun n hn ↦ Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
      (hcI n (net.mem_storageNodes_iff.mp hn) m hm t)
      (hvb.2.2.1 n (net.mem_storageNodes_iff.mp hn) m hm t).1)]

/-- Explicit uniform upper bound on `|baseProfit net par₁ s - baseProfit net par₂ s|`. -/
def econPerturbBound [Fintype N] [Fintype A] (net : SupplyChainNetwork N A M R)
    (par₁ par₂ : BaseParams N A M R T) : ℝ :=
  ∑ t : Fin (T + 1),
    ((∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
        (|par₁.priceDem c m t - par₂.priceDem c m t| * max 0 (par₁.demUpper c m t) +
          |par₁.costUnmet c m t - par₂.costUnmet c m t| * max 0 (par₁.unmetUpper c m t) +
          |par₁.costCancel c m t - par₂.costCancel c m t|)) +
      (∑ a : A, ∑ m ∈ net.arcMat a,
        |par₁.costFlow a m t - par₂.costFlow a m t| * max 0 (par₁.flowUpper a m t)) +
      (∑ sup ∈ net.suppliers, ∑ m ∈ net.nodeMat sup,
        |par₁.costBuy sup m t - par₂.costBuy sup m t| * max 0 (par₁.buyUpper sup m t)) +
      (∑ p ∈ net.plants, ∑ r ∈ net.recipes p,
        |par₁.costProd p r t - par₂.costProd p r t| * max 0 (par₁.prodUpper p r t)) +
      (∑ n ∈ net.storageNodes, ∑ m ∈ net.nodeMat n,
        |par₁.costInv n m t - par₂.costInv n m t| * max 0 (par₁.invUpper n m t)))

private lemma abs_sum_sub_le_max {ι κ : Type*} (S : Finset ι) (T : ι → Finset κ)
    (f₁ f₂ x u : ι → κ → ℝ) (hbd : ∀ i ∈ S, ∀ j ∈ T i, 0 ≤ x i j ∧ x i j ≤ u i j) :
    |∑ i ∈ S, ∑ j ∈ T i, (1 * f₁ i j + -1 * f₂ i j) * x i j| ≤
      ∑ i ∈ S, ∑ j ∈ T i, |f₁ i j - f₂ i j| * max 0 (u i j) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
  rw [show (1 * f₁ i j + -1 * f₂ i j) * x i j = (f₁ i j - f₂ i j) * x i j from by ring,
    abs_mul, abs_of_nonneg (hbd i hi j hj).1]
  exact mul_le_mul_of_nonneg_left ((hbd i hi j hj).2.trans (le_max_right 0 (u i j))) (abs_nonneg _)

theorem abs_baseProfit_sub_le_of_econPerturb [Fintype N] [Fintype A]
    (net : SupplyChainNetwork N A M R) {par₁ par₂ : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hvb : IsVarBounds net par₁ s) (hbc : IsBinaryCancel net s) :
    |baseProfit net par₁ s - baseProfit net par₂ s| ≤ econPerturbBound net par₁ par₂ := by
  have hmul : ∀ {d x u : ℝ}, 0 ≤ x → x ≤ u → |d * x| ≤ |d| * max 0 u := fun {d x u} hx hxu ↦ by
    rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left (hxu.trans (le_max_right 0 u))
      (abs_nonneg d)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y ↦ by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  rw [show baseProfit net par₁ s - baseProfit net par₂ s =
      baseProfit net (linCombEconParams 1 (-1) par₁ par₂) s from by
    rw [baseProfit_linCombEconParams]; ring]
  simp only [baseProfit_eq, linCombEconParams, econPerturbBound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  have h1 : |∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
        ((1 * par₁.priceDem c m t + -1 * par₂.priceDem c m t) * s.dem c m t -
          (1 * par₁.costUnmet c m t + -1 * par₂.costUnmet c m t) * s.unmet c m t -
          (1 * par₁.costCancel c m t + -1 * par₂.costCancel c m t) * s.cancel c m t)| ≤
      ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c,
        (|par₁.priceDem c m t - par₂.priceDem c m t| * max 0 (par₁.demUpper c m t) +
          |par₁.costUnmet c m t - par₂.costUnmet c m t| * max 0 (par₁.unmetUpper c m t) +
          |par₁.costCancel c m t - par₂.costCancel c m t|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_))
    have hcr := net.mem_customers_iff.mp hc
    have hC := hmul (hbc c hcr m hm t).nonneg (hbc c hcr m hm t).le_one
      (d := par₁.costCancel c m t - par₂.costCancel c m t) (u := 1)
    rw [max_eq_right zero_le_one, mul_one] at hC
    rw [show (1 * par₁.priceDem c m t + -1 * par₂.priceDem c m t) * s.dem c m t -
        (1 * par₁.costUnmet c m t + -1 * par₂.costUnmet c m t) * s.unmet c m t -
        (1 * par₁.costCancel c m t + -1 * par₂.costCancel c m t) * s.cancel c m t =
        (par₁.priceDem c m t - par₂.priceDem c m t) * s.dem c m t -
          (par₁.costUnmet c m t - par₂.costUnmet c m t) * s.unmet c m t -
          (par₁.costCancel c m t - par₂.costCancel c m t) * s.cancel c m t from by ring]
    linarith [hsub ((par₁.priceDem c m t - par₂.priceDem c m t) * s.dem c m t -
        (par₁.costUnmet c m t - par₂.costUnmet c m t) * s.unmet c m t)
        ((par₁.costCancel c m t - par₂.costCancel c m t) * s.cancel c m t),
      hsub ((par₁.priceDem c m t - par₂.priceDem c m t) * s.dem c m t)
        ((par₁.costUnmet c m t - par₂.costUnmet c m t) * s.unmet c m t),
      hmul (hvb.2.2.2.2.1 c hcr m hm t).1 (hvb.2.2.2.2.1 c hcr m hm t).2
        (d := par₁.priceDem c m t - par₂.priceDem c m t),
      hmul (hvb.2.2.2.2.2.2 c hcr m hm t).1 (hvb.2.2.2.2.2.2 c hcr m hm t).2
        (d := par₁.costUnmet c m t - par₂.costUnmet c m t)]
  exact (hsub _ _).trans (add_le_add ((hsub _ _).trans (add_le_add ((hsub _ _).trans
    (add_le_add (hsub _ _) le_rfl)) le_rfl)) le_rfl) |>.trans (add_le_add (add_le_add (add_le_add
      (add_le_add h1 (abs_sum_sub_le_max Finset.univ net.arcMat _ _ (fun a m ↦ s.fOut a m t) _
        (fun a _ m hm ↦ hvb.2.1 a m hm t)))
      (abs_sum_sub_le_max net.suppliers net.nodeMat _ _ (fun sup m ↦ s.buy sup m t) _
        (fun sup hsup m hm ↦ hvb.2.2.2.2.2.1 sup (net.mem_suppliers_iff.mp hsup) m hm t)))
      (abs_sum_sub_le_max net.plants net.recipes _ _ (fun p r ↦ s.prod p r t) _
        (fun p hp r hr ↦ hvb.2.2.2.1 p (net.mem_plants_iff.mp hp) r hr t)))
      (abs_sum_sub_le_max net.storageNodes net.nodeMat _ _ (fun n m ↦ s.inv n m t) _
        (fun n hn m hm ↦ hvb.2.2.1 n (net.mem_storageNodes_iff.mp hn) m hm t)))

/-- Optimal-profit stability under economic parameter perturbations sharing physical data. -/
theorem abs_optimalBaseProfit_sub_le_of_econPerturb [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par₁ par₂ : BaseParams N A M R T}
    (hphys : SamePhysicalParams par₁ par₂)
    (hne : ∃ s : BaseSchedule N A M R T, IsBaseFeasible net par₁ s) :
    |optimalBaseProfit net par₁ - optimalBaseProfit net par₂| ≤ econPerturbBound net par₁ par₂ := by
  have h21 : optimalBaseProfit net par₂ ≤ optimalBaseProfit net par₁ +
      econPerturbBound net par₁ par₂ := optimalBaseProfit_le (let ⟨s, hs⟩ := hne
      ⟨s, (isBaseFeasible_iff_of_samePhysicalParams s hphys).mp hs⟩) fun s hs₂ ↦ by
        have hs₁ := (isBaseFeasible_iff_of_samePhysicalParams s hphys).mpr hs₂
        linarith [(abs_le.mp (abs_baseProfit_sub_le_of_econPerturb net
          hs₁.1.2.2.2.2.2.2.2.1 hs₁.1.2.2.2.2.2.2.2.2 (par₂ := par₂))).1,
          baseProfit_le_optimalBaseProfit hs₁]
  have h12 : optimalBaseProfit net par₁ ≤ optimalBaseProfit net par₂ +
      econPerturbBound net par₁ par₂ := optimalBaseProfit_le hne fun s hs ↦ by
      linarith [(abs_le.mp (abs_baseProfit_sub_le_of_econPerturb net
        hs.1.2.2.2.2.2.2.2.1 hs.1.2.2.2.2.2.2.2.2 (par₂ := par₂))).2,
        baseProfit_le_optimalBaseProfit ((isBaseFeasible_iff_of_samePhysicalParams s hphys).mp hs)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Convexity of optimal profit with respect to convex combinations of economic parameters. -/
theorem optimalBaseProfit_convex_econ [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par₁ par₂ : BaseParams N A M R T}
    (hphys : SamePhysicalParams par₁ par₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    optimalBaseProfit net (linCombEconParams a b par₁ par₂) ≤
      a * optimalBaseProfit net par₁ + b * optimalBaseProfit net par₂ := by
  by_cases hne : ∃ s : BaseSchedule N A M R T, IsBaseFeasible net par₁ s
  · refine optimalBaseProfit_le (let ⟨s, hs⟩ := hne; ⟨s, (isBaseFeasible_iff_of_samePhysicalParams s
      (samePhysicalParams_linCombEconParams a b par₁ par₂)).mpr hs⟩) fun s hsC ↦ ?_
    have hs₁ := (isBaseFeasible_iff_of_samePhysicalParams s
      (samePhysicalParams_linCombEconParams a b par₁ par₂)).mp hsC
    rw [baseProfit_linCombEconParams]
    exact add_le_add (mul_le_mul_of_nonneg_left (baseProfit_le_optimalBaseProfit hs₁) ha)
      (mul_le_mul_of_nonneg_left (baseProfit_le_optimalBaseProfit
        ((isBaseFeasible_iff_of_samePhysicalParams s hphys).mp hs₁)) hb)
  · rw [optimalBaseProfit_eq_zero_of_not_feasible net _ (fun ⟨s, hsC⟩ ↦ hne ⟨s,
        (isBaseFeasible_iff_of_samePhysicalParams s
          (samePhysicalParams_linCombEconParams a b par₁ par₂)).mp hsC⟩),
      optimalBaseProfit_eq_zero_of_not_feasible net _ hne,
      optimalBaseProfit_eq_zero_of_not_feasible net _ (fun ⟨s, hs₂⟩ ↦ hne ⟨s,
        (isBaseFeasible_iff_of_samePhysicalParams s hphys).mpr hs₂⟩)]; ring_nf; rfl

end EconomicDisruptions

/-! ### Unexpected orders, forced fulfillment, and terminal FID recovery -/

section ForcedOrdersAndFid

variable {N A M R : Type*} {T : ℕ}

/-- Contractual forced-order condition on `(c', m', t')`. -/
def IsForcedOrder (c' : N) (m' : M) (t' : Fin (T + 1)) (s : BaseSchedule N A M R T) : Prop :=
  (∀ t : Fin (T + 1), s.unmet c' m' t = 0) ∧ s.cancel c' m' t' = 0

lemma isForcedOrder_def (c' : N) (m' : M) (t' : Fin (T + 1)) (s : BaseSchedule N A M R T) :
    IsForcedOrder c' m' t' s =
      ((∀ t : Fin (T + 1), s.unmet c' m' t = 0) ∧ s.cancel c' m' t' = 0) := rfl

@[simp, grind =]
lemma isForcedOrder_iff (c' : N) (m' : M) (t' : Fin (T + 1)) (s : BaseSchedule N A M R T) :
    IsForcedOrder c' m' t' s ↔
      (∀ t : Fin (T + 1), s.unmet c' m' t = 0) ∧ s.cancel c' m' t' = 0 := Iff.rfl

/-- At any period `t' > 0`, forced fulfillment requires exact on-time delivery `D = δ`. -/
theorem dem_eq_order_of_isForcedOrder_pos {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    {c' : N} (hc' : net.isCustomer c') {m' : M} (hm' : m' ∈ net.nodeMat c')
    {t' : Fin (T + 1)} (ht' : 0 < t'.val) (hfo : IsForcedOrder c' m' t' s)
    (hum : IsUnmetMilp net par s) : s.dem c' m' t' = par.order c' m' t' := by
  have hu := hum c' hc' m' hm' t'
  have hteq : t' = ⟨t'.val - 1 + 1, by omega⟩ := Fin.ext (by simp; omega)
  have hp : prevUnmet par s c' m' t' = 0 := by rw [hteq, prevUnmet_succ]; exact hfo.1 _
  rw [hfo.1 t', hp, hfo.2] at hu; linarith

/-- At `t' = 0`, forced fulfillment gives `D_{m'c'0} = U_{m'c',-1} + δ_{m'c'0}`. -/
theorem dem_eq_order_zero_of_isForcedOrder {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    {c' : N} (hc' : net.isCustomer c') {m' : M} (hm' : m' ∈ net.nodeMat c')
    (hfo : IsForcedOrder c' m' 0 s) (hum : IsUnmetMilp net par s) :
    s.dem c' m' 0 = par.unmetPrevInit c' m' + par.order c' m' 0 := by
  have hu := hum c' hc' m' hm' 0; rw [hfo.1 0, prevUnmet_zero, hfo.2] at hu; linarith

/-- When `0 ≤ U_{m'c',-1}`, forced fulfillment requires delivered demand to cover `δ_{m'c't'}`. -/
theorem order_le_dem_of_isForcedOrder {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    {c' : N} (hc' : net.isCustomer c') {m' : M} (hm' : m' ∈ net.nodeMat c')
    {t' : Fin (T + 1)} (hfo : IsForcedOrder c' m' t' s) (hum : IsUnmetMilp net par s)
    (hprev : 0 ≤ par.unmetPrevInit c' m') : par.order c' m' t' ≤ s.dem c' m' t' := by
  by_cases ht' : 0 < t'.val
  · rw [dem_eq_order_of_isForcedOrder_pos hc' hm' ht' hfo hum]
  · obtain rfl : t' = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht')
    rw [dem_eq_order_zero_of_isForcedOrder hc' hm' hfo hum]; linarith

/-- Under `IsForcedOrder`, cumulative delivered demand is at least `δ_{m'c't'}`. -/
theorem order_le_sum_dem_of_isForcedOrder {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    {c' : N} (hc' : net.isCustomer c') {m' : M} (hm' : m' ∈ net.nodeMat c')
    {t' : Fin (T + 1)} (hfo : IsForcedOrder c' m' t' s) (hum : IsUnmetMilp net par s)
    (hvb : IsVarBounds net par s) (hprev : 0 ≤ par.unmetPrevInit c' m') :
    par.order c' m' t' ≤ ∑ t : Fin (T + 1), s.dem c' m' t :=
  (order_le_dem_of_isForcedOrder hc' hm' hfo hum hprev).trans
    (Finset.single_le_sum (fun t _ ↦ (hvb.2.2.2.2.1 c' hc' m' hm' t).1) (Finset.mem_univ t'))

/-- Customer incoming-flow form of the forced-order cumulative delivery lower bound. -/
theorem order_le_sum_inArcs_fOut_of_isForcedOrder [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T} {s : BaseSchedule N A M R T}
    {c' : N} (hc' : net.isCustomer c') {m' : M} (hm' : m' ∈ net.nodeMat c')
    {t' : Fin (T + 1)} (hfo : IsForcedOrder c' m' t' s) (hdb : IsDemandBal net s)
    (hum : IsUnmetMilp net par s) (hvb : IsVarBounds net par s)
    (hprev : 0 ≤ par.unmetPrevInit c' m') :
    par.order c' m' t' ≤ ∑ t : Fin (T + 1), ∑ a ∈ net.inArcs c',
      if m' ∈ net.arcMat a then s.fOut a m' t else 0 :=
  (order_le_sum_dem_of_isForcedOrder hc' hm' hfo hum hvb hprev).trans_eq
    (Finset.sum_congr rfl fun t _ ↦ hdb c' hc' m' hm' t)

/-- Total non-canceled order fulfillment bound under `IsForcedOrder`. -/
theorem sum_noncanceled_order_le_sum_dem_of_isForcedOrder {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T} {c' : N} (hc' : net.isCustomer c')
    {m' : M} (hm' : m' ∈ net.nodeMat c') {t' : Fin (T + 1)} (hfo : IsForcedOrder c' m' t' s)
    (hum : IsUnmetMilp net par s) (hprev : 0 ≤ par.unmetPrevInit c' m') :
    ∑ t : Fin (T + 1), par.order c' m' t * (1 - s.cancel c' m' t) ≤
      ∑ t : Fin (T + 1), s.dem c' m' t := by
  have htel := cum_unmet_telescope hum hc' hm'; rw [hfo.1 (Fin.last T)] at htel; linarith

/-- Relaxed terminal inventory recovery via the symmetric L1 epigraph (`|I^0 - I_{|T|}| ≤ dev`). -/
def IsTerminalFidEpigraph (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (dev : N → M → ℝ) : Prop :=
  ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
    Optimization.IsSymmLinearEpigraph 1 0 (par.invInit n m - s.inv n m (Fin.last T)) (dev n m)

lemma isTerminalFidEpigraph_def (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (dev : N → M → ℝ) : IsTerminalFidEpigraph net par s dev =
      (∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, Optimization.IsSymmLinearEpigraph 1 0
        (par.invInit n m - s.inv n m (Fin.last T)) (dev n m)) := rfl

@[simp, grind =]
lemma isTerminalFidEpigraph_iff (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (dev : N → M → ℝ) : IsTerminalFidEpigraph net par s dev ↔
      ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n, Optimization.IsSymmLinearEpigraph 1 0
        (par.invInit n m - s.inv n m (Fin.last T)) (dev n m) := Iff.rfl

/-- Exact hard terminal recovery `IsTerminalRecovery` is equivalent to zero deviation. -/
theorem isTerminalRecovery_iff_isTerminalFidEpigraph_zero (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) :
    IsTerminalRecovery net par s ↔ IsTerminalFidEpigraph net par s (fun _ _ ↦ 0) := by
  rw [isTerminalFidEpigraph_iff]
  change (∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
      s.inv n m (Fin.last T) = par.invInit n m) ↔ _
  simp only [Optimization.isSymmLinearEpigraph_iff]
  exact forall₄_congr fun n _ m _ ↦ ⟨fun h ↦ by rw [h]; norm_num, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- Equivalence between `IsTerminalFidEpigraph` and bounding `|I^0_{mn} - I_{mn|T|}| ≤ dev_{mn}`. -/
theorem isTerminalFidEpigraph_iff_abs_le (net : SupplyChainNetwork N A M R)
    (par : BaseParams N A M R T) (s : BaseSchedule N A M R T) (dev : N → M → ℝ) :
    IsTerminalFidEpigraph net par s dev ↔ ∀ n : N, net.isStorageNode n → ∀ m ∈ net.nodeMat n,
      |par.invInit n m - s.inv n m (Fin.last T)| ≤ dev n m := forall₄_congr fun n _ m _ ↦ by
  simpa [Optimization.linearAbs_def] using Optimization.isSymmLinearEpigraph_iff_linearAbs_le
    (by norm_num : (0 : ℝ) ≤ 1) 0 (par.invInit n m - s.inv n m (Fin.last T)) (dev n m)

/-- Feasibility recovery via FID: any core-feasible schedule satisfying `IsInvLowerHard` admits
deviation bounds `dev n m = |I^0_{mn} - I_{mn|T|}|` satisfying `IsTerminalFidEpigraph`. -/
theorem exists_isTerminalFidEpigraph_of_coreFeasible [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    (hcore : ∃ s : BaseSchedule N A M R T, IsBaseCoreFeasible net par s ∧
      IsInvLowerHard net par s) : ∃ (s : BaseSchedule N A M R T) (dev : N → M → ℝ),
      IsBaseCoreFeasible net par s ∧ IsInvLowerHard net par s ∧
        IsTerminalFidEpigraph net par s dev :=
  let ⟨s, hsCore, hsLower⟩ := hcore
  ⟨s, fun n m ↦ |par.invInit n m - s.inv n m (Fin.last T)|, hsCore, hsLower, fun n _ m _ ↦ by
    simpa [Optimization.linearAbs_def] using Optimization.isSymmLinearEpigraph_linearAbs
      (by norm_num : (0 : ℝ) ≤ 1) 0 (par.invInit n m - s.inv n m (Fin.last T))⟩

end ForcedOrdersAndFid

/-! ### Late-delivery and cancellation penalty sensitivity analysis -/

section PenaltySensitivity

variable {N A M R : Type*} {T : ℕ}

/-- Uniform late-delivery (`uPen`) and cancellation (`cPen`) penalty parameterization. -/
def withUniformPenalties (par : BaseParams N A M R T) (uPen cPen : ℝ) : BaseParams N A M R T :=
  { par with costUnmet := fun _ _ _ ↦ uPen, costCancel := fun _ _ _ ↦ cPen }

lemma withUniformPenalties_def (par : BaseParams N A M R T) (uPen cPen : ℝ) :
    withUniformPenalties par uPen cPen =
      { par with costUnmet := fun _ _ _ ↦ uPen, costCancel := fun _ _ _ ↦ cPen } := rfl

theorem samePhysicalParams_withUniformPenalties (par : BaseParams N A M R T) (uPen cPen : ℝ) :
    SamePhysicalParams (withUniformPenalties par uPen cPen) par := by simp [withUniformPenalties]

theorem isBaseFeasible_withUniformPenalties_iff [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (uPen cPen : ℝ) :
    IsBaseFeasible net (withUniformPenalties par uPen cPen) s ↔ IsBaseFeasible net par s :=
  isBaseFeasible_iff_of_samePhysicalParams s (samePhysicalParams_withUniformPenalties par uPen cPen)

/-- Total unmet demand `∑ t c m U_{mct}` across customers, materials, and periods. -/
def totalUnmet [Fintype N] (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T) : ℝ :=
  ∑ t : Fin (T + 1), ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.unmet c m t

lemma totalUnmet_def [Fintype N] (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T) :
    totalUnmet net s =
      ∑ t : Fin (T + 1), ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.unmet c m t := rfl

/-- Total order cancellations `∑ t c m y_{mct}` across customers, materials, and periods. -/
def totalCancel [Fintype N] (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T) : ℝ :=
  ∑ t : Fin (T + 1), ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.cancel c m t

lemma totalCancel_def [Fintype N] (net : SupplyChainNetwork N A M R) (s : BaseSchedule N A M R T) :
    totalCancel net s =
      ∑ t : Fin (T + 1), ∑ c ∈ net.customers, ∑ m ∈ net.nodeMat c, s.cancel c m t := rfl

theorem totalUnmet_nonneg [Fintype N] {net : SupplyChainNetwork N A M R}
    {par : BaseParams N A M R T} {s : BaseSchedule N A M R T} (hvb : IsVarBounds net par s) :
    0 ≤ totalUnmet net s := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun c hc ↦
  Finset.sum_nonneg fun m hm ↦ (hvb.2.2.2.2.2.2 c (net.mem_customers_iff.mp hc) m hm t).1

theorem totalCancel_nonneg [Fintype N] {net : SupplyChainNetwork N A M R}
    {s : BaseSchedule N A M R T} (hbc : IsBinaryCancel net s) : 0 ≤ totalCancel net s :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun c hc ↦
    Finset.sum_nonneg fun m hm ↦ (hbc c (net.mem_customers_iff.mp hc) m hm t).nonneg

/-- Exact affine decomposition of `baseProfit` with respect to uniform penalties `(uPen, cPen)`. -/
theorem baseProfit_withUniformPenalties [Fintype N] [Fintype A]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T)
    (s : BaseSchedule N A M R T) (uPen cPen : ℝ) :
    baseProfit net (withUniformPenalties par uPen cPen) s =
      baseProfit net (withUniformPenalties par 0 0) s -
        uPen * totalUnmet net s - cPen * totalCancel net s := by
  simp only [baseProfit_eq, withUniformPenalties, totalUnmet, totalCancel, zero_mul, sub_zero,
    Finset.sum_sub_distrib, Finset.mul_sum]; ring

theorem baseProfit_antitone_penalties [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hs : IsBaseFeasible net par s)
    {u₁ u₂ c₁ c₂ : ℝ} (hu : u₁ ≤ u₂) (hc : c₁ ≤ c₂) :
    baseProfit net (withUniformPenalties par u₂ c₂) s ≤
      baseProfit net (withUniformPenalties par u₁ c₁) s := by
  rw [baseProfit_withUniformPenalties net par s u₂ c₂,
    baseProfit_withUniformPenalties net par s u₁ c₁]
  nlinarith [totalUnmet_nonneg hs.1.2.2.2.2.2.2.2.1, totalCancel_nonneg hs.1.2.2.2.2.2.2.2.2]

/-- Global antitone property of optimal profit in `(uPen, cPen)` on `ℝ × ℝ`. -/
theorem optimalProfit_antitone_penalties_global [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) :
    Antitone (fun p : ℝ × ℝ ↦ optimalBaseProfit net (withUniformPenalties par p.1 p.2)) := by
  intro p₁ p₂ hp; dsimp only
  by_cases hne : ∃ s : BaseSchedule N A M R T, IsBaseFeasible net par s
  · refine optimalBaseProfit_le (let ⟨s, hs⟩ := hne
      ⟨s, (isBaseFeasible_withUniformPenalties_iff _ _).mpr hs⟩) fun s hs₂ ↦ ?_
    have hs := (isBaseFeasible_withUniformPenalties_iff p₂.1 p₂.2).mp hs₂
    exact (baseProfit_antitone_penalties hs hp.1 hp.2).trans
      (baseProfit_le_optimalBaseProfit ((isBaseFeasible_withUniformPenalties_iff p₁.1 p₁.2).mpr hs))
  · have hnp : ∀ u c, ¬ ∃ s, IsBaseFeasible net (withUniformPenalties par u c) s :=
      fun u c ⟨s, hs⟩ ↦ hne ⟨s, (isBaseFeasible_withUniformPenalties_iff u c).mp hs⟩
    rw [optimalBaseProfit_eq_zero_of_not_feasible net _ (hnp _ _),
      optimalBaseProfit_eq_zero_of_not_feasible net _ (hnp _ _)]

/-- Optimal profit is monotone nonincreasing in `(uPen, cPen)` over `[0, ∞) × [0, ∞)`. -/
theorem optimalProfit_antitone_penalties [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) :
    AntitoneOn (fun p : ℝ × ℝ ↦ optimalBaseProfit net (withUniformPenalties par p.1 p.2))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  (optimalProfit_antitone_penalties_global net par).antitoneOn _

theorem optimalProfit_convex_penalties [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    (net : SupplyChainNetwork N A M R) (par : BaseParams N A M R T) :
    ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ optimalBaseProfit net (withUniformPenalties par p.1 p.2)) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  change optimalBaseProfit net (withUniformPenalties par (a * p₁.1 + b * p₂.1)
      (a * p₁.2 + b * p₂.2)) ≤ a * optimalBaseProfit net (withUniformPenalties par p₁.1 p₁.2) +
      b * optimalBaseProfit net (withUniformPenalties par p₂.1 p₂.2)
  by_cases hne : ∃ s : BaseSchedule N A M R T, IsBaseFeasible net par s
  · refine optimalBaseProfit_le (let ⟨s, hs⟩ := hne
      ⟨s, (isBaseFeasible_withUniformPenalties_iff _ _).mpr hs⟩) fun s hsComb ↦ ?_
    have hs := (isBaseFeasible_withUniformPenalties_iff _ _).mp hsComb
    rw [show baseProfit net (withUniformPenalties par (a * p₁.1 + b * p₂.1)
          (a * p₁.2 + b * p₂.2)) s = a * baseProfit net (withUniformPenalties par p₁.1 p₁.2) s +
          b * baseProfit net (withUniformPenalties par p₂.1 p₂.2) s from by
      rw [baseProfit_withUniformPenalties net par s _ _,
        baseProfit_withUniformPenalties net par s p₁.1 p₁.2,
        baseProfit_withUniformPenalties net par s p₂.1 p₂.2]
      conv_lhs => rw [show baseProfit net (withUniformPenalties par 0 0) s =
        (a + b) * baseProfit net (withUniformPenalties par 0 0) s from by rw [hab, one_mul]]
      ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (baseProfit_le_optimalBaseProfit
        ((isBaseFeasible_withUniformPenalties_iff p₁.1 p₁.2).mpr hs)) ha)
      (mul_le_mul_of_nonneg_left (baseProfit_le_optimalBaseProfit
        ((isBaseFeasible_withUniformPenalties_iff p₂.1 p₂.2).mpr hs)) hb)
  · have hnp : ∀ u c, ¬ ∃ s, IsBaseFeasible net (withUniformPenalties par u c) s :=
      fun u c ⟨s, hs⟩ ↦ hne ⟨s, (isBaseFeasible_withUniformPenalties_iff u c).mp hs⟩
    rw [optimalBaseProfit_eq_zero_of_not_feasible net _ (hnp _ _),
      optimalBaseProfit_eq_zero_of_not_feasible net _ (hnp _ _),
      optimalBaseProfit_eq_zero_of_not_feasible net _ (hnp _ _)]; ring_nf; rfl

private lemma isBaseOptimal_of_penalties_eq [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {u₀ c₀ u c : ℝ}
    (hopt : IsBaseOptimal net (withUniformPenalties par u₀ c₀) s) (hu : u₀ ≤ u) (hc : c₀ ≤ c)
    (heq : baseProfit net (withUniformPenalties par u c) s =
      baseProfit net (withUniformPenalties par u₀ c₀) s) :
    IsBaseOptimal net (withUniformPenalties par u c) s :=
  let hs := (isBaseFeasible_withUniformPenalties_iff u₀ c₀).mp hopt.1
  ⟨(isBaseFeasible_withUniformPenalties_iff u c).mpr hs, fun s' hs' ↦
    (baseProfit_antitone_penalties ((isBaseFeasible_withUniformPenalties_iff u c).mp hs') hu
      hc).trans ((hopt.2 s' ((isBaseFeasible_withUniformPenalties_iff u₀ c₀).mpr
      ((isBaseFeasible_withUniformPenalties_iff u c).mp hs'))).trans_eq heq.symm)⟩

theorem isBaseOptimal_plateau_of_zero_unmet_cancel [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {uPen₀ cPen₀ : ℝ}
    (hopt : IsBaseOptimal net (withUniformPenalties par uPen₀ cPen₀) s)
    (hu0 : totalUnmet net s = 0) (hc0 : totalCancel net s = 0) {uPen cPen : ℝ}
    (hu : uPen₀ ≤ uPen) (hc : cPen₀ ≤ cPen) :
    IsBaseOptimal net (withUniformPenalties par uPen cPen) s :=
  isBaseOptimal_of_penalties_eq hopt hu hc (by
    rw [baseProfit_withUniformPenalties net par s uPen cPen,
      baseProfit_withUniformPenalties net par s uPen₀ cPen₀, hu0, hc0]; ring)

/-- Zero-unmet and zero-cancellation plateau invariance for `optimalBaseProfit`. -/
theorem optimalBaseProfit_plateau_of_zero_unmet_cancel [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {uPen₀ cPen₀ : ℝ}
    (hopt : IsBaseOptimal net (withUniformPenalties par uPen₀ cPen₀) s)
    (hu0 : totalUnmet net s = 0) (hc0 : totalCancel net s = 0) {uPen cPen : ℝ}
    (hu : uPen₀ ≤ uPen) (hc : cPen₀ ≤ cPen) :
    optimalBaseProfit net (withUniformPenalties par uPen cPen) =
      optimalBaseProfit net (withUniformPenalties par uPen₀ cPen₀) := by
  rw [optimalBaseProfit_eq_of_isBaseOptimal (isBaseOptimal_plateau_of_zero_unmet_cancel hopt hu0
      hc0 hu hc), optimalBaseProfit_eq_of_isBaseOptimal hopt, baseProfit_withUniformPenalties net
      par s uPen cPen, baseProfit_withUniformPenalties net par s uPen₀ cPen₀, hu0, hc0]; ring

/-- Zero-cancellation plateau (`cPen` invariance) for optimal schedules. -/
theorem isBaseOptimal_plateau_of_zero_cancel [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {uPen cPen₀ : ℝ}
    (hopt : IsBaseOptimal net (withUniformPenalties par uPen cPen₀) s)
    (hc0 : totalCancel net s = 0) {cPen : ℝ} (hc : cPen₀ ≤ cPen) :
    IsBaseOptimal net (withUniformPenalties par uPen cPen) s :=
  isBaseOptimal_of_penalties_eq hopt le_rfl hc (by
    rw [baseProfit_withUniformPenalties net par s uPen cPen,
      baseProfit_withUniformPenalties net par s uPen cPen₀, hc0]; ring)

theorem optimalBaseProfit_plateau_of_zero_cancel [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {uPen cPen₀ : ℝ}
    (hopt : IsBaseOptimal net (withUniformPenalties par uPen cPen₀) s)
    (hc0 : totalCancel net s = 0) {cPen : ℝ} (hc : cPen₀ ≤ cPen) :
    optimalBaseProfit net (withUniformPenalties par uPen cPen) =
      optimalBaseProfit net (withUniformPenalties par uPen cPen₀) := by
  rw [optimalBaseProfit_eq_of_isBaseOptimal (isBaseOptimal_plateau_of_zero_cancel hopt hc0 hc),
    optimalBaseProfit_eq_of_isBaseOptimal hopt, baseProfit_withUniformPenalties net par s uPen cPen,
    baseProfit_withUniformPenalties net par s uPen cPen₀, hc0]; ring

/-- Dual zero-unmet plateau (`uPen` invariance) for optimal schedules. -/
theorem isBaseOptimal_plateau_of_zero_unmet [Fintype N] [Fintype A] [DecidableEq N] [DecidableEq M]
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {uPen₀ cPen : ℝ}
    (hopt : IsBaseOptimal net (withUniformPenalties par uPen₀ cPen) s)
    (hu0 : totalUnmet net s = 0) {uPen : ℝ} (hu : uPen₀ ≤ uPen) :
    IsBaseOptimal net (withUniformPenalties par uPen cPen) s :=
  isBaseOptimal_of_penalties_eq hopt hu le_rfl (by
    rw [baseProfit_withUniformPenalties net par s uPen cPen,
      baseProfit_withUniformPenalties net par s uPen₀ cPen, hu0]; ring)

theorem optimalBaseProfit_plateau_of_zero_unmet [Fintype N] [Fintype A] [DecidableEq N]
    [DecidableEq M] {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} {uPen₀ cPen : ℝ}
    (hopt : IsBaseOptimal net (withUniformPenalties par uPen₀ cPen) s)
    (hu0 : totalUnmet net s = 0) {uPen : ℝ} (hu : uPen₀ ≤ uPen) :
    optimalBaseProfit net (withUniformPenalties par uPen cPen) =
      optimalBaseProfit net (withUniformPenalties par uPen₀ cPen) := by
  rw [optimalBaseProfit_eq_of_isBaseOptimal (isBaseOptimal_plateau_of_zero_unmet hopt hu0 hu),
    optimalBaseProfit_eq_of_isBaseOptimal hopt, baseProfit_withUniformPenalties net par s uPen cPen,
    baseProfit_withUniformPenalties net par s uPen₀ cPen, hu0]; ring

end PenaltySensitivity

/-! ### Concrete non-vacuity and recovery witnesses -/

section ConcreteWitnesses

/-- Concrete 3-node multi-echelon supply chain network (`supplier → warehouse → customer`). -/
def witnessNet : SupplyChainNetwork (Fin 3) (Fin 2) Unit Unit where
  role := ![.supplier, .warehouse, .customer]
  src := ![0, 1]; dst := ![1, 2]; slaSupplier _ := False
  nodeMat _ := {()}; arcMat _ := {()}; recipes _ := ∅; bom _ _ := 0
private lemma witnessNet_inArcs (n : Fin 3) :
    witnessNet.inArcs n = if n = 1 then {0} else if n = 2 then {1} else ∅ := by
  fin_cases n <;> ext a <;> fin_cases a <;> decide
private lemma witnessNet_outArcs (n : Fin 3) :
    witnessNet.outArcs n = if n = 0 then {0} else if n = 1 then {1} else ∅ := by
  fin_cases n <;> ext a <;> fin_cases a <;> decide
private lemma witnessNet_sets : witnessNet.suppliers = {0} ∧ witnessNet.storageNodes = {1} ∧
    witnessNet.customers = {2} ∧ witnessNet.plants = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n <;> fin_cases n <;> decide
/-- Nominal base parameters on `witnessNet` with initial warehouse stock `5` and order `3`. -/
def witnessParNom : BaseParams (Fin 3) (Fin 2) Unit Unit 1 where
  order c _ t := if c = 2 ∧ t = 1 then 3 else 0
  bufferStock _ _ _ := 0; bufferFrac _ _ := 0; shipDelay _ _ _ := 0; flowUpper _ _ _ := 10
  prodUpper _ _ _ := 0; invUpper _ _ _ := 10; buyUpper _ _ _ := 10
  demUpper c _ t := if c = 2 ∧ t = 1 then 3 else 0; unmetUpper _ _ _ := 10; fInInit _ _ := 0
  fOutInit _ _ := 0; prodInit _ _ := 0; invInit n _ := if n = 1 then 5 else 0; buyInit _ _ := 0
  demInit _ _ := 0; unmetPrevInit _ _ := 0; priceDem _ _ _ := 10; costUnmet _ _ _ := 0
  costCancel _ _ _ := 0; costFlow _ _ _ := 0; costBuy _ _ _ := 0; costProd _ _ _ := 0
  costInv _ _ _ := 0
/-- Nominal optimal schedule on `witnessNet` maintaining terminal inventory `5`. -/
def witnessSchedNom : BaseSchedule (Fin 3) (Fin 2) Unit Unit 1 where
  fIn _ _ t := if t = 1 then 3 else 0; fOut _ _ t := if t = 1 then 3 else 0; prod _ _ _ := 0
  inv n _ _ := if n = 1 then 5 else 0; buy sup _ t := if sup = 0 ∧ t = 1 then 3 else 0
  dem c _ t := if c = 2 ∧ t = 1 then 3 else 0; unmet _ _ _ := 0; cancel _ _ _ := 0
/-- Disrupted parameters on `witnessNet` with complete supplier shutdown (`buyUpper = 0`). -/
def witnessParDisr : BaseParams (Fin 3) (Fin 2) Unit Unit 1 :=
  { witnessParNom with buyUpper := fun _ _ _ ↦ 0 }
/-- Recovering FID schedule on `witnessNet` depleting warehouse inventory from `5` to `2`. -/
def witnessSchedFid : BaseSchedule (Fin 3) (Fin 2) Unit Unit 1 :=
  { witnessSchedNom with
    buy := fun _ _ _ ↦ 0, fIn := fun a _ t ↦ if a = 1 ∧ t = 1 then 3 else 0,
    fOut := fun a _ t ↦ if a = 1 ∧ t = 1 then 3 else 0,
    inv := fun n _ t ↦ if n = 1 then (if t = 0 then 5 else 2) else 0 }

private lemma witness_shared_core (par : BaseParams (Fin 3) (Fin 2) Unit Unit 1)
    (s : BaseSchedule (Fin 3) (Fin 2) Unit Unit 1)
    (hphys : SamePhysicalParams par { witnessParNom with buyUpper := par.buyUpper })
    (hwb : IsWarehouseBal witnessNet s) (hbb : IsBuyBal witnessNet s)
    (hs : (∀ a m t, s.fIn a m t = s.fOut a m t ∧ 0 ≤ s.fIn a m t ∧ s.fIn a m t ≤ 10 ∧
        0 ≤ s.fOut a m t ∧ s.fOut a m t ≤ 10 ∧ s.fIn a m 0 = 0 ∧ s.fOut a m 0 = 0) ∧
      (∀ t, 0 ≤ s.inv 1 () t ∧ s.inv 1 () t ≤ 10 ∧ 0 ≤ s.buy 0 () t ∧
        s.buy 0 () t ≤ par.buyUpper 0 () t ∧ s.fOut 1 () t = if t = 1 then 3 else 0) ∧
      s.inv 1 () 0 = 5 ∧ s.buy 0 () 0 = 0 ∧ s.dem = witnessSchedNom.dem ∧
      s.unmet = witnessSchedNom.unmet ∧ s.cancel = witnessSchedNom.cancel) :
    IsBaseCoreFeasible witnessNet par s := by
  rcases hphys with
    ⟨hord, _, _, hsd0, hfu, _, hiu, _, hdu', huu, hfii, hfoi, _, hiii, hbii, hdii, hupi⟩
  have hP : ∀ p, witnessNet.isPlant p → False := fun p hp ↦ by
    fin_cases p <;> simp [witnessNet] at hp
  have hsd : IsShipDelay witnessNet par s :=
    ⟨fun a m _ t h ↦ (Fin.ext (by simp [hsd0, witnessParNom]) :
        (⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le h⟩ : Fin 2) = t).symm ▸ (hs.1 a m t).1,
      fun _ _ _ t ht ↦ by fin_cases t <;> simp [hsd0, witnessParNom] at ht,
      fun _ _ _ t ht ↦ by fin_cases t <;> simp [hsd0, witnessParNom] at ht⟩
  refine ⟨hsd, hwb, fun p hp ↦ (hP p hp).elim, fun c hc _ _ t ↦ by
      fin_cases c <;> fin_cases t <;> rw [witnessNet_inArcs] <;>
        simp [witnessNet, hs.2.2.2.2.1, (hs.2.1 _).2.2.2.2, witnessSchedNom] at hc ⊢, hbb,
    ⟨fun n hn _ _ ↦ by fin_cases n <;> simp [witnessNet, hiii, witnessParNom, hs.2.2.1] at hn ⊢,
      fun a _ _ ↦ by simp [hfii, (hs.1 a () 0).2.2.2.2.2.1, witnessParNom],
      fun a _ _ ↦ by simp [hfoi, (hs.1 a () 0).2.2.2.2.2.2, witnessParNom],
      fun p hp ↦ (hP p hp).elim, fun c hc _ _ ↦ by fin_cases c <;> simp [witnessNet, hdii,
        hs.2.2.2.2.1, witnessParNom, witnessSchedNom] at hc ⊢,
      fun sup hsup _ _ ↦ by
        fin_cases sup <;> simp [witnessNet, hbii, hs.2.2.2.1, witnessParNom] at hsup ⊢⟩,
    fun c hc _ _ t ↦ by
      fin_cases c <;> fin_cases t <;> simp [witnessNet] at hc
      · simp [hord, hupi, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, prevUnmet_zero,
          witnessParNom, witnessSchedNom]
      · dsimp only; rw [show (⟨1, by decide⟩ : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, prevUnmet_succ]
        simp [hord, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, witnessParNom, witnessSchedNom],
    ⟨fun a _ _ t ↦ ⟨(hs.1 a () t).2.1, by simpa [hfu, witnessParNom] using (hs.1 a () t).2.2.1⟩,
      fun a _ _ t ↦ ⟨(hs.1 a () t).2.2.2.1,
        by simpa [hfu, witnessParNom] using (hs.1 a () t).2.2.2.2.1⟩,
      fun n hn _ _ t ↦ by fin_cases n <;> simp [witnessNet] at hn; exact ⟨(hs.2.1 t).1,
        by simpa [hiu, witnessParNom] using (hs.2.1 t).2.1⟩,
      fun p hp ↦ (hP p hp).elim, fun c hc _ _ t ↦ by fin_cases c <;> fin_cases t <;>
        simp [witnessNet, hdu', hs.2.2.2.2.1, witnessParNom, witnessSchedNom] at hc ⊢,
      fun sup hsup _ _ t ↦ by fin_cases sup <;> simp [witnessNet] at hsup
                              exact ⟨(hs.2.1 t).2.2.1, (hs.2.1 t).2.2.2.1⟩,
      fun c hc _ _ t ↦ by fin_cases c <;> simp [witnessNet, huu, hs.2.2.2.2.2.1, witnessParNom,
        witnessSchedNom] at hc ⊢⟩,
    fun _ _ _ _ _ ↦ by simp only [Optimization.isBinary_iff, hs.2.2.2.2.2.2]; exact Or.inl rfl⟩

private lemma witnessSchedNom_feasible :
    IsBaseFeasible witnessNet (withUniformPenalties witnessParNom 0 0) witnessSchedNom :=
  ⟨witness_shared_core _ _ (by simp [withUniformPenalties])
      (fun n hn _ _ t ht ↦ by fin_cases n <;> fin_cases t <;>
        rw [witnessNet_inArcs, witnessNet_outArcs] <;> simp [witnessNet, witnessSchedNom] at hn ⊢)
      (fun sup hsup _ _ t ↦ by fin_cases sup <;> fin_cases t <;> rw [witnessNet_outArcs] <;>
        simp [witnessNet, witnessSchedNom] at hsup ⊢)
      ⟨(fun _ _ t ↦ (by fin_cases t <;> simp [witnessSchedNom]; norm_num)),
        (fun t ↦ (by fin_cases t <;> simp [witnessSchedNom, withUniformPenalties,
          witnessParNom] <;> norm_num)), rfl, rfl, rfl, rfl, rfl⟩,
    fun n hn _ _ ↦ by fin_cases n <;> simp [witnessNet, witnessSchedNom, witnessParNom,
      withUniformPenalties] at hn ⊢,
    fun n hn _ _ t ↦ by fin_cases n <;> fin_cases t <;> simp [witnessNet] at hn <;>
      simp [witnessSchedNom, witnessParNom, withUniformPenalties, BaseParams.invLower_def]⟩

/-- Concrete 3-node multi-echelon non-vacuity and plateau witness (`supplier → warehouse →
customer`): `witnessSchedNom` is optimal with zero unmet/canceled orders and strictly positive
profit `30` across the entire nonnegative penalty orthant `(uPen, cPen) ∈ [0, ∞) × [0, ∞)`. -/
theorem witness_nominal_optimal_and_plateau (uPen cPen : ℝ) (hu : 0 ≤ uPen) (hc : 0 ≤ cPen) :
    IsBaseOptimal witnessNet (withUniformPenalties witnessParNom 0 0) witnessSchedNom ∧
      totalUnmet witnessNet witnessSchedNom = 0 ∧ totalCancel witnessNet witnessSchedNom = 0 ∧
      optimalBaseProfit witnessNet (withUniformPenalties witnessParNom uPen cPen) = 30 := by
  have hsets := witnessNet_sets
  have hprof0 : baseProfit witnessNet (withUniformPenalties witnessParNom 0 0) witnessSchedNom =
      30 := by
    rw [baseProfit_eq, hsets.1, hsets.2.1, hsets.2.2.1, hsets.2.2.2, Fin.sum_univ_two]
    simp [witnessNet, witnessParNom, witnessSchedNom, withUniformPenalties]; norm_num
  have hopt0 : IsBaseOptimal witnessNet (withUniformPenalties witnessParNom 0 0) witnessSchedNom :=
    ⟨witnessSchedNom_feasible, fun s' hs' ↦ by
      have hd0 := hs'.1.2.2.2.2.2.2.2.1.2.2.2.2.1 2 rfl () (Finset.mem_singleton_self ()) 0
      have hd1 := hs'.1.2.2.2.2.2.2.2.1.2.2.2.2.1 2 rfl () (Finset.mem_singleton_self ()) 1
      simp [withUniformPenalties, witnessParNom] at hd0 hd1
      rw [hprof0, baseProfit_eq, hsets.1, hsets.2.1, hsets.2.2.1, hsets.2.2.2, Fin.sum_univ_two]
      simp only [witnessNet, witnessParNom, withUniformPenalties, Finset.sum_singleton,
        Finset.sum_const_zero, sub_zero, zero_mul]; linarith⟩
  have hu0 : totalUnmet witnessNet witnessSchedNom = 0 := by
    rw [totalUnmet, hsets.2.2.1]; simp [witnessNet, witnessSchedNom]
  have hc0 : totalCancel witnessNet witnessSchedNom = 0 := by
    rw [totalCancel, hsets.2.2.1]; simp [witnessNet, witnessSchedNom]
  exact ⟨hopt0, hu0, hc0, by rw [optimalBaseProfit_plateau_of_zero_unmet_cancel hopt0 hu0 hc0 hu hc,
    optimalBaseProfit_eq_of_isBaseOptimal hopt0, hprof0]⟩

private lemma witnessSchedFid_core :
    IsBaseCoreFeasible witnessNet witnessParDisr witnessSchedFid ∧
      IsInvLowerHard witnessNet witnessParDisr witnessSchedFid :=
  ⟨witness_shared_core witnessParDisr witnessSchedFid (by simp [witnessParDisr])
      (fun n hn _ _ t ht ↦ by
        fin_cases n <;> fin_cases t <;> rw [witnessNet_inArcs, witnessNet_outArcs] <;>
          simp [witnessNet, witnessSchedFid, witnessSchedNom] at hn ⊢; norm_num)
      (fun sup hsup _ _ t ↦ by fin_cases sup <;> fin_cases t <;> rw [witnessNet_outArcs] <;>
        simp [witnessNet, witnessSchedFid, witnessSchedNom] at hsup ⊢)
      ⟨(fun a _ t ↦ (by fin_cases a <;> fin_cases t <;>
          simp [witnessSchedFid, witnessSchedNom]; norm_num)),
        (fun t ↦ (by fin_cases t <;> simp [witnessSchedFid, witnessSchedNom,
          witnessParDisr] <;> norm_num)), rfl, rfl, rfl, rfl, rfl⟩,
    fun n hn _ _ t ↦ by fin_cases n <;> fin_cases t <;> simp [witnessNet, witnessSchedFid,
      witnessSchedNom, witnessParDisr, witnessParNom, BaseParams.invLower_def] at hn ⊢⟩

/-- Concrete supplier-shutdown and forced-order witness: under `buyUpper = 0` and forced order
`3` at `(2, (), 1)`, hard terminal recovery `IsBaseFeasible` is impossible, whereas core
feasibility with symmetric L1 final-inventory deviation (`dev 1 () = 3`) succeeds. -/
theorem witness_forcedOrder_infeasible_and_fid_recovery :
    IsBoundTightened witnessNet witnessParDisr witnessParNom ∧
      (¬ ∃ s : BaseSchedule (Fin 3) (Fin 2) Unit Unit 1,
        IsBaseFeasible witnessNet witnessParDisr s ∧ IsForcedOrder 2 () 1 s) ∧
      ∃ (s : BaseSchedule (Fin 3) (Fin 2) Unit Unit 1) (dev : Fin 3 → Unit → ℝ),
        IsBaseCoreFeasible witnessNet witnessParDisr s ∧
          IsInvLowerHard witnessNet witnessParDisr s ∧
          IsForcedOrder 2 () 1 s ∧ IsTerminalFidEpigraph witnessNet witnessParDisr s dev := by
  refine ⟨⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ ↦ by simp [witnessParDisr, witnessParNom], fun _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ ↦ le_rfl, by simp [SameNonUpperParams, witnessParDisr]⟩, ?_,
    witnessSchedFid, fun n _ ↦ if n = 1 then 3 else 0, witnessSchedFid_core.1,
    witnessSchedFid_core.2, ⟨fun _ ↦ rfl, rfl⟩, fun n hn _ _ ↦ ?_⟩
  · rintro ⟨s, ⟨⟨hsd, hwb, _, hdb, hbb, his, hum, hvb, _⟩, htr, _⟩, hfo⟩
    have hdem := dem_eq_order_of_isForcedOrder_pos (c' := 2) (by rfl)
      (Finset.mem_singleton_self ()) (by decide : 0 < (1 : Fin 2).val) hfo hum
    have hdb1 := hdb 2 rfl () (Finset.mem_singleton_self ()) 1; rw [witnessNet_inArcs] at hdb1
    have hsd1 := hsd.1 1 () (Finset.mem_singleton_self ()) 1
      (by simp [witnessParDisr, witnessParNom])
    have hbuy := hvb.2.2.2.2.2.1 0 rfl () (Finset.mem_singleton_self ()) 1
    have hbu0 := le_antisymm (by simpa [witnessParDisr] using hbuy.2) hbuy.1
    have hbb0 := hbb 0 rfl () (Finset.mem_singleton_self ()) 1; rw [witnessNet_outArcs] at hbb0
    have hsd0 := hsd.1 0 () (Finset.mem_singleton_self ()) 1
      (by simp [witnessParDisr, witnessParNom])
    have hwb1 := hwb 1 rfl () (Finset.mem_singleton_self ()) 1 (by decide)
    rw [witnessNet_inArcs, witnessNet_outArcs] at hwb1
    have his1 := his.1 1 (Or.inr rfl) () (Finset.mem_singleton_self ())
    have htr1 := htr 1 (Or.inr rfl) () (Finset.mem_singleton_self ())
    simp [witnessNet, hbu0, witnessParDisr,
      witnessParNom] at hdb1 hbb0 hwb1 hdem his1 htr1 hsd0 hsd1; linarith
  · fin_cases n <;> simp_all [witnessNet, witnessSchedFid, witnessSchedNom, witnessParDisr,
      witnessParNom, Optimization.isSymmLinearEpigraph_iff]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2412_08046
