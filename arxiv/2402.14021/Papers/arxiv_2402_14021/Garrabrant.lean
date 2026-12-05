module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Rat.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Rat

/-!
# Garrabrant Induction Background (Section 1.1)

Formalizes the expository background on Garrabrant induction from Section 1.1 of
*Betting on what is neither verifiable nor falsifiable* (`arXiv:2402.14021`), covering:

- Worlds and valuations (`World`, `GarrabrantInventory`, `valuation`, Def. 1.1)
- Propositionally consistent (PC) worlds (`PropFormula`, `IsPCWorld`, `pcWorlds`,
  `plausibleValuations`, Def. 1.2)
- Garrabrant induction algorithm (`GarrabrantSystem`, `resolveTheorems`,
  `GarrabrantSystem.inventory`, `GarrabrantSystem.aggregateTrade`, `def:garrabrant`)
- Inexploitability (`garrabrant_inexploitability`, `thm:garrabrant`)
- Concrete non-vacuity witness (`garrabrantSystemWitness`,
  `garrabrantSystemWitness_active_trade`)

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

/-- Propositional formulas built over atomic propositions of type `α`. -/
inductive PropFormula (α : Type*) : Type _
  | top : PropFormula α
  | bot : PropFormula α
  | atom : α → PropFormula α
  | neg : PropFormula α → PropFormula α
  | and : PropFormula α → PropFormula α → PropFormula α
  | or : PropFormula α → PropFormula α → PropFormula α
  | imp : PropFormula α → PropFormula α → PropFormula α
  deriving DecidableEq

/-- A truth-assignment (world) on a language `P` (Section 1.1, Definition of Worlds). -/
abbrev World (P : Type*) : Type _ := P → Bool

/-- A finitely-supported rational inventory over a language `P`
(Section 1.1, Definition of Worlds and valuations). -/
abbrev GarrabrantInventory (P : Type*) : Type _ := P →₀ ℚ

/-- Valuation `w · inv` of a finitely-supported inventory `inv` at world `w`
(Section 1.1, Definition of Worlds and valuations). -/
def valuation {P : Type*} (w : World P) (inv : GarrabrantInventory P) : ℚ :=
  inv.sum fun p q => if w p then q else 0

@[simp]
theorem valuation_zero {P : Type*} (w : World P) : valuation w 0 = 0 := by
  simp [valuation]

theorem valuation_add {P : Type*} (w : World P) (a b : GarrabrantInventory P) :
    valuation w (a + b) = valuation w a + valuation w b := by
  classical
  unfold valuation
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)

theorem valuation_single {P : Type*} (w : World P) (p : P) (q : ℚ) :
    valuation w (Finsupp.single p q) = if w p then q else 0 := by
  unfold valuation
  exact Finsupp.sum_single_index (by simp)

theorem valuation_finset_sum {P ι : Type*} (w : World P) (s : Finset ι)
    (f : ι → GarrabrantInventory P) :
    valuation w (∑ i ∈ s, f i) = ∑ i ∈ s, valuation w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, valuation_add, ih, Finset.sum_insert ha]

/-- A world on `PropFormula α` is propositionally consistent (PC) if it respects all
Boolean connectives (Section 1.1, Definition of PC worlds). -/
def IsPCWorld {α : Type*} (w : World (PropFormula α)) : Prop :=
  w .top = true ∧
  w .bot = false ∧
  (∀ φ, w (.neg φ) = !w φ) ∧
  (∀ φ ψ, w (.and φ ψ) = (w φ && w ψ)) ∧
  (∀ φ ψ, w (.or φ ψ) = (w φ || w ψ)) ∧
  (∀ φ ψ, w (.imp φ ψ) = (!w φ || w ψ))

/-- Boolean evaluation of a `PropFormula α` from an atomic assignment. -/
def evalPropFormula {α : Type*} (v : α → Bool) : PropFormula α → Bool
  | .top => true
  | .bot => false
  | .atom a => v a
  | .neg φ => !evalPropFormula v φ
  | .and φ ψ => evalPropFormula v φ && evalPropFormula v ψ
  | .or φ ψ => evalPropFormula v φ || evalPropFormula v ψ
  | .imp φ ψ => !evalPropFormula v φ || evalPropFormula v ψ

theorem isPCWorld_evalPropFormula {α : Type*} (v : α → Bool) :
    IsPCWorld (evalPropFormula v) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The set `PC(Θ)` of worlds propositionally consistent with a finite set of proven
theorems `Θ` (Section 1.1, Definition of PC worlds). -/
def pcWorlds {α : Type*} (Θ : Finset (PropFormula α)) : Set (World (PropFormula α)) :=
  { w | IsPCWorld w ∧ ∀ φ ∈ Θ, w φ = true }

theorem pcWorlds_anti {α : Type*} {Θ₁ Θ₂ : Finset (PropFormula α)} (h : Θ₁ ⊆ Θ₂) :
    pcWorlds Θ₂ ⊆ pcWorlds Θ₁ :=
  fun _ hw => ⟨hw.1, fun φ hφ => hw.2 φ (h hφ)⟩

/-- The set `PC(Θ, inv)` of plausible valuations of `inv` across `PC(Θ)`
(Section 1.1, Definition of PC worlds). -/
def plausibleValuations {α : Type*} (Θ : Finset (PropFormula α))
    (inv : GarrabrantInventory (PropFormula α)) : Set ℚ :=
  (fun w => valuation w inv) '' pcWorlds Θ

/-- Resolve all proven sentences `X ∈ Θ` in an inventory `inv` into cash `⊤`
(Section 1.1, `def:garrabrant`, lines 312–317). -/
noncomputable def resolveTheorems {α : Type*} [DecidableEq α]
    (Θ : Finset (PropFormula α)) (inv : GarrabrantInventory (PropFormula α)) :
    GarrabrantInventory (PropFormula α) :=
  let resolvedCash : ℚ := inv.sum fun x q => if x ∈ Θ then q else 0
  let kept : GarrabrantInventory (PropFormula α) :=
    Finsupp.filter (fun x => x ∉ Θ) inv
  kept + Finsupp.single PropFormula.top resolvedCash

theorem resolveTheorems_zero {α : Type*} [DecidableEq α]
    (Θ : Finset (PropFormula α)) : resolveTheorems Θ 0 = 0 := by
  unfold resolveTheorems
  ext x
  simp [Finsupp.filter_apply]

theorem valuation_resolveTheorems {α : Type*} [DecidableEq α]
    {Θ : Finset (PropFormula α)} {w : World (PropFormula α)} (hw : w ∈ pcWorlds Θ)
    (inv : GarrabrantInventory (PropFormula α)) :
    valuation w (resolveTheorems Θ inv) = valuation w inv := by
  classical
  unfold resolveTheorems
  rw [valuation_add, valuation_single, hw.1.1]
  simp only [↓reduceIte]
  unfold valuation
  have hkept : ∀ x, (if w x = true then Finsupp.filter (fun y => y ∉ Θ) inv x else 0) =
      if x ∉ Θ then (if w x = true then inv x else 0) else 0 := by
    intro x
    by_cases hx : x ∈ Θ <;> simp [hx]
  have hres : ∀ x, (if x ∈ Θ then inv x else 0) =
      if x ∈ Θ then (if w x = true then inv x else 0) else 0 := by
    intro x
    by_cases hx : x ∈ Θ
    · simp [hx, hw.2 x hx]
    · simp [hx]
  have hsum1 :
      (Finsupp.filter (fun y => y ∉ Θ) inv).sum (fun x q => if w x = true then q else 0) =
      inv.sum (fun x q => if x ∉ Θ then (if w x = true then q else 0) else 0) := by
    rw [Finsupp.sum, Finsupp.sum]
    have hsub : (Finsupp.filter (fun y => y ∉ Θ) inv).support ⊆ inv.support := by
      intro x hx
      rw [Finsupp.mem_support_iff] at hx ⊢
      intro h0
      apply hx
      by_cases hxt : x ∈ Θ <;> simp [hxt, h0]
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro x _
      exact hkept x
    · intro x _ hx
      simp only [Finsupp.mem_support_iff, not_not] at hx
      simp [hx]
  rw [hsum1, Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [hres x]
  by_cases hx : x ∈ Θ <;> simp [hx]

/-- Budget-validity check `min PC(Θ, inv) ≥ 0` (Section 1.1, `def:garrabrant`). -/
def IsBudgetValid {α : Type*} (Θ : Finset (PropFormula α))
    (inv : GarrabrantInventory (PropFormula α)) : Prop :=
  ∀ w ∈ pcWorlds Θ, 0 ≤ valuation w inv

/-- Recursive inventory update for Garrabrant induction (`def:garrabrant`, lines 309–325). -/
noncomputable def garrabrantInventoryAux {α : Type*} [DecidableEq α]
    (theorems : ℕ → Finset (PropFormula α))
    (endowment : ℕ → ℚ)
    (price : ℕ → PropFormula α → ℚ)
    (trader : ℕ → ℕ → (PropFormula α → ℚ) → GarrabrantInventory (PropFormula α)) :
    ℕ → ℕ → GarrabrantInventory (PropFormula α)
  | 0, _ => 0
  | s + 1, k => by
      classical
      let base := garrabrantInventoryAux theorems endowment price trader s k +
        if k = s then Finsupp.single .top (endowment k) else 0
      let res := resolveTheorems (theorems s) base
      exact if k ≤ s then
        let ord := trader k s (price s)
        if IsBudgetValid (theorems s) (res + ord) then res + ord else res
      else res

/-- Single-trader executed trade at step `t` under Garrabrant induction (`def:garrabrant`). -/
noncomputable def garrabrantExecutedTradeAux {α : Type*} [DecidableEq α]
    (theorems : ℕ → Finset (PropFormula α))
    (endowment : ℕ → ℚ)
    (price : ℕ → PropFormula α → ℚ)
    (trader : ℕ → ℕ → (PropFormula α → ℚ) → GarrabrantInventory (PropFormula α))
    (t k : ℕ) : GarrabrantInventory (PropFormula α) := by
  classical
  let base := garrabrantInventoryAux theorems endowment price trader t k +
    if k = t then Finsupp.single .top (endowment k) else 0
  let res := resolveTheorems (theorems t) base
  let ord := trader k t (price t)
  exact if IsBudgetValid (theorems t) (res + ord) then ord else 0

/-- A Garrabrant induction market system (`def:garrabrant`, Section 1.1).

The enumerator assigns each trader `k : ℕ` a birthday `k`, nonnegative rational endowment
`endowment k` with finite total endowment `∑' k, (endowment k : ℝ) < ∞`, and a trade schedule
`trader k t` evaluated at the equilibrium price sequence `price t`. The equilibrium price
sequence approximates a zero of the aggregate trade to within `2⁻ᵗ` at every PC world
consistent with `theorems t`. -/
structure GarrabrantSystem (α : Type*) [DecidableEq α] where
  /-- Theorem enumerator `Θ : ℕ → Finset (PropFormula α)`. -/
  theorems : ℕ → Finset (PropFormula α)
  /-- Monotonicity `s ≤ t → Θ s ⊆ Θ t`. -/
  theorems_mono : Monotone theorems
  /-- Consistency: `PC(Θ t)` is nonempty at every time step `t`. -/
  theorems_consistent : ∀ t, (pcWorlds (theorems t)).Nonempty
  /-- Nonnegative rational endowment `μ^{bh}_2(k)` of trader `k`. -/
  endowment : ℕ → ℚ
  /-- Endowments are nonnegative. -/
  endowment_nonneg : ∀ k, 0 ≤ endowment k
  /-- Finite total endowment `∑ k, endowment k < ∞`. -/
  endowment_summable : Summable (fun k => (endowment k : ℝ))
  /-- Price sequence `π(t) : PropFormula α → ℚ`. -/
  price : ℕ → PropFormula α → ℚ
  /-- Demand schedule of trader `k` at time `t` and price `p`. -/
  trader : ℕ → ℕ → (PropFormula α → ℚ) → GarrabrantInventory (PropFormula α)
  /-- Approximate equilibrium condition: the aggregate trade at `price t` has valuation
  at most `(1 / 2)^t` in every PC world consistent with `theorems t`. -/
  equilibrium_error : ∀ t, ∀ w ∈ pcWorlds (theorems t),
    |valuation w (∑ k ∈ Finset.range (t + 1),
      garrabrantExecutedTradeAux theorems endowment price trader t k)| ≤ (1 / 2 : ℚ) ^ t

/-- Inventory of trader `k` after `t` rounds of Garrabrant induction (`def:garrabrant`). -/
noncomputable def GarrabrantSystem.inventory {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (t k : ℕ) : GarrabrantInventory (PropFormula α) :=
  garrabrantInventoryAux G.theorems G.endowment G.price G.trader t k

/-- Effective trade executed by trader `k` at step `t` (`def:garrabrant`). -/
noncomputable def GarrabrantSystem.executedTrade {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (t k : ℕ) : GarrabrantInventory (PropFormula α) :=
  garrabrantExecutedTradeAux G.theorems G.endowment G.price G.trader t k

/-- Aggregate trade `μ(t, π(t))` of active traders `0, ..., t` at step `t` (`def:garrabrant`). -/
noncomputable def GarrabrantSystem.aggregateTrade {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (t : ℕ) : GarrabrantInventory (PropFormula α) :=
  ∑ k ∈ Finset.range (t + 1), G.executedTrade t k

theorem GarrabrantSystem.inventory_zero {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (k : ℕ) : G.inventory 0 k = 0 := by
  rfl

theorem GarrabrantSystem.inventory_succ {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (s k : ℕ) :
    G.inventory (s + 1) k = by
      classical
      let base := G.inventory s k +
        if k = s then Finsupp.single PropFormula.top (G.endowment k) else 0
      let res := resolveTheorems (G.theorems s) base
      exact if k ≤ s then
        let ord := G.trader k s (G.price s)
        if IsBudgetValid (G.theorems s) (res + ord) then res + ord else res
      else res := by
  rfl

theorem GarrabrantSystem.inventory_of_gt {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) {t k : ℕ} (h : t ≤ k) : G.inventory t k = 0 := by
  classical
  induction t with
  | zero => exact G.inventory_zero k
  | succ s ih =>
    have hlt : s < k := Nat.lt_of_succ_le h
    have hne : k ≠ s := Nat.ne_of_gt hlt
    have hnotle : ¬ k ≤ s := Nat.not_le_of_gt hlt
    rw [G.inventory_succ]
    simp only [ih (Nat.le_of_lt hlt), hne, ↓reduceIte, add_zero, hnotle, resolveTheorems_zero]

/-- Every trader's inventory remains nonnegatively valued in every PC world consistent with
`theorems t`. -/
theorem GarrabrantSystem.inventory_budgetValid {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (t k : ℕ) :
    ∀ w ∈ pcWorlds (G.theorems t), 0 ≤ valuation w (G.inventory t k) := by
  classical
  induction t with
  | zero =>
    intro w _
    simp [G.inventory_zero]
  | succ s ih =>
    intro w hw
    have hws : w ∈ pcWorlds (G.theorems s) :=
      pcWorlds_anti (G.theorems_mono (Nat.le_succ s)) hw
    rw [G.inventory_succ]
    dsimp only
    set base := G.inventory s k +
      if k = s then Finsupp.single PropFormula.top (G.endowment k) else 0
    set res := resolveTheorems (G.theorems s) base
    have hres : 0 ≤ valuation w res := by
      rw [valuation_resolveTheorems hws, valuation_add]
      have h1 : 0 ≤ valuation w (G.inventory s k) := ih w hws
      have h2 : 0 ≤ valuation w
          (if k = s then Finsupp.single PropFormula.top (G.endowment k) else 0) := by
        by_cases hks : k = s
        · simp only [hks, ↓reduceIte, valuation_single, hw.1.1]
          exact G.endowment_nonneg s
        · simp only [hks, ↓reduceIte, valuation_zero, le_refl]
      linarith
    by_cases hle : k ≤ s
    · simp only [hle, ↓reduceIte]
      by_cases hvalid : IsBudgetValid (G.theorems s) (res + G.trader k s (G.price s))
      · simp only [hvalid, ↓reduceIte]
        exact hvalid w hws
      · simp only [hvalid, ↓reduceIte]
        exact hres
    · simp only [hle, ↓reduceIte]
      exact hres

/-- Stepwise total valuation balance across all active traders in `G`. -/
theorem GarrabrantSystem.sum_valuation_succ {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (s : ℕ) {w : World (PropFormula α)}
    (hw : w ∈ pcWorlds (G.theorems s)) :
    (∑ k ∈ Finset.range (s + 1), valuation w (G.inventory (s + 1) k)) =
      (∑ k ∈ Finset.range s, valuation w (G.inventory s k)) +
        G.endowment s + valuation w (G.aggregateTrade s) := by
  classical
  have hstep : ∀ k ∈ Finset.range (s + 1),
      valuation w (G.inventory (s + 1) k) =
        valuation w (G.inventory s k) +
          (if k = s then G.endowment s else 0) +
          valuation w (G.executedTrade s k) := by
    intro k hk
    have hle : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [G.inventory_succ]
    unfold GarrabrantSystem.executedTrade garrabrantExecutedTradeAux
    change valuation w
        (let base := G.inventory s k +
          if k = s then Finsupp.single PropFormula.top (G.endowment k) else 0
         let res := resolveTheorems (G.theorems s) base
         if k ≤ s then
           let ord := G.trader k s (G.price s)
           if IsBudgetValid (G.theorems s) (res + ord) then res + ord else res
         else res) =
      valuation w (G.inventory s k) + (if k = s then G.endowment s else 0) +
        valuation w
          (let base := G.inventory s k +
            if k = s then Finsupp.single PropFormula.top (G.endowment k) else 0
           let res := resolveTheorems (G.theorems s) base
           let ord := G.trader k s (G.price s)
           if IsBudgetValid (G.theorems s) (res + ord) then ord else 0)
    dsimp only
    simp only [hle, ↓reduceIte]
    set base := G.inventory s k +
      if k = s then Finsupp.single PropFormula.top (G.endowment k) else 0
    set res := resolveTheorems (G.theorems s) base
    have hres : valuation w res =
        valuation w (G.inventory s k) + (if k = s then G.endowment s else 0) := by
      rw [valuation_resolveTheorems hw, valuation_add]
      congr 1
      by_cases hks : k = s
      · subst hks
        simp only [↓reduceIte, valuation_single, hw.1.1]
      · simp only [hks, ↓reduceIte, valuation_zero]
    by_cases hvalid : IsBudgetValid (G.theorems s) (res + G.trader k s (G.price s))
    · simp only [hvalid, ↓reduceIte, valuation_add, hres]
    · simp only [hvalid, ↓reduceIte, hres, valuation_zero, add_zero]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hrange : ∑ k ∈ Finset.range (s + 1), valuation w (G.inventory s k) =
      ∑ k ∈ Finset.range s, valuation w (G.inventory s k) := by
    rw [Finset.sum_range_succ, G.inventory_of_gt le_rfl, valuation_zero, add_zero]
  have hend : ∑ k ∈ Finset.range (s + 1), (if k = s then G.endowment s else 0) =
      G.endowment s := by
    rw [Finset.sum_ite_eq' (Finset.range (s + 1)) s (fun _ => G.endowment s)]
    simp
  rw [hrange, hend, GarrabrantSystem.aggregateTrade, valuation_finset_sum]

/-- Closed-form bound on the total valuation of all active traders at step `t`. -/
theorem GarrabrantSystem.sum_valuation_le {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (t : ℕ) {w : World (PropFormula α)}
    (hw : w ∈ pcWorlds (G.theorems t)) :
    (∑ k ∈ Finset.range t, valuation w (G.inventory t k)) ≤
      (∑ s ∈ Finset.range t, G.endowment s) + ∑ s ∈ Finset.range t, (1 / 2 : ℚ) ^ s := by
  induction t with
  | zero => simp
  | succ s ih =>
    have hws : w ∈ pcWorlds (G.theorems s) :=
      pcWorlds_anti (G.theorems_mono (Nat.le_succ s)) hw
    rw [G.sum_valuation_succ s hws, Finset.sum_range_succ, Finset.sum_range_succ]
    have herr : valuation w (G.aggregateTrade s) ≤ (1 / 2 : ℚ) ^ s :=
      (le_abs_self _).trans (G.equilibrium_error s w hws)
    have hprev := ih hws
    linarith

private theorem geometric_half_sum_le_two (t : ℕ) :
    (∑ s ∈ Finset.range t, ((1 / 2 : ℚ) ^ s : ℝ)) ≤ 2 := by
  have hgeom : ∑ s ∈ Finset.range t, ((1 / 2 : ℝ) ^ s) = 2 * (1 - (1 / 2 : ℝ) ^ t) := by
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hcast : (∑ s ∈ Finset.range t, ((1 / 2 : ℚ) ^ s : ℝ)) =
      ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ s := by
    apply Finset.sum_congr rfl
    intro s _
    push_cast
    rfl
  rw [hcast, hgeom]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
  linarith

/-- **Theorem 1.1 (Inexploitability of Garrabrant induction, `thm:garrabrant`)**:
No trader `k` can exploit the equilibrium price sequence `G.price`: the set of plausible
valuations `PC(Θ t, inv(t))` of trader `k` remains uniformly bounded from above across all
time steps `t`. -/
theorem garrabrant_inexploitability {α : Type*} [DecidableEq α]
    (G : GarrabrantSystem α) (k : ℕ) :
    ∃ B : ℝ, ∀ t : ℕ, ∀ v ∈ plausibleValuations (G.theorems t) (G.inventory t k),
      (v : ℝ) ≤ B := by
  refine ⟨(∑' s, (G.endowment s : ℝ)) + 2, fun t v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hv
  by_cases hkt : k < t
  · have hsingle : valuation w (G.inventory t k) ≤
        ∑ j ∈ Finset.range t, valuation w (G.inventory t j) := by
      exact Finset.single_le_sum (f := fun j => valuation w (G.inventory t j))
        (fun j _ => G.inventory_budgetValid t j w hw) (Finset.mem_range.mpr hkt)
    have hsum := hsingle.trans (G.sum_valuation_le t hw)
    have hreal : (valuation w (G.inventory t k) : ℝ) ≤
        (∑ s ∈ Finset.range t, (G.endowment s : ℝ)) +
          ∑ s ∈ Finset.range t, ((1 / 2 : ℚ) ^ s : ℝ) := by
      exact_mod_cast hsum
    have htsum : ∑ s ∈ Finset.range t, (G.endowment s : ℝ) ≤
        ∑' s, (G.endowment s : ℝ) :=
      G.endowment_summable.sum_le_tsum (Finset.range t)
        (fun s _ => by exact_mod_cast G.endowment_nonneg s)
    have hgeo := geometric_half_sum_le_two t
    linarith
  · have hzero : G.inventory t k = 0 := G.inventory_of_gt (Nat.not_lt.mp hkt)
    dsimp only
    rw [hzero, valuation_zero]
    have htsum : (0 : ℝ) ≤ ∑' s, (G.endowment s : ℝ) :=
      tsum_nonneg fun s => by exact_mod_cast G.endowment_nonneg s
    norm_num
    linarith

private def witnessTheorems (t : ℕ) : Finset (PropFormula ℕ) :=
  (Finset.range (t + 1)).image fun n =>
    PropFormula.or (PropFormula.atom n) (PropFormula.neg (PropFormula.atom n))

private noncomputable def witnessTrader (k t : ℕ) (_ : PropFormula ℕ → ℚ) :
    GarrabrantInventory (PropFormula ℕ) :=
  if t = 1 then
    if k = 0 then
      Finsupp.single (PropFormula.atom 0) (1 / 4) + Finsupp.single PropFormula.top (-1 / 8)
    else if k = 1 then
      Finsupp.single (PropFormula.atom 0) (-1 / 4) + Finsupp.single PropFormula.top (1 / 8)
    else 0
  else 0

private theorem witness_step1_k0_valid :
    IsBudgetValid (witnessTheorems 1)
      (resolveTheorems (witnessTheorems 1)
        (garrabrantInventoryAux witnessTheorems (fun k => (1 / 2 : ℚ) ^ k)
          (fun _ _ => 1 / 2) witnessTrader 1 0 + 0) +
        (Finsupp.single (PropFormula.atom 0) (1 / 4) +
          Finsupp.single PropFormula.top (-1 / 8))) := by
  classical
  intro u hu
  have hu0 : u ∈ pcWorlds (witnessTheorems 0) :=
    pcWorlds_anti (Finset.image_subset_image (Finset.range_mono (by decide))) hu
  have hinv : garrabrantInventoryAux witnessTheorems (fun k => (1 / 2 : ℚ) ^ k)
      (fun _ _ => 1 / 2) witnessTrader 1 0 =
      resolveTheorems (witnessTheorems 0)
        ((0 : GarrabrantInventory (PropFormula ℕ)) +
          Finsupp.single PropFormula.top ((1 / 2 : ℚ) ^ 0)) := by
    change (let base := (0 : GarrabrantInventory (PropFormula ℕ)) +
        if (0 : ℕ) = 0 then Finsupp.single PropFormula.top ((1 / 2 : ℚ) ^ 0) else 0
      let res := resolveTheorems (witnessTheorems 0) base
      if (0 : ℕ) ≤ 0 then
        let ord := witnessTrader 0 0 (fun _ => 1 / 2)
        if IsBudgetValid (witnessTheorems 0) (res + ord) then res + ord else res
      else res) = _
    simp only [↓reduceIte, witnessTrader, zero_ne_one, add_zero, zero_le]
    split_ifs <;> rfl
  rw [hinv, valuation_add, valuation_resolveTheorems hu, add_zero,
    valuation_resolveTheorems hu0, zero_add, valuation_single, valuation_add,
    valuation_single, valuation_single, hu.1.1]
  simp only [↓reduceIte]
  cases u (PropFormula.atom 0) <;> norm_num

private theorem witness_step1_k1_valid :
    IsBudgetValid (witnessTheorems 1)
      (resolveTheorems (witnessTheorems 1)
        (garrabrantInventoryAux witnessTheorems (fun k => (1 / 2 : ℚ) ^ k)
          (fun _ _ => 1 / 2) witnessTrader 1 1 +
          Finsupp.single PropFormula.top ((1 / 2 : ℚ) ^ 1)) +
        (Finsupp.single (PropFormula.atom 0) (-1 / 4) +
          Finsupp.single PropFormula.top (1 / 8))) := by
  classical
  intro u hu
  have hinv : garrabrantInventoryAux witnessTheorems (fun k => (1 / 2 : ℚ) ^ k)
      (fun _ _ => 1 / 2) witnessTrader 1 1 = 0 := by
    change (let base := (0 : GarrabrantInventory (PropFormula ℕ)) +
        if (1 : ℕ) = 0 then Finsupp.single PropFormula.top ((1 / 2 : ℚ) ^ 1) else 0
      let res := resolveTheorems (witnessTheorems 0) base
      if (1 : ℕ) ≤ 0 then
        let ord := witnessTrader 1 0 (fun _ => 1 / 2)
        if IsBudgetValid (witnessTheorems 0) (res + ord) then res + ord else res
      else res) = 0
    simp only [one_ne_zero, ↓reduceIte, add_zero, Nat.not_le.mpr Nat.zero_lt_one,
      resolveTheorems_zero]
  rw [hinv, valuation_add, valuation_resolveTheorems hu, zero_add, valuation_single,
    valuation_add, valuation_single, valuation_single, hu.1.1]
  simp only [↓reduceIte]
  cases u (PropFormula.atom 0) <;> norm_num

/-- Non-vacuity witness for `GarrabrantSystem`: a concrete nontrivial Garrabrant system
over atomic propositions `ℕ` with strictly growing tautology enumeration, positive summable
endowments `2⁻ᵏ`, and an active balancing trade at step `1`. -/
noncomputable def garrabrantSystemWitness : GarrabrantSystem ℕ where
  theorems := witnessTheorems
  theorems_mono := by
    intro s t hst
    exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hst 1))
  theorems_consistent := by
    intro t
    refine ⟨evalPropFormula (fun _ => true), isPCWorld_evalPropFormula _, fun φ hφ => ?_⟩
    rcases Finset.mem_image.mp hφ with ⟨n, _, rfl⟩
    rfl
  endowment := fun k => (1 / 2 : ℚ) ^ k
  endowment_nonneg := fun k => by positivity
  endowment_summable := by
    have h : (fun k : ℕ => (((1 / 2 : ℚ) ^ k : ℚ) : ℝ)) = fun k => (1 / 2 : ℝ) ^ k := by
      ext k; push_cast; rfl
    rw [h]
    exact summable_geometric_two
  price := fun _ _ => 1 / 2
  trader := witnessTrader
  equilibrium_error := by
    classical
    intro t w hw
    by_cases ht : t = 1
    · subst ht
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have he0 : garrabrantExecutedTradeAux witnessTheorems (fun k => (1 / 2 : ℚ) ^ k)
          (fun _ _ => 1 / 2) witnessTrader 1 0 =
          Finsupp.single (PropFormula.atom 0) (1 / 4) +
            Finsupp.single PropFormula.top (-1 / 8) := by
        unfold garrabrantExecutedTradeAux
        simp only [zero_ne_one, ↓reduceIte, witnessTrader, witness_step1_k0_valid]
      have he1 : garrabrantExecutedTradeAux witnessTheorems (fun k => (1 / 2 : ℚ) ^ k)
          (fun _ _ => 1 / 2) witnessTrader 1 1 =
          Finsupp.single (PropFormula.atom 0) (-1 / 4) +
            Finsupp.single PropFormula.top (1 / 8) := by
        unfold garrabrantExecutedTradeAux
        simp only [↓reduceIte, witnessTrader, one_ne_zero, witness_step1_k1_valid]
      rw [he0, he1, valuation_add, valuation_add, valuation_add, valuation_single,
        valuation_single, valuation_single, valuation_single, hw.1.1]
      simp only [↓reduceIte]
      cases w (PropFormula.atom 0) <;> norm_num
    · have hzero : ∀ k, garrabrantExecutedTradeAux witnessTheorems (fun k => (1 / 2 : ℚ) ^ k)
          (fun _ _ => 1 / 2) witnessTrader t k = 0 := by
        intro k
        unfold garrabrantExecutedTradeAux
        simp [witnessTrader, ht]
      simp only [hzero, Finset.sum_const_zero, valuation_zero, abs_zero]
      positivity

/-- The concrete `garrabrantSystemWitness` executes a genuinely nonzero trade at step `1`. -/
theorem garrabrantSystemWitness_active_trade :
    garrabrantSystemWitness.executedTrade 1 0 =
      Finsupp.single (PropFormula.atom 0) (1 / 4) + Finsupp.single PropFormula.top (-1 / 8) := by
  classical
  unfold GarrabrantSystem.executedTrade garrabrantExecutedTradeAux
  simp only [garrabrantSystemWitness, zero_ne_one, ↓reduceIte, witnessTrader,
    witness_step1_k0_valid]

end Papers.arxiv_2402_14021
