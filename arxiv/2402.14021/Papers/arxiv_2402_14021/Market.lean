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

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2402_14021.Agents
public import Papers.arxiv_2402_14021.Demand
public import Papers.arxiv_2402_14021.Sentences

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prediction Market Dynamics for Verification–Falsification Games (Definition 2.2)

Formalizes Definition 2.2 (`def:vfmarket`, Section 2) of
*Betting on what is neither verifiable nor falsifiable* (`arXiv:2402.14021`):

1. **`FatherOfAgents`**: genuine bijection `ℕ ≃ PolyTimeAgentCore` assigning positive summable
   endowments `b_k > 0` and birthdays `k` to every polynomial-time agent.
2. **`VFMarket env`**: sequential 4-phase round dynamics (`phase0` birth endowment → `phase1`
   budget-checked equilibrium trading → `phase2` VF-game moves on `Σ` and opponent-sliced
   moves on `Π` → `phase3` empirical reality `ξ`-payouts on `Δ₀`).
3. **Core global invariants**: proved unconditionally for every `M : VFMarket env` and every
   round `t : ℕ`:
   - `state_inactive`: agents with `k ≥ t` have zero inventory before round `t`.
   - `state_nonneg`: every agent's inventory stays nonnegative on every sentence.
   - `state_pair_symm`: aggregate holdings of `P` and `¬P` match on every tradable sentence.
   - `totalWealth_state`: exact conservation of aggregate weighted wealth
     `∑_{k < t} agentWealth (M.state t k) = ∑_{s < t} M.father.endowment s`.
   - `eqPrice_mem_Icc`, `eqPrice_neg`, `eqPrice_clears`: exact `[0, 1]` symmetric market
     clearing.
4. **Single-agent transition lemmas**: clean API lemmas characterizing `phase1`, `phase2`,
   and `phase3` for concrete trading/playing strategies used in `Results.lean`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

/-! ### Part 1: Tradable Sentences and Additive Wealth Functional -/

/-- A sentence is tradable (non-numéraire) when it is distinct from `⊤` and `⊥`. -/
@[expose] def IsTradable (P : Sentence) : Prop :=
  P ≠ Sentence.top ∧ P ≠ Sentence.bot

instance (P : Sentence) : Decidable (IsTradable P) := by
  unfold IsTradable; infer_instance

theorem isTradable_neg_iff (P : Sentence) : IsTradable P.neg ↔ IsTradable P := by
  unfold IsTradable
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h2 (by rw [h]; exact Sentence.neg_top),
      fun h => h1 (by rw [h]; exact Sentence.neg_bot)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h2 (by have := congrArg Sentence.neg h; simpa using this),
      fun h => h1 (by have := congrArg Sentence.neg h; simpa using this)⟩

theorem isTradable_of_isSigma {P : Sentence} (hP : P.IsSigma) : IsTradable P := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Sentence.top_eq] at hP; exact hP
  · rw [h, Sentence.bot_eq] at hP; exact hP

theorem isTradable_of_isPi {P : Sentence} (hP : P.IsPi) : IsTradable P := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, Sentence.top_eq] at hP; exact hP
  · rw [h, Sentence.bot_eq] at hP; exact hP

/-- Exact wealth weight of a sentence: `1` for cash `⊤`, `0` for worthless `⊥`, and `1/2`
for every tradable sentence `P ∉ {⊤, ⊥}`. Satisfies `w(P) + w(¬P) = 1` universally. -/
def sentenceWeight (P : Sentence) : ℚ :=
  if P = Sentence.top then 1 else if P = Sentence.bot then 0 else 1 / 2

theorem sentenceWeight_top : sentenceWeight Sentence.top = 1 := by
  unfold sentenceWeight; simp

theorem sentenceWeight_bot : sentenceWeight Sentence.bot = 0 := by
  unfold sentenceWeight
  simp [Sentence.top_ne_bot.symm]

theorem sentenceWeight_tradable {P : Sentence} (hP : IsTradable P) :
    sentenceWeight P = 1 / 2 := by
  unfold sentenceWeight
  simp [hP.1, hP.2]

theorem sentenceWeight_nonneg (P : Sentence) : 0 ≤ sentenceWeight P := by
  unfold sentenceWeight
  split_ifs <;> norm_num

theorem sentenceWeight_add_neg (P : Sentence) :
    sentenceWeight P + sentenceWeight P.neg = 1 := by
  by_cases h1 : P = Sentence.top
  · subst h1; simp [sentenceWeight_top, sentenceWeight_bot]
  · by_cases h2 : P = Sentence.bot
    · subst h2; simp [sentenceWeight_top, sentenceWeight_bot]
    · have ht : IsTradable P := ⟨h1, h2⟩
      have htn : IsTradable P.neg := (isTradable_neg_iff P).mpr ht
      rw [sentenceWeight_tradable ht, sentenceWeight_tradable htn]
      norm_num

/-- Additive weighted wealth of an inventory: `inv(⊤) + (1/2) ∑_{P ∉ {⊤, ⊥}} inv(P)`. -/
def agentWealth (inv : Inventory) : ℚ :=
  inv.sum (fun P q => sentenceWeight P * q)

@[simp]
theorem agentWealth_zero : agentWealth 0 = 0 := by
  simp [agentWealth]

theorem agentWealth_single (P : Sentence) (q : ℚ) :
    agentWealth (Finsupp.single P q) = sentenceWeight P * q := by
  unfold agentWealth
  rw [Finsupp.sum_single_index (by simp)]

theorem agentWealth_add (inv₁ inv₂ : Inventory) :
    agentWealth (inv₁ + inv₂) = agentWealth inv₁ + agentWealth inv₂ := by
  unfold agentWealth
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

theorem agentWealth_neg (inv : Inventory) :
    agentWealth (-inv) = -agentWealth inv := by
  have h := agentWealth_add inv (-inv)
  rw [add_neg_cancel, agentWealth_zero] at h
  linarith

theorem agentWealth_sub (inv₁ inv₂ : Inventory) :
    agentWealth (inv₁ - inv₂) = agentWealth inv₁ - agentWealth inv₂ := by
  rw [sub_eq_add_neg, agentWealth_add, agentWealth_neg, sub_eq_add_neg]

theorem agentWealth_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Inventory) :
    agentWealth (∑ i ∈ s, f i) = ∑ i ∈ s, agentWealth (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, agentWealth_add, ih]

theorem agentWealth_nonneg {inv : Inventory} (hinv : ∀ P, 0 ≤ inv P) :
    0 ≤ agentWealth inv := by
  unfold agentWealth
  exact Finset.sum_nonneg fun P _ => mul_nonneg (sentenceWeight_nonneg P) (hinv P)

theorem inv_top_le_agentWealth {inv : Inventory} (hinv : ∀ P, 0 ≤ inv P) :
    inv Sentence.top ≤ agentWealth inv := by
  by_cases hmem : Sentence.top ∈ inv.support
  · unfold agentWealth Finsupp.sum
    have hle := Finset.single_le_sum (f := fun P => sentenceWeight P * inv P)
      (fun P _ => mul_nonneg (sentenceWeight_nonneg P) (hinv P)) hmem
    simpa [sentenceWeight_top] using hle
  · have h0 : inv Sentence.top = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0]
    exact agentWealth_nonneg hinv

theorem inv_tradable_le_two_mul_agentWealth {inv : Inventory} (hinv : ∀ P, 0 ≤ inv P)
    {P : Sentence} (hP : IsTradable P) :
    inv P ≤ 2 * agentWealth inv := by
  by_cases hmem : P ∈ inv.support
  · unfold agentWealth Finsupp.sum
    have hle := Finset.single_le_sum (f := fun Q => sentenceWeight Q * inv Q)
      (fun Q _ => mul_nonneg (sentenceWeight_nonneg Q) (hinv Q)) hmem
    rw [sentenceWeight_tradable hP] at hle
    linarith
  · have h0 : inv P = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0]
    linarith [agentWealth_nonneg hinv]

/-! ### Part 2: Prefix-Tag Decoding for Aggregate Player `μ̃` -/

private def splitAgentPrefixChars : List Char → Option (ℕ × List Char)
  | [] => none
  | ':' :: rest => some (0, rest)
  | 'a' :: rest => (splitAgentPrefixChars rest).map (fun p => (p.1 + 1, p.2))
  | _ :: _ => none

/-- Decode `agentPrefix k ++ l` back to `some (k, l)`. -/
def splitAgentPrefix (s : String) : Option (ℕ × String) :=
  (splitAgentPrefixChars s.toList).map (fun p => (p.1, String.ofList p.2))

private theorem splitAgentPrefixChars_replicate (k : ℕ) (xs : List Char) :
    splitAgentPrefixChars (List.replicate k 'a' ++ ':' :: xs) = some (k, xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, splitAgentPrefixChars, ih, Option.map_some]

private theorem eq_replicate_of_splitAgentPrefixChars :
    ∀ {cs : List Char} {k : ℕ} {xs : List Char},
      splitAgentPrefixChars cs = some (k, xs) →
      cs = List.replicate k 'a' ++ ':' :: xs := by
  intro cs
  induction cs with
  | nil => intro k xs h; simp [splitAgentPrefixChars] at h
  | cons c rest ih =>
    intro k xs h
    by_cases hc1 : c = ':'
    · subst hc1
      simp only [splitAgentPrefixChars, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · by_cases hc2 : c = 'a'
      · subst hc2
        simp only [splitAgentPrefixChars] at h
        cases hrest : splitAgentPrefixChars rest with
        | none => simp [hrest] at h
        | some p =>
          simp only [hrest, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [List.replicate_succ, List.cons_append, ih hrest]
      · unfold splitAgentPrefixChars at h
        split at h <;> simp_all

theorem splitAgentPrefix_agentPrefix (k : ℕ) (l : String) :
    splitAgentPrefix (agentPrefix k ++ l) = some (k, l) := by
  unfold splitAgentPrefix
  have hl : (agentPrefix k ++ l).toList = List.replicate k 'a' ++ ':' :: l.toList := by
    rw [String.toList_append, agentPrefix_eq, String.toList_ofList, List.append_assoc,
      List.singleton_append]
  rw [hl, splitAgentPrefixChars_replicate]
  simp [String.ofList_toList]

theorem eq_agentPrefix_of_splitAgentPrefix {s : String} {k : ℕ} {l : String}
    (h : splitAgentPrefix s = some (k, l)) :
    s = agentPrefix k ++ l := by
  unfold splitAgentPrefix at h
  cases hc : splitAgentPrefixChars s.toList with
  | none => simp [hc] at h
  | some p =>
    simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hlist := eq_replicate_of_splitAgentPrefixChars hc
    apply String.ext_iff.mpr
    rw [String.toList_append, agentPrefix_eq, String.toList_ofList, List.append_assoc,
      List.singleton_append, String.toList_ofList]
    exact hlist

/-! ### Part 3: Father of Agents and VF-Game Prediction Market (`def:vfmarket`) -/

/-- The Father of Agents (`def:vfmarket`, line 462): a bijection `ℕ ≃ PolyTimeAgentCore`
assigning positive summable endowments `endowment k > 0` and birthdays `k`. -/
structure FatherOfAgents where
  /-- Enumeration `ℕ → PolyTimeAgentCore` of all polynomial-time agent cores. -/
  agent : ℕ → PolyTimeAgentCore
  bijective : Function.Bijective agent
  /-- Positive initial cash endowment `b_k > 0` granted to agent `k` at its birth round `k`. -/
  endowment : ℕ → ℚ
  endowment_pos : ∀ k, 0 < endowment k
  endowment_summable : Summable (fun k => (endowment k : ℝ))

/-- A VF-game prediction market instance (`def:vfmarket`) consisting of a `FatherOfAgents`
and an `EmpiricalReality env`. -/
structure VFMarket (env : ℕ → ℕ → Bool) where
  /-- Father of Agents specifying the enumeration and summable birth endowments. -/
  father : FatherOfAgents
  /-- Empirical reality resolution process `ξ` on `Δ₀` sentences. -/
  reality : EmpiricalReality env

namespace VFMarket

variable {env : ℕ → ℕ → Bool}

/-- Phase 0 (birth endowment): agent `t` receives its initial cash endowment `b_t` in `⊤`. -/
@[expose] noncomputable def phase0 (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    ℕ → Inventory :=
  fun k => if k = t then invs k + Finsupp.single Sentence.top (M.father.endowment t) else invs k

/-- Budget-validity indicator `λ_k(t)` (`def:vfmarket`, lines 453 & 465):
agent `k` can afford all worst-case sells and total worst-case purchase costs. -/
@[expose] noncomputable def canAfford (M : VFMarket env) (t k : ℕ) (inv : Inventory) : Bool :=
  let dm := (M.father.agent k).1.trader t inv
  decide (
    (∀ P ∈ dm.support, IsTradable P → (dm P).maxSell ≤ inv P) ∧
    (∑ P ∈ dm.support.filter IsTradable, (dm P).maxBuyCost ≤ inv Sentence.top))

/-- Effective demand schedule of agent `k` on sentence `P` in round `t`. -/
@[expose] noncomputable def effDemand (M : VFMarket env) (t k : ℕ) (inv : Inventory)
    (P : Sentence) : DemandSchedule :=
  if k < t + 1 ∧ M.canAfford t k inv = true ∧ IsTradable P then
    (M.father.agent k).1.trader t inv P
  else 0

/-- Aggregate market demand schedule `μ̂(t, P)` across all active agents `k ≤ t`. -/
noncomputable def aggDemand (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (P : Sentence) :
    DemandSchedule :=
  DemandSchedule.sumList ((List.range (t + 1)).map (fun k => M.effDemand t k (invs k) P))

private theorem list_sum_map_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Inventory)
    (P : Sentence) : (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private theorem finsupp_sum_single {ι : Type*} (s : Finset ι) (P : Sentence) (f : ι → ℚ) :
    ∑ i ∈ s, Finsupp.single P (f i) = Finsupp.single P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Finsupp.single_add]

theorem eval_aggDemand (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (P : Sentence) (p : ℚ) :
    (M.aggDemand t invs P).eval p =
      ∑ k ∈ Finset.range (t + 1), (M.effDemand t k (invs k) P).eval p := by
  unfold aggDemand
  rw [DemandSchedule.eval_sumList, List.map_map]
  exact list_sum_map_range (fun k => (M.effDemand t k (invs k) P).eval p) (t + 1)

/-- Equilibrium price `ϖ*(t, P)` computed from Phase-0 inventories `invs`:
`1` on `⊤`, `0` on `⊥`, and `DemandSchedule.eqPrice (μ̂(t, P)) (μ̂(t, ¬P))` on tradable `P`. -/
noncomputable def eqPriceAt (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (P : Sentence) : ℚ :=
  if P = Sentence.top then 1
  else if P = Sentence.bot then 0
  else DemandSchedule.eqPrice (M.aggDemand t invs P) (M.aggDemand t invs P.neg)

theorem eqPriceAt_top (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    M.eqPriceAt t invs Sentence.top = 1 := by
  unfold eqPriceAt; simp

theorem eqPriceAt_bot (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    M.eqPriceAt t invs Sentence.bot = 0 := by
  unfold eqPriceAt
  simp [Sentence.top_ne_bot.symm]

theorem eqPriceAt_mem_Icc (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (P : Sentence) :
    0 ≤ M.eqPriceAt t invs P ∧ M.eqPriceAt t invs P ≤ 1 := by
  unfold eqPriceAt
  split_ifs
  · norm_num
  · norm_num
  · exact DemandSchedule.eqPrice_mem_Icc _ _

theorem eqPriceAt_neg (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (P : Sentence) :
    M.eqPriceAt t invs P.neg = 1 - M.eqPriceAt t invs P := by
  by_cases h1 : P = Sentence.top
  · subst h1; simp [eqPriceAt_top, eqPriceAt_bot]
  · by_cases h2 : P = Sentence.bot
    · subst h2; simp [eqPriceAt_top, eqPriceAt_bot]
    · have ht : IsTradable P := ⟨h1, h2⟩
      have htn : IsTradable P.neg := (isTradable_neg_iff P).mpr ht
      unfold eqPriceAt
      simp only [ht.1, ht.2, htn.1, htn.2, ↓reduceIte, Sentence.neg_neg]
      exact DemandSchedule.eqPrice_symm _ _

theorem eqPriceAt_clears (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) {P : Sentence}
    (hP : IsTradable P) :
    (M.aggDemand t invs P).eval (M.eqPriceAt t invs P) =
      (M.aggDemand t invs P.neg).eval (M.eqPriceAt t invs P.neg) := by
  rw [eqPriceAt_neg]
  unfold eqPriceAt
  simp only [hP.1, hP.2, ↓reduceIte]
  exact DemandSchedule.eqPrice_spec _ _

/-- Trade inventory delta for agent `k` in Phase 1 (`Δ_{P,1}` and `Δ_{P,2}` in `def:vfmarket`). -/
@[expose] noncomputable def tradeDelta (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (k : ℕ) :
    Inventory :=
  let dm := (M.father.agent k).1.trader t (invs k)
  ∑ Q ∈ dm.support.filter IsTradable,
    let q := (M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q)
    Finsupp.single Q q - Finsupp.single Sentence.top (M.eqPriceAt t invs Q * q)

/-- Phase 1 (equilibrium trading). -/
@[expose] noncomputable def phase1 (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    ℕ → Inventory :=
  fun k => if k < t + 1 then invs k + M.tradeDelta t invs k else 0

/-- Chosen finite support of agent `k`'s player on sentence `P` at round `t`. -/
noncomputable def playerSupp (M : VFMarket env) (t k : ℕ) (P : Sentence) : Finset String :=
  (((M.father.agent k).1.player_finite_support t).choose.filter
    (fun Pl => Pl.1 = P)).image Prod.snd

theorem mem_playerSupp_of_isSome (M : VFMarket env) (t k : ℕ) (P : Sentence) (l : String)
    (h : ((M.father.agent k).1.player t P l).isSome) :
    l ∈ M.playerSupp t k P := by
  unfold playerSupp
  rw [Finset.mem_image]
  refine ⟨(P, l), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
  exact ((M.father.agent k).1.player_finite_support t).choose_spec P l h

/-- Aggregate labeler `μ^#(t, P)` across active agents `k ≤ t`. -/
noncomputable def aggLabeler (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (P : Sentence) :
    LabeledPartition :=
  concatLabeled (t + 1) (fun k => (M.father.agent k).1.labeler t (invs k) P)

/-- Aggregate player `μ̃(t, P, lbl)` dispatching prefixed labels `agentPrefix k ++ l`. -/
def aggPlayer (M : VFMarket env) (t : ℕ) (P : Sentence) (lbl : String) : Option (Finset ℕ) :=
  match splitAgentPrefix lbl with
  | some (k, l) => if k < t + 1 then (M.father.agent k).1.player t P l else none
  | none => none

/-- Finite label support of `aggPlayer M t P`. -/
noncomputable def suppAggPlayer (M : VFMarket env) (t : ℕ) (P : Sentence) : Finset String :=
  (Finset.range (t + 1)).biUnion fun k =>
    (M.playerSupp t k P).image (fun l => agentPrefix k ++ l)

/-- Agent `k`'s slice `I_k(t, P)` of the opponent's labeler `ϖ^#(t, P) = μ^#(t, ¬P)`
(Figure 3, `fig:matchup`). -/
noncomputable def opponentSlice (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (k : ℕ) (P : Sentence) : LabeledPartition :=
  (M.aggLabeler t invs P.neg).slice
    (∑ i ∈ Finset.range k, invs i P)
    (∑ i ∈ Finset.range (k + 1), invs i P)

/-- Move delta for agent `k` arising from holdings of sentence `P` in Phase 2
(`Δ_{P,3..6}` in `def:vfmarket`). -/
@[expose] noncomputable def moveDelta (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (k : ℕ) (P : Sentence) : Inventory :=
  if P.IsSigma then
    let L := (M.father.agent k).1.labeler t (invs k) P
    ∑ l ∈ M.playerSupp t k P,
      match (M.father.agent k).1.player t P l with
      | some S =>
        let vol := L.preimageLen l
        Finsupp.single (P.play S) vol - Finsupp.single P vol
      | none => 0
  else if P.IsPi then
    let sl := M.opponentSlice t invs k P
    ∑ lbl ∈ M.suppAggPlayer t P.neg,
      match M.aggPlayer t P.neg lbl with
      | some S =>
        let vol := sl.preimageLen lbl
        Finsupp.single (P.play S) vol - Finsupp.single P vol
      | none => 0
  else 0

/-- Phase 2 (VF-game moves on `Σ` and opponent-sliced moves on `Π`). -/
@[expose] noncomputable def phase2 (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    ℕ → Inventory :=
  fun k => if k < t + 1 then invs k + ∑ P ∈ (invs k).support, M.moveDelta t invs k P else 0

/-- Empirical-reality payout delta for agent `k` in Phase 3 (`Δ_{P,7..8}` in `def:vfmarket`). -/
@[expose] noncomputable def payoutDelta (M : VFMarket env) (t : ℕ) (inv : Inventory) : Inventory :=
  ∑ P ∈ inv.support.filter IsTradable,
    match M.reality.resolve t P with
    | some true => Finsupp.single Sentence.top (inv P) - Finsupp.single P (inv P)
    | some false => Finsupp.single Sentence.bot (inv P) - Finsupp.single P (inv P)
    | none => 0

/-- Phase 3 (empirical reality `ξ`-payout on tradable `Δ₀` sentences). -/
@[expose] noncomputable def phase3 (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    ℕ → Inventory :=
  fun k => if k < t + 1 then invs k + M.payoutDelta t (invs k) else 0

/-- One full sequential market round `t`. -/
@[expose] noncomputable def step (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    ℕ → Inventory :=
  M.phase3 t (M.phase2 t (M.phase1 t (M.phase0 t invs)))

/-- Recursive market state: `M.state t k` is agent `k`'s inventory at the start of round `t`. -/
@[expose] noncomputable def state (M : VFMarket env) : ℕ → ℕ → Inventory
  | 0 => fun _ => 0
  | t + 1 => M.step t (M.state t)

/-- Equilibrium price sequence `ϖ*(t, P)` of the market `M`. -/
@[expose] noncomputable def eqPrice (M : VFMarket env) (t : ℕ) (P : Sentence) : ℚ :=
  M.eqPriceAt t (M.phase0 t (M.state t)) P

/-- Aggregate market demand `μ̂(t, P)` at round `t`. -/
@[expose] noncomputable def marketDemand (M : VFMarket env) (t : ℕ) (P : Sentence) :
    DemandSchedule :=
  M.aggDemand t (M.phase0 t (M.state t)) P

/-- Budget-validity indicator `λ_k(t)` at round `t`. -/
@[expose] noncomputable def isAffordable (M : VFMarket env) (t k : ℕ) : Bool :=
  M.canAfford t k (M.phase0 t (M.state t) k)

theorem phase0_self (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) :
    M.phase0 t invs t = invs t + Finsupp.single Sentence.top (M.father.endowment t) := by
  simp [phase0]

theorem phase0_of_ne (M : VFMarket env) {t k : ℕ} (h : k ≠ t) (invs : ℕ → Inventory) :
    M.phase0 t invs k = invs k := by
  simp [phase0, h]

theorem canAfford_eq_true_iff (M : VFMarket env) (t k : ℕ) (inv : Inventory) :
    M.canAfford t k inv = true ↔
      (∀ P ∈ ((M.father.agent k).1.trader t inv).support,
        IsTradable P → ((M.father.agent k).1.trader t inv P).maxSell ≤ inv P) ∧
      (∑ P ∈ ((M.father.agent k).1.trader t inv).support.filter IsTradable,
        ((M.father.agent k).1.trader t inv P).maxBuyCost ≤ inv Sentence.top) := by
  unfold canAfford; exact decide_eq_true_iff

theorem effDemand_of_afford (M : VFMarket env) {t k : ℕ} {inv : Inventory} {P : Sentence}
    (hk : k < t + 1) (haff : M.canAfford t k inv = true) (hP : IsTradable P) :
    M.effDemand t k inv P = (M.father.agent k).1.trader t inv P := by
  unfold effDemand; simp [hk, haff, hP]

theorem effDemand_of_not_afford (M : VFMarket env) {t k : ℕ} {inv : Inventory} {P : Sentence}
    (h : ¬ (k < t + 1 ∧ M.canAfford t k inv = true ∧ IsTradable P)) :
    M.effDemand t k inv P = 0 := by
  unfold effDemand; simp only [h, ↓reduceIte]

theorem eval_marketDemand (M : VFMarket env) (t : ℕ) (P : Sentence) (p : ℚ) :
    (M.marketDemand t P).eval p =
      ∑ k ∈ Finset.range (t + 1), (M.effDemand t k (M.phase0 t (M.state t) k) P).eval p :=
  M.eval_aggDemand t (M.phase0 t (M.state t)) P p

theorem phase1_of_single_trader (M : VFMarket env) (t k : ℕ) (invs : ℕ → Inventory)
    {P : Sentence} (hP : IsTradable P) (d : DemandSchedule) (hk : k < t + 1)
    (htr : (M.father.agent k).1.trader t (invs k) = Finsupp.single P d) :
    M.phase1 t invs k = invs k +
      Finsupp.single P ((M.effDemand t k (invs k) P).eval (M.eqPriceAt t invs P)) -
      Finsupp.single Sentence.top
        (M.eqPriceAt t invs P * (M.effDemand t k (invs k) P).eval (M.eqPriceAt t invs P)) := by
  unfold phase1 tradeDelta
  simp only [hk, ↓reduceIte, htr]
  by_cases hd0 : d = 0
  · have heff0 : M.effDemand t k (invs k) P = 0 := by
      unfold effDemand; split_ifs <;> simp [htr, hd0]
    simp [hd0, heff0]
  · have hsupp : (Finsupp.single P d).support = {P} := by simp [Finsupp.support_single, hd0]
    rw [hsupp, Finset.filter_singleton]
    simp only [hP, ↓reduceIte, Finset.sum_singleton, add_sub_assoc]

theorem phase2_of_lt (M : VFMarket env) {t k : ℕ} (hk : k < t + 1) (invs : ℕ → Inventory) :
    M.phase2 t invs k = invs k + ∑ P ∈ (invs k).support, M.moveDelta t invs k P := by
  simp [phase2, hk]

theorem moveDelta_of_isSigma (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (k : ℕ)
    {P : Sentence} (hP : P.IsSigma) :
    M.moveDelta t invs k P =
      ∑ l ∈ M.playerSupp t k P,
        match (M.father.agent k).1.player t P l with
        | some S =>
          let vol := ((M.father.agent k).1.labeler t (invs k) P).preimageLen l
          Finsupp.single (P.play S) vol - Finsupp.single P vol
        | none => 0 := by
  unfold moveDelta; simp [hP]

theorem moveDelta_of_isDelta0 (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (k : ℕ)
    {P : Sentence} (hP : P.IsDelta0) : M.moveDelta t invs k P = 0 := by
  unfold moveDelta
  simp [Sentence.not_isSigma_of_isDelta0 hP, Sentence.not_isPi_of_isDelta0 hP]

theorem phase3_of_lt (M : VFMarket env) {t k : ℕ} (hk : k < t + 1) (invs : ℕ → Inventory) :
    M.phase3 t invs k = invs k +
      ∑ P ∈ (invs k).support.filter IsTradable,
        match M.reality.resolve t P with
        | some true => Finsupp.single Sentence.top (invs k P) - Finsupp.single P (invs k P)
        | some false => Finsupp.single Sentence.bot (invs k P) - Finsupp.single P (invs k P)
        | none => 0 := by
  simp [phase3, payoutDelta, hk]

/-! ### Part 4: Phase-by-Phase Preservation of Global Invariants -/

private theorem mem_symm_neg {S₀ : Finset Sentence} {P : Sentence}
    (hP : P ∈ S₀ ∪ S₀.image Sentence.neg) : P.neg ∈ S₀ ∪ S₀.image Sentence.neg := by
  rcases Finset.mem_union.mp hP with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp h
    rw [Sentence.neg_neg]; exact Finset.mem_union_left _ hR

private theorem isTradable_of_mem_symm_biUnion {f : ℕ → Finset Sentence} {n : ℕ}
    {P : Sentence}
    (hP : P ∈ ((Finset.range n).biUnion fun k => (f k).filter IsTradable) ∪
      ((Finset.range n).biUnion fun k => (f k).filter IsTradable).image Sentence.neg) :
    IsTradable P := by
  rcases Finset.mem_union.mp hP with h | h
  · obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hmem).2
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hR
    exact (isTradable_neg_iff R).mpr (Finset.mem_filter.mp hmem).2

private theorem finset_sum_involution_zero {S : Finset Sentence}
    (hclosed : ∀ P ∈ S, P.neg ∈ S) {f : Sentence → ℚ}
    (hpair : ∀ P ∈ S, f P + f P.neg = 0) :
    ∑ P ∈ S, f P = 0 := by
  have h1 : ∑ P ∈ S, f P.neg = ∑ P ∈ S, f P := by
    refine Finset.sum_bij (fun P _ => P.neg) (fun P hP => hclosed P hP)
      (fun a _ b _ h => by have := congrArg Sentence.neg h; simpa using this)
      (fun b hb => ⟨b.neg, hclosed b hb, Sentence.neg_neg b⟩) (fun _ _ => rfl)
  have h2 : ∑ P ∈ S, (f P + f P.neg) = 0 := Finset.sum_eq_zero hpair
  rw [Finset.sum_add_distrib, h1] at h2
  linarith

private theorem tradeDelta_apply_tradable (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (k : ℕ) {P : Sentence} (hP : IsTradable P) :
    M.tradeDelta t invs k P = (M.effDemand t k (invs k) P).eval (M.eqPriceAt t invs P) := by
  classical
  unfold tradeDelta
  rw [finsupp_finset_sum_apply]
  let dm := (M.father.agent k).1.trader t (invs k)
  have hterm : ∀ Q ∈ dm.support.filter IsTradable,
      (Finsupp.single Q ((M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q)) -
        Finsupp.single Sentence.top
          (M.eqPriceAt t invs Q * (M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q))) P =
      if Q = P then (M.effDemand t k (invs k) P).eval (M.eqPriceAt t invs P) else 0 := by
    intro Q _
    rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
    have htop : Sentence.top ≠ P := hP.1.symm
    simp only [htop, ↓reduceIte, sub_zero]
    by_cases hQP : Q = P
    · subst hQP; simp
    · simp [hQP]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : P ∈ dm.support.filter IsTradable
  · simp only [hmem, ↓reduceIte]
  · simp only [hmem, ↓reduceIte]
    have hdm0 : dm P = 0 := by
      rw [Finset.mem_filter] at hmem
      exact Finsupp.notMem_support_iff.mp (fun hs => hmem ⟨hs, hP⟩)
    unfold effDemand
    split_ifs
    · change dm P = 0 at hdm0
      rw [hdm0, DemandSchedule.eval_zero_schedule]
    · exact (DemandSchedule.eval_zero_schedule _).symm

private theorem tradeDelta_apply_top (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (k : ℕ) :
    M.tradeDelta t invs k Sentence.top =
      - ∑ Q ∈ ((M.father.agent k).1.trader t (invs k)).support.filter IsTradable,
          M.eqPriceAt t invs Q * (M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q) := by
  unfold tradeDelta
  rw [finsupp_finset_sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQt : IsTradable Q := (Finset.mem_filter.mp hQ).2
  rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp [hQt.1]

private theorem tradeDelta_apply_bot (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory) (k : ℕ) :
    M.tradeDelta t invs k Sentence.bot = 0 := by
  unfold tradeDelta
  rw [finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun Q hQ => ?_
  have hQt : IsTradable Q := (Finset.mem_filter.mp hQ).2
  rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp [hQt.2, Sentence.top_ne_bot]

private theorem phase0_invariants (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (hinact : ∀ k, t ≤ k → invs k = 0)
    (hnn : ∀ k P, 0 ≤ invs k P)
    (hsym : ∀ P, IsTradable P →
      ∑ k ∈ Finset.range t, invs k P = ∑ k ∈ Finset.range t, invs k P.neg)
    (hw : ∑ k ∈ Finset.range t, agentWealth (invs k) =
      ∑ s ∈ Finset.range t, M.father.endowment s) :
    (∀ k, t + 1 ≤ k → M.phase0 t invs k = 0) ∧
    (∀ k P, 0 ≤ M.phase0 t invs k P) ∧
    (∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), M.phase0 t invs k P =
        ∑ k ∈ Finset.range (t + 1), M.phase0 t invs k P.neg) ∧
    (∑ k ∈ Finset.range (t + 1), agentWealth (M.phase0 t invs k) =
      ∑ s ∈ Finset.range (t + 1), M.father.endowment s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold phase0
    have hne : k ≠ t := by omega
    simp [hne, hinact k (by omega)]
  · intro k P
    unfold phase0
    by_cases hkt : k = t
    · subst hkt
      simp only [↓reduceIte, Finsupp.add_apply]
      have h1 := hnn k P
      have h2 : 0 ≤ Finsupp.single Sentence.top (M.father.endowment k) P := by
        rw [Finsupp.single_apply]
        split_ifs
        · exact (M.father.endowment_pos k).le
        · exact le_rfl
      linarith
    · simp [hkt, hnn k P]
  · intro P hP
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have htn : IsTradable P.neg := (isTradable_neg_iff P).mpr hP
    have hlt : ∀ k ∈ Finset.range t, M.phase0 t invs k = invs k := fun k hk => by
      have hne : k ≠ t := (Finset.mem_range.mp hk).ne
      simp [phase0, hne]
    have h1 : ∑ k ∈ Finset.range t, M.phase0 t invs k P = ∑ k ∈ Finset.range t, invs k P :=
      Finset.sum_congr rfl fun k hk => by rw [hlt k hk]
    have h2 : ∑ k ∈ Finset.range t, M.phase0 t invs k P.neg = ∑ k ∈ Finset.range t, invs k P.neg :=
      Finset.sum_congr rfl fun k hk => by rw [hlt k hk]
    rw [h1, h2, hsym P hP]
    have ht1 : M.phase0 t invs t P = 0 := by
      simp [phase0, hinact t le_rfl, hP.1.symm]
    have ht2 : M.phase0 t invs t P.neg = 0 := by
      simp [phase0, hinact t le_rfl, htn.1.symm]
    rw [ht1, ht2]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : ∑ k ∈ Finset.range t, agentWealth (M.phase0 t invs k) =
        ∑ k ∈ Finset.range t, agentWealth (invs k) :=
      Finset.sum_congr rfl fun k hk => by
        have hne : k ≠ t := (Finset.mem_range.mp hk).ne
        simp [phase0, hne]
    rw [h1, hw]
    simp [phase0, hinact t le_rfl, agentWealth_single, sentenceWeight_top]

private theorem phase1_invariants (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (hnn : ∀ k P, 0 ≤ invs k P)
    (hsym : ∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), invs k P = ∑ k ∈ Finset.range (t + 1), invs k P.neg) :
    (∀ k, t + 1 ≤ k → M.phase1 t invs k = 0) ∧
    (∀ k P, 0 ≤ M.phase1 t invs k P) ∧
    (∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), M.phase1 t invs k P =
        ∑ k ∈ Finset.range (t + 1), M.phase1 t invs k P.neg) ∧
    (∑ k ∈ Finset.range (t + 1), agentWealth (M.phase1 t invs k) =
      ∑ k ∈ Finset.range (t + 1), agentWealth (invs k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold phase1
    have : ¬ k < t + 1 := by omega
    simp [this]
  · intro k P
    unfold phase1
    by_cases hk : k < t + 1
    · simp only [hk, ↓reduceIte, Finsupp.add_apply]
      by_cases htop : P = Sentence.top
      · subst htop
        rw [tradeDelta_apply_top]
        by_cases haff : M.canAfford t k (invs k) = true
        · have hcond := of_decide_eq_true haff
          have hsum_le :
              ∑ Q ∈ ((M.father.agent k).1.trader t (invs k)).support.filter IsTradable,
                M.eqPriceAt t invs Q *
                  (M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q) ≤
              ∑ Q ∈ ((M.father.agent k).1.trader t (invs k)).support.filter IsTradable,
                ((M.father.agent k).1.trader t (invs k) Q).maxBuyCost := by
            refine Finset.sum_le_sum fun Q hQ => ?_
            have hQt : IsTradable Q := (Finset.mem_filter.mp hQ).2
            have heff : M.effDemand t k (invs k) Q = (M.father.agent k).1.trader t (invs k) Q := by
              unfold effDemand; simp [hk, haff, hQt]
            rw [heff]
            have hp := M.eqPriceAt_mem_Icc t invs Q
            exact DemandSchedule.mul_eval_le_maxBuyCost _ hp.1 hp.2
          linarith [hcond.2]
        · have hzero : ∑ Q ∈ ((M.father.agent k).1.trader t (invs k)).support.filter IsTradable,
              M.eqPriceAt t invs Q *
                (M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q) = 0 :=
            Finset.sum_eq_zero fun Q _ => by unfold effDemand; simp [haff]
          rw [hzero]; linarith [hnn k Sentence.top]
      · by_cases hbot : P = Sentence.bot
        · subst hbot
          rw [tradeDelta_apply_bot]; linarith [hnn k Sentence.bot]
        · have hP : IsTradable P := ⟨htop, hbot⟩
          rw [tradeDelta_apply_tradable M t invs k hP]
          by_cases haff : M.canAfford t k (invs k) = true
          · have hcond := of_decide_eq_true haff
            have heff : M.effDemand t k (invs k) P = (M.father.agent k).1.trader t (invs k) P := by
              unfold effDemand; simp [hk, haff, hP]
            rw [heff]
            by_cases hmem : P ∈ ((M.father.agent k).1.trader t (invs k)).support
            · have hs := hcond.1 P hmem hP
              have hp := M.eqPriceAt_mem_Icc t invs P
              have hle := DemandSchedule.neg_eval_le_maxSell
                ((M.father.agent k).1.trader t (invs k) P) hp.2
              linarith
            · have h0 := Finsupp.notMem_support_iff.mp hmem
              rw [h0, DemandSchedule.eval_zero_schedule]; linarith [hnn k P]
          · unfold effDemand; simp [haff, hnn k P]
    · simp [hk]
  · intro P hP
    have htn : IsTradable P.neg := (isTradable_neg_iff P).mpr hP
    have h1 : ∑ k ∈ Finset.range (t + 1), M.phase1 t invs k P =
        ∑ k ∈ Finset.range (t + 1), invs k P +
          (M.aggDemand t invs P).eval (M.eqPriceAt t invs P) := by
      rw [eval_aggDemand, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      simp only [phase1, hkt, ↓reduceIte, Finsupp.add_apply,
        tradeDelta_apply_tradable M t invs k hP]
    have h2 : ∑ k ∈ Finset.range (t + 1), M.phase1 t invs k P.neg =
        ∑ k ∈ Finset.range (t + 1), invs k P.neg +
          (M.aggDemand t invs P.neg).eval (M.eqPriceAt t invs P.neg) := by
      rw [eval_aggDemand, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      simp only [phase1, hkt, ↓reduceIte, Finsupp.add_apply,
        tradeDelta_apply_tradable M t invs k htn]
    rw [h1, h2, hsym P hP, M.eqPriceAt_clears t invs hP]
  · -- Exact wealth conservation in Phase 1
    classical
    let S₀ : Finset Sentence :=
      (Finset.range (t + 1)).biUnion fun k =>
        ((M.father.agent k).1.trader t (invs k)).support.filter IsTradable
    let S : Finset Sentence := S₀ ∪ S₀.image Sentence.neg
    have hS_trad : ∀ Q ∈ S, IsTradable Q := fun _ hQ => isTradable_of_mem_symm_biUnion hQ
    have hS_closed : ∀ Q ∈ S, Q.neg ∈ S := fun _ hQ => mem_symm_neg hQ
    have hagent_w : ∀ k ∈ Finset.range (t + 1),
        agentWealth (M.phase1 t invs k) = agentWealth (invs k) +
          ∑ Q ∈ S, (1 / 2 - M.eqPriceAt t invs Q) *
            (M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q) := by
      intro k hk
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      simp only [phase1, hkt, ↓reduceIte, agentWealth_add]
      congr 1
      unfold tradeDelta
      rw [agentWealth_finset_sum]
      have hsub : ((M.father.agent k).1.trader t (invs k)).support.filter IsTradable ⊆ S := by
        intro Q hQ
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, hQ⟩)
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun Q hQ => ?_
        have hQt : IsTradable Q := hS_trad Q hQ
        rw [agentWealth_sub, agentWealth_single, agentWealth_single,
          sentenceWeight_tradable hQt, sentenceWeight_top]
        ring
      · intro Q hQS hnot
        have hQt := hS_trad Q hQS
        have h0 : (M.father.agent k).1.trader t (invs k) Q = 0 :=
          Finsupp.notMem_support_iff.mp fun hs => hnot (Finset.mem_filter.mpr ⟨hs, hQt⟩)
        unfold effDemand
        split_ifs <;> simp [h0]
    rw [Finset.sum_congr rfl hagent_w, Finset.sum_add_distrib, Finset.sum_comm]
    have hdelta_zero :
        ∑ Q ∈ S, ∑ k ∈ Finset.range (t + 1),
          (1 / 2 - M.eqPriceAt t invs Q) *
            (M.effDemand t k (invs k) Q).eval (M.eqPriceAt t invs Q) = 0 := by
      refine finset_sum_involution_zero hS_closed fun Q hQ => ?_
      have hQt := hS_trad Q hQ
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← eval_aggDemand, ← eval_aggDemand,
        M.eqPriceAt_clears t invs hQt, M.eqPriceAt_neg t invs Q]
      ring
    linarith

private theorem moveDelta_eq_zero_of_inv_zero (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (hnn : ∀ k P, 0 ≤ invs k P) {k : ℕ} {P : Sentence} (h0 : invs k P = 0) :
    M.moveDelta t invs k P = 0 := by
  unfold moveDelta
  split_ifs with hsig hpi
  · refine Finset.sum_eq_zero fun l _ => ?_
    cases (M.father.agent k).1.player t P l with
    | none => rfl
    | some S =>
      have hlen : ((M.father.agent k).1.labeler t (invs k) P).totalLen = 0 := by
        rw [(M.father.agent k).1.labeler_len t (invs k) P (hnn k), h0]
      have hvol0 : ((M.father.agent k).1.labeler t (invs k) P).preimageLen l = 0 := by
        have h1 := LabeledPartition.preimageLen_nonneg
          ((M.father.agent k).1.labeler t (invs k) P) l
        have h2 := LabeledPartition.preimageLen_le_totalLen
          ((M.father.agent k).1.labeler t (invs k) P) l
        linarith
      simp [hvol0]
  · refine Finset.sum_eq_zero fun lbl _ => ?_
    cases M.aggPlayer t P.neg lbl with
    | none => rfl
    | some S =>
      have hdiff : ∑ i ∈ Finset.range (k + 1), invs i P - ∑ i ∈ Finset.range k, invs i P = 0 := by
        rw [Finset.sum_range_succ, h0]; ring
      have hlen : (M.opponentSlice t invs k P).totalLen = 0 := by
        have hle := LabeledPartition.totalLen_slice_le (M.aggLabeler t invs P.neg)
          (by linarith : ∑ i ∈ Finset.range k, invs i P ≤ ∑ i ∈ Finset.range (k + 1), invs i P)
        rw [hdiff] at hle
        exact le_antisymm hle (LabeledPartition.totalLen_nonneg _)
      have hvol0 : (M.opponentSlice t invs k P).preimageLen lbl = 0 := by
        have h1 := LabeledPartition.preimageLen_nonneg (M.opponentSlice t invs k P) lbl
        have h2 := LabeledPartition.preimageLen_le_totalLen (M.opponentSlice t invs k P) lbl
        linarith
      simp [hvol0]
  · rfl

private theorem sum_moveDelta_sigma_add_pi (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (hnn : ∀ k P, 0 ≤ invs k P)
    (hsym : ∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), invs k P = ∑ k ∈ Finset.range (t + 1), invs k P.neg)
    {P : Sentence} (hP : P.IsSigma) :
    ∑ k ∈ Finset.range (t + 1), (M.moveDelta t invs k P + M.moveDelta t invs k P.neg) =
      ∑ k ∈ Finset.range (t + 1), ∑ l ∈ M.playerSupp t k P,
        match (M.father.agent k).1.player t P l with
        | some S =>
          let vol := ((M.father.agent k).1.labeler t (invs k) P).preimageLen l
          (Finsupp.single (P.play S) vol + Finsupp.single (P.play S).neg vol) -
          (Finsupp.single P vol + Finsupp.single P.neg vol)
        | none => 0 := by
  have hPn_pi : P.neg.IsPi := (Sentence.isPi_neg_iff P).mpr hP
  have hPn_not_sig : ¬ P.neg.IsSigma := Sentence.not_isSigma_of_isPi hPn_pi
  have hPn_trad : IsTradable P.neg := isTradable_of_isPi hPn_pi
  have htot_eq : ∑ i ∈ Finset.range (t + 1), invs i P.neg =
      (M.aggLabeler t invs P).totalLen := by
    unfold aggLabeler
    rw [totalLen_concatLabeled, ← hsym P (isTradable_of_isSigma hP)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ((M.father.agent k).1.labeler_len t (invs k) P (hnn k)).symm
  have hpi_sum :
      ∑ k ∈ Finset.range (t + 1), M.moveDelta t invs k P.neg =
        ∑ k ∈ Finset.range (t + 1), ∑ l ∈ M.playerSupp t k P,
          match (M.father.agent k).1.player t P l with
          | some S =>
            let vol := ((M.father.agent k).1.labeler t (invs k) P).preimageLen l
            Finsupp.single (P.play S).neg vol - Finsupp.single P.neg vol
          | none => 0 := by
    have hstep : ∀ k ∈ Finset.range (t + 1), M.moveDelta t invs k P.neg =
        ∑ lbl ∈ M.suppAggPlayer t P,
          match M.aggPlayer t P lbl with
          | some S =>
            let vol := (M.opponentSlice t invs k P.neg).preimageLen lbl
            Finsupp.single (P.play S).neg vol - Finsupp.single P.neg vol
          | none => 0 := by
      intro k _
      unfold moveDelta
      simp only [hPn_not_sig, hPn_pi, ↓reduceIte, Sentence.neg_neg]
      refine Finset.sum_congr rfl fun lbl _ => ?_
      cases M.aggPlayer t P lbl with
      | none => rfl
      | some S => dsimp only; rw [← Sentence.neg_play]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ lbl ∈ M.suppAggPlayer t P,
        ∑ k ∈ Finset.range (t + 1),
          (match M.aggPlayer t P lbl with
            | some S =>
              let vol := (M.opponentSlice t invs k P.neg).preimageLen lbl
              Finsupp.single (P.play S).neg vol - Finsupp.single P.neg vol
            | none => 0) =
        match M.aggPlayer t P lbl with
        | some S =>
          let vol := (M.aggLabeler t invs P).preimageLen lbl
          Finsupp.single (P.play S).neg vol - Finsupp.single P.neg vol
        | none => 0 := by
      intro lbl _
      cases M.aggPlayer t P lbl with
      | none => simp
      | some S =>
        rw [Finset.sum_sub_distrib, finsupp_sum_single, finsupp_sum_single]
        have hslice_sum :
            ∑ k ∈ Finset.range (t + 1), (M.opponentSlice t invs k P.neg).preimageLen lbl =
              (M.aggLabeler t invs P).preimageLen lbl := by
          unfold opponentSlice
          rw [Sentence.neg_neg]
          exact LabeledPartition.sum_preimageLen_slice_range (M.aggLabeler t invs P) (t + 1)
            (fun i => invs i P.neg) (fun i => hnn i P.neg) htot_eq lbl
        rw [hslice_sum]
    rw [Finset.sum_congr rfl hinner]
    unfold suppAggPlayer
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hpl : M.aggPlayer t P (agentPrefix k ++ l) = (M.father.agent k).1.player t P l := by
          unfold aggPlayer
          rw [splitAgentPrefix_agentPrefix]
          simp [hkt]
        have hvol : (M.aggLabeler t invs P).preimageLen (agentPrefix k ++ l) =
            ((M.father.agent k).1.labeler t (invs k) P).preimageLen l := by
          unfold aggLabeler
          rw [preimageLen_concatLabeled]
          simp [hkt]
        rw [hpl, hvol]
      · intro l₁ _ l₂ _ heq
        exact (agentPrefix_append_inj heq).2
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_image] at hs1 hs2
      obtain ⟨l₁, _, rfl⟩ := hs1
      obtain ⟨l₂, _, heq⟩ := hs2
      exact hne (agentPrefix_append_inj heq).1.symm
  rw [Finset.sum_add_distrib, hpi_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsig : M.moveDelta t invs k P =
      ∑ l ∈ M.playerSupp t k P,
        match (M.father.agent k).1.player t P l with
        | some S =>
          let vol := ((M.father.agent k).1.labeler t (invs k) P).preimageLen l
          Finsupp.single (P.play S) vol - Finsupp.single P vol
        | none => 0 := by
    unfold moveDelta; simp [hP]
  rw [hsig, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases (M.father.agent k).1.player t P l with
  | none => simp
  | some S => ext R; simp; ring

private theorem phase2_invariants (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (hnn : ∀ k P, 0 ≤ invs k P)
    (hsym : ∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), invs k P = ∑ k ∈ Finset.range (t + 1), invs k P.neg) :
    (∀ k, t + 1 ≤ k → M.phase2 t invs k = 0) ∧
    (∀ k P, 0 ≤ M.phase2 t invs k P) ∧
    (∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), M.phase2 t invs k P =
        ∑ k ∈ Finset.range (t + 1), M.phase2 t invs k P.neg) ∧
    (∑ k ∈ Finset.range (t + 1), agentWealth (M.phase2 t invs k) =
      ∑ k ∈ Finset.range (t + 1), agentWealth (invs k)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold phase2
    have : ¬ k < t + 1 := by omega
    simp [this]
  · intro k Q
    unfold phase2
    by_cases hk : k < t + 1
    · simp only [hk, ↓reduceIte, Finsupp.add_apply, finsupp_finset_sum_apply]
      have hne_term : ∀ P ∈ (invs k).support, P ≠ Q → 0 ≤ M.moveDelta t invs k P Q := by
        intro P _ hPQ
        unfold moveDelta
        split_ifs with hsig hpi
        · rw [finsupp_finset_sum_apply]
          refine Finset.sum_nonneg fun l _ => ?_
          cases (M.father.agent k).1.player t P l with
          | none => simp
          | some S =>
            rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
            simp only [hPQ, ↓reduceIte, sub_zero]
            split_ifs
            · exact LabeledPartition.preimageLen_nonneg _ _
            · exact le_rfl
        · rw [finsupp_finset_sum_apply]
          refine Finset.sum_nonneg fun lbl _ => ?_
          cases M.aggPlayer t P.neg lbl with
          | none => simp
          | some S =>
            rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
            simp only [hPQ, ↓reduceIte, sub_zero]
            split_ifs
            · exact LabeledPartition.preimageLen_nonneg _ _
            · exact le_rfl
        · simp
      have hself_ge : 0 ≤ invs k Q + M.moveDelta t invs k Q Q := by
        unfold moveDelta
        split_ifs with hsig hpi
        · rw [finsupp_finset_sum_apply]
          have hnd0 : ¬ Q.IsDelta0 := Sentence.not_isDelta0_of_isSigma hsig
          have hterm : ∀ l ∈ M.playerSupp t k Q,
              (match (M.father.agent k).1.player t Q l with
                | some S =>
                  let vol := ((M.father.agent k).1.labeler t (invs k) Q).preimageLen l
                  Finsupp.single (Q.play S) vol - Finsupp.single Q vol
                | none => 0) Q ≥
              - ((M.father.agent k).1.labeler t (invs k) Q).preimageLen l := by
            intro l _
            cases (M.father.agent k).1.player t Q l with
            | none =>
              simp only [Finsupp.coe_zero, Pi.zero_apply, ge_iff_le]
              linarith [LabeledPartition.preimageLen_nonneg
                ((M.father.agent k).1.labeler t (invs k) Q) l]
            | some S =>
              have hne : Q.play S ≠ Q := fun h => by
                have hlt := Sentence.rank_play_lt hnd0 S
                rw [h] at hlt
                exact Nat.lt_irrefl _ hlt
              rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
              simp [hne]
          have hsum_ge := Finset.sum_le_sum fun l hl => hterm l hl
          rw [Finset.sum_neg_distrib] at hsum_ge
          have hle := LabeledPartition.sum_preimageLen_le_totalLen
            ((M.father.agent k).1.labeler t (invs k) Q) (M.playerSupp t k Q)
          rw [(M.father.agent k).1.labeler_len t (invs k) Q (hnn k)] at hle
          linarith
        · rw [finsupp_finset_sum_apply]
          have hnd0 : ¬ Q.IsDelta0 := Sentence.not_isDelta0_of_isPi hpi
          have hterm : ∀ lbl ∈ M.suppAggPlayer t Q.neg,
              (match M.aggPlayer t Q.neg lbl with
                | some S =>
                  let vol := (M.opponentSlice t invs k Q).preimageLen lbl
                  Finsupp.single (Q.play S) vol - Finsupp.single Q vol
                | none => 0) Q ≥
              - (M.opponentSlice t invs k Q).preimageLen lbl := by
            intro lbl _
            cases M.aggPlayer t Q.neg lbl with
            | none =>
              simp only [Finsupp.coe_zero, Pi.zero_apply, ge_iff_le]
              linarith [LabeledPartition.preimageLen_nonneg (M.opponentSlice t invs k Q) lbl]
            | some S =>
              have hne : Q.play S ≠ Q := fun h => by
                have hlt := Sentence.rank_play_lt hnd0 S
                rw [h] at hlt
                exact Nat.lt_irrefl _ hlt
              rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
              simp [hne]
          have hsum_ge := Finset.sum_le_sum fun lbl hlbl => hterm lbl hlbl
          rw [Finset.sum_neg_distrib] at hsum_ge
          have hle := LabeledPartition.sum_preimageLen_le_totalLen
            (M.opponentSlice t invs k Q) (M.suppAggPlayer t Q.neg)
          have hsl_le : (M.opponentSlice t invs k Q).totalLen ≤ invs k Q := by
            have hdiff : ∑ i ∈ Finset.range (k + 1), invs i Q -
                ∑ i ∈ Finset.range k, invs i Q = invs k Q := by
              rw [Finset.sum_range_succ]; ring
            have hslice := LabeledPartition.totalLen_slice_le (M.aggLabeler t invs Q.neg)
              (by linarith [hnn k Q] :
                ∑ i ∈ Finset.range k, invs i Q ≤ ∑ i ∈ Finset.range (k + 1), invs i Q)
            rwa [hdiff] at hslice
          linarith
        · simp [hnn k Q]
      by_cases hmem : Q ∈ (invs k).support
      · rw [← Finset.add_sum_erase _ _ hmem, ← add_assoc]
        have hrest : 0 ≤ ∑ P ∈ (invs k).support.erase Q, M.moveDelta t invs k P Q :=
          Finset.sum_nonneg fun P hP => hne_term P (Finset.mem_of_mem_erase hP)
            (Finset.ne_of_mem_erase hP)
        linarith
      · have hrest : 0 ≤ ∑ P ∈ (invs k).support, M.moveDelta t invs k P Q :=
          Finset.sum_nonneg fun P hP => hne_term P hP (fun heq => hmem (heq ▸ hP))
        linarith [hnn k Q]
    · simp [hk]
  · -- Aggregate pair symmetry in Phase 2
    intro Q hQ
    let S₀ : Finset Sentence := (Finset.range (t + 1)).biUnion fun k => (invs k).support
    let S : Finset Sentence := S₀ ∪ S₀.image Sentence.neg
    have hS_closed : ∀ P ∈ S, P.neg ∈ S := fun _ hP => mem_symm_neg hP
    have hsub : ∀ k ∈ Finset.range (t + 1), (invs k).support ⊆ S := fun k hk P hP =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, hP⟩)
    have hrewrite : ∀ R : Sentence,
        ∑ k ∈ Finset.range (t + 1), M.phase2 t invs k R =
          ∑ k ∈ Finset.range (t + 1), invs k R +
          ∑ P ∈ S, ∑ k ∈ Finset.range (t + 1), M.moveDelta t invs k P R := by
      intro R
      have h1 : ∀ k ∈ Finset.range (t + 1),
          M.phase2 t invs k R = invs k R + ∑ P ∈ S, M.moveDelta t invs k P R := by
        intro k hk
        have hkt : k < t + 1 := Finset.mem_range.mp hk
        simp only [phase2, hkt, ↓reduceIte, Finsupp.add_apply, finsupp_finset_sum_apply]
        congr 1
        refine Finset.sum_subset (hsub k hk) fun P _ hnot => ?_
        rw [moveDelta_eq_zero_of_inv_zero M t invs hnn (Finsupp.notMem_support_iff.mp hnot)]
        rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    rw [hrewrite Q, hrewrite Q.neg, hsym Q hQ]
    congr 1
    have hdiff_zero :
        ∑ P ∈ S, (∑ k ∈ Finset.range (t + 1), M.moveDelta t invs k P Q -
          ∑ k ∈ Finset.range (t + 1), M.moveDelta t invs k P Q.neg) = 0 := by
      refine finset_sum_involution_zero hS_closed fun P _ => ?_
      have hsym_pair : ∀ (X : Sentence) (v : ℚ),
          (Finsupp.single X v + Finsupp.single X.neg v) Q -
          (Finsupp.single X v + Finsupp.single X.neg v) Q.neg = 0 := by
        intro X v
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        have h1 : X = Q ↔ X.neg = Q.neg :=
          ⟨fun h => by rw [h], fun h => by have := congrArg Sentence.neg h; simpa using this⟩
        have h2 : X.neg = Q ↔ X = Q.neg :=
          ⟨fun h => by rw [← h, Sentence.neg_neg], fun h => by rw [h, Sentence.neg_neg]⟩
        have hne : Q.neg ≠ Q := Sentence.neg_ne_self Q
        by_cases c1 : X = Q
        · subst c1; simp [hne, hne.symm]
        · by_cases c2 : X.neg = Q
          · have hxq : X = Q.neg := h2.mp c2
            subst hxq; simp [hne, hne.symm]
          · simp [c1, c2, mt h1.mpr, mt h2.mpr]
      have hcomb : ∀ R : Sentence, R.IsSigma →
          ∑ k ∈ Finset.range (t + 1), (M.moveDelta t invs k R Q - M.moveDelta t invs k R Q.neg) +
          ∑ k ∈ Finset.range (t + 1),
            (M.moveDelta t invs k R.neg Q - M.moveDelta t invs k R.neg Q.neg) = 0 := by
        intro R hR
        have hsum_eq := sum_moveDelta_sigma_add_pi M t invs hnn hsym hR
        have hQ_eq := congrArg (fun f : Inventory => f Q) hsum_eq
        have hQn_eq := congrArg (fun f : Inventory => f Q.neg) hsum_eq
        simp only [finsupp_finset_sum_apply, Finsupp.add_apply] at hQ_eq hQn_eq
        have hsub_eq :
            (∑ k ∈ Finset.range (t + 1),
              (M.moveDelta t invs k R Q - M.moveDelta t invs k R Q.neg)) +
            (∑ k ∈ Finset.range (t + 1),
              (M.moveDelta t invs k R.neg Q - M.moveDelta t invs k R.neg Q.neg)) =
            (∑ k ∈ Finset.range (t + 1),
              (M.moveDelta t invs k R Q + M.moveDelta t invs k R.neg Q)) -
            (∑ k ∈ Finset.range (t + 1),
              (M.moveDelta t invs k R Q.neg + M.moveDelta t invs k R.neg Q.neg)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
        rw [hsub_eq, hQ_eq, hQn_eq, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun l _ => ?_
        cases (M.father.agent k).1.player t R l with
        | none => simp
        | some S =>
          simp only [Finsupp.sub_apply]
          have a := hsym_pair (R.play S) (((M.father.agent k).1.labeler t (invs k) R).preimageLen l)
          have b := hsym_pair R (((M.father.agent k).1.labeler t (invs k) R).preimageLen l)
          linarith
      cases hcase : P with
      | delta0 φ =>
        simp [M.moveDelta_of_isDelta0 t invs _ (P := Sentence.delta0 φ) trivial,
          M.moveDelta_of_isDelta0 t invs _ (P := Sentence.delta0 φ.neg) trivial]
      | quant pol r body =>
        cases pol
        · simpa only [Finset.sum_sub_distrib] using hcomb (Sentence.quant .sigma r body) trivial
        · have hR :=
            hcomb (Sentence.quant .pi r body).neg ((Sentence.isSigma_neg_iff _).mpr trivial)
          rw [Sentence.neg_neg] at hR
          simp only [Finset.sum_sub_distrib] at hR ⊢
          linarith
    rw [Finset.sum_sub_distrib] at hdiff_zero
    linarith
  · -- Exact wealth conservation in Phase 2
    let S₀ : Finset Sentence := (Finset.range (t + 1)).biUnion fun k => (invs k).support
    let S : Finset Sentence := S₀ ∪ S₀.image Sentence.neg
    have hS_closed : ∀ P ∈ S, P.neg ∈ S := fun _ hP => mem_symm_neg hP
    have hsub : ∀ k ∈ Finset.range (t + 1), (invs k).support ⊆ S := fun k hk P hP =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, hP⟩)
    have h1 : ∀ k ∈ Finset.range (t + 1),
        agentWealth (M.phase2 t invs k) =
          agentWealth (invs k) + ∑ P ∈ S, agentWealth (M.moveDelta t invs k P) := by
      intro k hk
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      simp only [phase2, hkt, ↓reduceIte, agentWealth_add, agentWealth_finset_sum]
      congr 1
      refine Finset.sum_subset (hsub k hk) fun P _ hnot => ?_
      rw [moveDelta_eq_zero_of_inv_zero M t invs hnn (Finsupp.notMem_support_iff.mp hnot),
        agentWealth_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    have hzero : ∑ P ∈ S, ∑ k ∈ Finset.range (t + 1), agentWealth (M.moveDelta t invs k P) = 0 := by
      refine finset_sum_involution_zero hS_closed fun P _ => ?_
      have hcomb : ∀ R : Sentence, R.IsSigma →
          ∑ k ∈ Finset.range (t + 1), agentWealth (M.moveDelta t invs k R) +
          ∑ k ∈ Finset.range (t + 1), agentWealth (M.moveDelta t invs k R.neg) = 0 := by
        intro R hR
        rw [← Finset.sum_add_distrib]
        have hstep : ∑ k ∈ Finset.range (t + 1),
            (agentWealth (M.moveDelta t invs k R) + agentWealth (M.moveDelta t invs k R.neg)) =
            agentWealth (∑ k ∈ Finset.range (t + 1),
              (M.moveDelta t invs k R + M.moveDelta t invs k R.neg)) := by
          rw [agentWealth_finset_sum]
          exact Finset.sum_congr rfl fun k _ => (agentWealth_add _ _).symm
        rw [hstep, sum_moveDelta_sigma_add_pi M t invs hnn hsym hR, agentWealth_finset_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [agentWealth_finset_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        cases (M.father.agent k).1.player t R l with
        | none => simp
        | some S =>
          rw [agentWealth_sub, agentWealth_add, agentWealth_add,
            agentWealth_single, agentWealth_single, agentWealth_single, agentWealth_single]
          have h1 := sentenceWeight_add_neg (R.play S)
          have h2 := sentenceWeight_add_neg R
          set v := ((M.father.agent k).1.labeler t (invs k) R).preimageLen l
          calc sentenceWeight (R.play S) * v + sentenceWeight (R.play S).neg * v -
                (sentenceWeight R * v + sentenceWeight R.neg * v)
              = (sentenceWeight (R.play S) + sentenceWeight (R.play S).neg) * v -
                (sentenceWeight R + sentenceWeight R.neg) * v := by ring
            _ = 1 * v - 1 * v := by rw [h1, h2]
            _ = 0 := by ring
      cases hcase : P with
      | delta0 φ =>
        simp [M.moveDelta_of_isDelta0 t invs _ (P := Sentence.delta0 φ) trivial,
          M.moveDelta_of_isDelta0 t invs _ (P := Sentence.delta0 φ.neg) trivial]
      | quant pol r body =>
        cases pol
        · exact hcomb (Sentence.quant .sigma r body) trivial
        · have hR :=
            hcomb (Sentence.quant .pi r body).neg ((Sentence.isSigma_neg_iff _).mpr trivial)
          rw [Sentence.neg_neg] at hR
          linarith
    linarith

private theorem phase3_invariants (M : VFMarket env) (t : ℕ) (invs : ℕ → Inventory)
    (hnn : ∀ k P, 0 ≤ invs k P)
    (hsym : ∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), invs k P = ∑ k ∈ Finset.range (t + 1), invs k P.neg) :
    (∀ k, t + 1 ≤ k → M.phase3 t invs k = 0) ∧
    (∀ k P, 0 ≤ M.phase3 t invs k P) ∧
    (∀ P, IsTradable P →
      ∑ k ∈ Finset.range (t + 1), M.phase3 t invs k P =
        ∑ k ∈ Finset.range (t + 1), M.phase3 t invs k P.neg) ∧
    (∑ k ∈ Finset.range (t + 1), agentWealth (M.phase3 t invs k) =
      ∑ k ∈ Finset.range (t + 1), agentWealth (invs k)) := by
  classical
  have hpayout_trad : ∀ (inv : Inventory) (Q : Sentence), IsTradable Q →
      M.payoutDelta t inv Q = if (M.reality.resolve t Q).isSome then -inv Q else 0 := by
    intro inv Q hQ
    unfold payoutDelta
    rw [finsupp_finset_sum_apply]
    have hterm : ∀ P ∈ inv.support.filter IsTradable,
        (match M.reality.resolve t P with
          | some true => Finsupp.single Sentence.top (inv P) - Finsupp.single P (inv P)
          | some false => Finsupp.single Sentence.bot (inv P) - Finsupp.single P (inv P)
          | none => 0) Q =
        if P = Q then (if (M.reality.resolve t Q).isSome then -inv Q else 0) else 0 := by
      intro P _
      cases hres : M.reality.resolve t P with
      | none =>
        by_cases hPQ : P = Q
        · subst hPQ; simp [hres]
        · simp [hPQ]
      | some b =>
        cases b <;> rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply] <;>
        · by_cases hPQ : P = Q
          · subst hPQ; simp [hQ.1.symm, hQ.2.symm, hres]
          · simp [hQ.1.symm, hQ.2.symm, hPQ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hmem : Q ∈ inv.support.filter IsTradable
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      have h0 : inv Q = 0 :=
        Finsupp.notMem_support_iff.mp fun hs => hmem (Finset.mem_filter.mpr ⟨hs, hQ⟩)
      simp [h0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold phase3
    have : ¬ k < t + 1 := by omega
    simp [this]
  · intro k Q
    unfold phase3
    by_cases hk : k < t + 1
    · simp only [hk, ↓reduceIte, Finsupp.add_apply]
      by_cases hQ : IsTradable Q
      · rw [hpayout_trad (invs k) Q hQ]; split_ifs <;> linarith [hnn k Q]
      · unfold payoutDelta; rw [finsupp_finset_sum_apply]
        have hge : 0 ≤ ∑ P ∈ (invs k).support.filter IsTradable,
            (match M.reality.resolve t P with
              | some true => Finsupp.single Sentence.top (invs k P) - Finsupp.single P (invs k P)
              | some false => Finsupp.single Sentence.bot (invs k P) - Finsupp.single P (invs k P)
              | none => 0) Q := by
          refine Finset.sum_nonneg fun P hP => ?_
          have hPt := (Finset.mem_filter.mp hP).2
          have hPQ : P ≠ Q := fun h => hQ (h ▸ hPt)
          cases M.reality.resolve t P with
          | none => simp
          | some b =>
            cases b <;> rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply] <;>
            · simp only [hPQ, ↓reduceIte, sub_zero]
              split_ifs <;> [exact hnn k P; exact le_rfl]
        linarith [hnn k Q]
    · simp [hk]
  · intro Q hQ
    have hQn : IsTradable Q.neg := (isTradable_neg_iff Q).mpr hQ
    have hres_iff : (M.reality.resolve t Q.neg).isSome = (M.reality.resolve t Q).isSome := by
      rw [M.reality.neg_consistent t Q]; cases M.reality.resolve t Q <;> rfl
    have h1 : ∀ k ∈ Finset.range (t + 1), M.phase3 t invs k Q =
        if (M.reality.resolve t Q).isSome then 0 else invs k Q := by
      intro k hk
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      simp only [phase3, hkt, ↓reduceIte, Finsupp.add_apply, hpayout_trad (invs k) Q hQ]
      split_ifs <;> ring
    have h2 : ∀ k ∈ Finset.range (t + 1), M.phase3 t invs k Q.neg =
        if (M.reality.resolve t Q).isSome then 0 else invs k Q.neg := by
      intro k hk
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      simp only [phase3, hkt, ↓reduceIte, Finsupp.add_apply, hpayout_trad (invs k) Q.neg hQn,
        hres_iff]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    split_ifs
    · simp
    · exact hsym Q hQ
  · -- Exact wealth conservation in Phase 3
    let S₀ : Finset Sentence :=
      (Finset.range (t + 1)).biUnion fun k => (invs k).support.filter IsTradable
    let S : Finset Sentence := S₀ ∪ S₀.image Sentence.neg
    have hS_trad : ∀ P ∈ S, IsTradable P := fun _ hP => isTradable_of_mem_symm_biUnion hP
    have hS_closed : ∀ P ∈ S, P.neg ∈ S := fun _ hP => mem_symm_neg hP
    have h1 : ∀ k ∈ Finset.range (t + 1),
        agentWealth (M.phase3 t invs k) = agentWealth (invs k) +
          ∑ P ∈ S,
            match M.reality.resolve t P with
            | some true => (1 / 2 : ℚ) * invs k P
            | some false => -(1 / 2 : ℚ) * invs k P
            | none => 0 := by
      intro k hk
      have hkt : k < t + 1 := Finset.mem_range.mp hk
      simp only [phase3, hkt, ↓reduceIte, agentWealth_add]
      congr 1
      unfold payoutDelta
      rw [agentWealth_finset_sum]
      have hsub : (invs k).support.filter IsTradable ⊆ S := fun P hP =>
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, hP⟩)
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun P hP => ?_
        have hPt := hS_trad P hP
        cases M.reality.resolve t P with
        | none => simp
        | some b =>
          cases b
          · rw [agentWealth_sub, agentWealth_single, agentWealth_single,
              sentenceWeight_bot, sentenceWeight_tradable hPt]; ring
          · rw [agentWealth_sub, agentWealth_single, agentWealth_single,
              sentenceWeight_top, sentenceWeight_tradable hPt]; ring
      · intro P hPS hnot
        have h0 : invs k P = 0 :=
          Finsupp.notMem_support_iff.mp fun hs => hnot (Finset.mem_filter.mpr ⟨hs, hS_trad P hPS⟩)
        cases M.reality.resolve t P with
        | none => rfl
        | some b => cases b <;> simp [h0]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    have hzero :
        ∑ P ∈ S, ∑ k ∈ Finset.range (t + 1),
          (match M.reality.resolve t P with
            | some true => (1 / 2 : ℚ) * invs k P
            | some false => -(1 / 2 : ℚ) * invs k P
            | none => 0) = 0 := by
      refine finset_sum_involution_zero hS_closed fun P hP => ?_
      have hPt := hS_trad P hP
      rw [M.reality.neg_consistent t P]
      cases M.reality.resolve t P with
      | none => simp
      | some b =>
        cases b
        · simp only [Option.map_some, Bool.not_false]
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsym P hPt]; ring
        · simp only [Option.map_some, Bool.not_true]
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsym P hPt]; ring
    linarith

/-! ### Part 5: Master Induction and Exported Global Market Invariants -/

private theorem state_all_invariants (M : VFMarket env) (t : ℕ) :
    (∀ k, t ≤ k → M.state t k = 0) ∧
    (∀ k P, 0 ≤ M.state t k P) ∧
    (∀ P, IsTradable P →
      ∑ k ∈ Finset.range t, M.state t k P = ∑ k ∈ Finset.range t, M.state t k P.neg) ∧
    (∑ k ∈ Finset.range t, agentWealth (M.state t k) =
      ∑ s ∈ Finset.range t, M.father.endowment s) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ => rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h0_in, h0_nn, h0_sym, h0_w⟩ :=
      phase0_invariants M t (M.state t) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
    obtain ⟨_, h1_nn, h1_sym, h1_w⟩ := phase1_invariants M t (M.phase0 t (M.state t)) h0_nn h0_sym
    obtain ⟨_, h2_nn, h2_sym, h2_w⟩ :=
      phase2_invariants M t (M.phase1 t (M.phase0 t (M.state t))) h1_nn h1_sym
    obtain ⟨h3_in, h3_nn, h3_sym, h3_w⟩ :=
      phase3_invariants M t (M.phase2 t (M.phase1 t (M.phase0 t (M.state t)))) h2_nn h2_sym
    exact ⟨h3_in, h3_nn, h3_sym, by rw [state, step, h3_w, h2_w, h1_w, h0_w]⟩

theorem state_inactive (M : VFMarket env) {t k : ℕ} (h : t ≤ k) : M.state t k = 0 :=
  (M.state_all_invariants t).1 k h

theorem state_nonneg (M : VFMarket env) (t k : ℕ) (P : Sentence) : 0 ≤ M.state t k P :=
  (M.state_all_invariants t).2.1 k P

theorem state_pair_symm (M : VFMarket env) (t : ℕ) {P : Sentence} (hP : IsTradable P) :
    ∑ k ∈ Finset.range t, M.state t k P = ∑ k ∈ Finset.range t, M.state t k P.neg :=
  (M.state_all_invariants t).2.2.1 P hP

/-- Exact global conservation of weighted market wealth at every round `t`. -/
theorem totalWealth_state (M : VFMarket env) (t : ℕ) :
    ∑ k ∈ Finset.range t, agentWealth (M.state t k) =
      ∑ s ∈ Finset.range t, M.father.endowment s :=
  (M.state_all_invariants t).2.2.2

theorem eqPrice_mem_Icc (M : VFMarket env) (t : ℕ) (P : Sentence) :
    0 ≤ M.eqPrice t P ∧ M.eqPrice t P ≤ 1 :=
  M.eqPriceAt_mem_Icc t (M.phase0 t (M.state t)) P

theorem eqPrice_top (M : VFMarket env) (t : ℕ) : M.eqPrice t Sentence.top = 1 :=
  M.eqPriceAt_top t (M.phase0 t (M.state t))

theorem eqPrice_bot (M : VFMarket env) (t : ℕ) : M.eqPrice t Sentence.bot = 0 :=
  M.eqPriceAt_bot t (M.phase0 t (M.state t))

theorem eqPrice_neg (M : VFMarket env) (t : ℕ) (P : Sentence) :
    M.eqPrice t P.neg = 1 - M.eqPrice t P :=
  M.eqPriceAt_neg t (M.phase0 t (M.state t)) P

theorem eqPrice_clears (M : VFMarket env) (t : ℕ) {P : Sentence} (hP : IsTradable P) :
    (M.marketDemand t P).eval (M.eqPrice t P) =
      (M.marketDemand t P.neg).eval (M.eqPrice t P.neg) :=
  M.eqPriceAt_clears t (M.phase0 t (M.state t)) hP

theorem phase0_nonneg (M : VFMarket env) (t k : ℕ) (P : Sentence) :
    0 ≤ M.phase0 t (M.state t) k P :=
  (phase0_invariants M t (M.state t) (fun _ => M.state_inactive) (M.state_nonneg t)
    (fun _ => M.state_pair_symm t) (M.totalWealth_state t)).2.1 k P

theorem phase0_pair_symm (M : VFMarket env) (t : ℕ) {P : Sentence} (hP : IsTradable P) :
    ∑ k ∈ Finset.range (t + 1), M.phase0 t (M.state t) k P =
      ∑ k ∈ Finset.range (t + 1), M.phase0 t (M.state t) k P.neg :=
  (phase0_invariants M t (M.state t) (fun _ => M.state_inactive) (M.state_nonneg t)
    (fun _ => M.state_pair_symm t) (M.totalWealth_state t)).2.2.1 P hP

theorem totalWealth_phase0 (M : VFMarket env) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), agentWealth (M.phase0 t (M.state t) k) =
      ∑ s ∈ Finset.range (t + 1), M.father.endowment s :=
  (phase0_invariants M t (M.state t) (fun _ => M.state_inactive) (M.state_nonneg t)
    (fun _ => M.state_pair_symm t) (M.totalWealth_state t)).2.2.2

theorem phase1_nonneg (M : VFMarket env) (t k : ℕ) (P : Sentence) :
    0 ≤ M.phase1 t (M.phase0 t (M.state t)) k P :=
  (phase1_invariants M t (M.phase0 t (M.state t)) (M.phase0_nonneg t)
    (fun _ hP => M.phase0_pair_symm t hP)).2.1 k P

end VFMarket

end Papers.arxiv_2402_14021
