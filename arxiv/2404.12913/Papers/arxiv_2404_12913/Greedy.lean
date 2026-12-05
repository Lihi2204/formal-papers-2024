module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Billboard Slot Selection under Zonal Influence Constraint", arXiv:2404.12913,
   https://arxiv.org/abs/2404.12913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Papers.arxiv_2404_12913.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# Section 3.1: Simple Greedy Allocation Scheme (Algorithm 1)

Formalizes Algorithm 1 (`\label{Algo:Greedy}`, `main.tex:99-179`) of Dildar Ali, Suman Banerjee,
and Yamuna Prasad, *Influential Billboard Slot Selection under Zonal Influence Constraint*
(`arXiv:2404.12913`):

* `simpleGreedy`: two-pass greedy allocation scheme (Pass 1 maximizing marginal gain per unit cost
  in each demanding zone followed by a global residual-budget loop; Pass 2 maximizing raw
  influence in each demanding zone followed by a global residual-budget loop; returning the
  higher-influence allocation).
* `simpleGreedy_totalCost_le`: the output always satisfies the budget constraint `C(P) ≤ B`.
* `simpleGreedy_may_be_infeasible` and `simpleGreedy_not_const_approx`: refutation (for every
  permutation of the slot list) of the prose claim at `main.tex:99` and `main.tex:181` that
  `Algo:Greedy` achieves a constant-factor approximation guarantee under zonal influence
  constraints.
* `unconstrained_unitCost_submodularGreedy_approx`: direct bridge to
  `Cslib.Algorithms.Lean.Submodular.submodularGreedy` establishing the `(1 - 1/e)` guarantee in the
  unconstrained unit-cost setting (`σ = 0`, `C ≡ 1`).
-/

public section

namespace Papers.arxiv_2404_12913

open Finset BigOperators

/-! ### Generic Real-Valued Argmax on Nonempty Lists -/

/-- Auxiliary loop for selecting an element maximizing a real-valued score `score`. -/
noncomputable def argmaxLoop {α : Type*} (score : α → ℝ) (best : α) (bestScore : ℝ) :
    List α → α
  | [] => best
  | b :: rest => by
    classical
    let sb := score b
    exact if bestScore < sb then argmaxLoop score b sb rest
      else argmaxLoop score best bestScore rest

/-- Select an element of `a :: rest` maximizing `score`, breaking ties by keeping the earlier
element. -/
noncomputable def argmaxBy {α : Type*} (score : α → ℝ) (a : α) (rest : List α) : α :=
  argmaxLoop score a (score a) rest

private theorem argmaxLoop_mem {α : Type*} (score : α → ℝ) (best : α) (bestScore : ℝ)
    (l : List α) :
    argmaxLoop score best bestScore l ∈ best :: l := by
  induction l generalizing best bestScore with
  | nil => simp [argmaxLoop]
  | cons b rest ih =>
    unfold argmaxLoop
    dsimp only
    split_ifs
    · have hm := ih b (score b)
      exact List.mem_cons_of_mem _ hm
    · have hm := ih best bestScore
      simp only [List.mem_cons] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (Or.inr hm)

/-- `argmaxBy score a rest` always belongs to `a :: rest`. -/
theorem argmaxBy_mem {α : Type*} (score : α → ℝ) (a : α) (rest : List α) :
    argmaxBy score a rest ∈ a :: rest :=
  argmaxLoop_mem score a (score a) rest

private theorem argmaxLoop_spec {α : Type*} (score : α → ℝ) (best : α) (bestScore : ℝ)
    (hbest : bestScore = score best) (l : List α) :
    bestScore ≤ score (argmaxLoop score best bestScore l) ∧
      ∀ x ∈ l, score x ≤ score (argmaxLoop score best bestScore l) := by
  induction l generalizing best bestScore with
  | nil =>
    simp [argmaxLoop, hbest]
  | cons b rest ih =>
    unfold argmaxLoop
    dsimp only
    split_ifs with hlt
    · obtain ⟨h1, h2⟩ := ih b (score b) rfl
      refine ⟨le_trans (le_of_lt hlt) h1, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h1
      · exact h2 x hx
    · obtain ⟨h1, h2⟩ := ih best bestScore hbest
      refine ⟨h1, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_trans (not_lt.1 hlt) h1
      · exact h2 x hx

/-- `argmaxBy score a rest` achieves the maximum score over `a :: rest`. -/
theorem le_score_argmaxBy {α : Type*} (score : α → ℝ) (a : α) (rest : List α)
    {x : α} (hx : x ∈ a :: rest) :
    score x ≤ score (argmaxBy score a rest) := by
  obtain ⟨h1, h2⟩ := argmaxLoop_spec score a (score a) rfl rest
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact h1
  · exact h2 x hx

/-- If `x ∈ a :: rest` strictly beats every other element of `a :: rest`, then
`argmaxBy score a rest = x`. -/
theorem argmaxBy_eq_of_strict_max {α : Type*} (score : α → ℝ) (a : α) (rest : List α)
    {x : α} (hx : x ∈ a :: rest) (hstrict : ∀ y ∈ a :: rest, y ≠ x → score y < score x) :
    argmaxBy score a rest = x := by
  by_contra hne
  have hmem := argmaxBy_mem score a rest
  have hlt := hstrict _ hmem hne
  have hle := le_score_argmaxBy score a rest hx
  linarith

/-! ### Algorithm 1: Simple Greedy Allocation Scheme (`main.tex:102-174`) -/

section GreedyDefs

variable {Slot Traj Zone : Type*} [Fintype Slot] [Fintype Traj] [Fintype Zone]
  [DecidableEq Slot]

/-- Generic greedy selection loop removing each examined maximizer from `rem` so termination is
guaranteed in at most `rem.length` steps while preserving `P.totalCost cur ≤ P.budget`. -/
noncomputable def greedyLoop (P : ZonalBillboardProblem Slot Traj Zone)
    (stopPred : Finset Slot → Prop) (score : Finset Slot → Slot → ℝ)
    (cur : Finset Slot) : (rem : List Slot) → Finset Slot
  | [] => cur
  | a :: rest => by
    classical
    exact if stopPred cur then cur
    else
      let s := argmaxBy (score cur) a rest
      let nextRem := (a :: rest).erase s
      let nextCur := if P.totalCost cur + P.cost s ≤ P.budget then insert s cur else cur
      greedyLoop P stopPred score nextCur nextRem
termination_by rem => rem.length
decreasing_by
  have hmem : argmaxBy (score cur) a rest ∈ a :: rest := argmaxBy_mem (score cur) a rest
  have hlen : ((a :: rest).erase (argmaxBy (score cur) a rest)).length + 1 = (a :: rest).length :=
    List.length_erase_add_one hmem
  change ((a :: rest).erase (argmaxBy (score cur) a rest)).length < (a :: rest).length
  omega

/-- Equation lemma for `greedyLoop` on an empty candidate list. -/
@[simp]
theorem greedyLoop_nil (P : ZonalBillboardProblem Slot Traj Zone)
    (stopPred : Finset Slot → Prop) (score : Finset Slot → Slot → ℝ)
    (cur : Finset Slot) :
    greedyLoop P stopPred score cur [] = cur := by
  simp [greedyLoop]

/-- Equation lemma for `greedyLoop` on a nonempty candidate list `a :: rest`. -/
theorem greedyLoop_cons (P : ZonalBillboardProblem Slot Traj Zone)
    (stopPred : Finset Slot → Prop) (score : Finset Slot → Slot → ℝ)
    (cur : Finset Slot) (a : Slot) (rest : List Slot) :
    greedyLoop P stopPred score cur (a :: rest) =
      let _ := Classical.dec (stopPred cur)
      if stopPred cur then cur
      else
        let s := argmaxBy (score cur) a rest
        let nextRem := (a :: rest).erase s
        let nextCur := if P.totalCost cur + P.cost s ≤ P.budget then insert s cur else cur
        greedyLoop P stopPred score nextCur nextRem := by
  conv_lhs => rw [greedyLoop]

/-- If `stopPred cur` already holds, `greedyLoop` returns `cur` immediately. -/
theorem greedyLoop_eq_of_stop (P : ZonalBillboardProblem Slot Traj Zone)
    (stopPred : Finset Slot → Prop) (score : Finset Slot → Slot → ℝ)
    (cur : Finset Slot) (rem : List Slot) (hstop : stopPred cur) :
    greedyLoop P stopPred score cur rem = cur := by
  cases rem with
  | nil => exact greedyLoop_nil P stopPred score cur
  | cons a rest =>
    rw [greedyLoop_cons]
    simp [hstop]

/-- `greedyLoop` preserves the budget invariant `P.totalCost cur ≤ P.budget`. -/
theorem greedyLoop_totalCost_le (P : ZonalBillboardProblem Slot Traj Zone)
    (stopPred : Finset Slot → Prop) (score : Finset Slot → Slot → ℝ)
    (cur : Finset Slot) (rem : List Slot) (hcur : P.totalCost cur ≤ P.budget) :
    P.totalCost (greedyLoop P stopPred score cur rem) ≤ P.budget := by
  induction hlen : rem.length using Nat.strong_induction_on generalizing cur rem with
  | ind n ih =>
    cases rem with
    | nil =>
      simpa [greedyLoop_nil] using hcur
    | cons a rest =>
      rw [greedyLoop_cons]
      dsimp only
      by_cases hstop : stopPred cur
      · rw [ite_eq_left hstop]
        exact hcur
      · rw [ite_eq_right hstop]
        set s := argmaxBy (score cur) a rest
        set nextRem := (a :: rest).erase s
        have hmem : s ∈ a :: rest := argmaxBy_mem (score cur) a rest
        have hnextLen : nextRem.length < n := by
          have h1 : nextRem.length + 1 = (a :: rest).length := List.length_erase_add_one hmem
          omega
        have hnextCur :
            P.totalCost (if P.totalCost cur + P.cost s ≤ P.budget then insert s cur else cur) ≤
              P.budget := by
          by_cases hfit : P.totalCost cur + P.cost s ≤ P.budget
          · rw [ite_eq_left hfit]
            by_cases hs : s ∈ cur
            · rwa [Finset.insert_eq_of_mem hs]
            · rw [P.totalCost_insert hs]
              omega
          · rw [ite_eq_right hfit]
            exact hcur
        exact ih nextRem.length hnextLen _ nextRem hnextCur rfl

/-- Ratio-greedy score `(I(S ∪ {s}) - I(S)) / C(s)` used in Lines 5 and 16 of Algorithm 1. -/
noncomputable def ratioScore (P : ZonalBillboardProblem Slot Traj Zone)
    (S : Finset Slot) (s : Slot) : ℝ :=
  (P.influence (insert s S) - P.influence S) / (P.cost s : ℝ)

/-- Raw-influence score `I(S ∪ {s})` used in Lines 27 and 38 of Algorithm 1. -/
noncomputable def influenceScore (P : ZonalBillboardProblem Slot Traj Zone)
    (S : Finset Slot) (s : Slot) : ℝ :=
  P.influence (insert s S)

/-- Pass 1 (Lines 2–22 of `Algo:Greedy`): zonal ratio-greedy loop over `zones` followed by a
global residual-budget ratio-greedy loop over remaining slots. -/
noncomputable def simpleGreedyRatioPass [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) (zones : List Zone) (slots : List Slot) :
    Finset Slot :=
  let zonalAcc : Finset Slot :=
    zones.foldl (fun acc z ↦
      let zRem := slots.filter fun s ↦ P.zone s = z ∧ s ∉ acc
      greedyLoop P (fun cur ↦ P.demand z ≤ P.zonalInfluence z cur) (ratioScore P) acc zRem) ∅
  let globalRem := slots.filter fun s ↦ s ∉ zonalAcc
  greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (ratioScore P) zonalAcc globalRem

/-- Pass 2 (Lines 23–45 of `Algo:Greedy`): zonal max-influence greedy loop over `zones` followed
by a global residual-budget max-influence greedy loop over remaining slots. -/
noncomputable def simpleGreedyInfluencePass [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) (zones : List Zone) (slots : List Slot) :
    Finset Slot :=
  let zonalAcc : Finset Slot :=
    zones.foldl (fun acc z ↦
      let zRem := slots.filter fun s ↦ P.zone s = z ∧ s ∉ acc
      greedyLoop P (fun cur ↦ P.demand z ≤ P.zonalInfluence z cur) (influenceScore P) acc zRem) ∅
  let globalRem := slots.filter fun s ↦ s ∉ zonalAcc
  greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (influenceScore P) zonalAcc globalRem

/-- **Algorithm 1 (`\label{Algo:Greedy}`, `main.tex:102-174`)**: Simple Greedy Allocation Scheme,
running the ratio-greedy pass `P_set` and max-influence greedy pass `Q_set` and returning the
higher-influence allocation (Lines 46–49). -/
noncomputable def simpleGreedy [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (zones : List Zone) (slots : List Slot) : Finset Slot := by
  classical
  let P_set := simpleGreedyRatioPass P zones slots
  let Q_set := simpleGreedyInfluencePass P zones slots
  exact if P.influence P_set < P.influence Q_set then Q_set else P_set

/-- **Budget feasibility of Algorithm 1 (`main.tex:106`)**: `simpleGreedy` always outputs a slot
subset of total cost at most `P.budget`. -/
theorem simpleGreedy_totalCost_le [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (zones : List Zone) (slots : List Slot) :
    P.totalCost (simpleGreedy P zones slots) ≤ P.budget := by
  classical
  have hfold : ∀ (score : Finset Slot → Slot → ℝ) (zs : List Zone) (acc : Finset Slot),
      P.totalCost acc ≤ P.budget →
      P.totalCost (zs.foldl (fun cur z ↦
        let zRem := slots.filter fun s ↦ P.zone s = z ∧ s ∉ cur
        greedyLoop P (fun S ↦ P.demand z ≤ P.zonalInfluence z S) score cur zRem) acc) ≤
        P.budget := by
    intro score zs
    induction zs with
    | nil => intro acc hacc; exact hacc
    | cons z rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (greedyLoop_totalCost_le P _ score acc _ hacc)
  have hP : P.totalCost (simpleGreedyRatioPass P zones slots) ≤ P.budget :=
    greedyLoop_totalCost_le P _ _ _ _ (hfold _ zones ∅ (by simp))
  have hQ : P.totalCost (simpleGreedyInfluencePass P zones slots) ≤ P.budget :=
    greedyLoop_totalCost_le P _ _ _ _ (hfold _ zones ∅ (by simp))
  unfold simpleGreedy
  dsimp only
  split_ifs
  · exact hQ
  · exact hP

private theorem greedyLoop_zoneSlots_eq_of_cost_gt [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone)
    (stopPred : Finset Slot → Prop) (score : Finset Slot → Slot → ℝ)
    (z : Zone) (cur : Finset Slot) (rem : List Slot)
    (hgt : ∀ s ∈ rem, P.zone s = z → P.budget < P.totalCost cur + P.cost s) :
    P.zoneSlots z (greedyLoop P stopPred score cur rem) = P.zoneSlots z cur := by
  induction hlen : rem.length using Nat.strong_induction_on generalizing cur rem with
  | ind n ih =>
    cases rem with
    | nil => rw [greedyLoop_nil]
    | cons a rest =>
      rw [greedyLoop_cons]
      dsimp only
      by_cases hstop : stopPred cur
      · rw [ite_eq_left hstop]
      · rw [ite_eq_right hstop]
        set s := argmaxBy (score cur) a rest
        have hs_mem : s ∈ a :: rest := argmaxBy_mem _ a rest
        have hlen_lt : ((a :: rest).erase s).length < n := by
          have := List.length_erase_add_one hs_mem
          omega
        set nextCur := if P.totalCost cur + P.cost s ≤ P.budget then insert s cur else cur
        have hcost_mono : P.totalCost cur ≤ P.totalCost nextCur := by
          dsimp only [nextCur]
          by_cases hfit : P.totalCost cur + P.cost s ≤ P.budget
          · rw [ite_eq_left hfit]
            exact P.totalCost_mono (Finset.subset_insert s cur)
          · rw [ite_eq_right hfit]
        have hzone_eq : P.zoneSlots z nextCur = P.zoneSlots z cur := by
          dsimp only [nextCur]
          by_cases hfit : P.totalCost cur + P.cost s ≤ P.budget
          · rw [ite_eq_left hfit]
            have hzne : P.zone s ≠ z := fun hz ↦ by
              have := hgt s hs_mem hz
              omega
            ext x
            simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hzx⟩
              · exact (hzne hzx).elim
              · exact ⟨hx, hzx⟩
            · rintro ⟨hx, hzx⟩
              exact ⟨Or.inr hx, hzx⟩
          · rw [ite_eq_right hfit]
        have hgt' : ∀ x ∈ (a :: rest).erase s, P.zone x = z →
            P.budget < P.totalCost nextCur + P.cost x := by
          intro x hx hzx
          have hx_mem : x ∈ a :: rest := List.mem_of_mem_erase hx
          have := hgt x hx_mem hzx
          omega
        rw [ih ((a :: rest).erase s).length hlen_lt nextCur ((a :: rest).erase s) hgt' rfl,
          hzone_eq]

end GreedyDefs

/-! ### Refutation of Prose Constant-Factor Guarantee for Simple Greedy (`main.tex:99, 181`) -/

/-- Parametrized 4-slot, 2-zone, zone-disjoint, `{0, 1}`-probability IBSSP instance parameterized
by reward trajectory count `M`, budget `B`, and reward slot cost `rCost`:
* Slot `0` (`a₁`, zone `0`, cost `49`): covers `{0, 1, 2, 3, 4}` (influence `5`).
* Slot `1` (`a₂`, zone `0`, cost `49`): covers `{5, 6, 7, 8, 9}` (influence `5`).
* Slot `2` (`d`, zone `0`, cost `3`): covers `{0, 1, 2, 5, 6, 7}` (influence `6`, density `2`).
* Slot `3` (`r`, zone `1`, cost `rCost`): covers `{10, ..., 10 + M - 1}` (influence `M`).
Zone `0` demand is `10`; zone `1` demand is `0`. -/
def greedyTrapProblem (M B rCost : ℕ) (hr : 0 < rCost) :
    ZonalBillboardProblem (Fin 4) (Fin (10 + M)) (Fin 2) where
  prob s u :=
    match s.1 with
    | 0 => if u.1 < 5 then 1 else 0
    | 1 => if 5 ≤ u.1 ∧ u.1 < 10 then 1 else 0
    | 2 => if u.1 < 3 ∨ (5 ≤ u.1 ∧ u.1 < 8) then 1 else 0
    | _ => if 10 ≤ u.1 then 1 else 0
  prob_nonneg s u := by
    rcases s with ⟨k, hk⟩
    match k with
    | 0 => split_ifs <;> norm_num
    | 1 => split_ifs <;> norm_num
    | 2 => split_ifs <;> norm_num
    | 3 => split_ifs <;> norm_num
  prob_le_one s u := by
    rcases s with ⟨k, hk⟩
    match k with
    | 0 => split_ifs <;> norm_num
    | 1 => split_ifs <;> norm_num
    | 2 => split_ifs <;> norm_num
    | 3 => split_ifs <;> norm_num
  cost s :=
    match s.1 with
    | 0 => 49
    | 1 => 49
    | 2 => 3
    | _ => rCost
  cost_pos s := by
    rcases s with ⟨k, hk⟩
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => exact hr
  zone s := if s.1 = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  budget := B
  demand z := if z.1 = 0 then 10 else 0
  demand_nonneg z := by split_ifs <;> norm_num

private theorem greedyTrap_prob_zero_one (M B rCost : ℕ) (hr : 0 < rCost)
    (s : Fin 4) (u : Fin (10 + M)) :
    (greedyTrapProblem M B rCost hr).prob s u = 0 ∨
    (greedyTrapProblem M B rCost hr).prob s u = 1 := by
  rcases s with ⟨k, hk⟩
  simp only [greedyTrapProblem]
  match k with
  | 0 => split_ifs <;> simp
  | 1 => split_ifs <;> simp
  | 2 => split_ifs <;> simp
  | 3 => split_ifs <;> simp

/-- `greedyTrapProblem` has zone-disjoint trajectory influences (`I(S) = ∑_z I(S ∩ BS_z)`). -/
theorem greedyTrapProblem_isZoneDisjoint (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).IsZoneDisjoint := by
  rw [ZonalBillboardProblem.isZoneDisjoint_iff]
  intro u s₁ s₂ h₁ h₂
  rcases s₁ with ⟨k₁, hk₁⟩; rcases s₂ with ⟨k₂, hk₂⟩
  simp only [greedyTrapProblem] at h₁ h₂ ⊢
  match k₁, k₂ with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 3 => rfl
  | 0, 3 | 1, 3 | 2, 3 =>
    split_ifs at h₁ h₂ <;> first | omega | contradiction
  | 3, 0 | 3, 1 | 3, 2 =>
    split_ifs at h₁ h₂ <;> first | omega | contradiction

private theorem card_fin_lt (M k : ℕ) (hk : k ≤ 10 + M) :
    (Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < k).card = k := by
  refine (Finset.card_bij (fun (u : Fin (10 + M)) _ ↦ u.1)
    (fun u hu ↦ Finset.mem_range.2 (Finset.mem_filter.1 hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.1 hj) hk⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hj⟩, rfl⟩)).trans
    (Finset.card_range k)

private theorem card_fin_Ico (M a b : ℕ) (hb : b ≤ 10 + M) :
    (Finset.univ.filter fun u : Fin (10 + M) ↦ a ≤ u.1 ∧ u.1 < b).card = b - a := by
  refine (Finset.card_bij (fun (u : Fin (10 + M)) _ ↦ u.1)
    (fun u hu ↦ Finset.mem_Ico.2 (Finset.mem_filter.1 hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_Ico.1 hj).2 hb⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ico.1 hj⟩, rfl⟩)).trans
    (Nat.card_Ico a b)

private theorem greedyTrap_inf_singleton0 (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence {⟨0, by decide⟩} = 5 := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _
    (Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 5)]
  · rw [card_fin_lt M 5 (by omega)]; norm_num
  · intro u
    simp [greedyTrapProblem]

private theorem greedyTrap_inf_singleton1 (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence {⟨1, by decide⟩} = 5 := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _
    (Finset.univ.filter fun u : Fin (10 + M) ↦ 5 ≤ u.1 ∧ u.1 < 10)]
  · rw [card_fin_Ico M 5 10 (by omega)]; norm_num
  · intro u
    simp [greedyTrapProblem]

private theorem greedyTrap_inf_singleton2 (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence {⟨2, by decide⟩} = 6 := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _
    ((Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 3) ∪
      (Finset.univ.filter fun u : Fin (10 + M) ↦ 5 ≤ u.1 ∧ u.1 < 8))]
  · have hdisj : Disjoint (Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 3)
        (Finset.univ.filter fun u : Fin (10 + M) ↦ 5 ≤ u.1 ∧ u.1 < 8) := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2
      omega
    rw [Finset.card_union_of_disjoint hdisj, card_fin_lt M 3 (by omega),
      card_fin_Ico M 5 8 (by omega)]
    norm_num
  · intro u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exists_eq_left, greedyTrapProblem]
    constructor
    · intro h; simp [h]
    · intro h; split_ifs at h with hc
      · exact hc
      · norm_num at h

private theorem greedyTrap_inf_pair02 (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence {⟨0, by decide⟩, ⟨2, by decide⟩} = 8 := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _
    (Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 8)]
  · rw [card_fin_lt M 8 (by omega)]; norm_num
  · intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, greedyTrapProblem]
    constructor
    · intro hu
      by_cases h5 : u.1 < 5
      · left; simp [h5]
      · right; have h58 : 5 ≤ u.1 ∧ u.1 < 8 := by omega
        simp [h58]
    · rintro (h | h) <;> split_ifs at h <;> first | omega | norm_num at h

private theorem greedyTrap_inf_pair12 (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence {⟨1, by decide⟩, ⟨2, by decide⟩} = 8 := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _
    ((Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 3) ∪
      (Finset.univ.filter fun u : Fin (10 + M) ↦ 5 ≤ u.1 ∧ u.1 < 10))]
  · have hdisj : Disjoint (Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 3)
        (Finset.univ.filter fun u : Fin (10 + M) ↦ 5 ≤ u.1 ∧ u.1 < 10) := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2
      omega
    rw [Finset.card_union_of_disjoint hdisj, card_fin_lt M 3 (by omega),
      card_fin_Ico M 5 10 (by omega)]
    norm_num
  · intro u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, greedyTrapProblem]
    constructor
    · rintro (h | h)
      · right; simp [h]
      · left; simp [h]
    · rintro (h | h) <;> split_ifs at h <;> first | omega | norm_num at h

private theorem greedyTrap_inf_z0_pair01 (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence {⟨0, by decide⟩, ⟨1, by decide⟩} = 10 := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _
    (Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 10)]
  · rw [card_fin_lt M 10 (by omega)]; norm_num
  · intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, greedyTrapProblem]
    constructor
    · intro hu
      by_cases h5 : u.1 < 5
      · left; simp [h5]
      · right; have : 5 ≤ u.1 ∧ u.1 < 10 := by omega
        simp [this]
    · rintro (h | h) <;> split_ifs at h <;> first | omega | norm_num at h

private theorem greedyTrap_inf_z0_triple (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} = 10 := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _
    (Finset.univ.filter fun u : Fin (10 + M) ↦ u.1 < 10)]
  · rw [card_fin_lt M 10 (by omega)]; norm_num
  · intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, greedyTrapProblem]
    constructor
    · intro hu
      by_cases h5 : u.1 < 5
      · left; simp [h5]
      · right; left; have : 5 ≤ u.1 ∧ u.1 < 10 := by omega
        simp [this]
    · rintro (h | h | h) <;> split_ifs at h <;> first | omega | norm_num at h

private theorem greedyTrap_inf_optSet (M B rCost : ℕ) (hr : 0 < rCost) :
    (greedyTrapProblem M B rCost hr).influence
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} = 10 + (M : ℝ) := by
  rw [(greedyTrapProblem M B rCost hr).influence_eq_card_of_zero_one
    (greedyTrap_prob_zero_one M B rCost hr) _ Finset.univ]
  · rw [Finset.card_univ, Fintype.card_fin]; push_cast; rfl
  · intro u
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, greedyTrapProblem]
    by_cases h5 : u.1 < 5
    · left; simp [h5]
    · by_cases h10 : u.1 < 10
      · right; left; have : 5 ≤ u.1 ∧ u.1 < 10 := by omega
        simp [this]
      · right; right; have : 10 ≤ u.1 := by omega
        simp [this]

/-- Any permutation of `[0, 1, 2]` with `greedyLoop` on zone `0` of `greedyTrapProblem` starts by
picking slot `2` (strict unique maximizer for both `ratioScore` and `influenceScore`), and then
either picks one of `{0, 1}` (when `B = 100`) or both `{0, 1}` (when `B = 101`). -/
private theorem greedyTrap_z0_step_ratio_or_inf (M B rCost : ℕ) (hr : 0 < rCost)
    (hB : 52 ≤ B) (rem : List (Fin 4))
    (hrem_nodup : rem.Nodup)
    (hrem_mem : ∀ s : Fin 4, s ∈ rem ↔ s.1 < 3)
    (useRatio : Bool) :
    let P := greedyTrapProblem M B rCost hr
    let score := if useRatio then ratioScore P else influenceScore P
    let res := greedyLoop P
      (fun cur ↦ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ cur) score ∅ rem
    (B = 100 → res = {⟨0, by decide⟩, ⟨2, by decide⟩} ∨ res = {⟨1, by decide⟩, ⟨2, by decide⟩}) ∧
    (B = 101 → res = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}) := by
  dsimp only
  let P := greedyTrapProblem M B rCost hr
  let score := if useRatio then ratioScore P else influenceScore P
  let s0 : Fin 4 := ⟨0, by decide⟩
  let s1 : Fin 4 := ⟨1, by decide⟩
  let s2 : Fin 4 := ⟨2, by decide⟩
  have h2_mem : s2 ∈ rem := (hrem_mem s2).2 (by decide)
  cases rem with
  | nil => simp at h2_mem
  | cons a rest =>
    have hstop0 : ¬ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ ∅ := by
      rw [ZonalBillboardProblem.zonalInfluence_empty]
      change ¬ (10 : ℝ) ≤ 0
      norm_num
    have hargmax1 : argmaxBy (score ∅) a rest = s2 := by
      refine argmaxBy_eq_of_strict_max (score ∅) a rest h2_mem ?_
      intro y hy hne
      have hy01 : y = s0 ∨ y = s1 := by
        rcases y with ⟨k, hk⟩
        have hylt : k < 3 := (hrem_mem ⟨k, hk⟩).1 hy
        have hne2 : k ≠ 2 := fun h ↦ hne (Fin.ext h)
        have h01 : k = 0 ∨ k = 1 := by omega
        rcases h01 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hi0 := greedyTrap_inf_singleton0 M B rCost hr
      have hi1 := greedyTrap_inf_singleton1 M B rCost hr
      have hi2 := greedyTrap_inf_singleton2 M B rCost hr
      have hins : ∀ x : Fin 4, insert x (∅ : Finset (Fin 4)) = {x} := fun _ ↦ rfl
      cases useRatio
      · rcases hy01 with rfl | rfl
        · simp only [score, Bool.false_eq_true, ↓reduceIte, influenceScore, hins]
          change P.influence {s0} < P.influence {s2}
          rw [hi0, hi2]; norm_num
        · simp only [score, Bool.false_eq_true, ↓reduceIte, influenceScore, hins]
          change P.influence {s1} < P.influence {s2}
          rw [hi1, hi2]; norm_num
      · rcases hy01 with rfl | rfl
        · simp only [score, ↓reduceIte, ratioScore, hins,
            BillboardInfluenceModel.influence_empty, sub_zero]
          change P.influence {s0} / (P.cost s0 : ℝ) < P.influence {s2} / (P.cost s2 : ℝ)
          rw [hi0, hi2]
          simp [P, greedyTrapProblem, s0, s2]
          norm_num
        · simp only [score, ↓reduceIte, ratioScore, hins,
            BillboardInfluenceModel.influence_empty, sub_zero]
          change P.influence {s1} / (P.cost s1 : ℝ) < P.influence {s2} / (P.cost s2 : ℝ)
          rw [hi1, hi2]
          simp [P, greedyTrapProblem, s1, s2]
          norm_num
    have hfit1 : P.totalCost ∅ + P.cost s2 ≤ P.budget := by
      rw [P.totalCost_empty]
      change 0 + 3 ≤ B
      omega
    have hins2 : insert s2 (∅ : Finset (Fin 4)) = {s2} := rfl
    rw [greedyLoop_cons]
    dsimp only
    rw [ite_eq_right hstop0, hargmax1, ite_eq_left hfit1, hins2]
    set rem1 := (a :: rest).erase s2
    have hrem1_nodup : rem1.Nodup := hrem_nodup.erase s2
    have hrem1_mem : ∀ s : Fin 4, s ∈ rem1 ↔ s = s0 ∨ s = s1 := by
      intro s
      rw [hrem_nodup.mem_erase_iff, hrem_mem]
      constructor
      · rintro ⟨hne, hlt⟩
        rcases s with ⟨k, hk⟩
        have hlt' : k < 3 := hlt
        have hne2 : k ≠ 2 := fun h ↦ hne (Fin.ext h)
        have h01 : k = 0 ∨ k = 1 := by omega
        rcases h01 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩
    have h0_mem1 : s0 ∈ rem1 := (hrem1_mem s0).2 (Or.inl rfl)
    cases hrem1_eq : rem1 with
    | nil => simp [hrem1_eq] at h0_mem1
    | cons b rest1 =>
      have hstop1 : ¬ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ {s2} := by
        have hzs : P.zoneSlots ⟨0, by decide⟩ {s2} = {s2} := by
          ext s
          simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.1
          · rintro rfl; simp [P, greedyTrapProblem, s2]
        rw [ZonalBillboardProblem.zonalInfluence_eq, hzs]
        have hi2 := greedyTrap_inf_singleton2 M B rCost hr
        change ¬ (10 : ℝ) ≤ P.influence {s2}
        rw [hi2]; norm_num
      rw [greedyLoop_cons]
      dsimp only
      rw [ite_eq_right hstop1]
      set pick2 := argmaxBy (score {s2}) b rest1
      have hpick2_mem : pick2 ∈ b :: rest1 := argmaxBy_mem _ b rest1
      have hpick2_01 : pick2 = s0 ∨ pick2 = s1 := (hrem1_mem pick2).1 (hrem1_eq ▸ hpick2_mem)
      have hrem2_single : ∀ other : Fin 4,
          (pick2 = s0 ∧ other = s1 ∨ pick2 = s1 ∧ other = s0) →
          (b :: rest1).erase pick2 = [other] := by
        intro other hpair
        have hnodup_br : (b :: rest1).Nodup := hrem1_eq ▸ hrem1_nodup
        have hnodup2 : ((b :: rest1).erase pick2).Nodup := hnodup_br.erase pick2
        have hmem2 : ∀ s : Fin 4, s ∈ (b :: rest1).erase pick2 ↔ s = other := by
          intro s
          rw [hnodup_br.mem_erase_iff]
          have hmem_br : s ∈ b :: rest1 ↔ s = s0 ∨ s = s1 := by
            rw [← hrem1_eq]; exact hrem1_mem s
          rw [hmem_br]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
            constructor
            · rintro ⟨hne, rfl | rfl⟩
              · exact (hne rfl).elim
              · rfl
            · rintro rfl; exact ⟨by decide, Or.inr rfl⟩
          · rw [h1, h2]
            constructor
            · rintro ⟨hne, rfl | rfl⟩
              · rfl
              · exact (hne rfl).elim
            · rintro rfl; exact ⟨by decide, Or.inl rfl⟩
        cases hlist : (b :: rest1).erase pick2 with
        | nil =>
          have := (hmem2 other).2 rfl
          simp [hlist] at this
        | cons x xs =>
          have hx : x = other := (hmem2 x).1 (by simp [hlist])
          cases xs with
          | nil => exact congrArg (fun t ↦ [t]) hx
          | cons y ys =>
            have hy : y = other := (hmem2 y).1 (by simp [hlist])
            rw [hlist, List.nodup_cons] at hnodup2
            exact (hnodup2.1 (by simp [hx, hy])).elim
      rcases hpick2_01 with hpick0 | hpick1
      · have hfit2 : P.totalCost {s2} + P.cost pick2 ≤ P.budget := by
          rw [hpick0, P.totalCost_singleton]
          change 3 + 49 ≤ B
          omega
        rw [ite_eq_left hfit2, hrem2_single s1 (Or.inl ⟨hpick0, rfl⟩), hpick0]
        have hstop2 : ¬ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ {s0, s2} := by
          have hzs : P.zoneSlots ⟨0, by decide⟩ {s0, s2} = {s0, s2} := by
            ext s
            simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · exact fun h ↦ h.1
            · rintro (rfl | rfl) <;> simp [P, greedyTrapProblem, s0, s2]
          rw [ZonalBillboardProblem.zonalInfluence_eq, hzs]
          have hi02 := greedyTrap_inf_pair02 M B rCost hr
          change ¬ (10 : ℝ) ≤ P.influence {s0, s2}
          rw [hi02]; norm_num
        rw [greedyLoop_cons]
        dsimp only
        rw [ite_eq_right hstop2]
        have harg3 : argmaxBy (score {s0, s2}) s1 [] = s1 := rfl
        rw [harg3]
        have herase3 : ([s1] : List (Fin 4)).erase s1 = [] := by simp
        rw [herase3]
        constructor
        · intro hB100
          have hnofit : ¬ P.totalCost {s0, s2} + P.cost s1 ≤ P.budget := by
            rw [P.totalCost_insert (by decide : s0 ∉ ({s2} : Finset (Fin 4))),
              P.totalCost_singleton]
            change ¬ 49 + 3 + 49 ≤ B
            omega
          rw [ite_eq_right hnofit, greedyLoop_nil]
          exact Or.inl rfl
        · intro hB101
          have hfit3 : P.totalCost {s0, s2} + P.cost s1 ≤ P.budget := by
            rw [P.totalCost_insert (by decide : s0 ∉ ({s2} : Finset (Fin 4))),
              P.totalCost_singleton]
            change 49 + 3 + 49 ≤ B
            omega
          rw [ite_eq_left hfit3, greedyLoop_nil]
          ext s; simp [s0, s1, s2]; tauto
      · have hfit2 : P.totalCost {s2} + P.cost pick2 ≤ P.budget := by
          rw [hpick1, P.totalCost_singleton]
          change 3 + 49 ≤ B
          omega
        rw [ite_eq_left hfit2, hrem2_single s0 (Or.inr ⟨hpick1, rfl⟩), hpick1]
        have hstop2 : ¬ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ {s1, s2} := by
          have hzs : P.zoneSlots ⟨0, by decide⟩ {s1, s2} = {s1, s2} := by
            ext s
            simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · exact fun h ↦ h.1
            · rintro (rfl | rfl) <;> simp [P, greedyTrapProblem, s1, s2]
          rw [ZonalBillboardProblem.zonalInfluence_eq, hzs]
          have hi12 := greedyTrap_inf_pair12 M B rCost hr
          change ¬ (10 : ℝ) ≤ P.influence {s1, s2}
          rw [hi12]; norm_num
        rw [greedyLoop_cons]
        dsimp only
        rw [ite_eq_right hstop2]
        have harg3 : argmaxBy (score {s1, s2}) s0 [] = s0 := rfl
        rw [harg3]
        have herase3 : ([s0] : List (Fin 4)).erase s0 = [] := by simp
        rw [herase3]
        constructor
        · intro hB100
          have hnofit : ¬ P.totalCost {s1, s2} + P.cost s0 ≤ P.budget := by
            rw [P.totalCost_insert (by decide : s1 ∉ ({s2} : Finset (Fin 4))),
              P.totalCost_singleton]
            change ¬ 49 + 3 + 49 ≤ B
            omega
          rw [ite_eq_right hnofit, greedyLoop_nil]
          exact Or.inr rfl
        · intro hB101
          have hfit3 : P.totalCost {s1, s2} + P.cost s0 ≤ P.budget := by
            rw [P.totalCost_insert (by decide : s1 ∉ ({s2} : Finset (Fin 4))),
              P.totalCost_singleton]
            change 49 + 3 + 49 ≤ B
            omega
          rw [ite_eq_left hfit3, greedyLoop_nil]

private theorem greedyTrap_mem_filter_z0 (M B rCost : ℕ) (hr : 0 < rCost)
    (slots : List (Fin 4)) (hall : ∀ s, s ∈ slots) (s : Fin 4) :
    s ∈ (slots.filter fun x ↦
      (greedyTrapProblem M B rCost hr).zone x = ⟨0, by decide⟩ ∧ x ∉ (∅ : Finset (Fin 4))) ↔
    s.1 < 3 := by
  rcases s with ⟨k, hk⟩
  simp only [List.mem_filter, hall ⟨k, hk⟩, true_and, decide_eq_true_eq, Finset.notMem_empty,
    greedyTrapProblem]
  constructor
  · intro h
    by_contra hge
    have hk3 : k = 3 := by omega
    simp [hk3] at h
  · intro h
    have hne : k ≠ 3 := by omega
    simp [hne]

/-- **Infeasibility counterexample for Algorithm 1 (`Algo:Greedy`)**: there exists a feasible,
zone-disjoint, `{0, 1}`-probability IBSSP instance on which `simpleGreedy` returns an infeasible
slot subset (violating Definition 3 for zone `0`), for every permutation of the slot list. -/
theorem simpleGreedy_may_be_infeasible :
    ∃ P : ZonalBillboardProblem (Fin 4) (Fin 110) (Fin 2),
      P.IsZoneDisjoint ∧ P.HasFeasible ∧
      ∀ slots : List (Fin 4), slots.Nodup → (∀ s, s ∈ slots) →
        ¬ P.IsFeasible (simpleGreedy P [⟨0, by decide⟩, ⟨1, by decide⟩] slots) := by
  let P := greedyTrapProblem 100 100 2 (by omega)
  refine ⟨P, greedyTrapProblem_isZoneDisjoint 100 100 2 (by omega), ?_, ?_⟩
  · rw [ZonalBillboardProblem.hasFeasible_iff]
    refine ⟨{⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩}, ?_⟩
    rw [ZonalBillboardProblem.isFeasible_iff]
    refine ⟨?_, ?_⟩
    · rw [P.totalCost_insert (by decide), P.totalCost_insert (by decide), P.totalCost_singleton]
      simp [P, greedyTrapProblem]
    · intro ⟨z, hz⟩
      have h01 : z = 0 ∨ z = 1 := by omega
      rcases h01 with rfl | rfl
      · have hzs : P.zoneSlots ⟨0, hz⟩ {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} =
            {⟨0, by decide⟩, ⟨1, by decide⟩} := by
          ext s
          simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hzone⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp [P, greedyTrapProblem] at hzone
          · rintro (rfl | rfl) <;> simp [P, greedyTrapProblem]
        rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
          ZonalBillboardProblem.zonalInfluence_eq, hzs, greedyTrap_inf_z0_pair01]
        simp [P, greedyTrapProblem]
      · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff]
        have hd0 : P.demand ⟨1, hz⟩ = 0 := by simp [P, greedyTrapProblem]
        rw [hd0]
        exact P.zonalInfluence_nonneg _ _
  · intro slots hnodup hall
    have hz0_filter := greedyTrap_mem_filter_z0 100 100 2 (by omega) slots hall
    have hstop_z1 : ∀ S : Finset (Fin 4),
        P.demand ⟨1, by decide⟩ ≤ P.zonalInfluence ⟨1, by decide⟩ S := fun S ↦ by
      have hd0 : P.demand ⟨1, by decide⟩ = 0 := by simp [P, greedyTrapProblem]
      rw [hd0]
      exact P.zonalInfluence_nonneg _ S
    have hz0_after : ∀ (score : Finset (Fin 4) → Fin 4 → ℝ) (acc : Finset (Fin 4)),
        (acc = {⟨0, by decide⟩, ⟨2, by decide⟩} ∨ acc = {⟨1, by decide⟩, ⟨2, by decide⟩}) →
        P.zonalInfluence ⟨0, by decide⟩
          (greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) score acc
            (slots.filter fun s ↦ s ∉ acc)) = 8 := by
      intro score acc hacc
      have hcost_acc : P.totalCost acc = 52 := by
        rcases hacc with rfl | rfl <;>
          · rw [P.totalCost_insert (by decide), P.totalCost_singleton]
            simp [P, greedyTrapProblem]
      have hgt : ∀ s ∈ (slots.filter fun x ↦ x ∉ acc),
          P.zone s = ⟨0, by decide⟩ → P.budget < P.totalCost acc + P.cost s := by
        intro s hs hzs
        have hsnot : s ∉ acc := of_decide_eq_true (List.mem_filter.1 hs).2
        rcases hacc with rfl | rfl
        · rcases s with ⟨k, hk⟩
          match k with
          | 0 => exact (hsnot (by simp)).elim
          | 1 => rw [hcost_acc]; simp [P, greedyTrapProblem]
          | 2 => exact (hsnot (by simp)).elim
          | 3 => simp [P, greedyTrapProblem] at hzs
        · rcases s with ⟨k, hk⟩
          match k with
          | 0 => rw [hcost_acc]; simp [P, greedyTrapProblem]
          | 1 => exact (hsnot (by simp)).elim
          | 2 => exact (hsnot (by simp)).elim
          | 3 => simp [P, greedyTrapProblem] at hzs
      rw [ZonalBillboardProblem.zonalInfluence_eq,
        greedyLoop_zoneSlots_eq_of_cost_gt P _ score ⟨0, by decide⟩ acc _ hgt]
      rcases hacc with rfl | rfl
      · have hzs : P.zoneSlots ⟨0, by decide⟩ {⟨0, by decide⟩, ⟨2, by decide⟩} =
            {⟨0, by decide⟩, ⟨2, by decide⟩} := by
          ext x
          simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.1
          · rintro (rfl | rfl) <;> simp [P, greedyTrapProblem]
        rw [hzs, greedyTrap_inf_pair02]
      · have hzs : P.zoneSlots ⟨0, by decide⟩ {⟨1, by decide⟩, ⟨2, by decide⟩} =
            {⟨1, by decide⟩, ⟨2, by decide⟩} := by
          ext x
          simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.1
          · rintro (rfl | rfl) <;> simp [P, greedyTrapProblem]
        rw [hzs, greedyTrap_inf_pair12]
    have hpass_infeas : ∀ useRatio : Bool,
        ¬ P.IsFeasible
          (if useRatio then simpleGreedyRatioPass P [⟨0, by decide⟩, ⟨1, by decide⟩] slots
           else simpleGreedyInfluencePass P [⟨0, by decide⟩, ⟨1, by decide⟩] slots) := by
      intro useRatio
      have hstep := (greedyTrap_z0_step_ratio_or_inf 100 100 2 (by omega) (by omega)
        (slots.filter fun x ↦ P.zone x = ⟨0, by decide⟩ ∧ x ∉ (∅ : Finset (Fin 4)))
        (hnodup.filter _) hz0_filter useRatio).1 rfl
      cases useRatio
      · simp only [Bool.false_eq_true, ↓reduceIte, simpleGreedyInfluencePass]
        set acc0 := greedyLoop P
          (fun cur ↦ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ cur)
          (influenceScore P) ∅
          (slots.filter fun s ↦ P.zone s = ⟨0, by decide⟩ ∧ s ∉ (∅ : Finset (Fin 4)))
        have hzonal : ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).foldl (fun acc z ↦
            let zRem := slots.filter fun s ↦ P.zone s = z ∧ s ∉ acc
            greedyLoop P (fun cur ↦ P.demand z ≤ P.zonalInfluence z cur)
              (influenceScore P) acc zRem) ∅ = acc0 := by
          simp only [List.foldl_cons, List.foldl_nil]
          exact greedyLoop_eq_of_stop P _ _ acc0 _ (hstop_z1 acc0)
        have hcongr : ∀ {a b : Finset (Fin 4)}, a = b →
            greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (influenceScore P) a
              (slots.filter fun s ↦ s ∉ a) =
            greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (influenceScore P) b
              (slots.filter fun s ↦ s ∉ b) := by
          rintro a _ rfl; rfl
        rw [hcongr hzonal]
        intro hfeas
        have hz0 := (ZonalBillboardProblem.isFeasible_iff P _).1 hfeas |>.2 ⟨0, by decide⟩
        rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
          hz0_after (influenceScore P) acc0 (by simpa [acc0] using hstep)] at hz0
        simp [P, greedyTrapProblem] at hz0
        linarith
      · simp only [↓reduceIte, simpleGreedyRatioPass]
        set acc0 := greedyLoop P
          (fun cur ↦ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ cur)
          (ratioScore P) ∅
          (slots.filter fun s ↦ P.zone s = ⟨0, by decide⟩ ∧ s ∉ (∅ : Finset (Fin 4)))
        have hzonal : ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).foldl (fun acc z ↦
            let zRem := slots.filter fun s ↦ P.zone s = z ∧ s ∉ acc
            greedyLoop P (fun cur ↦ P.demand z ≤ P.zonalInfluence z cur)
              (ratioScore P) acc zRem) ∅ = acc0 := by
          simp only [List.foldl_cons, List.foldl_nil]
          exact greedyLoop_eq_of_stop P _ _ acc0 _ (hstop_z1 acc0)
        have hcongr : ∀ {a b : Finset (Fin 4)}, a = b →
            greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (ratioScore P) a
              (slots.filter fun s ↦ s ∉ a) =
            greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (ratioScore P) b
              (slots.filter fun s ↦ s ∉ b) := by
          rintro a _ rfl; rfl
        rw [hcongr hzonal]
        intro hfeas
        have hz0 := (ZonalBillboardProblem.isFeasible_iff P _).1 hfeas |>.2 ⟨0, by decide⟩
        rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
          hz0_after (ratioScore P) acc0 (by simpa [acc0] using hstep)] at hz0
        simp [P, greedyTrapProblem] at hz0
        linarith
    classical
    unfold simpleGreedy
    dsimp only
    split_ifs
    · exact hpass_infeas false
    · exact hpass_infeas true

/-- **Constant-factor refutation for Algorithm 1 (`Algo:Greedy`, `main.tex:99, 181`)**:
for every constant `c > 0`, there exists a feasible, zone-disjoint, `{0, 1}`-probability IBSSP
instance on which `simpleGreedy` returns a feasible allocation with
`I(simpleGreedy) < c * I(OPT)`, for every permutation of the slot list. -/
theorem simpleGreedy_not_const_approx {c : ℝ} (hc : 0 < c) :
    ∃ (M : ℕ) (P : ZonalBillboardProblem (Fin 4) (Fin (10 + M)) (Fin 2)),
      P.IsZoneDisjoint ∧ P.HasFeasible ∧
      ∀ slots : List (Fin 4), slots.Nodup → (∀ s, s ∈ slots) →
        let S := simpleGreedy P [⟨0, by decide⟩, ⟨1, by decide⟩] slots
        P.IsFeasible S ∧ P.influence S < c * P.optInfluence := by
  let M : ℕ := Nat.ceil (10 / c) + 1
  let P := greedyTrapProblem M 101 3 (by omega)
  have hopt_feas : P.IsFeasible {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} := by
    rw [ZonalBillboardProblem.isFeasible_iff]
    refine ⟨?_, ?_⟩
    · rw [P.totalCost_insert (by decide), P.totalCost_insert (by decide), P.totalCost_singleton]
      simp [P, greedyTrapProblem]
    · intro ⟨z, hz⟩
      have h01 : z = 0 ∨ z = 1 := by omega
      rcases h01 with rfl | rfl
      · have hzs : P.zoneSlots ⟨0, hz⟩ {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} =
            {⟨0, by decide⟩, ⟨1, by decide⟩} := by
          ext s
          simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hzone⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp [P, greedyTrapProblem] at hzone
          · rintro (rfl | rfl) <;> simp [P, greedyTrapProblem]
        rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
          ZonalBillboardProblem.zonalInfluence_eq, hzs, greedyTrap_inf_z0_pair01]
        simp [P, greedyTrapProblem]
      · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff]
        have hd0 : P.demand ⟨1, hz⟩ = 0 := by simp [P, greedyTrapProblem]
        rw [hd0]
        exact P.zonalInfluence_nonneg _ _
  refine ⟨M, P, greedyTrapProblem_isZoneDisjoint M 101 3 (by omega),
    (ZonalBillboardProblem.hasFeasible_iff P).2 ⟨_, hopt_feas⟩, ?_⟩
  intro slots hnodup hall
  have hz0_filter := greedyTrap_mem_filter_z0 M 101 3 (by omega) slots hall
  have hstop_z1 : ∀ S : Finset (Fin 4),
      P.demand ⟨1, by decide⟩ ≤ P.zonalInfluence ⟨1, by decide⟩ S := fun S ↦ by
    have hd0 : P.demand ⟨1, by decide⟩ = 0 := by simp [P, greedyTrapProblem]
    rw [hd0]
    exact P.zonalInfluence_nonneg _ S
  have htriple_cost : P.totalCost {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} = 101 := by
    rw [P.totalCost_insert (by decide), P.totalCost_insert (by decide), P.totalCost_singleton]
    simp [P, greedyTrapProblem]
  have hpass_eq : ∀ useRatio : Bool,
      (if useRatio then simpleGreedyRatioPass P [⟨0, by decide⟩, ⟨1, by decide⟩] slots
       else simpleGreedyInfluencePass P [⟨0, by decide⟩, ⟨1, by decide⟩] slots) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
    intro useRatio
    have hstep := (greedyTrap_z0_step_ratio_or_inf M 101 3 (by omega) (by omega)
      (slots.filter fun x ↦ P.zone x = ⟨0, by decide⟩ ∧ x ∉ (∅ : Finset (Fin 4)))
      (hnodup.filter _) hz0_filter useRatio).2 rfl
    cases useRatio
    · simp only [Bool.false_eq_true, ↓reduceIte, simpleGreedyInfluencePass]
      set acc0 := greedyLoop P
        (fun cur ↦ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ cur)
        (influenceScore P) ∅
        (slots.filter fun s ↦ P.zone s = ⟨0, by decide⟩ ∧ s ∉ (∅ : Finset (Fin 4)))
      have hzonal : ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).foldl (fun acc z ↦
          let zRem := slots.filter fun s ↦ P.zone s = z ∧ s ∉ acc
          greedyLoop P (fun cur ↦ P.demand z ≤ P.zonalInfluence z cur)
            (influenceScore P) acc zRem) ∅ =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
        simp only [List.foldl_cons, List.foldl_nil]
        rw [greedyLoop_eq_of_stop P _ _ acc0 _ (hstop_z1 acc0)]
        simpa [acc0] using hstep
      have hcongr : ∀ {a b : Finset (Fin 4)}, a = b →
          greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (influenceScore P) a
            (slots.filter fun s ↦ s ∉ a) =
          greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (influenceScore P) b
            (slots.filter fun s ↦ s ∉ b) := by
        rintro a _ rfl; rfl
      rw [hcongr hzonal]
      exact greedyLoop_eq_of_stop P _ _ _ _ (by rw [htriple_cost]; simp [P, greedyTrapProblem])
    · simp only [↓reduceIte, simpleGreedyRatioPass]
      set acc0 := greedyLoop P
        (fun cur ↦ P.demand ⟨0, by decide⟩ ≤ P.zonalInfluence ⟨0, by decide⟩ cur)
        (ratioScore P) ∅
        (slots.filter fun s ↦ P.zone s = ⟨0, by decide⟩ ∧ s ∉ (∅ : Finset (Fin 4)))
      have hzonal : ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 2)).foldl (fun acc z ↦
          let zRem := slots.filter fun s ↦ P.zone s = z ∧ s ∉ acc
          greedyLoop P (fun cur ↦ P.demand z ≤ P.zonalInfluence z cur)
            (ratioScore P) acc zRem) ∅ =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
        simp only [List.foldl_cons, List.foldl_nil]
        rw [greedyLoop_eq_of_stop P _ _ acc0 _ (hstop_z1 acc0)]
        simpa [acc0] using hstep
      have hcongr : ∀ {a b : Finset (Fin 4)}, a = b →
          greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (ratioScore P) a
            (slots.filter fun s ↦ s ∉ a) =
          greedyLoop P (fun cur ↦ P.budget ≤ P.totalCost cur) (ratioScore P) b
            (slots.filter fun s ↦ s ∉ b) := by
        rintro a _ rfl; rfl
      rw [hcongr hzonal]
      exact greedyLoop_eq_of_stop P _ _ _ _ (by rw [htriple_cost]; simp [P, greedyTrapProblem])
  have hS_eq : simpleGreedy P [⟨0, by decide⟩, ⟨1, by decide⟩] slots =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
    classical
    unfold simpleGreedy
    dsimp only
    have h1 : simpleGreedyRatioPass P [⟨0, by decide⟩, ⟨1, by decide⟩] slots =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := hpass_eq true
    have h2 : simpleGreedyInfluencePass P [⟨0, by decide⟩, ⟨1, by decide⟩] slots =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := hpass_eq false
    rw [h1, h2]
    simp
  dsimp only
  rw [hS_eq]
  constructor
  · rw [ZonalBillboardProblem.isFeasible_iff]
    refine ⟨by rw [htriple_cost]; simp [P, greedyTrapProblem], ?_⟩
    intro ⟨z, hz⟩
    have h01 : z = 0 ∨ z = 1 := by omega
    rcases h01 with rfl | rfl
    · have hzs : P.zoneSlots ⟨0, hz⟩ {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext x
        simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · rintro (rfl | rfl | rfl) <;> simp [P, greedyTrapProblem]
      rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
        ZonalBillboardProblem.zonalInfluence_eq, hzs, greedyTrap_inf_z0_triple]
      simp [P, greedyTrapProblem]
    · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff]
      have hd0 : P.demand ⟨1, hz⟩ = 0 := by simp [P, greedyTrapProblem]
      rw [hd0]
      exact P.zonalInfluence_nonneg _ _
  · rw [greedyTrap_inf_z0_triple]
    have hopt_ge : 10 + (M : ℝ) ≤ P.optInfluence := by
      have h := P.influence_le_optInfluence hopt_feas
      rwa [greedyTrap_inf_optSet] at h
    have hceil : 10 / c ≤ (Nat.ceil (10 / c) : ℝ) := Nat.le_ceil _
    have hM_gt : 10 / c < (M : ℝ) := by
      simp only [M]
      push_cast
      linarith
    have h10 : 10 < c * (M : ℝ) := by
      have := mul_lt_mul_of_pos_left hM_gt hc
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    nlinarith

/-! ### Unconstrained Unit-Cost Bridge to `CslibFrontier`'s Submodular Greedy -/

/-- **Unconstrained unit-cost `(1 - 1/e)` guarantee** (reusing
`Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`): when all zonal
demands vanish (`σ ≡ 0`) and all slot costs equal `1`, `submodularGreedy` produces a feasible
allocation achieving `(1 - e⁻¹) * I(OPT)`. -/
theorem unconstrained_unitCost_submodularGreedy_approx
    {Slot Traj Zone : Type*} [Fintype Slot] [Fintype Traj] [Fintype Zone]
    [DecidableEq Slot] [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone)
    (hdem : ∀ z : Zone, P.demand z = 0)
    (hcost : ∀ s : Slot, P.cost s = 1)
    (slots : List Slot) (hall : ∀ s : Slot, s ∈ slots) :
    let S := Cslib.Algorithms.Lean.Submodular.submodularGreedy P.influence slots P.budget
    P.IsFeasible S ∧ (1 - Real.exp (-1)) * P.optInfluence ≤ P.influence S := by
  dsimp only
  set S := Cslib.Algorithms.Lean.Submodular.submodularGreedy P.influence slots P.budget
  have hfeas : P.IsFeasible S := by
    rw [ZonalBillboardProblem.isFeasible_iff]
    refine ⟨?_, ?_⟩
    · have hsum : P.totalCost S = S.card := by
        rw [P.totalCost_eq_sum, Finset.sum_congr rfl fun s _ ↦ hcost s]
        simp
      rw [hsum]
      exact Cslib.Algorithms.Lean.Submodular.card_submodularGreedy_le P.influence slots P.budget
    · intro z
      rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff, hdem z]
      exact P.zonalInfluence_nonneg z S
  refine ⟨hfeas, ?_⟩
  obtain ⟨OPT, hOPT_feas, hOPT_eq⟩ :=
    P.exists_isFeasible_eq_optInfluence ((ZonalBillboardProblem.hasFeasible_iff P).2 ⟨S, hfeas⟩)
  rw [← hOPT_eq]
  have hOPT_card : OPT.card ≤ P.budget := by
    have hsum : P.totalCost OPT = OPT.card := by
      rw [P.totalCost_eq_sum, Finset.sum_congr rfl fun s _ ↦ hcost s]
      simp
    rw [← hsum]
    exact ((ZonalBillboardProblem.isFeasible_iff P OPT).1 hOPT_feas).1
  have hOPT_sub : OPT ⊆ slots.toFinset := fun s _ ↦ List.mem_toFinset.2 (hall s)
  exact Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy
    P.influence_isSubmodular P.influence_monotone
    (by simp) slots P.budget hOPT_sub hOPT_card

end Papers.arxiv_2404_12913
