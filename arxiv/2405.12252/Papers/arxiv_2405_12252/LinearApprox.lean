module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, "Enhanced Deterministic
   Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint
   with Linear Query Complexity", arXiv:2405.12252, https://arxiv.org/abs/2405.12252. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12252.Defs
public import Cslib.Algorithms.Lean.Query.Bounds
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Query Constant-Factor Approximation Subroutine for Non-monotone SMK

Step 1 of Algorithm 1 (`\EDL`, `main.tex:209,220,515`) invokes a deterministic linear-query
constant-factor approximation subroutine returning a feasible solution `S'` satisfying
`f O ≤ 19 * f S'` in `O(n)` value-oracle queries (citing `\LA` from Pham et al., IJCAI 2023).

To keep the formalization completely unconditional under standard Lean axioms (zero external
subroutine hypotheses and zero axioms), this module implements and verifies a self-contained
deterministic single-pass algorithm `la17` (and its value-oracle query program `la17Query` in
`FreeM (ValueQuery α ℝ)`) achieving a `17`-approximation (hence a `19`-approximation) for
non-monotone `SMK` in at most `3n + 2 ≤ 5n` value queries:

1. Scan all distinct singletons to find the best singleton `{e*}` (`≤ n` queries).
2. Filter the small items `V_small = {e ∈ V : c e ≤ B / 2}` (0 queries) and run one twin-set
   pass maintaining disjoint `A, B ⊆ V_small` using dynamic threshold
   `2 * max (f A) (f B) / B` (`≤ 2n` queries).
3. Extract maximal feasible suffixes `A_suf` and `B_suf` of cost `≤ B` (0 queries), evaluate
   both (`2` queries), and return the best among `{e*}`, `A_suf`, and `B_suf`.

## Main definitions

* `Papers.arxiv_2405_12252.LAOutput`: bundled output recording both the `17`-approximate
  feasible solution `sol` (with `solVal = f sol`) and the best singleton `bestSingle` (with
  `bestSingleVal = f bestSingle`).
* `Papers.arxiv_2405_12252.la17WithBest`, `Papers.arxiv_2405_12252.la17`: pure
  `17`-approximation algorithm for non-monotone `SMK`.
* `Papers.arxiv_2405_12252.la17WithBestM`, `Papers.arxiv_2405_12252.la17WithBestQuery`,
  `Papers.arxiv_2405_12252.la17Query`: monadic and `FreeM (ValueQuery α ℝ)` versions.

## Main results

* `la17_feasible`: feasibility of `la17 f c B xs`.
* `la17_approx`: `f O ≤ 17 * f (la17 f c B xs)` for every feasible `O`.
* `la17_approx_nineteen`: `f O ≤ 19 * f (la17 f c B xs)` (fulfilling Step 1 of `\EDL`).
* `eval_la17Query_oracleOf`: agreement between `la17Query` and `la17`.
* `countQueries_la17Query_le`, `la17Query_upperBound`: `≤ 5 * xs.length` value-query bound.
-/

public section

open Cslib
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query

namespace Papers.arxiv_2405_12252

/-! ## Algorithm definitions -/

/-- Output of the linear-query preprocessing routine, bundling the feasible `17`-approximate
solution together with the best feasible singleton and their cached objective values. -/
@[ext]
structure LAOutput (α : Type*) where
  /-- Feasible `17`-approximate solution `S'`. -/
  sol : Finset α
  /-- Cached value `f sol`. -/
  solVal : ℝ
  /-- Best singleton `{e*}` (or `∅` if the ground list is empty). -/
  bestSingle : Finset α
  /-- Cached value `f bestSingle`. -/
  bestSingleVal : ℝ

/-- Internal state for the single-pass twin-set subroutine of `la17`. -/
@[ext]
structure LAState (α : Type*) where
  /-- Insertion-ordered list of elements placed in `A`. -/
  listA : List α
  /-- Current set `A = listA.toFinset`. -/
  setA : Finset α
  /-- Cached value `f setA`. -/
  valA : ℝ
  /-- Insertion-ordered list of elements placed in `B`. -/
  listB : List α
  /-- Current set `B = listB.toFinset`. -/
  setB : Finset α
  /-- Cached value `f setB`. -/
  valB : ℝ

/-- Pure scan over `cs` computing a singleton maximizing `f {e}`. -/
noncomputable def scanSingletons {α : Type*} (f : Finset α → ℝ)
    (best : α) (bestVal : ℝ) : List α → α × ℝ
  | [] => (best, bestVal)
  | a :: as =>
    let v := f {a}
    if bestVal < v then
      scanSingletons f a v as
    else
      scanSingletons f best bestVal as

/-- Monadic scan over `cs` evaluating `evalSet {e}` once per element. -/
noncomputable def scanSingletonsM {α : Type} {m : Type → Type*} [Monad m]
    (evalSet : Finset α → m ℝ) (best : α) (bestVal : ℝ) : List α → m (α × ℝ)
  | [] => return (best, bestVal)
  | a :: as => do
    let v ← evalSet {a}
    if bestVal < v then
      scanSingletonsM evalSet a v as
    else
      scanSingletonsM evalSet best bestVal as

/-- Greedily take the longest prefix of `R` whose cumulative cost is at most `rem`. -/
noncomputable def takeWithinBudget {α : Type*} (c : α → ℝ) : ℝ → List α → List α
  | _, [] => []
  | rem, a :: as =>
    if c a ≤ rem then a :: takeWithinBudget c (rem - c a) as else []

/-- Maximal feasible suffix of an insertion list `L` with total cost at most `B`. -/
noncomputable def maxFeasibleSuffix {α : Type*} (c : α → ℝ) (B : ℝ) (L : List α) : List α :=
  (takeWithinBudget c B L.reverse).reverse

/-- Pure single-pass twin-set loop over small items using dynamic density threshold
`2 * max valA valB / B`. -/
noncomputable def la17Pass {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) : List α → LAState α → LAState α
  | [], st => st
  | e :: es, st =>
    let vA' := f (insert e st.setA)
    let vB' := f (insert e st.setB)
    let gA := vA' - st.valA
    let gB := vB' - st.valB
    let thresh := 2 * max st.valA st.valB / B
    let st' :=
      if gB ≤ gA then
        if c e * thresh ≤ gA then
          { st with listA := st.listA ++ [e], setA := insert e st.setA, valA := vA' }
        else st
      else
        if c e * thresh ≤ gB then
          { st with listB := st.listB ++ [e], setB := insert e st.setB, valB := vB' }
        else st
    la17Pass f c B es st'

/-- Monadic single-pass twin-set loop making 2 oracle queries per small item. -/
noncomputable def la17PassM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B : ℝ) : List α → LAState α → m (LAState α)
  | [], st => return st
  | e :: es, st => do
    let vA' ← evalSet (insert e st.setA)
    let vB' ← evalSet (insert e st.setB)
    let gA := vA' - st.valA
    let gB := vB' - st.valB
    let thresh := 2 * max st.valA st.valB / B
    let st' :=
      if gB ≤ gA then
        if c e * thresh ≤ gA then
          { st with listA := st.listA ++ [e], setA := insert e st.setA, valA := vA' }
        else st
      else
        if c e * thresh ≤ gB then
          { st with listB := st.listB ++ [e], setB := insert e st.setB, valB := vB' }
        else st
    la17PassM evalSet c B es st'

/-- Choose the highest-value candidate among three `(set, value)` pairs. -/
noncomputable def pickBestThree {α : Type*} (s₁ : Finset α) (v₁ : ℝ)
    (s₂ : Finset α) (v₂ : ℝ) (s₃ : Finset α) (v₃ : ℝ) : Finset α × ℝ :=
  let (s₁₂, v₁₂) := if v₁ < v₂ then (s₂, v₂) else (s₁, v₁)
  if v₁₂ < v₃ then (s₃, v₃) else (s₁₂, v₁₂)

/-- Pure `17`-approximation algorithm returning both its feasible solution and the best
singleton. -/
noncomputable def la17WithBest {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) : LAOutput α :=
  match xs.eraseDups with
  | [] => ⟨∅, 0, ∅, 0⟩
  | a :: as =>
    let (eStar, vStar) := scanSingletons f a (f {a}) as
    let small := (a :: as).filter (fun e => decide (c e ≤ B / 2))
    let st := la17Pass f c B small ⟨[], ∅, 0, [], ∅, 0⟩
    let aSuf := (maxFeasibleSuffix c B st.listA).toFinset
    let bSuf := (maxFeasibleSuffix c B st.listB).toFinset
    let vASuf := f aSuf
    let vBSuf := f bSuf
    let (bestSol, bestVal) := pickBestThree {eStar} vStar aSuf vASuf bSuf vBSuf
    ⟨bestSol, bestVal, {eStar}, vStar⟩

/-- Pure `17`-approximation algorithm for non-monotone `SMK`. -/
noncomputable def la17 {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) : Finset α :=
  (la17WithBest f c B xs).sol

/-- Monadic `17`-approximation algorithm returning both solution and best singleton. -/
noncomputable def la17WithBestM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B : ℝ) (xs : List α) : m (LAOutput α) :=
  match xs.eraseDups with
  | [] => return ⟨∅, 0, ∅, 0⟩
  | a :: as => do
    let v0 ← evalSet {a}
    let (eStar, vStar) ← scanSingletonsM evalSet a v0 as
    let small := (a :: as).filter (fun e => decide (c e ≤ B / 2))
    let st ← la17PassM evalSet c B small ⟨[], ∅, 0, [], ∅, 0⟩
    let aSuf := (maxFeasibleSuffix c B st.listA).toFinset
    let bSuf := (maxFeasibleSuffix c B st.listB).toFinset
    let vASuf ← evalSet aSuf
    let vBSuf ← evalSet bSuf
    let (bestSol, bestVal) := pickBestThree {eStar} vStar aSuf vASuf bSuf vBSuf
    return ⟨bestSol, bestVal, {eStar}, vStar⟩

/-- Value-oracle query program for `la17WithBest`. -/
noncomputable def la17WithBestQuery {α : Type} [DecidableEq α]
    (xs : List α) (c : α → ℝ) (B : ℝ) : FreeM (ValueQuery α ℝ) (LAOutput α) :=
  la17WithBestM ValueQuery.ask c B xs

/-- Value-oracle query program for `la17`. -/
noncomputable def la17Query {α : Type} [DecidableEq α]
    (xs : List α) (c : α → ℝ) (B : ℝ) : FreeM (ValueQuery α ℝ) (Finset α) :=
  LAOutput.sol <$> la17WithBestQuery xs c B

/-! ## Helper lemmas for singletons and feasible suffixes -/

section BasicHelpers

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem scanSingletons_spec (f : Finset α → ℝ) (best : α) (bestVal : ℝ)
    (hbest : bestVal = f {best}) (cs : List α) :
    let res := scanSingletons f best bestVal cs
    (res.1 = best ∨ res.1 ∈ cs) ∧
      res.2 = f {res.1} ∧
      bestVal ≤ res.2 ∧
      ∀ e ∈ cs, f {e} ≤ res.2 := by
  induction cs generalizing best bestVal with
  | nil =>
    simp [scanSingletons, hbest]
  | cons a as ih =>
    dsimp only [scanSingletons]
    split_ifs with hlt
    · obtain ⟨hmem, hval, hle, hall⟩ := ih a (f {a}) rfl
      refine ⟨?_, hval, hlt.le.trans hle, ?_⟩
      · rcases hmem with h1 | h1
        · exact Or.inr (by rw [h1]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem a h1)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hle
        · exact hall e he'
    · obtain ⟨hmem, hval, hle, hall⟩ := ih best bestVal hbest
      refine ⟨?_, hval, hle, ?_⟩
      · rcases hmem with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem a h1)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact (le_of_not_gt hlt).trans hle
        · exact hall e he'

omit [DecidableEq α] in
/-- Specification of `pickBestThree`: returns one of the three inputs achieving the maximum
value. -/
theorem pickBestThree_spec (f : Finset α → ℝ) {s₁ s₂ s₃ : Finset α} {v₁ v₂ v₃ : ℝ}
    (h₁ : v₁ = f s₁) (h₂ : v₂ = f s₂) (h₃ : v₃ = f s₃) :
    let res := pickBestThree s₁ v₁ s₂ v₂ s₃ v₃
    (res.1 = s₁ ∨ res.1 = s₂ ∨ res.1 = s₃) ∧
      res.2 = f res.1 ∧ v₁ ≤ res.2 ∧ v₂ ≤ res.2 ∧ v₃ ≤ res.2 := by
  dsimp only [pickBestThree]
  split_ifs with h12 h3a h3b
  · exact ⟨Or.inr (Or.inr rfl), h₃, (h12.trans h3a).le, h3a.le, le_rfl⟩
  · exact ⟨Or.inr (Or.inl rfl), h₂, h12.le, le_rfl, le_of_not_gt h3a⟩
  · exact ⟨Or.inr (Or.inr rfl), h₃, h3b.le, (le_of_not_gt h12).trans h3b.le, le_rfl⟩
  · exact ⟨Or.inl rfl, h₁, le_rfl, le_of_not_gt h12, le_of_not_gt h3b⟩

omit [DecidableEq α] in
private theorem takeWithinBudget_spec (c : α → ℝ) (rem : ℝ) (hrem : 0 ≤ rem) (R : List α) :
    ∃ R₂ : List α,
      R = takeWithinBudget c rem R ++ R₂ ∧
      ((takeWithinBudget c rem R).map c).sum ≤ rem ∧
      (R₂ = [] ∨ ∃ a R₂', R₂ = a :: R₂' ∧ rem < c a + ((takeWithinBudget c rem R).map c).sum) := by
  induction R generalizing rem with
  | nil =>
    exact ⟨[], by simp [takeWithinBudget], by simpa [takeWithinBudget] using hrem, Or.inl rfl⟩
  | cons a as ih =>
    dsimp only [takeWithinBudget]
    split_ifs with hle
    · obtain ⟨R₂, hsplit, hsum, hmax⟩ := ih (rem - c a) (sub_nonneg.mpr hle)
      refine ⟨R₂, by simpa [List.cons_append] using congrArg (a :: ·) hsplit, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
      · rcases hmax with rfl | ⟨b, R₂', rfl, hgt⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨b, R₂', rfl, ?_⟩
          simp only [List.map_cons, List.sum_cons]
          linarith
    · refine ⟨a :: as, rfl, by simpa using hrem, Or.inr ⟨a, as, rfl, ?_⟩⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      exact lt_of_not_ge hle

private theorem list_sum_map_eq_modularSum (c : α → ℝ) {L : List α} (hnd : L.Nodup) :
    (L.map c).sum = modularSum c L.toFinset := by
  induction L with
  | nil => simp [modularSum]
  | cons a as ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, modularSum,
      Finset.sum_insert (by simpa using ha), ← modularSum, ih hnd']

private theorem maxFeasibleSuffix_spec (c : α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    {L : List α} (hnd : L.Nodup) :
    ∃ Lpre : List α,
      L = Lpre ++ maxFeasibleSuffix c B L ∧
      modularSum c (maxFeasibleSuffix c B L).toFinset ≤ B ∧
      (Lpre = [] ∨
        ∃ a ∈ Lpre, B < c a + modularSum c (maxFeasibleSuffix c B L).toFinset) := by
  obtain ⟨R₂, hsplit, hsum, hmax⟩ := takeWithinBudget_spec c B hB L.reverse
  refine ⟨R₂.reverse, ?_, ?_, ?_⟩
  · have hrev := congrArg List.reverse hsplit
    simpa [maxFeasibleSuffix, List.reverse_append] using hrev
  · have hnd_rev : L.reverse.Nodup := List.nodup_reverse.mpr hnd
    rw [hsplit] at hnd_rev
    have hnd_take : (takeWithinBudget c B L.reverse).Nodup := (List.nodup_append.mp hnd_rev).1
    have hnd_suf : (maxFeasibleSuffix c B L).Nodup := List.nodup_reverse.mpr hnd_take
    rw [← list_sum_map_eq_modularSum c hnd_suf]
    simpa [maxFeasibleSuffix, List.map_reverse, List.sum_reverse] using hsum
  · rcases hmax with rfl | ⟨a, R₂', rfl, hgt⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨a, List.mem_reverse.mpr List.mem_cons_self, ?_⟩
      have hnd_rev : L.reverse.Nodup := List.nodup_reverse.mpr hnd
      rw [hsplit] at hnd_rev
      have hnd_take : (takeWithinBudget c B L.reverse).Nodup := (List.nodup_append.mp hnd_rev).1
      have hnd_suf : (maxFeasibleSuffix c B L).Nodup := List.nodup_reverse.mpr hnd_take
      rw [← list_sum_map_eq_modularSum c hnd_suf]
      simpa [maxFeasibleSuffix, List.map_reverse, List.sum_reverse] using hgt

end BasicHelpers

/-! ## Invariant and approximation analysis of `la17` -/

section ApproxProof

variable {α : Type*} [DecidableEq α]

private structure LAInv (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ)
    (processed : Finset α) (st : LAState α) : Prop where
  nodupA : st.listA.Nodup
  nodupB : st.listB.Nodup
  setA_eq : st.setA = st.listA.toFinset
  setB_eq : st.setB = st.listB.toFinset
  valA_eq : st.valA = f st.setA
  valB_eq : st.valB = f st.setB
  disj : Disjoint st.setA st.setB
  sub_proc : st.setA ∪ st.setB ⊆ processed
  gainA_nonneg : ∀ x ∈ st.listA, 0 ≤ marginalGain f (beforeSet st.listA x) x
  gainB_nonneg : ∀ x ∈ st.listB, 0 ≤ marginalGain f (beforeSet st.listB x) x
  cmpA : ∀ x ∈ st.listA,
    ∃ bPre ⊆ st.setB, marginalGain f bPre x ≤ marginalGain f (beforeSet st.listA x) x
  cmpB : ∀ x ∈ st.listB,
    ∃ aPre ⊆ st.setA, marginalGain f aPre x ≤ marginalGain f (beforeSet st.listB x) x
  threshA : ∀ x ∈ st.listA,
    c x * (2 * f (beforeSet st.listA x) / B) ≤ marginalGain f (beforeSet st.listA x) x
  threshB : ∀ x ∈ st.listB,
    c x * (2 * f (beforeSet st.listB x) / B) ≤ marginalGain f (beforeSet st.listB x) x
  rej : ∀ x ∈ processed, x ∉ st.setA → x ∉ st.setB →
    ∃ aPre ⊆ st.setA, ∃ bPre ⊆ st.setB,
      marginalGain f aPre x ≤ c x * (2 * max st.valA st.valB / B) ∧
      marginalGain f bPre x ≤ c x * (2 * max st.valA st.valB / B)

private theorem laInv_init {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} (h0 : f ∅ = 0) :
    LAInv f c B ∅ ⟨[], ∅, 0, [], ∅, 0⟩ where
  nodupA := List.nodup_nil
  nodupB := List.nodup_nil
  setA_eq := rfl
  setB_eq := rfl
  valA_eq := h0.symm
  valB_eq := h0.symm
  disj := Finset.disjoint_empty_left ∅
  sub_proc := by simp
  gainA_nonneg := by simp
  gainB_nonneg := by simp
  cmpA := by simp
  cmpB := by simp
  threshA := by simp
  threshB := by simp
  rej := by simp

private theorem la17Pass_inv
    {f : Finset α → ℝ} (hnonneg : ∀ S, 0 ≤ f S)
    {c : α → ℝ} {B : ℝ} (hB : 0 < B)
    (es : List α) (processed : Finset α) (st : LAState α)
    (hes_nd : es.Nodup) (hdisj_proc : Disjoint es.toFinset processed)
    (hc_proc : ∀ x ∈ processed, 0 < c x) (hc_es : ∀ x ∈ es, 0 < c x)
    (hinv : LAInv f c B processed st) :
    LAInv f c B (processed ∪ es.toFinset) (la17Pass f c B es st) := by
  induction es generalizing processed st with
  | nil =>
    simpa [la17Pass] using hinv
  | cons e es ih =>
    obtain ⟨he_es, hes_nd'⟩ := List.nodup_cons.mp hes_nd
    have he_proc : e ∉ processed :=
      Finset.disjoint_left.mp hdisj_proc (List.mem_toFinset.mpr List.mem_cons_self)
    have hdisj' : Disjoint es.toFinset (insert e processed) := by
      refine Finset.disjoint_right.mpr fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hx_proc
      · simpa using he_es
      · intro hxes
        exact Finset.disjoint_left.mp hdisj_proc
          (List.mem_toFinset.mpr (List.mem_cons_of_mem e (List.mem_toFinset.mp hxes))) hx_proc
    have hce : 0 < c e := hc_es e List.mem_cons_self
    have hc_es' : ∀ x ∈ es, 0 < c x := fun x hx => hc_es x (List.mem_cons_of_mem e hx)
    have hc_proc' : ∀ x ∈ insert e processed, 0 < c x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hce
      · exact hc_proc x hx'
    have hU : processed ∪ (e :: es).toFinset = insert e processed ∪ es.toFinset := by
      ext x; simp
    rw [hU]
    dsimp only [la17Pass]
    have heA : e ∉ st.setA := fun h => he_proc (hinv.sub_proc (Finset.mem_union_left _ h))
    have heB : e ∉ st.setB := fun h => he_proc (hinv.sub_proc (Finset.mem_union_right _ h))
    have he_listA : e ∉ st.listA := by rwa [← List.mem_toFinset, ← hinv.setA_eq]
    have he_listB : e ∉ st.listB := by rwa [← List.mem_toFinset, ← hinv.setB_eq]
    have hvA_nonneg : 0 ≤ st.valA := hinv.valA_eq ▸ hnonneg st.setA
    have hvB_nonneg : 0 ≤ st.valB := hinv.valB_eq ▸ hnonneg st.setB
    have hthresh_nonneg : 0 ≤ 2 * max st.valA st.valB / B := by
      have hm : 0 ≤ max st.valA st.valB := le_max_of_le_left hvA_nonneg
      positivity
    have hgA_eq : f (insert e st.setA) - st.valA = marginalGain f st.setA e := by
      rw [hinv.valA_eq, marginalGain]
    have hgB_eq : f (insert e st.setB) - st.valB = marginalGain f st.setB e := by
      rw [hinv.valB_eq, marginalGain]
    refine ih (insert e processed) _ hes_nd' hdisj' hc_proc' hc_es' ?_
    split_ifs with hcmp haccA haccB
    · -- Added to A
      have hvalA_le : st.valA ≤ f (insert e st.setA) := by
        have : 0 ≤ c e * (2 * max st.valA st.valB / B) := mul_nonneg hce.le hthresh_nonneg
        linarith
      have hmax_le : max st.valA st.valB ≤ max (f (insert e st.setA)) st.valB :=
        max_le_max_right _ hvalA_le
      refine
        { nodupA := List.nodup_append.mpr
            ⟨hinv.nodupA, List.nodup_singleton e, fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact he_listA hx⟩
          nodupB := hinv.nodupB
          setA_eq := by simp [hinv.setA_eq]
          setB_eq := hinv.setB_eq
          valA_eq := rfl
          valB_eq := hinv.valB_eq
          disj := Finset.disjoint_insert_left.mpr ⟨heB, hinv.disj⟩
          sub_proc := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxA | hxB
            · rcases Finset.mem_insert.mp hxA with rfl | hxA'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hinv.sub_proc (Finset.mem_union_left _ hxA'))
            · exact Finset.mem_insert_of_mem (hinv.sub_proc (Finset.mem_union_right _ hxB))
          gainA_nonneg := by
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · rw [beforeSet_append_left hx']; exact hinv.gainA_nonneg x hx'
            · rw [List.mem_singleton.mp hx', beforeSet_append_right he_listA,
                beforeSet_cons_eq, Finset.union_empty, ← hinv.setA_eq, ← hgA_eq]
              exact (mul_nonneg hce.le hthresh_nonneg).trans haccA
          gainB_nonneg := hinv.gainB_nonneg
          cmpA := by
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · rw [beforeSet_append_left hx']; exact hinv.cmpA x hx'
            · rw [List.mem_singleton.mp hx', beforeSet_append_right he_listA,
                beforeSet_cons_eq, Finset.union_empty, ← hinv.setA_eq]
              exact ⟨st.setB, Finset.Subset.refl _, by rw [← hgA_eq, ← hgB_eq]; exact hcmp⟩
          cmpB := fun x hx =>
            let ⟨aPre, haSub, hle⟩ := hinv.cmpB x hx
            ⟨aPre, haSub.trans (Finset.subset_insert e st.setA), hle⟩
          threshA := by
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · rw [beforeSet_append_left hx']; exact hinv.threshA x hx'
            · rw [List.mem_singleton.mp hx', beforeSet_append_right he_listA,
                beforeSet_cons_eq, Finset.union_empty, ← hinv.setA_eq, ← hgA_eq]
              have hle : c e * (2 * f st.setA / B) ≤ c e * (2 * max st.valA st.valB / B) := by
                rw [← hinv.valA_eq]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by linarith [le_max_left st.valA st.valB]) hB.le)
                  hce.le
              exact hle.trans haccA
          threshB := hinv.threshB
          rej := by
            intro x hx hxA hxB
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (hxA (Finset.mem_insert_self _ _)).elim
            · have hxA' : x ∉ st.setA := fun h => hxA (Finset.mem_insert_of_mem h)
              obtain ⟨aPre, haSub, bPre, hbSub, hleA, hleB⟩ := hinv.rej x hx' hxA' hxB
              have hcx := (hc_proc x hx').le
              have hmono : c x * (2 * max st.valA st.valB / B) ≤
                  c x * (2 * max (f (insert e st.setA)) st.valB / B) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by linarith) hB.le) hcx
              exact ⟨aPre, haSub.trans (Finset.subset_insert _ _), bPre, hbSub,
                hleA.trans hmono, hleB.trans hmono⟩ }
    · -- Rejected (gB ≤ gA < c e * thresh)
      refine
        { nodupA := hinv.nodupA
          nodupB := hinv.nodupB
          setA_eq := hinv.setA_eq
          setB_eq := hinv.setB_eq
          valA_eq := hinv.valA_eq
          valB_eq := hinv.valB_eq
          disj := hinv.disj
          sub_proc := hinv.sub_proc.trans (Finset.subset_insert e processed)
          gainA_nonneg := hinv.gainA_nonneg
          gainB_nonneg := hinv.gainB_nonneg
          cmpA := hinv.cmpA
          cmpB := hinv.cmpB
          threshA := hinv.threshA
          threshB := hinv.threshB
          rej := by
            intro x hx hxA hxB
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · refine ⟨st.setA, Finset.Subset.refl _, st.setB, Finset.Subset.refl _, ?_, ?_⟩
              · rw [← hgA_eq]; exact le_of_not_ge haccA
              · rw [← hgB_eq]; exact hcmp.trans (le_of_not_ge haccA)
            · exact hinv.rej x hx' hxA hxB }
    · -- Added to B
      have hvalB_le : st.valB ≤ f (insert e st.setB) := by
        have : 0 ≤ c e * (2 * max st.valA st.valB / B) := mul_nonneg hce.le hthresh_nonneg
        linarith
      have hmax_le : max st.valA st.valB ≤ max st.valA (f (insert e st.setB)) :=
        max_le_max_left _ hvalB_le
      refine
        { nodupA := hinv.nodupA
          nodupB := List.nodup_append.mpr
            ⟨hinv.nodupB, List.nodup_singleton e, fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact he_listB hx⟩
          setA_eq := hinv.setA_eq
          setB_eq := by simp [hinv.setB_eq]
          valA_eq := hinv.valA_eq
          valB_eq := rfl
          disj := Finset.disjoint_insert_right.mpr ⟨heA, hinv.disj⟩
          sub_proc := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxA | hxB
            · exact Finset.mem_insert_of_mem (hinv.sub_proc (Finset.mem_union_left _ hxA))
            · rcases Finset.mem_insert.mp hxB with rfl | hxB'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hinv.sub_proc (Finset.mem_union_right _ hxB'))
          gainA_nonneg := hinv.gainA_nonneg
          gainB_nonneg := by
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · rw [beforeSet_append_left hx']; exact hinv.gainB_nonneg x hx'
            · rw [List.mem_singleton.mp hx', beforeSet_append_right he_listB,
                beforeSet_cons_eq, Finset.union_empty, ← hinv.setB_eq, ← hgB_eq]
              exact (mul_nonneg hce.le hthresh_nonneg).trans haccB
          cmpA := fun x hx =>
            let ⟨bPre, hbSub, hle⟩ := hinv.cmpA x hx
            ⟨bPre, hbSub.trans (Finset.subset_insert e st.setB), hle⟩
          cmpB := by
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · rw [beforeSet_append_left hx']; exact hinv.cmpB x hx'
            · rw [List.mem_singleton.mp hx', beforeSet_append_right he_listB,
                beforeSet_cons_eq, Finset.union_empty, ← hinv.setB_eq]
              exact ⟨st.setA, Finset.Subset.refl _,
                by rw [← hgA_eq, ← hgB_eq]; exact le_of_not_ge hcmp⟩
          threshA := hinv.threshA
          threshB := by
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · rw [beforeSet_append_left hx']; exact hinv.threshB x hx'
            · rw [List.mem_singleton.mp hx', beforeSet_append_right he_listB,
                beforeSet_cons_eq, Finset.union_empty, ← hinv.setB_eq, ← hgB_eq]
              have hle : c e * (2 * f st.setB / B) ≤ c e * (2 * max st.valA st.valB / B) := by
                rw [← hinv.valB_eq]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by linarith [le_max_right st.valA st.valB]) hB.le)
                  hce.le
              exact hle.trans haccB
          rej := by
            intro x hx hxA hxB
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (hxB (Finset.mem_insert_self _ _)).elim
            · have hxB' : x ∉ st.setB := fun h => hxB (Finset.mem_insert_of_mem h)
              obtain ⟨aPre, haSub, bPre, hbSub, hleA, hleB⟩ := hinv.rej x hx' hxA hxB'
              have hcx := (hc_proc x hx').le
              have hmono : c x * (2 * max st.valA st.valB / B) ≤
                  c x * (2 * max st.valA (f (insert e st.setB)) / B) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by linarith) hB.le) hcx
              exact ⟨aPre, haSub, bPre, hbSub.trans (Finset.subset_insert _ _),
                hleA.trans hmono, hleB.trans hmono⟩ }
    · -- Rejected (gA < gB < c e * thresh)
      refine
        { nodupA := hinv.nodupA
          nodupB := hinv.nodupB
          setA_eq := hinv.setA_eq
          setB_eq := hinv.setB_eq
          valA_eq := hinv.valA_eq
          valB_eq := hinv.valB_eq
          disj := hinv.disj
          sub_proc := hinv.sub_proc.trans (Finset.subset_insert e processed)
          gainA_nonneg := hinv.gainA_nonneg
          gainB_nonneg := hinv.gainB_nonneg
          cmpA := hinv.cmpA
          cmpB := hinv.cmpB
          threshA := hinv.threshA
          threshB := hinv.threshB
          rej := by
            intro x hx hxA hxB
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · refine ⟨st.setA, Finset.Subset.refl _, st.setB, Finset.Subset.refl _, ?_, ?_⟩
              · rw [← hgA_eq]; exact (le_of_not_ge hcmp).trans (le_of_not_ge haccB)
              · rw [← hgB_eq]; exact le_of_not_ge haccB
            · exact hinv.rej x hx' hxA hxB }

/-- Bounding `f L.toFinset ≤ 2 * f (maxFeasibleSuffix c B L).toFinset` when every item in `L`
has cost `≤ B / 2` and satisfies the dynamic threshold condition. -/
private theorem full_le_two_mul_suffix
    {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {c : α → ℝ} {B : ℝ} (hB : 0 < B)
    {L : List α} (hnd : L.Nodup)
    (hsmall : ∀ e ∈ L, c e ≤ B / 2)
    (hc_pos : ∀ e ∈ L, 0 < c e)
    (hgain : ∀ e ∈ L, 0 ≤ marginalGain f (beforeSet L e) e)
    (hthresh : ∀ e ∈ L, c e * (2 * f (beforeSet L e) / B) ≤ marginalGain f (beforeSet L e) e) :
    f L.toFinset ≤ 2 * f (maxFeasibleSuffix c B L).toFinset := by
  obtain ⟨Lpre, hsplit, _, hmax⟩ := maxFeasibleSuffix_spec c hB.le hnd
  set Lsuf := maxFeasibleSuffix c B L
  rcases hmax with rfl | ⟨a, ha_pre, hcost_gt⟩
  · simp only [List.nil_append] at hsplit
    rw [← hsplit]
    have hnonneg_L : 0 ≤ f L.toFinset := by
      rw [← sum_marginalGain_beforeSet_eq f h0 hnd]
      exact Finset.sum_nonneg fun e he => hgain e (List.mem_toFinset.mp he)
    linarith
  · have hca : c a ≤ B / 2 := hsmall a (hsplit ▸ List.mem_append_left _ ha_pre)
    have hsuf_cost : B / 2 < modularSum c Lsuf.toFinset := by linarith
    have hnd_app : (Lpre ++ Lsuf).Nodup := hsplit ▸ hnd
    obtain ⟨hnd_pre, hnd_suf, hdisj_list⟩ := List.nodup_append.mp hnd_app
    have hdisj_fin : Disjoint Lpre.toFinset Lsuf.toFinset := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hdisj_list x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
    have hpre_val_nonneg : 0 ≤ f Lpre.toFinset := by
      have htake : L.take Lpre.length = Lpre := by
        rw [hsplit, List.take_left]
      have hmono := prefix_value_mono f hnd hgain (Nat.zero_le Lpre.length)
      simpa [htake, h0] using hmono
    -- Telescoping lower bound along `Lsuf`
    have hdiff_eq : f L.toFinset - f Lpre.toFinset =
        ∑ e ∈ Lsuf.toFinset, marginalGain f (beforeSet L e) e := by
      have h1 := sum_marginalGain_beforeSet_eq_listMarginalSum f Lpre.toFinset hnd_suf
      rw [listMarginalSum_eq_sub, ← List.toFinset_append, ← hsplit] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_not_pre : e ∉ Lpre := fun hp =>
        Finset.disjoint_left.mp hdisj_fin (List.mem_toFinset.mpr hp) he
      rw [hsplit, beforeSet_append_right he_not_pre]
    have hterm_ge : ∀ e ∈ Lsuf.toFinset,
        c e * (2 * f Lpre.toFinset / B) ≤ marginalGain f (beforeSet L e) e := by
      intro e he
      have he_L : e ∈ L := hsplit ▸ List.mem_append_right _ (List.mem_toFinset.mp he)
      have he_not_pre : e ∉ Lpre := fun hp =>
        Finset.disjoint_left.mp hdisj_fin (List.mem_toFinset.mpr hp) he
      have hpre_le_bef : f Lpre.toFinset ≤ f (beforeSet L e) := by
        have hbef : beforeSet L e = Lpre.toFinset ∪ beforeSet Lsuf e := by
          rw [hsplit, beforeSet_append_right he_not_pre]
        have hk : ∃ k, Lpre.length ≤ k ∧ (L.take k).toFinset = beforeSet L e := by
          let tw := Lsuf.takeWhile (· != e)
          refine ⟨Lpre.length + tw.length, Nat.le_add_right _ _, ?_⟩
          have htw_pre : ∃ t', Lsuf = tw ++ t' := ⟨Lsuf.dropWhile (· != e),
            (List.takeWhile_append_dropWhile (p := (· != e)) (l := Lsuf)).symm⟩
          rcases htw_pre with ⟨t', ht'⟩
          have htake_eq : L.take (Lpre.length + tw.length) = Lpre ++ tw := by
            rw [hsplit, ht', ← List.append_assoc, List.take_left']
            simp
          rw [htake_eq, List.toFinset_append, hbef, beforeSet_eq_toFinset_takeWhile]
        obtain ⟨k, hk_ge, hk_eq⟩ := hk
        have htake_pre : L.take Lpre.length = Lpre := by rw [hsplit, List.take_left]
        have hmono := prefix_value_mono f hnd hgain hk_ge
        rwa [htake_pre, hk_eq] at hmono
      have h1 : c e * (2 * f Lpre.toFinset / B) ≤ c e * (2 * f (beforeSet L e) / B) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith) hB.le) (hc_pos e he_L).le
      exact h1.trans (hthresh e he_L)
    have hsum_ge : modularSum c Lsuf.toFinset * (2 * f Lpre.toFinset / B) ≤
        f L.toFinset - f Lpre.toFinset := by
      rw [hdiff_eq, modularSum, Finset.sum_mul]
      exact Finset.sum_le_sum hterm_ge
    have hpre_le_diff : f Lpre.toFinset ≤ f L.toFinset - f Lpre.toFinset := by
      have hmul : (B / 2) * (2 * f Lpre.toFinset / B) ≤
          modularSum c Lsuf.toFinset * (2 * f Lpre.toFinset / B) :=
        mul_le_mul_of_nonneg_right hsuf_cost.le (by positivity)
      have hsimp : (B / 2) * (2 * f Lpre.toFinset / B) = f Lpre.toFinset := by
        field_simp [hB.ne']
      linarith
    have hdiff_le_suf : f L.toFinset - f Lpre.toFinset ≤ f Lsuf.toFinset := by
      have hU : L.toFinset = Lpre.toFinset ∪ Lsuf.toFinset := by
        rw [hsplit, List.toFinset_append]
      rw [hU]
      exact sub_le_of_disjoint hf h0 hdisj_fin
    linarith

/-- Correctness bundle for `la17WithBest`: feasibility, cached values, singleton optimality,
and `17`-approximation guarantee. -/
theorem la17WithBest_spec
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B : ℝ} (hB : 0 < B) (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B) :
    let out := la17WithBest f c B xs
    IsFeasible xs.toFinset c B out.sol ∧
      out.solVal = f out.sol ∧
      IsFeasible xs.toFinset c B out.bestSingle ∧
      out.bestSingleVal = f out.bestSingle ∧
      (∀ e ∈ xs.toFinset, f {e} ≤ out.bestSingleVal) ∧
      out.bestSingleVal ≤ out.solVal ∧
      ∀ O : Finset α, IsFeasible xs.toFinset c B O → f O ≤ 17 * out.solVal := by
  dsimp only [la17WithBest]
  cases hu : xs.eraseDups with
  | nil =>
    have hV : xs.toFinset = ∅ := by
      rw [← List.toFinset_eraseDups, hu, List.toFinset_nil]
    refine ⟨isFeasible_empty _ _ hB.le, h0.symm, isFeasible_empty _ _ hB.le, h0.symm,
      by simp [hV], le_rfl, ?_⟩
    intro O hO
    have hO_eq : O = ∅ := Finset.subset_empty.mp (hV ▸ hO.subset)
    simp [hO_eq, h0]
  | cons a as =>
    have hV_eq : xs.toFinset = (a :: as).toFinset := by
      rw [← List.toFinset_eraseDups, hu]
    have hu_nd : (a :: as).Nodup := hu ▸ List.nodup_eraseDups xs
    set singRes := scanSingletons f a (f {a}) as
    obtain ⟨heStar_mem, hvStar_eq, ha_le_vStar, has_le_vStar⟩ :=
      scanSingletons_spec f a (f {a}) rfl as
    have heStar_in_V : singRes.1 ∈ xs.toFinset := by
      rw [hV_eq, List.mem_toFinset]
      rcases heStar_mem with h1 | h1
      · exact h1 ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem a h1
    have hbest_feas : IsFeasible xs.toFinset c B {singRes.1} :=
      isFeasible_singleton heStar_in_V (hc_le singRes.1 heStar_in_V)
    have hall_sing : ∀ e ∈ xs.toFinset, f {e} ≤ singRes.2 := by
      intro e he
      rw [hV_eq, List.mem_toFinset] at he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ha_le_vStar
      · exact has_le_vStar e he'
    set small := (a :: as).filter (fun e => decide (c e ≤ B / 2))
    have hsmall_nd : small.Nodup := hu_nd.filter _
    have hsmall_sub : small.toFinset ⊆ xs.toFinset := by
      intro e he
      rw [hV_eq, List.mem_toFinset]
      exact (List.mem_filter.mp (List.mem_toFinset.mp he)).1
    have hsmall_pos : ∀ e ∈ small, 0 < c e :=
      fun e he => hc_pos e (hsmall_sub (List.mem_toFinset.mpr he))
    have hsmall_half : ∀ e ∈ small, c e ≤ B / 2 :=
      fun e he => of_decide_eq_true (List.mem_filter.mp he).2
    set st := la17Pass f c B small ⟨[], ∅, 0, [], ∅, 0⟩
    have hinv : LAInv f c B small.toFinset st := by
      simpa using la17Pass_inv hnonneg hB small ∅ ⟨[], ∅, 0, [], ∅, 0⟩
        hsmall_nd (Finset.disjoint_empty_right _) (by simp) hsmall_pos (laInv_init h0)
    set aSuf := (maxFeasibleSuffix c B st.listA).toFinset
    set bSuf := (maxFeasibleSuffix c B st.listB).toFinset
    obtain ⟨_, ha_split, ha_cost, _⟩ := maxFeasibleSuffix_spec c hB.le hinv.nodupA
    obtain ⟨_, hb_split, hb_cost, _⟩ := maxFeasibleSuffix_spec c hB.le hinv.nodupB
    have haSuf_feas : IsFeasible xs.toFinset c B aSuf := by
      refine IsFeasible.mk ?_ ha_cost
      intro x hx
      have hxA : x ∈ st.setA := by
        rw [hinv.setA_eq, List.mem_toFinset, ha_split]
        exact List.mem_append_right _ (List.mem_toFinset.mp hx)
      exact hsmall_sub (hinv.sub_proc (Finset.mem_union_left _ hxA))
    have hbSuf_feas : IsFeasible xs.toFinset c B bSuf := by
      refine IsFeasible.mk ?_ hb_cost
      intro x hx
      have hxB : x ∈ st.setB := by
        rw [hinv.setB_eq, List.mem_toFinset, hb_split]
        exact List.mem_append_right _ (List.mem_toFinset.mp hx)
      exact hsmall_sub (hinv.sub_proc (Finset.mem_union_right _ hxB))
    set best := pickBestThree {singRes.1} singRes.2 aSuf (f aSuf) bSuf (f bSuf)
    obtain ⟨hbest_cases, hbest_val, hsing_le, haSuf_le, hbSuf_le⟩ :=
      pickBestThree_spec f hvStar_eq rfl rfl
    have hsol_feas : IsFeasible xs.toFinset c B best.1 := by
      rcases hbest_cases with h | h | h
      · exact h ▸ hbest_feas
      · exact h ▸ haSuf_feas
      · exact h ▸ hbSuf_feas
    refine ⟨hsol_feas, hbest_val, hbest_feas, hvStar_eq, hall_sing, hsing_le, ?_⟩
    -- 17-approximation proof for any feasible `O`
    intro O hO
    set Osmall := O.filter (fun e => c e ≤ B / 2)
    set Obig := O.filter (fun e => ¬ c e ≤ B / 2)
    have hO_split : O = Osmall ∪ Obig := by
      ext e
      simp only [Osmall, Obig, Finset.mem_union, Finset.mem_filter]
      by_cases h : c e ≤ B / 2 <;> simp [h]
    have hOsmall_sub : Osmall ⊆ small.toFinset := by
      intro e he
      obtain ⟨heO, hce⟩ := Finset.mem_filter.mp he
      have heV : e ∈ a :: as := List.mem_toFinset.mp (hV_eq ▸ hO.subset heO)
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨heV, decide_eq_true hce⟩)
    have hOsmall_cost : modularSum c Osmall ≤ B :=
      (modularSum_le_of_subset (Finset.filter_subset _ O)
        fun e he => (hc_pos e (hO.subset he)).le).trans hO.cost_le
    -- Step 1: `f Osmall ≤ 8 * max st.valA st.valB`
    set M := max st.valA st.valB
    have hM_nonneg : 0 ≤ M := le_max_of_le_left (hinv.valA_eq ▸ hnonneg st.setA)
    have hboundA : f (Osmall ∪ st.setA) ≤ 4 * M := by
      have h1 := hf.sub_le_sum_marginalGain_sdiff st.setA Osmall
      rw [Finset.union_comm] at h1
      have hpart : Osmall \ st.setA =
          (Osmall ∩ st.setB) ∪ (Osmall \ (st.setA ∪ st.setB)) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨heO, heA⟩
          by_cases heB : e ∈ st.setB
          · exact Or.inl ⟨heO, heB⟩
          · exact Or.inr ⟨heO, fun h => h.elim heA heB⟩
        · rintro (⟨heO, heB⟩ | ⟨heO, heAB⟩)
          · exact ⟨heO, fun heA => Finset.disjoint_left.mp hinv.disj heA heB⟩
          · exact ⟨heO, fun heA => heAB (Or.inl heA)⟩
      have hdisj_part : Disjoint (Osmall ∩ st.setB) (Osmall \ (st.setA ∪ st.setB)) := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
      rw [hpart, Finset.sum_union hdisj_part] at h1
      have hsumB : ∑ e ∈ Osmall ∩ st.setB, marginalGain f st.setA e ≤ f st.setB := by
        have hterm : ∀ e ∈ Osmall ∩ st.setB,
            marginalGain f st.setA e ≤ marginalGain f (beforeSet st.listB e) e := by
          intro e he
          have heB : e ∈ st.setB := (Finset.mem_inter.mp he).2
          have heA' : e ∉ st.setA := fun h => Finset.disjoint_left.mp hinv.disj h heB
          obtain ⟨aPre, haSub, hle⟩ := hinv.cmpB e (List.mem_toFinset.mp (hinv.setB_eq ▸ heB))
          exact (hf.marginalGain_le e haSub heA').trans hle
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [hinv.setB_eq]
        exact sum_marginalGain_beforeSet_subset_le f h0 hinv.nodupB hinv.gainB_nonneg
          (hinv.setB_eq ▸ Finset.inter_subset_right)
      have hsumRej : ∑ e ∈ Osmall \ (st.setA ∪ st.setB), marginalGain f st.setA e ≤ 2 * M := by
        have hterm : ∀ e ∈ Osmall \ (st.setA ∪ st.setB),
            marginalGain f st.setA e ≤ c e * (2 * M / B) := by
          intro e he
          obtain ⟨heO, heAB⟩ := Finset.mem_sdiff.mp he
          have heA' : e ∉ st.setA := fun h => heAB (Finset.mem_union_left _ h)
          have heB' : e ∉ st.setB := fun h => heAB (Finset.mem_union_right _ h)
          obtain ⟨aPre, haSub, _, _, hleA, _⟩ := hinv.rej e (hOsmall_sub heO) heA' heB'
          exact (hf.marginalGain_le e haSub heA').trans hleA
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul]
        have hcost_sub : modularSum c (Osmall \ (st.setA ∪ st.setB)) ≤ B :=
          (modularSum_le_of_subset Finset.sdiff_subset fun e he =>
            (hc_pos e (hO.subset (Finset.filter_subset _ O he))).le).trans hOsmall_cost
        have hmul : modularSum c (Osmall \ (st.setA ∪ st.setB)) * (2 * M / B) ≤
            B * (2 * M / B) :=
          mul_le_mul_of_nonneg_right hcost_sub (by positivity)
        have hcancel : B * (2 * M / B) = 2 * M := by field_simp [hB.ne']
        exact hmul.trans hcancel.le
      have hA_le : f st.setA ≤ M := hinv.valA_eq ▸ le_max_left _ _
      have hB_le : f st.setB ≤ M := hinv.valB_eq ▸ le_max_right _ _
      linarith
    have hboundB : f (Osmall ∪ st.setB) ≤ 4 * M := by
      have h1 := hf.sub_le_sum_marginalGain_sdiff st.setB Osmall
      rw [Finset.union_comm] at h1
      have hpart : Osmall \ st.setB =
          (Osmall ∩ st.setA) ∪ (Osmall \ (st.setA ∪ st.setB)) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨heO, heB⟩
          by_cases heA : e ∈ st.setA
          · exact Or.inl ⟨heO, heA⟩
          · exact Or.inr ⟨heO, fun h => h.elim heA heB⟩
        · rintro (⟨heO, heA⟩ | ⟨heO, heAB⟩)
          · exact ⟨heO, fun heB => Finset.disjoint_left.mp hinv.disj heA heB⟩
          · exact ⟨heO, fun heB => heAB (Or.inr heB)⟩
      have hdisj_part : Disjoint (Osmall ∩ st.setA) (Osmall \ (st.setA ∪ st.setB)) := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h1).2)
      rw [hpart, Finset.sum_union hdisj_part] at h1
      have hsumA : ∑ e ∈ Osmall ∩ st.setA, marginalGain f st.setB e ≤ f st.setA := by
        have hterm : ∀ e ∈ Osmall ∩ st.setA,
            marginalGain f st.setB e ≤ marginalGain f (beforeSet st.listA e) e := by
          intro e he
          have heA : e ∈ st.setA := (Finset.mem_inter.mp he).2
          have heB' : e ∉ st.setB := fun h => Finset.disjoint_left.mp hinv.disj heA h
          obtain ⟨bPre, hbSub, hle⟩ := hinv.cmpA e (List.mem_toFinset.mp (hinv.setA_eq ▸ heA))
          exact (hf.marginalGain_le e hbSub heB').trans hle
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [hinv.setA_eq]
        exact sum_marginalGain_beforeSet_subset_le f h0 hinv.nodupA hinv.gainA_nonneg
          (hinv.setA_eq ▸ Finset.inter_subset_right)
      have hsumRej : ∑ e ∈ Osmall \ (st.setA ∪ st.setB), marginalGain f st.setB e ≤ 2 * M := by
        have hterm : ∀ e ∈ Osmall \ (st.setA ∪ st.setB),
            marginalGain f st.setB e ≤ c e * (2 * M / B) := by
          intro e he
          obtain ⟨heO, heAB⟩ := Finset.mem_sdiff.mp he
          have heA' : e ∉ st.setA := fun h => heAB (Finset.mem_union_left _ h)
          have heB' : e ∉ st.setB := fun h => heAB (Finset.mem_union_right _ h)
          obtain ⟨_, _, bPre, hbSub, _, hleB⟩ := hinv.rej e (hOsmall_sub heO) heA' heB'
          exact (hf.marginalGain_le e hbSub heB').trans hleB
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul]
        have hcost_sub : modularSum c (Osmall \ (st.setA ∪ st.setB)) ≤ B :=
          (modularSum_le_of_subset Finset.sdiff_subset fun e he =>
            (hc_pos e (hO.subset (Finset.filter_subset _ O he))).le).trans hOsmall_cost
        have hmul : modularSum c (Osmall \ (st.setA ∪ st.setB)) * (2 * M / B) ≤
            B * (2 * M / B) :=
          mul_le_mul_of_nonneg_right hcost_sub (by positivity)
        have hcancel : B * (2 * M / B) = 2 * M := by field_simp [hB.ne']
        exact hmul.trans hcancel.le
      have hA_le : f st.setA ≤ M := hinv.valA_eq ▸ le_max_left _ _
      have hB_le : f st.setB ≤ M := hinv.valB_eq ▸ le_max_right _ _
      linarith
    have hOsmall_le : f Osmall ≤ 8 * M := by
      have hdisj_bound := le_union_add_union_of_disjoint hf hnonneg Osmall st.setA st.setB hinv.disj
      linarith
    -- Step 2: `M ≤ 2 * best.2`
    have hM_le : M ≤ 2 * best.2 := by
      have hA_in_small : ∀ e ∈ st.listA, e ∈ small := fun e he =>
        List.mem_toFinset.mp (hinv.sub_proc (Finset.mem_union_left _
          (hinv.setA_eq ▸ List.mem_toFinset.mpr he)))
      have hB_in_small : ∀ e ∈ st.listB, e ∈ small := fun e he =>
        List.mem_toFinset.mp (hinv.sub_proc (Finset.mem_union_right _
          (hinv.setB_eq ▸ List.mem_toFinset.mpr he)))
      have hA_suf_bound : st.valA ≤ 2 * best.2 := by
        rw [hinv.valA_eq, hinv.setA_eq]
        exact (full_le_two_mul_suffix hf h0 hB hinv.nodupA
          (fun e he => hsmall_half e (hA_in_small e he))
          (fun e he => hsmall_pos e (hA_in_small e he))
          hinv.gainA_nonneg hinv.threshA).trans (by linarith)
      have hB_suf_bound : st.valB ≤ 2 * best.2 := by
        rw [hinv.valB_eq, hinv.setB_eq]
        exact (full_le_two_mul_suffix hf h0 hB hinv.nodupB
          (fun e he => hsmall_half e (hB_in_small e he))
          (fun e he => hsmall_pos e (hB_in_small e he))
          hinv.gainB_nonneg hinv.threshB).trans (by linarith)
      exact max_le hA_suf_bound hB_suf_bound
    -- Step 3: at most one big element in `Obig`
    have hObig_le : f Obig ≤ best.2 := by
      by_cases hne : Obig.Nonempty
      · obtain ⟨o, ho⟩ := hne
        have hObig_eq : Obig = {o} := by
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx => ?_, fun h => h ▸ ho⟩
          by_contra hne_xo
          have hpair : ({o, x} : Finset α) ⊆ O := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact (Finset.mem_filter.mp ho).1
            · exact (Finset.mem_filter.mp (Finset.mem_singleton.mp hy' ▸ hx)).1
          have hcost_pair : modularSum c {o, x} ≤ B :=
            (modularSum_le_of_subset hpair
              fun y hy => (hc_pos y (hO.subset hy)).le).trans hO.cost_le
          have hsum_pair : modularSum c {o, x} = c o + c x := by
            rw [modularSum, Finset.sum_pair (Ne.symm hne_xo)]
          have hco : B / 2 < c o := lt_of_not_ge (Finset.mem_filter.mp ho).2
          have hcx : B / 2 < c x := lt_of_not_ge (Finset.mem_filter.mp hx).2
          linarith
        rw [hObig_eq]
        exact (hall_sing o (hO.subset (Finset.mem_filter.mp ho).1)).trans hsing_le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, h0]
        exact (hnonneg best.1).trans_eq hbest_val.symm
    have hO_le : f O ≤ f Osmall + f Obig := by
      rw [hO_split]
      exact union_le_add hf hnonneg Osmall Obig
    linarith

/-- Feasibility of `la17 f c B xs`. -/
theorem la17_feasible
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B : ℝ} (hB : 0 < B) (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B) :
    IsFeasible xs.toFinset c B (la17 f c B xs) :=
  (la17WithBest_spec hf hnonneg h0 hB xs hc_pos hc_le).1

/-- `17`-approximation guarantee for `la17` on non-monotone `SMK`. -/
theorem la17_approx
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B : ℝ} (hB : 0 < B) (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B)
    {O : Finset α} (hO : IsFeasible xs.toFinset c B O) :
    f O ≤ 17 * f (la17 f c B xs) := by
  have hspec := la17WithBest_spec hf hnonneg h0 hB xs hc_pos hc_le
  have h1 := hspec.2.2.2.2.2.2 O hO
  simpa [la17, hspec.2.1] using h1

/-- `19`-approximation corollary of `la17_approx`, matching the Step-1 specification of `\EDL`
(`main.tex:209,220`). -/
theorem la17_approx_nineteen
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B : ℝ} (hB : 0 < B) (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B)
    {O : Finset α} (hO : IsFeasible xs.toFinset c B O) :
    f O ≤ 19 * f (la17 f c B xs) := by
  have h17 := la17_approx hf hnonneg h0 hB xs hc_pos hc_le hO
  have hnn := hnonneg (la17 f c B xs)
  linarith

end ApproxProof

/-! ## Oracle evaluation and linear query complexity -/

section QueryComplexity

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
private theorem eval_scanSingletonsM
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (best : α) (bestVal : ℝ) (cs : List α) :
    (scanSingletonsM ValueQuery.ask best bestVal cs).eval oracle =
      scanSingletons (fun S => oracle (.value S)) best bestVal cs := by
  induction cs generalizing best bestVal with
  | nil => simp [scanSingletonsM, scanSingletons]
  | cons a as ih =>
    simp only [scanSingletonsM, scanSingletons, FreeM.eval_bind, ValueQuery.eval_ask]
    by_cases h : bestVal < oracle (.value {a}) <;> simp only [h, ↓reduceIte] <;> exact ih _ _

omit [DecidableEq α] in
private theorem countQueries_scanSingletonsM
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (best : α) (bestVal : ℝ) (cs : List α) :
    (scanSingletonsM ValueQuery.ask best bestVal cs).countQueries oracle = cs.length := by
  induction cs generalizing best bestVal with
  | nil => simp [scanSingletonsM]
  | cons a as ih =>
    simp only [scanSingletonsM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask]
    by_cases h : bestVal < oracle (.value {a}) <;> simp [h, ih, Nat.add_comm]

private theorem eval_la17PassM
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (es : List α) (st : LAState α) :
    (la17PassM ValueQuery.ask c B es st).eval oracle =
      la17Pass (fun S => oracle (.value S)) c B es st := by
  induction es generalizing st with
  | nil => simp [la17PassM, la17Pass]
  | cons e es ih =>
    simp only [la17PassM, la17Pass, FreeM.eval_bind, ValueQuery.eval_ask]
    exact ih _

private theorem countQueries_la17PassM
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (es : List α) (st : LAState α) :
    (la17PassM ValueQuery.ask c B es st).countQueries oracle = 2 * es.length := by
  induction es generalizing st with
  | nil => simp [la17PassM]
  | cons e es ih =>
    simp only [la17PassM, FreeM.countQueries_bind, ValueQuery.countQueries_ask,
      ValueQuery.eval_ask, ih, List.length_cons]
    omega

/-- Evaluating `la17WithBestQuery` against `oracle` agrees with `la17WithBest`. -/
theorem eval_la17WithBestM_ask
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (xs : List α) (c : α → ℝ) (B : ℝ) :
    (la17WithBestM ValueQuery.ask c B xs).eval oracle =
      la17WithBest (fun S => oracle (.value S)) c B xs := by
  unfold la17WithBestM la17WithBest
  cases xs.eraseDups with
  | nil => simp
  | cons a as =>
    simp only [FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask,
      eval_scanSingletonsM, eval_la17PassM]

/-- Evaluating `la17WithBestQuery` against `oracle` agrees with `la17WithBest`. -/
theorem eval_la17WithBestQuery
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (xs : List α) (c : α → ℝ) (B : ℝ) :
    (la17WithBestQuery xs c B).eval oracle =
      la17WithBest (fun S => oracle (.value S)) c B xs :=
  eval_la17WithBestM_ask oracle xs c B

/-- Evaluating `la17Query` against `ValueQuery.oracleOf f` recovers `la17 f c B xs`. -/
theorem eval_la17Query_oracleOf
    (f : Finset α → ℝ) (xs : List α) (c : α → ℝ) (B : ℝ) :
    (la17Query xs c B).eval (ValueQuery.oracleOf f) = la17 f c B xs := by
  simp [la17Query, la17, FreeM.eval_map, eval_la17WithBestQuery]

/-- Exact linear upper bound on the number of value queries made by `la17WithBestM ValueQuery.ask`:
`0` on empty inputs and at most `3 * n + 2 ≤ 5 * n` on every input of length `n`. -/
theorem countQueries_la17WithBestM_ask_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (xs : List α) (c : α → ℝ) (B : ℝ) :
    (la17WithBestM ValueQuery.ask c B xs).countQueries oracle ≤ 5 * xs.length := by
  unfold la17WithBestM
  cases hu : xs.eraseDups with
  | nil => simp
  | cons a as =>
    have hlen : (a :: as).length ≤ xs.length := by
      rw [← hu, List.length_eraseDups]
      exact List.toFinset_card_le xs
    have hfilt : ((a :: as).filter (fun e => decide (c e ≤ B / 2))).length ≤ (a :: as).length :=
      List.length_filter_le _ _
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, ValueQuery.countQueries_ask,
      countQueries_scanSingletonsM, countQueries_la17PassM]
    simp only [List.length_cons] at hlen hfilt ⊢
    omega

/-- Exact linear upper bound on the number of value queries made by `la17WithBestQuery`:
`0` on empty inputs and at most `3 * n + 2 ≤ 5 * n` on every input of length `n`. -/
theorem countQueries_la17WithBestQuery_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (xs : List α) (c : α → ℝ) (B : ℝ) :
    (la17WithBestQuery xs c B).countQueries oracle ≤ 5 * xs.length :=
  countQueries_la17WithBestM_ask_le oracle xs c B

/-- Pointwise linear query bound for `la17Query`. -/
theorem countQueries_la17Query_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (xs : List α) (c : α → ℝ) (B : ℝ) :
    (la17Query xs c B).countQueries oracle ≤ 5 * xs.length := by
  simpa [la17Query, FreeM.countQueries_map] using countQueries_la17WithBestQuery_le oracle xs c B

/-- Uniform `Cslib.Query.UpperBound`: `la17Query` makes at most `5 * n` value queries on every
ground list of length `n`. -/
theorem la17Query_upperBound (c : α → ℝ) (B : ℝ) :
    UpperBound (fun xs : List α => la17Query xs c B) List.length (5 * ·) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul_left 5 h)
    (fun oracle xs => countQueries_la17Query_le oracle xs c B)

end QueryComplexity

end Papers.arxiv_2405_12252
