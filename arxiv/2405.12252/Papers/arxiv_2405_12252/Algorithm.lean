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

public import Papers.arxiv_2405_12252.LinearApprox
public import Papers.arxiv_2405_12252.Thresholds
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Enhanced Deterministic Linear-Query Algorithm (`\EDL`) and Execution Invariants

This module formalizes Algorithm 1 (`\EDL`, `main.tex:214-256`) of Canh V. Pham, *Enhanced
Deterministic Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack
Constraint with Linear Query Complexity* (`arXiv:2405.12252`), together with:

1. **Literal Algorithm 1** (`edlLiteralPhase2`, `edlLiteral`), which returns
   `argmax_{T ∈ {X, Y}} f(T)` exactly as written on `main.tex:251`.
2. **Repaired Algorithm 1** (`edlPhase2`, `edl`, `edlM`, `edlQuery`), which returns
   `argmax_{T ∈ {X, Y, {e*}}} f(T)` where `{e*}` is the best singleton (already computed in
   Step 1 without extra queries). As shown in `Counterexamples.lean`, including the best
   singleton is necessary for Lemma 1 (`lem:r-small`) and Theorem 1 (`theo:dla`), whose proofs
   (`main.tex:363,405,539`) implicitly rely on `f {r} ≤ f S`.
3. **Symmetric execution-trace invariants** (`EDLTraceSpec`, `EDLTraceSpec.swap`) for Step 2,
   recording insertion order, per-element pre-insertion snapshots `(X^{<e}, Y^{<e})`, iteration
   indices `l(e)`, end-of-iteration snapshots `(X_j, Y_j)`, density-threshold lower bounds,
   selection-rule optimality, and rejection upper bounds.
4. **Query complexity bounds** (`countQueries_edlQuery_le`, `countQueries_edlQuery_real_le`,
   `countQueries_edlQuery_real_le_half`, `edlQuery_upperBound`).

## Main definitions

* `Papers.arxiv_2405_12252.Side`, `Papers.arxiv_2405_12252.EDLEvent`,
  `Papers.arxiv_2405_12252.EDLState`: state and insertion trace of Step 2.
* `Papers.arxiv_2405_12252.edlPhase2`, `Papers.arxiv_2405_12252.edlLiteralPhase2`,
  `Papers.arxiv_2405_12252.edlLiteral`, `Papers.arxiv_2405_12252.edl`,
  `Papers.arxiv_2405_12252.edlQuery`: pure and value-oracle query implementations of `\EDL`.
* `Papers.arxiv_2405_12252.EDLTraceSpec`: self-dual execution specification of Step 2.

## Main results

* `edlPhase2_traceSpec`: Step 2 satisfies `EDLTraceSpec`.
* `EDLTraceSpec.swap`: exact symmetry between `X` and `Y`.
* `eval_edlQuery_oracleOf`: `edlQuery` evaluates to `edl` on `ValueQuery.oracleOf f`.
* `countQueries_edlQuery_le`, `countQueries_edlQuery_real_le`,
  `countQueries_edlQuery_real_le_half`, `edlQuery_upperBound`: `O(n \log(1/\epsilon)/\epsilon)`
  query complexity bounds.
-/

public section

open Cslib
open Cslib.Algorithms.Lean.Submodular
open Cslib.Query

namespace Papers.arxiv_2405_12252

/-! ## Algorithm 1 (`\EDL`) state, trace, pure and monadic definitions -/

/-- Destination candidate set (`left` for `X`, `right` for `Y`). -/
inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

/-- Flip `Side.left` and `Side.right`. -/
def Side.swap : Side → Side
  | .left => .right
  | .right => .left

/-- Swapping `Side.left` gives `Side.right`. -/
@[simp]
theorem Side.swap_left : Side.left.swap = .right := by rfl

/-- Swapping `Side.right` gives `Side.left`. -/
@[simp]
theorem Side.swap_right : Side.right.swap = .left := by rfl

/-- `Side.swap` is an involution. -/
@[simp]
theorem Side.swap_swap (s : Side) : s.swap.swap = s := by
  cases s <;> rfl

/-- Record of a single insertion event during Step 2 of Algorithm 1. -/
@[ext]
structure EDLEvent (α : Type*) where
  /-- Inserted element `e`. -/
  elem : α
  /-- Outer loop iteration index `i = l(e)` (`main.tex:268`). -/
  iter : ℕ
  /-- Destination set (`left` for `X`, `right` for `Y`). -/
  side : Side
  /-- Set `X^{<e}` immediately before inserting `e` (`main.tex:268`). -/
  xBefore : Finset α
  /-- Set `Y^{<e}` immediately before inserting `e` (`main.tex:268`). -/
  yBefore : Finset α

/-- Swap the roles of `X` and `Y` in an insertion event. -/
@[expose, simps]
def EDLEvent.swap {α : Type*} (ev : EDLEvent α) : EDLEvent α :=
  ⟨ev.elem, ev.iter, ev.side.swap, ev.yBefore, ev.xBefore⟩

/-- `EDLEvent.swap` is an involution. -/
@[simp]
theorem EDLEvent.swap_swap {α : Type*} (ev : EDLEvent α) : ev.swap.swap = ev := by
  cases ev; simp [EDLEvent.swap]

/-- Runtime state of Step 2 of Algorithm 1 (`main.tex:223-236`), storing the disjoint candidate
sets `X, Y`, their cached objective values `vX = f X`, `vY = f Y`, and the insertion trace. -/
@[ext]
structure EDLState (α : Type*) where
  /-- Candidate set `X`. -/
  setX : Finset α
  /-- Cached value `f setX`. -/
  valX : ℝ
  /-- Candidate set `Y`. -/
  setY : Finset α
  /-- Cached value `f setY`. -/
  valY : ℝ
  /-- Chronological list of insertion events. -/
  events : List (EDLEvent α)

/-- Initial empty state of Step 2 (`X = ∅, Y = ∅`, `main.tex:223`). -/
@[expose, simps]
def EDLState.empty (α : Type*) : EDLState α :=
  ⟨∅, 0, ∅, 0, []⟩

/-- Elements inserted into `X` in insertion order (`[x_1, ..., x_{|X|}]`). -/
def xListOf {α : Type*} (evs : List (EDLEvent α)) : List α :=
  (evs.filter (fun ev => decide (ev.side = .left))).map EDLEvent.elem

/-- Elements inserted into `Y` in insertion order (`[y_1, ..., y_{|Y|}]`). -/
def yListOf {α : Type*} (evs : List (EDLEvent α)) : List α :=
  (evs.filter (fun ev => decide (ev.side = .right))).map EDLEvent.elem

/-- Subset `X_j` of elements inserted into `X` during iterations `0, ..., j` (`main.tex:266`). -/
def xAfterIter {α : Type*} [DecidableEq α] (evs : List (EDLEvent α)) (j : ℕ) : Finset α :=
  ((evs.filter (fun ev => decide (ev.side = .left ∧ ev.iter ≤ j))).map EDLEvent.elem).toFinset

/-- Subset `Y_j` of elements inserted into `Y` during iterations `0, ..., j` (`main.tex:266`). -/
def yAfterIter {α : Type*} [DecidableEq α] (evs : List (EDLEvent α)) (j : ℕ) : Finset α :=
  ((evs.filter (fun ev => decide (ev.side = .right ∧ ev.iter ≤ j))).map EDLEvent.elem).toFinset

/-- Membership characterization for `xListOf`. -/
theorem mem_xListOf_iff {α : Type*} {evs : List (EDLEvent α)} {e : α} :
    e ∈ xListOf evs ↔ ∃ ev ∈ evs, ev.side = .left ∧ ev.elem = e := by
  unfold xListOf
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ev, ⟨hm, hs⟩, rfl⟩; exact ⟨ev, hm, hs, rfl⟩
  · rintro ⟨ev, hm, hs, rfl⟩; exact ⟨ev, ⟨hm, hs⟩, rfl⟩

/-- Membership characterization for `yListOf`. -/
theorem mem_yListOf_iff {α : Type*} {evs : List (EDLEvent α)} {e : α} :
    e ∈ yListOf evs ↔ ∃ ev ∈ evs, ev.side = .right ∧ ev.elem = e := by
  unfold yListOf
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ev, ⟨hm, hs⟩, rfl⟩; exact ⟨ev, hm, hs, rfl⟩
  · rintro ⟨ev, hm, hs, rfl⟩; exact ⟨ev, ⟨hm, hs⟩, rfl⟩

/-- Membership characterization for `xAfterIter`. -/
theorem mem_xAfterIter_iff {α : Type*} [DecidableEq α] {evs : List (EDLEvent α)} {j : ℕ} {e : α} :
    e ∈ xAfterIter evs j ↔ ∃ ev ∈ evs, ev.side = .left ∧ ev.iter ≤ j ∧ ev.elem = e := by
  unfold xAfterIter
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ev, ⟨hm, hs, hi⟩, rfl⟩; exact ⟨ev, hm, hs, hi, rfl⟩
  · rintro ⟨ev, hm, hs, hi, rfl⟩; exact ⟨ev, ⟨hm, hs, hi⟩, rfl⟩

/-- Membership characterization for `yAfterIter`. -/
theorem mem_yAfterIter_iff {α : Type*} [DecidableEq α] {evs : List (EDLEvent α)} {j : ℕ} {e : α} :
    e ∈ yAfterIter evs j ↔ ∃ ev ∈ evs, ev.side = .right ∧ ev.iter ≤ j ∧ ev.elem = e := by
  unfold yAfterIter
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ev, ⟨hm, hs, hi⟩, rfl⟩; exact ⟨ev, hm, hs, hi, rfl⟩
  · rintro ⟨ev, hm, hs, hi, rfl⟩; exact ⟨ev, ⟨hm, hs, hi⟩, rfl⟩

/-- `xListOf` distributes over list append. -/
@[simp]
theorem xListOf_append {α : Type*} (l₁ l₂ : List (EDLEvent α)) :
    xListOf (l₁ ++ l₂) = xListOf l₁ ++ xListOf l₂ := by
  simp [xListOf, List.filter_append]

/-- `yListOf` distributes over list append. -/
@[simp]
theorem yListOf_append {α : Type*} (l₁ l₂ : List (EDLEvent α)) :
    yListOf (l₁ ++ l₂) = yListOf l₁ ++ yListOf l₂ := by
  simp [yListOf, List.filter_append]

/-- Pure single-element update for `e` at iteration `i` with threshold `θ` (`main.tex:229-235`). -/
noncomputable def edlElemStep {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (i : ℕ) (θ : ℝ)
    (e : α) (st : EDLState α) : EDLState α :=
  if e ∈ st.setX ∨ e ∈ st.setY then
    st
  else
    let fitX := modularSum c st.setX + c e ≤ B
    let fitY := modularSum c st.setY + c e ≤ B
    let vX' := if fitX then f (insert e st.setX) else st.valX
    let vY' := if fitY then f (insert e st.setY) else st.valY
    let dX := (vX' - st.valX) / c e
    let dY := (vY' - st.valY) / c e
    let okX := fitX ∧ θ ≤ dX
    let okY := fitY ∧ θ ≤ dY
    if okX ∧ okY then
      if dY ≤ dX then
        { setX := insert e st.setX, valX := vX', setY := st.setY, valY := st.valY,
          events := st.events ++ [⟨e, i, .left, st.setX, st.setY⟩] }
      else
        { setX := st.setX, valX := st.valX, setY := insert e st.setY, valY := vY',
          events := st.events ++ [⟨e, i, .right, st.setX, st.setY⟩] }
    else if okX then
      { setX := insert e st.setX, valX := vX', setY := st.setY, valY := st.valY,
        events := st.events ++ [⟨e, i, .left, st.setX, st.setY⟩] }
    else if okY then
      { setX := st.setX, valX := st.valX, setY := insert e st.setY, valY := vY',
        events := st.events ++ [⟨e, i, .right, st.setX, st.setY⟩] }
    else
      st

/-- Monadic single-element update making at most `2` value-oracle queries (`0` if `e ∈ X ∪ Y`). -/
noncomputable def edlElemStepM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B : ℝ) (i : ℕ) (θ : ℝ)
    (e : α) (st : EDLState α) : m (EDLState α) :=
  if e ∈ st.setX ∨ e ∈ st.setY then
    return st
  else do
    let fitX := modularSum c st.setX + c e ≤ B
    let fitY := modularSum c st.setY + c e ≤ B
    let vX' ← if fitX then evalSet (insert e st.setX) else pure st.valX
    let vY' ← if fitY then evalSet (insert e st.setY) else pure st.valY
    let dX := (vX' - st.valX) / c e
    let dY := (vY' - st.valY) / c e
    let okX := fitX ∧ θ ≤ dX
    let okY := fitY ∧ θ ≤ dY
    return (
      if okX ∧ okY then
        if dY ≤ dX then
          EDLState.mk (insert e st.setX) vX' st.setY st.valY
            (st.events ++ [⟨e, i, .left, st.setX, st.setY⟩])
        else
          EDLState.mk st.setX st.valX (insert e st.setY) vY'
            (st.events ++ [⟨e, i, .right, st.setX, st.setY⟩])
      else if okX then
        EDLState.mk (insert e st.setX) vX' st.setY st.valY
          (st.events ++ [⟨e, i, .left, st.setX, st.setY⟩])
      else if okY then
        EDLState.mk st.setX st.valX (insert e st.setY) vY'
          (st.events ++ [⟨e, i, .right, st.setX, st.setY⟩])
      else
        st)

/-- Pure inner pass over `es` at iteration `i` with threshold `θ` (`main.tex:229-235`). -/
noncomputable def edlIterPass {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (i : ℕ) (θ : ℝ) :
    List α → EDLState α → EDLState α
  | [], st => st
  | e :: es, st => edlIterPass f c B i θ es (edlElemStep f c B i θ e st)

/-- Monadic inner pass over `es` at iteration `i` with threshold `θ`. -/
noncomputable def edlIterPassM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B : ℝ) (i : ℕ) (θ : ℝ) :
    List α → EDLState α → m (EDLState α)
  | [], st => return st
  | e :: es, st => do
    let st' ← edlElemStepM evalSet c B i θ e st
    edlIterPassM evalSet c B i θ es st'

/-- Pure outer loop over iterations `0, 1, ..., n - 1` (`main.tex:225-236`). -/
noncomputable def edlLoop {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ) (u : List α) :
    ℕ → EDLState α
  | 0 => EDLState.empty α
  | k + 1 => edlIterPass f c B k (edlThreshold M B ε k) u (edlLoop f c M B ε u k)

/-- Monadic outer loop over iterations `0, 1, ..., n - 1`. -/
noncomputable def edlLoopM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (M B ε : ℝ) (u : List α) :
    ℕ → m (EDLState α)
  | 0 => return EDLState.empty α
  | k + 1 => do
    let st ← edlLoopM evalSet c M B ε u k
    edlIterPassM evalSet c B k (edlThreshold M B ε k) u st

/-- Step 2 of Algorithm 1 (`main.tex:223-236`) executed with Step-1 value estimate `M`, returning
the final `EDLState` containing `(X, Y)` and the insertion trace. -/
noncomputable def edlPhase2 {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ) (xs : List α) : EDLState α :=
  edlLoop f c M B ε xs.eraseDups (edlLastIter ε + 1)

/-- Literal Algorithm 1 (`main.tex:251`) final selection from Step-2 state:
`S = argmax_{T ∈ {X, Y}} f(T)` (without singleton comparison). -/
noncomputable def edlLiteralSelect {α : Type*} (st : EDLState α) : Finset α :=
  if st.valX < st.valY then st.setY else st.setX

/-- Literal Algorithm 1 Step 2 + selection (`main.tex:223-253`) parameterized by `M = f(S')`. -/
noncomputable def edlLiteralPhase2 {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ) (xs : List α) : Finset α :=
  edlLiteralSelect (edlPhase2 f c M B ε xs)

/-- Literal Algorithm 1 (`\EDL`, `main.tex:214-256`) using `la17` in Step 1 and returning
`argmax_{T ∈ {X, Y}} f(T)` without singleton comparison. -/
noncomputable def edlLiteral {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε : ℝ) (xs : List α) : Finset α :=
  let out := la17WithBest f c B xs
  edlLiteralPhase2 f c out.solVal B ε xs

/-- Repaired Algorithm 1 (`\EDL^+`) final selection: `S = argmax_{T ∈ {X, Y, bestSingle}} f(T)`. -/
noncomputable def edlSelect {α : Type*} (st : EDLState α)
    (bestSingle : Finset α) (bestSingleVal : ℝ) : Finset α :=
  (pickBestThree st.setX st.valX st.setY st.valY bestSingle bestSingleVal).1

/-- Repaired Algorithm 1 (`\EDL^+`, pure): runs `la17WithBest` in Step 1 to obtain both the
`19`-approximate value `M` and the best singleton `{e*}`, runs Step 2 (`edlPhase2`), and returns
`argmax_{T ∈ {X, Y, {e*}}} f(T)`. -/
noncomputable def edl {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε : ℝ) (xs : List α) : Finset α :=
  let u := xs.eraseDups
  if u.isEmpty then
    ∅
  else
    let out := la17WithBest f c B u
    let st := edlLoop f c out.solVal B ε u (edlLastIter ε + 1)
    edlSelect st out.bestSingle out.bestSingleVal

/-- Monadic repaired Algorithm 1 (`\EDL^+`). -/
noncomputable def edlM {α : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    (evalSet : Finset α → m ℝ) (c : α → ℝ) (B ε : ℝ) (xs : List α) : m (Finset α) :=
  let u := xs.eraseDups
  if u.isEmpty then
    return ∅
  else do
    let out ← la17WithBestM evalSet c B u
    let st ← edlLoopM evalSet c out.solVal B ε u (edlLastIter ε + 1)
    return edlSelect st out.bestSingle out.bestSingleVal

/-- Value-oracle query program for repaired Algorithm 1 (`\EDL^+`) in
`FreeM (ValueQuery α ℝ) (Finset α)`. -/
noncomputable def edlQuery {α : Type} [DecidableEq α]
    (xs : List α) (c : α → ℝ) (B ε : ℝ) : FreeM (ValueQuery α ℝ) (Finset α) :=
  edlM ValueQuery.ask c B ε xs

/-! ### Semantic API lemmas for Algorithm 1 step and wrapper functions -/

/-- `edlIterPass` on the empty list returns `st`. -/
@[simp]
theorem edlIterPass_nil {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (i : ℕ) (θ : ℝ) (st : EDLState α) :
    edlIterPass f c B i θ [] st = st := by rfl

/-- `edlIterPass` on a cons list steps on the head then recurses on the tail. -/
@[simp]
theorem edlIterPass_cons {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (i : ℕ) (θ : ℝ)
    (e : α) (es : List α) (st : EDLState α) :
    edlIterPass f c B i θ (e :: es) st =
      edlIterPass f c B i θ es (edlElemStep f c B i θ e st) := by rfl

/-- `edlLoop` at `0` iterations returns `EDLState.empty`. -/
@[simp]
theorem edlLoop_zero {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ) (u : List α) :
    edlLoop f c M B ε u 0 = EDLState.empty α := by rfl

/-- `edlLoop` at `k + 1` runs one inner pass at threshold `edlThreshold M B ε k`. -/
@[simp]
theorem edlLoop_succ {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ) (u : List α) (k : ℕ) :
    edlLoop f c M B ε u (k + 1) =
      edlIterPass f c B k (edlThreshold M B ε k) u (edlLoop f c M B ε u k) := by rfl

/-- `edlElemStep` leaves `st` unchanged if `e` is already in `X` or `Y`. -/
theorem edlElemStep_of_mem {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {i : ℕ} {θ : ℝ} {e : α} {st : EDLState α}
    (hmem : e ∈ st.setX ∨ e ∈ st.setY) :
    edlElemStep f c B i θ e st = st := by
  simp [edlElemStep, hmem]

/-- `edlElemStep` leaves `st` unchanged when neither `X` nor `Y` can accept `e` at threshold `θ`. -/
theorem edlElemStep_of_reject {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {i : ℕ} {θ : ℝ} {e : α} {st : EDLState α}
    (hnotX : ¬ (modularSum c st.setX + c e ≤ B ∧
      θ ≤ (f (insert e st.setX) - st.valX) / c e))
    (hnotY : ¬ (modularSum c st.setY + c e ≤ B ∧
      θ ≤ (f (insert e st.setY) - st.valY) / c e)) :
    edlElemStep f c B i θ e st = st := by
  unfold edlElemStep
  by_cases hmem : e ∈ st.setX ∨ e ∈ st.setY
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    have h1 : ¬ (modularSum c st.setX + c e ≤ B ∧
        θ ≤ ((if modularSum c st.setX + c e ≤ B then f (insert e st.setX) else st.valX) -
          st.valX) / c e) := by
      rintro ⟨hf, hd⟩; simp only [hf, ↓reduceIte] at hd; exact hnotX ⟨hf, hd⟩
    have h2 : ¬ (modularSum c st.setY + c e ≤ B ∧
        θ ≤ ((if modularSum c st.setY + c e ≤ B then f (insert e st.setY) else st.valY) -
          st.valY) / c e) := by
      rintro ⟨hf, hd⟩; simp only [hf, ↓reduceIte] at hd; exact hnotY ⟨hf, hd⟩
    simp [h1, h2]

/-- `edlElemStep` inserts `e` into `X` when `e ∉ X ∪ Y`, `X` accepts `e`, and `Y` either does
not accept `e` or has density at most `X`'s density. -/
theorem edlElemStep_left {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {i : ℕ} {θ : ℝ} {e : α} {st : EDLState α}
    (hnotmem : ¬ (e ∈ st.setX ∨ e ∈ st.setY))
    (hfitX : modularSum c st.setX + c e ≤ B)
    (hdX : θ ≤ (f (insert e st.setX) - st.valX) / c e)
    (hpref : ¬ (modularSum c st.setY + c e ≤ B ∧
        θ ≤ (f (insert e st.setY) - st.valY) / c e) ∨
      (f (insert e st.setY) - st.valY) / c e ≤ (f (insert e st.setX) - st.valX) / c e) :
    edlElemStep f c B i θ e st =
      { setX := insert e st.setX, valX := f (insert e st.setX),
        setY := st.setY, valY := st.valY,
        events := st.events ++ [⟨e, i, .left, st.setX, st.setY⟩] } := by
  unfold edlElemStep
  simp only [hnotmem, ↓reduceIte, hfitX, hdX, and_self, true_and]
  by_cases hfitY : modularSum c st.setY + c e ≤ B
  · simp only [hfitY, ↓reduceIte, true_and]
    by_cases hdY : θ ≤ (f (insert e st.setY) - st.valY) / c e
    · simp only [hdY, ↓reduceIte]
      rcases hpref with hno | hle
      · exact absurd ⟨hfitY, hdY⟩ hno
      · simp [hle]
    · simp [hdY]
  · simp [hfitY]

/-- `edlElemStep` inserts `e` into `Y` when `e ∉ X ∪ Y`, `Y` accepts `e`, and `X` either does
not accept `e` or has strictly smaller density than `Y`. -/
theorem edlElemStep_right {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {i : ℕ} {θ : ℝ} {e : α} {st : EDLState α}
    (hnotmem : ¬ (e ∈ st.setX ∨ e ∈ st.setY))
    (hfitY : modularSum c st.setY + c e ≤ B)
    (hdY : θ ≤ (f (insert e st.setY) - st.valY) / c e)
    (hpref : ¬ (modularSum c st.setX + c e ≤ B ∧
        θ ≤ (f (insert e st.setX) - st.valX) / c e) ∨
      (f (insert e st.setX) - st.valX) / c e < (f (insert e st.setY) - st.valY) / c e) :
    edlElemStep f c B i θ e st =
      { setX := st.setX, valX := st.valX,
        setY := insert e st.setY, valY := f (insert e st.setY),
        events := st.events ++ [⟨e, i, .right, st.setX, st.setY⟩] } := by
  unfold edlElemStep
  simp only [hnotmem, ↓reduceIte, hfitY, hdY, and_self, and_true]
  by_cases hfitX : modularSum c st.setX + c e ≤ B
  · simp only [hfitX, ↓reduceIte, true_and]
    by_cases hdX : θ ≤ (f (insert e st.setX) - st.valX) / c e
    · simp only [hdX, ↓reduceIte]
      rcases hpref with hno | hlt
      · exact absurd ⟨hfitX, hdX⟩ hno
      · simp [not_le_of_gt hlt]
    · simp [hdX]
  · simp [hfitX]

/-- `edlPhase2` executes `edlLoop` for `edlLastIter ε + 1` iterations on `xs.eraseDups`. -/
theorem edlPhase2_eq_edlLoop {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ) (xs : List α) :
    edlPhase2 f c M B ε xs = edlLoop f c M B ε xs.eraseDups (edlLastIter ε + 1) := by rfl

/-- `edlLiteralPhase2` applies `edlLiteralSelect` to `edlPhase2`. -/
theorem edlLiteralPhase2_eq_select {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ) (xs : List α) :
    edlLiteralPhase2 f c M B ε xs = edlLiteralSelect (edlPhase2 f c M B ε xs) := by rfl

/-- `edlLiteral` runs `edlLiteralPhase2` using the `la17WithBest` value estimate. -/
theorem edlLiteral_eq_phase2 {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε : ℝ) (xs : List α) :
    edlLiteral f c B ε xs =
      edlLiteralPhase2 f c (la17WithBest f c B xs).solVal B ε xs := by rfl

/-- `edlLiteralSelect` dominates `f st.setX` when cached values are exact. -/
theorem val_setX_le_edlLiteralSelect {α : Type*} {f : Finset α → ℝ} {st : EDLState α}
    (hvX : st.valX = f st.setX) (hvY : st.valY = f st.setY) :
    f st.setX ≤ f (edlLiteralSelect st) := by
  unfold edlLiteralSelect
  split_ifs with hlt
  · rw [hvX, hvY] at hlt; exact hlt.le
  · exact le_rfl

/-- `edlLiteralSelect` dominates `f st.setY` when cached values are exact. -/
theorem val_setY_le_edlLiteralSelect {α : Type*} {f : Finset α → ℝ} {st : EDLState α}
    (hvX : st.valX = f st.setX) (hvY : st.valY = f st.setY) :
    f st.setY ≤ f (edlLiteralSelect st) := by
  unfold edlLiteralSelect
  split_ifs with hlt
  · exact le_rfl
  · rw [hvX, hvY] at hlt; exact le_of_not_gt hlt

/-- When `st.valX = st.valY`, `edlLiteralSelect` returns `st.setX`. -/
theorem edlLiteralSelect_of_val_eq {α : Type*} {st : EDLState α} (heq : st.valX = st.valY) :
    edlLiteralSelect st = st.setX := by
  simp [edlLiteralSelect, heq]

/-- Specification of `edlSelect`: returns one of `{st.setX, st.setY, bestSingle}` maximizing `f`. -/
theorem edlSelect_spec {α : Type*} (f : Finset α → ℝ) {st : EDLState α}
    {bestSingle : Finset α} {bestSingleVal : ℝ}
    (hvX : st.valX = f st.setX) (hvY : st.valY = f st.setY)
    (hvB : bestSingleVal = f bestSingle) :
    let S := edlSelect st bestSingle bestSingleVal
    (S = st.setX ∨ S = st.setY ∨ S = bestSingle) ∧
      f st.setX ≤ f S ∧ f st.setY ≤ f S ∧ f bestSingle ≤ f S := by
  have h := pickBestThree_spec f hvX hvY hvB
  refine ⟨h.1, ?_, ?_, ?_⟩
  · exact le_trans hvX.symm.le (h.2.2.1.trans h.2.1.le)
  · exact le_trans hvY.symm.le (h.2.2.2.1.trans h.2.1.le)
  · exact le_trans hvB.symm.le (h.2.2.2.2.trans h.2.1.le)

/-- `edl` returns `∅` when the deduplicated ground list is empty. -/
theorem edl_eq_empty_of_isEmpty {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε : ℝ) {xs : List α} (h : xs.eraseDups.isEmpty = true) :
    edl f c B ε xs = ∅ := by
  simp [edl, h]

/-- `edl` selects the best of `{X, Y, bestSingle}` when the deduplicated ground list is nonempty. -/
theorem edl_eq_select_of_nonempty {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε : ℝ) {xs : List α} (h : xs.eraseDups.isEmpty = false) :
    let u := xs.eraseDups
    let out := la17WithBest f c B u
    let st := edlLoop f c out.solVal B ε u (edlLastIter ε + 1)
    edl f c B ε xs = edlSelect st out.bestSingle out.bestSingleVal := by
  simp [edl, h]

/-! ## Execution-trace specification and exact `X`/`Y` symmetry -/

section TraceSpec

variable {α : Type*} [DecidableEq α]

/-- Complete, self-dual execution specification of Step 2 of Algorithm 1 after `k` completed
iterations (`0, ..., k - 1`) on ground set `V`. -/
structure EDLTraceSpec (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ)
    (V : Finset α) (k : ℕ) (st : EDLState α) : Prop where
  /-- `X ⊆ V`. -/
  subX : st.setX ⊆ V
  /-- `Y ⊆ V`. -/
  subY : st.setY ⊆ V
  /-- `c(X) ≤ B`. -/
  costX : modularSum c st.setX ≤ B
  /-- `c(Y) ≤ B`. -/
  costY : modularSum c st.setY ≤ B
  /-- `X` and `Y` are disjoint. -/
  disj : Disjoint st.setX st.setY
  /-- Cached value `valX = f setX`. -/
  valX_eq : st.valX = f st.setX
  /-- Cached value `valY = f setY`. -/
  valY_eq : st.valY = f st.setY
  /-- Distinct elements across all insertion events. -/
  nodup_elems : (st.events.map EDLEvent.elem).Nodup
  /-- `setX` equals the set of `left` events. -/
  setX_eq : st.setX = (xListOf st.events).toFinset
  /-- `setY` equals the set of `right` events. -/
  setY_eq : st.setY = (yListOf st.events).toFinset
  /-- All event iterations lie in `{0, ..., k - 1}`. -/
  iter_lt : ∀ ev ∈ st.events, ev.iter < k
  /-- Event iteration indices are non-decreasing along `events`. -/
  iter_mono : (st.events.map EDLEvent.iter).Pairwise (· ≤ ·)
  /-- Exact pre-insertion snapshots at every event index `idx`. -/
  snapshots : ∀ idx (h : idx < st.events.length),
    let ev := st.events[idx]
    ev.xBefore = (xListOf (st.events.take idx)).toFinset ∧
    ev.yBefore = (yListOf (st.events.take idx)).toFinset
  /-- Density threshold and selection optimality for every `left` (`X`) insertion. -/
  left_spec : ∀ ev ∈ st.events, ev.side = .left →
    c ev.elem * edlThreshold M B ε ev.iter ≤ marginalGain f ev.xBefore ev.elem ∧
    (modularSum c ev.yBefore + c ev.elem ≤ B →
      marginalGain f ev.yBefore ev.elem ≤ marginalGain f ev.xBefore ev.elem)
  /-- Density threshold and selection optimality for every `right` (`Y`) insertion. -/
  right_spec : ∀ ev ∈ st.events, ev.side = .right →
    c ev.elem * edlThreshold M B ε ev.iter ≤ marginalGain f ev.yBefore ev.elem ∧
    (modularSum c ev.xBefore + c ev.elem ≤ B →
      marginalGain f ev.xBefore ev.elem ≤ marginalGain f ev.yBefore ev.elem)
  /-- Rejection bound after every completed iteration `j < k`. -/
  rej_after : ∀ j < k, ∀ e ∈ V,
    e ∉ xAfterIter st.events j → e ∉ yAfterIter st.events j →
    (modularSum c (xAfterIter st.events j) + c e ≤ B →
      marginalGain f (xAfterIter st.events j) e < c e * edlThreshold M B ε j) ∧
    (modularSum c (yAfterIter st.events j) + c e ≤ B →
      marginalGain f (yAfterIter st.events j) e < c e * edlThreshold M B ε j)

/-- Swap the roles of `X` and `Y` in an `EDLState`. -/
@[expose, simps]
def EDLState.swap (st : EDLState α) : EDLState α :=
  ⟨st.setY, st.valY, st.setX, st.valX, st.events.map EDLEvent.swap⟩

omit [DecidableEq α] in
/-- Swapping events turns `xListOf` into `yListOf`. -/
theorem xListOf_map_swap (evs : List (EDLEvent α)) :
    xListOf (evs.map EDLEvent.swap) = yListOf evs := by
  unfold xListOf yListOf
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    cases hs : ev.side <;> simp [EDLEvent.swap, Side.swap, hs, ih]

omit [DecidableEq α] in
/-- Swapping events turns `yListOf` into `xListOf`. -/
theorem yListOf_map_swap (evs : List (EDLEvent α)) :
    yListOf (evs.map EDLEvent.swap) = xListOf evs := by
  unfold xListOf yListOf
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    cases hs : ev.side <;> simp [EDLEvent.swap, Side.swap, hs, ih]

/-- Swapping events turns `xAfterIter` into `yAfterIter`. -/
theorem xAfterIter_map_swap (evs : List (EDLEvent α)) (j : ℕ) :
    xAfterIter (evs.map EDLEvent.swap) j = yAfterIter evs j := by
  unfold xAfterIter yAfterIter
  congr 1
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    by_cases hle : ev.iter ≤ j <;> cases hs : ev.side <;>
      simpa [EDLEvent.swap, Side.swap, hs, hle] using ih

/-- Swapping events turns `yAfterIter` into `xAfterIter`. -/
theorem yAfterIter_map_swap (evs : List (EDLEvent α)) (j : ℕ) :
    yAfterIter (evs.map EDLEvent.swap) j = xAfterIter evs j := by
  unfold xAfterIter yAfterIter
  congr 1
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    by_cases hle : ev.iter ≤ j <;> cases hs : ev.side <;>
      simpa [EDLEvent.swap, Side.swap, hs, hle] using ih

/-- `EDLTraceSpec` is strictly symmetric under swapping `X` and `Y`. -/
theorem EDLTraceSpec.swap {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st) :
    EDLTraceSpec f c M B ε V k st.swap where
  subX := h.subY
  subY := h.subX
  costX := h.costY
  costY := h.costX
  disj := h.disj.symm
  valX_eq := h.valY_eq
  valY_eq := h.valX_eq
  nodup_elems := by
    have heq : (st.events.map EDLEvent.swap).map EDLEvent.elem = st.events.map EDLEvent.elem := by
      simp [List.map_map, Function.comp_def, EDLEvent.swap]
    rw [EDLState.swap, heq]
    exact h.nodup_elems
  setX_eq := by
    simpa [EDLState.swap, xListOf_map_swap] using h.setY_eq
  setY_eq := by
    simpa [EDLState.swap, yListOf_map_swap] using h.setX_eq
  iter_lt := by
    intro ev hev
    obtain ⟨ev0, hev0, rfl⟩ := List.mem_map.mp hev
    exact h.iter_lt ev0 hev0
  iter_mono := by
    have heq : (st.events.map EDLEvent.swap).map EDLEvent.iter = st.events.map EDLEvent.iter := by
      simp [List.map_map, Function.comp_def, EDLEvent.swap]
    rw [EDLState.swap, heq]
    exact h.iter_mono
  snapshots := by
    intro idx hidx
    simp only [EDLState.swap, List.length_map] at hidx
    have hsnap := h.snapshots idx hidx
    simp only [EDLState.swap, List.getElem_map, EDLEvent.swap, ← List.map_take,
      xListOf_map_swap, yListOf_map_swap]
    exact ⟨hsnap.2, hsnap.1⟩
  left_spec := by
    intro ev hev hside
    obtain ⟨ev0, hev0, rfl⟩ := List.mem_map.mp hev
    have hside0 : ev0.side = .right := by
      cases hs : ev0.side <;> simp [EDLEvent.swap, Side.swap, hs] at hside ⊢
    exact h.right_spec ev0 hev0 hside0
  right_spec := by
    intro ev hev hside
    obtain ⟨ev0, hev0, rfl⟩ := List.mem_map.mp hev
    have hside0 : ev0.side = .left := by
      cases hs : ev0.side <;> simp [EDLEvent.swap, Side.swap, hs] at hside ⊢
    exact h.left_spec ev0 hev0 hside0
  rej_after := by
    intro j hj e he heX heY
    simp only [EDLState.swap, xAfterIter_map_swap, yAfterIter_map_swap] at heX heY ⊢
    have hrej := h.rej_after j hj e he heY heX
    exact ⟨hrej.2, hrej.1⟩

/-! ### Derived trace properties used in Lemma 1 and Lemma 2 -/

/-- The insertion order `xListOf st.events` is duplicate-free. -/
theorem EDLTraceSpec.xList_nodup {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st) :
    (xListOf st.events).Nodup := by
  have hsub : (xListOf st.events).Sublist (st.events.map EDLEvent.elem) := by
    unfold xListOf
    exact (List.filter_sublist).map EDLEvent.elem
  exact h.nodup_elems.sublist hsub

/-- The insertion order `yListOf st.events` is duplicate-free. -/
theorem EDLTraceSpec.yList_nodup {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st) :
    (yListOf st.events).Nodup := by
  simpa [EDLState.swap, xListOf_map_swap] using h.swap.xList_nodup

/-- Every element in `st.setX` corresponds to a unique index in `st.events` with `side = .left`,
whose `xBefore` equals `beforeSet (xListOf st.events) e`. -/
theorem EDLTraceSpec.beforeSet_eq_xBefore {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st)
    {idx : ℕ} (hidx : idx < st.events.length) (hside : st.events[idx].side = .left) :
    beforeSet (xListOf st.events) st.events[idx].elem = st.events[idx].xBefore := by
  have hsplit : st.events = st.events.take idx ++ st.events[idx] :: st.events.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx st.events).symm
    rwa [List.drop_eq_getElem_cons hidx] at h1
  have hnd : (st.events.map EDLEvent.elem).Nodup := h.nodup_elems
  rw [hsplit, List.map_append, List.map_cons] at hnd
  have hnot_before : st.events[idx].elem ∉ (st.events.take idx).map EDLEvent.elem := by
    intro hmem
    have hdisj := (List.nodup_append.mp hnd).2.2
    exact hdisj _ hmem _ List.mem_cons_self rfl
  have hnot_xbefore : st.events[idx].elem ∉ xListOf (st.events.take idx) := by
    intro hmem
    apply hnot_before
    unfold xListOf at hmem
    obtain ⟨ev, hev, heq⟩ := List.mem_map.mp hmem
    exact List.mem_map.mpr ⟨ev, (List.mem_filter.mp hev).1, heq⟩
  have hxsplit : xListOf st.events =
      xListOf (st.events.take idx) ++
        st.events[idx].elem :: xListOf (st.events.drop (idx + 1)) := by
    unfold xListOf
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_cons, decide_eq_true hside]
    simp
  rw [hxsplit, beforeSet_append_right hnot_xbefore, beforeSet_cons_eq, Finset.union_empty,
    (h.snapshots idx hidx).1]

/-- Every `e ∈ st.setX` has a unique event index `idx` with `side = .left`. -/
theorem EDLTraceSpec.exists_left_event {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st) {e : α} (he : e ∈ st.setX) :
    ∃ (idx : ℕ) (hidx : idx < st.events.length),
      st.events[idx].elem = e ∧ st.events[idx].side = .left := by
  rw [h.setX_eq, List.mem_toFinset] at he
  unfold xListOf at he
  obtain ⟨ev, hev_filt, hev_eq⟩ := List.mem_map.mp he
  obtain ⟨hev_mem, hside⟩ := List.mem_filter.mp hev_filt
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hev_mem
  exact ⟨idx, hidx, hev_eq, of_decide_eq_true hside⟩

/-- Non-negativity of all sequential marginal gains along `xListOf st.events`. -/
theorem EDLTraceSpec.xList_gain_nonneg {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ e ∈ xListOf st.events, 0 ≤ marginalGain f (beforeSet (xListOf st.events) e) e := by
  intro e he
  have heX : e ∈ st.setX := h.setX_eq ▸ List.mem_toFinset.mpr he
  obtain ⟨idx, hidx, helem, hside⟩ := h.exists_left_event heX
  have hbef := h.beforeSet_eq_xBefore hidx hside
  rw [helem] at hbef
  rw [hbef]
  have hspec := (h.left_spec st.events[idx] (List.getElem_mem hidx) hside).1
  rw [helem] at hspec
  have hth := edlThreshold_nonneg hM hB hε0 hε1 st.events[idx].iter
  exact (mul_nonneg (hc_pos e (h.subX heX)).le hth).trans hspec

/-- `xAfterIter st.events j` is a prefix of `xListOf st.events` because `ev.iter` is monotone. -/
theorem EDLTraceSpec.xAfterIter_eq_take {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st) (j : ℕ) :
    ∃ m : ℕ, xAfterIter st.events j = ((xListOf st.events).take m).toFinset := by
  have htake : st.events.filter (fun ev => decide (ev.iter ≤ j)) =
      st.events.takeWhile (fun ev => decide (ev.iter ≤ j)) := by
    have hm := h.iter_mono
    generalize st.events = evs at hm ⊢
    induction evs with
    | nil => rfl
    | cons ev rest ih =>
      rw [List.map_cons] at hm
      obtain ⟨hall, hm'⟩ := List.pairwise_cons.mp hm
      by_cases hj : ev.iter ≤ j
      · simp [hj, ih hm']
      · have hnone : rest.filter (fun x => decide (x.iter ≤ j)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have hle : ev.iter ≤ x.iter := hall x.iter (List.mem_map_of_mem hx)
          simp [show ¬ x.iter ≤ j by omega]
        simp [hj, hnone]
  set p := st.events.takeWhile (fun ev => decide (ev.iter ≤ j))
  set q := st.events.dropWhile (fun ev => decide (ev.iter ≤ j))
  have hsplit : st.events = p ++ q :=
    (List.takeWhile_append_dropWhile (p := fun ev => decide (ev.iter ≤ j)) (l := st.events)).symm
  have hfilt_eq : st.events.filter (fun ev => decide (ev.side = .left ∧ ev.iter ≤ j)) =
      p.filter (fun ev => decide (ev.side = .left)) := by
    have h1 : st.events.filter (fun ev => decide (ev.side = .left ∧ ev.iter ≤ j)) =
        (st.events.filter (fun ev => decide (ev.iter ≤ j))).filter
          (fun ev => decide (ev.side = .left)) := by
      rw [List.filter_filter]
      refine List.filter_congr fun ev _ => ?_
      by_cases h1 : ev.side = .left <;> by_cases h2 : ev.iter ≤ j <;> simp [h1, h2]
    rw [h1, htake]
  refine ⟨(xListOf p).length, ?_⟩
  have hxsplit : xListOf st.events = xListOf p ++ xListOf q := by
    conv_lhs => rw [hsplit]
    simp [xListOf, List.filter_append]
  rw [hxsplit, List.take_left]
  unfold xAfterIter xListOf
  rw [hfilt_eq]

/-- Value of any end-of-iteration snapshot `X_j` is at most `f X`. -/
theorem EDLTraceSpec.val_xAfterIter_le {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (j : ℕ) :
    f (xAfterIter st.events j) ≤ f st.setX := by
  obtain ⟨m, hm⟩ := h.xAfterIter_eq_take j
  rw [hm, h.setX_eq]
  exact prefix_value_le_full f h.xList_nodup (h.xList_gain_nonneg hc_pos hM hB hε0 hε1) m

/-- For any event at index `idx` with `ev.iter > j`, `xAfterIter st.events j ⊆ ev.xBefore` and
`yAfterIter st.events j ⊆ ev.yBefore`. -/
theorem EDLTraceSpec.afterIter_subset_before {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st)
    {idx : ℕ} (hidx : idx < st.events.length) {j : ℕ} (hgt : j < st.events[idx].iter) :
    xAfterIter st.events j ⊆ st.events[idx].xBefore ∧
    yAfterIter st.events j ⊆ st.events[idx].yBefore := by
  have hsnap := h.snapshots idx hidx
  have hsub : ∀ side : Side,
      ((st.events.filter (fun ev => decide (ev.side = side ∧ ev.iter ≤ j))).map
        EDLEvent.elem).toFinset ⊆
      ((st.events.take idx |>.filter (fun ev => decide (ev.side = side))).map
        EDLEvent.elem).toFinset := by
    intro side e he
    obtain ⟨ev, hev_filt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨hev_mem, hcond⟩ := List.mem_filter.mp hev_filt
    obtain ⟨hs, hle⟩ := of_decide_eq_true hcond
    obtain ⟨idx', hidx', rfl⟩ := List.getElem_of_mem hev_mem
    have hlt_idx : idx' < idx := by
      by_contra hge
      have hle_idx : idx ≤ idx' := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle_idx with rfl | hlt
      · omega
      · have hpair := List.pairwise_iff_getElem.mp h.iter_mono idx idx'
          (by simpa using hidx) (by simpa using hidx') hlt
        simp only [List.getElem_map] at hpair
        omega
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨st.events[idx'], ?_, rfl⟩)
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hs⟩
    have hmem_take : st.events[idx'] = (st.events.take idx)[idx']'(by simp [hlt_idx, hidx']) := by
      simp
    rw [hmem_take]
    exact List.getElem_mem _
  exact ⟨by rw [hsnap.1]; exact hsub .left, by rw [hsnap.2]; exact hsub .right⟩

/-- At the final iteration `k - 1` (when `0 < k`), `xAfterIter st.events (k - 1) = st.setX` and
`yAfterIter st.events (k - 1) = st.setY`. -/
theorem EDLTraceSpec.afterIter_last_eq {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} (hk : 0 < k) {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st) :
    xAfterIter st.events (k - 1) = st.setX ∧ yAfterIter st.events (k - 1) = st.setY := by
  have heq : ∀ side : Side,
      st.events.filter (fun ev => decide (ev.side = side ∧ ev.iter ≤ k - 1)) =
      st.events.filter (fun ev => decide (ev.side = side)) := by
    intro side
    refine List.filter_congr fun ev hev => ?_
    have hlt := h.iter_lt ev hev
    have hle : ev.iter ≤ k - 1 := by omega
    by_cases hs : ev.side = side <;> simp [hs, hle]
  exact ⟨by rw [h.setX_eq]; unfold xAfterIter xListOf; rw [heq .left],
    by rw [h.setY_eq]; unfold yAfterIter yListOf; rw [heq .right]⟩

/-- Monotonicity of `xBefore` and `yBefore` along event indices: if `idx₁ ≤ idx₂`, then
`ev₁.xBefore ⊆ ev₂.xBefore` and `ev₁.yBefore ⊆ ev₂.yBefore`. -/
theorem EDLTraceSpec.snapshots_mono {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st)
    {idx₁ idx₂ : ℕ} (h1 : idx₁ < st.events.length) (h2 : idx₂ < st.events.length)
    (hle : idx₁ ≤ idx₂) :
    st.events[idx₁].xBefore ⊆ st.events[idx₂].xBefore ∧
    st.events[idx₁].yBefore ⊆ st.events[idx₂].yBefore := by
  have hs1 := h.snapshots idx₁ h1
  have hs2 := h.snapshots idx₂ h2
  have htake_sub : ∀ ev ∈ st.events.take idx₁, ev ∈ st.events.take idx₂ := fun ev hev => by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hev
    have hm1 : m < idx₁ := by simp at hm; omega
    have hm2 : m < idx₂ := Nat.lt_of_lt_of_le hm1 hle
    have hm_len : m < st.events.length := Nat.lt_trans hm1 h1
    have heq : (st.events.take idx₁)[m] = (st.events.take idx₂)[m]'(by simp [hm2, hm_len]) := by
      simp
    rw [heq]
    exact List.getElem_mem _
  refine ⟨?_, ?_⟩
  · rw [hs1.1, hs2.1]
    intro e he
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨hm, hs⟩ := List.mem_filter.mp hev
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨ev, List.mem_filter.mpr ⟨htake_sub ev hm, hs⟩, rfl⟩)
  · rw [hs1.2, hs2.2]
    intro e he
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨hm, hs⟩ := List.mem_filter.mp hev
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨ev, List.mem_filter.mpr ⟨htake_sub ev hm, hs⟩, rfl⟩)

/-- For `idx₁ < idx₂`, if `st.events[idx₁].side = .left`, then
`st.events[idx₁].elem ∈ st.events[idx₂].xBefore` (and `insert` is a subset). -/
theorem EDLTraceSpec.mem_xBefore_of_lt {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ}
    {V : Finset α} {k : ℕ} {st : EDLState α}
    (h : EDLTraceSpec f c M B ε V k st)
    {idx₁ idx₂ : ℕ} (h1 : idx₁ < st.events.length) (h2 : idx₂ < st.events.length)
    (hlt : idx₁ < idx₂) (hside : st.events[idx₁].side = .left) :
    st.events[idx₁].elem ∈ st.events[idx₂].xBefore := by
  rw [(h.snapshots idx₂ h2).1, List.mem_toFinset]
  unfold xListOf
  refine List.mem_map.mpr ⟨st.events[idx₁], List.mem_filter.mpr ⟨?_, decide_eq_true hside⟩, rfl⟩
  have heq : st.events[idx₁] = (st.events.take idx₂)[idx₁]'(by simp [hlt, h1]) := by simp
  rw [heq]
  exact List.getElem_mem _

/-! ### Proving that `edlLoop` satisfies `EDLTraceSpec` -/

/-- Auxiliary mid-iteration invariant used while stepping through `edlIterPass` at iteration `k`. -/
private structure EDLPassInv (f : Finset α → ℝ) (c : α → ℝ) (M B ε : ℝ)
    (V : Finset α) (k : ℕ) (scanned : Finset α) (st : EDLState α) : Prop where
  subX : st.setX ⊆ V
  subY : st.setY ⊆ V
  costX : modularSum c st.setX ≤ B
  costY : modularSum c st.setY ≤ B
  disj : Disjoint st.setX st.setY
  valX_eq : st.valX = f st.setX
  valY_eq : st.valY = f st.setY
  nodup_elems : (st.events.map EDLEvent.elem).Nodup
  setX_eq : st.setX = (xListOf st.events).toFinset
  setY_eq : st.setY = (yListOf st.events).toFinset
  iter_le : ∀ ev ∈ st.events, ev.iter ≤ k
  iter_mono : (st.events.map EDLEvent.iter).Pairwise (· ≤ ·)
  snapshots : ∀ idx (h : idx < st.events.length),
    let ev := st.events[idx]
    ev.xBefore = (xListOf (st.events.take idx)).toFinset ∧
    ev.yBefore = (yListOf (st.events.take idx)).toFinset
  left_spec : ∀ ev ∈ st.events, ev.side = .left →
    c ev.elem * edlThreshold M B ε ev.iter ≤ marginalGain f ev.xBefore ev.elem ∧
    (modularSum c ev.yBefore + c ev.elem ≤ B →
      marginalGain f ev.yBefore ev.elem ≤ marginalGain f ev.xBefore ev.elem)
  right_spec : ∀ ev ∈ st.events, ev.side = .right →
    c ev.elem * edlThreshold M B ε ev.iter ≤ marginalGain f ev.yBefore ev.elem ∧
    (modularSum c ev.xBefore + c ev.elem ≤ B →
      marginalGain f ev.xBefore ev.elem ≤ marginalGain f ev.yBefore ev.elem)
  rej_prev : ∀ j < k, ∀ e ∈ V,
    e ∉ xAfterIter st.events j → e ∉ yAfterIter st.events j →
    (modularSum c (xAfterIter st.events j) + c e ≤ B →
      marginalGain f (xAfterIter st.events j) e < c e * edlThreshold M B ε j) ∧
    (modularSum c (yAfterIter st.events j) + c e ≤ B →
      marginalGain f (yAfterIter st.events j) e < c e * edlThreshold M B ε j)
  rej_cur : ∀ e ∈ scanned, e ∉ st.setX → e ∉ st.setY →
    (modularSum c st.setX + c e ≤ B →
      marginalGain f st.setX e < c e * edlThreshold M B ε k) ∧
    (modularSum c st.setY + c e ≤ B →
      marginalGain f st.setY e < c e * edlThreshold M B ε k)

private theorem edlElemStep_preserves
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {c : α → ℝ} {M B ε : ℝ} {V : Finset α}
    (hc_pos : ∀ e ∈ V, 0 < c e)
    {k : ℕ} {scanned : Finset α} {st : EDLState α}
    {e : α} (heV : e ∈ V)
    (hinv : EDLPassInv f c M B ε V k scanned st) :
    EDLPassInv f c M B ε V k (insert e scanned)
      (edlElemStep f c B k (edlThreshold M B ε k) e st) := by
  have hce : 0 < c e := hc_pos e heV
  unfold edlElemStep
  by_cases hmem : e ∈ st.setX ∨ e ∈ st.setY
  · simp only [hmem, ↓reduceIte]
    refine
      { subX := hinv.subX, subY := hinv.subY, costX := hinv.costX, costY := hinv.costY,
        disj := hinv.disj, valX_eq := hinv.valX_eq, valY_eq := hinv.valY_eq,
        nodup_elems := hinv.nodup_elems, setX_eq := hinv.setX_eq, setY_eq := hinv.setY_eq,
        iter_le := hinv.iter_le, iter_mono := hinv.iter_mono, snapshots := hinv.snapshots,
        left_spec := hinv.left_spec, right_spec := hinv.right_spec, rej_prev := hinv.rej_prev,
        rej_cur := ?_ }
    intro x hx hxX hxY
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (hmem.elim hxX hxY).elim
    · exact hinv.rej_cur x hx' hxX hxY
  · simp only [hmem, ↓reduceIte]
    push Not at hmem
    obtain ⟨heX, heY⟩ := hmem
    have he_not_evs : e ∉ st.events.map EDLEvent.elem := by
      intro h
      obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp h
      cases hs : ev.side
      · apply heX
        rw [hinv.setX_eq, List.mem_toFinset]
        exact List.mem_map.mpr ⟨ev, List.mem_filter.mpr ⟨hev, decide_eq_true hs⟩, rfl⟩
      · apply heY
        rw [hinv.setY_eq, List.mem_toFinset]
        exact List.mem_map.mpr ⟨ev, List.mem_filter.mpr ⟨hev, decide_eq_true hs⟩, rfl⟩
    set θ := edlThreshold M B ε k
    -- Helper for appending one event at iteration `k`
    let mkEv (side : Side) : EDLEvent α := ⟨e, k, side, st.setX, st.setY⟩
    have hprev_eq : ∀ (side : Side) (j : ℕ), j < k →
        xAfterIter (st.events ++ [mkEv side]) j = xAfterIter st.events j ∧
        yAfterIter (st.events ++ [mkEv side]) j = yAfterIter st.events j := by
      intro side j hj
      have hnk : ¬ k ≤ j := by omega
      constructor
      · unfold xAfterIter; simp [mkEv, List.filter_append, hnk]
      · unfold yAfterIter; simp [mkEv, List.filter_append, hnk]
    have hiter_mono_app : ∀ side : Side,
        ((st.events ++ [mkEv side]).map EDLEvent.iter).Pairwise (· ≤ ·) := by
      intro side
      rw [List.map_append, List.map_singleton]
      exact List.pairwise_append.mpr ⟨hinv.iter_mono, List.pairwise_singleton _ _,
        fun a ha b hb => by
          obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp ha
          rw [List.mem_singleton.mp hb]
          exact hinv.iter_le ev hev⟩
    have hnodup_app : ∀ side : Side,
        ((st.events ++ [mkEv side]).map EDLEvent.elem).Nodup := by
      intro side
      rw [List.map_append, List.map_singleton]
      exact List.nodup_append.mpr ⟨hinv.nodup_elems, List.nodup_singleton e,
        fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab; subst hab; exact he_not_evs ha⟩
    have hsnap_app : ∀ side : Side, ∀ idx (hidx : idx < (st.events ++ [mkEv side]).length),
        let ev := (st.events ++ [mkEv side])[idx]
        ev.xBefore = (xListOf ((st.events ++ [mkEv side]).take idx)).toFinset ∧
        ev.yBefore = (yListOf ((st.events ++ [mkEv side]).take idx)).toFinset := by
      intro side idx hidx
      rw [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < st.events.length
      · have hget : (st.events ++ [mkEv side])[idx] = st.events[idx] :=
          List.getElem_append_left hlt
        have htake : (st.events ++ [mkEv side]).take idx = st.events.take idx :=
          List.take_append_of_le_length hlt.le
        simpa only [hget, htake] using hinv.snapshots idx hlt
      · have heq_idx : idx = st.events.length := by omega
        subst heq_idx
        have hget : (st.events ++ [mkEv side])[st.events.length] = mkEv side := by simp
        have htake : (st.events ++ [mkEv side]).take st.events.length = st.events := by simp
        simpa only [hget, htake, mkEv] using And.intro hinv.setX_eq hinv.setY_eq
    have hcost_insX : modularSum c (insert e st.setX) = modularSum c st.setX + c e := by
      rw [modularSum, Finset.sum_insert heX, add_comm]; rfl
    have hcost_insY : modularSum c (insert e st.setY) = modularSum c st.setY + c e := by
      rw [modularSum, Finset.sum_insert heY, add_comm]; rfl
    have hleft_step :
        modularSum c st.setX + c e ≤ B →
        c e * θ ≤ marginalGain f st.setX e →
        (modularSum c st.setY + c e ≤ B →
          marginalGain f st.setY e ≤ marginalGain f st.setX e) →
        EDLPassInv f c M B ε V k (insert e scanned)
          ⟨insert e st.setX, f (insert e st.setX), st.setY, st.valY,
            st.events ++ [mkEv .left]⟩ := by
      intro hfitX hthX hcmpY
      exact
        { subX := Finset.insert_subset heV hinv.subX
          subY := hinv.subY
          costX := hcost_insX.le.trans hfitX
          costY := hinv.costY
          disj := Finset.disjoint_insert_left.mpr ⟨heY, hinv.disj⟩
          valX_eq := rfl
          valY_eq := hinv.valY_eq
          nodup_elems := hnodup_app .left
          setX_eq := by simp [mkEv, xListOf, List.filter_append, hinv.setX_eq]
          setY_eq := by simp [mkEv, yListOf, List.filter_append, hinv.setY_eq]
          iter_le := fun ev hev => by
            rcases List.mem_append.mp hev with h1 | h1
            · exact hinv.iter_le ev h1
            · rw [List.mem_singleton.mp h1]
          iter_mono := hiter_mono_app .left
          snapshots := hsnap_app .left
          left_spec := fun ev hev hs => by
            rcases List.mem_append.mp hev with h1 | h1
            · exact hinv.left_spec ev h1 hs
            · rw [List.mem_singleton.mp h1]; exact ⟨hthX, hcmpY⟩
          right_spec := fun ev hev hs => by
            rcases List.mem_append.mp hev with h1 | h1
            · exact hinv.right_spec ev h1 hs
            · rw [List.mem_singleton.mp h1] at hs; cases hs
          rej_prev := fun j hj x hx hxX hxY => by
            have hpe := hprev_eq .left j hj
            rw [hpe.1] at hxX ⊢
            rw [hpe.2] at hxY ⊢
            exact hinv.rej_prev j hj x hx hxX hxY
          rej_cur := fun x hx hxX hxY => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (hxX (Finset.mem_insert_self _ _)).elim
            · have hxX' : x ∉ st.setX := fun h => hxX (Finset.mem_insert_of_mem h)
              have hrc := hinv.rej_cur x hx' hxX' hxY
              refine ⟨fun hcx => ?_, hrc.2⟩
              have hcx_le : modularSum c st.setX + c x ≤ B := by linarith [hcost_insX]
              exact (hf.marginalGain_le x (Finset.subset_insert e st.setX) hxX).trans_lt
                (hrc.1 hcx_le) }
    have hright_step :
        modularSum c st.setY + c e ≤ B →
        c e * θ ≤ marginalGain f st.setY e →
        (modularSum c st.setX + c e ≤ B →
          marginalGain f st.setX e ≤ marginalGain f st.setY e) →
        EDLPassInv f c M B ε V k (insert e scanned)
          ⟨st.setX, st.valX, insert e st.setY, f (insert e st.setY),
            st.events ++ [mkEv .right]⟩ := by
      intro hfitY hthY hcmpX
      exact
        { subX := hinv.subX
          subY := Finset.insert_subset heV hinv.subY
          costX := hinv.costX
          costY := hcost_insY.le.trans hfitY
          disj := Finset.disjoint_insert_right.mpr ⟨heX, hinv.disj⟩
          valX_eq := hinv.valX_eq
          valY_eq := rfl
          nodup_elems := hnodup_app .right
          setX_eq := by simp [mkEv, xListOf, List.filter_append, hinv.setX_eq]
          setY_eq := by simp [mkEv, yListOf, List.filter_append, hinv.setY_eq]
          iter_le := fun ev hev => by
            rcases List.mem_append.mp hev with h1 | h1
            · exact hinv.iter_le ev h1
            · rw [List.mem_singleton.mp h1]
          iter_mono := hiter_mono_app .right
          snapshots := hsnap_app .right
          left_spec := fun ev hev hs => by
            rcases List.mem_append.mp hev with h1 | h1
            · exact hinv.left_spec ev h1 hs
            · rw [List.mem_singleton.mp h1] at hs; cases hs
          right_spec := fun ev hev hs => by
            rcases List.mem_append.mp hev with h1 | h1
            · exact hinv.right_spec ev h1 hs
            · rw [List.mem_singleton.mp h1]; exact ⟨hthY, hcmpX⟩
          rej_prev := fun j hj x hx hxX hxY => by
            have hpe := hprev_eq .right j hj
            rw [hpe.1] at hxX ⊢
            rw [hpe.2] at hxY ⊢
            exact hinv.rej_prev j hj x hx hxX hxY
          rej_cur := fun x hx hxX hxY => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact (hxY (Finset.mem_insert_self _ _)).elim
            · have hxY' : x ∉ st.setY := fun h => hxY (Finset.mem_insert_of_mem h)
              have hrc := hinv.rej_cur x hx' hxX hxY'
              refine ⟨hrc.1, fun hcy => ?_⟩
              have hcy_le : modularSum c st.setY + c x ≤ B := by linarith [hcost_insY]
              exact (hf.marginalGain_le x (Finset.subset_insert e st.setY) hxY).trans_lt
                (hrc.2 hcy_le) }
    have hrej_step :
        (modularSum c st.setX + c e ≤ B → marginalGain f st.setX e < c e * θ) →
        (modularSum c st.setY + c e ≤ B → marginalGain f st.setY e < c e * θ) →
        EDLPassInv f c M B ε V k (insert e scanned) st := by
      intro hrx hry
      exact
        { subX := hinv.subX, subY := hinv.subY, costX := hinv.costX, costY := hinv.costY,
          disj := hinv.disj, valX_eq := hinv.valX_eq, valY_eq := hinv.valY_eq,
          nodup_elems := hinv.nodup_elems, setX_eq := hinv.setX_eq, setY_eq := hinv.setY_eq,
          iter_le := hinv.iter_le, iter_mono := hinv.iter_mono, snapshots := hinv.snapshots,
          left_spec := hinv.left_spec, right_spec := hinv.right_spec, rej_prev := hinv.rej_prev,
          rej_cur := fun x hx hxX hxY => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ⟨hrx, hry⟩
            · exact hinv.rej_cur x hx' hxX hxY }
    have hgX_eq : f (insert e st.setX) - st.valX = marginalGain f st.setX e := by
      rw [hinv.valX_eq, marginalGain]
    have hgY_eq : f (insert e st.setY) - st.valY = marginalGain f st.setY e := by
      rw [hinv.valY_eq, marginalGain]
    by_cases hfitX : modularSum c st.setX + c e ≤ B <;>
      by_cases hfitY : modularSum c st.setY + c e ≤ B
    · simp only [hfitX, hfitY, ↓reduceIte, true_and]
      by_cases hdX : θ ≤ (f (insert e st.setX) - st.valX) / c e <;>
        by_cases hdY : θ ≤ (f (insert e st.setY) - st.valY) / c e
      · simp only [hdX, hdY, and_self, ↓reduceIte]
        by_cases hcmp : (f (insert e st.setY) - st.valY) / c e ≤
            (f (insert e st.setX) - st.valX) / c e
        · simp only [hcmp, ↓reduceIte]
          exact hleft_step hfitX
            (by rw [← hgX_eq]; linarith [(le_div_iff₀ hce).mp hdX])
            (fun _ => by rw [← hgX_eq, ← hgY_eq]; exact (div_le_div_iff_of_pos_right hce).mp hcmp)
        · simp only [hcmp, ↓reduceIte]
          exact hright_step hfitY
            (by rw [← hgY_eq]; linarith [(le_div_iff₀ hce).mp hdY])
            (fun _ => by
              rw [← hgX_eq, ← hgY_eq]
              exact ((div_lt_div_iff_of_pos_right hce).mp (lt_of_not_ge hcmp)).le)
      · simp only [hdX, hdY, and_false, ↓reduceIte]
        have hthX : c e * θ ≤ marginalGain f st.setX e := by
          rw [← hgX_eq]; linarith [(le_div_iff₀ hce).mp hdX]
        have hltY : marginalGain f st.setY e < c e * θ := by
          rw [← hgY_eq]; linarith [(div_lt_iff₀ hce).mp (lt_of_not_ge hdY)]
        exact hleft_step hfitX hthX (fun _ => hltY.le.trans hthX)
      · simp only [hdX, hdY, false_and, ↓reduceIte]
        have hthY : c e * θ ≤ marginalGain f st.setY e := by
          rw [← hgY_eq]; linarith [(le_div_iff₀ hce).mp hdY]
        have hltX : marginalGain f st.setX e < c e * θ := by
          rw [← hgX_eq]; linarith [(div_lt_iff₀ hce).mp (lt_of_not_ge hdX)]
        exact hright_step hfitY hthY (fun _ => hltX.le.trans hthY)
      · simp only [hdX, hdY, and_self, ↓reduceIte]
        exact hrej_step
          (fun _ => by rw [← hgX_eq]; linarith [(div_lt_iff₀ hce).mp (lt_of_not_ge hdX)])
          (fun _ => by rw [← hgY_eq]; linarith [(div_lt_iff₀ hce).mp (lt_of_not_ge hdY)])
    · simp only [hfitX, hfitY, ↓reduceIte, true_and, false_and, and_false]
      by_cases hdX : θ ≤ (f (insert e st.setX) - st.valX) / c e
      · simp only [hdX, ↓reduceIte]
        exact hleft_step hfitX
          (by rw [← hgX_eq]; linarith [(le_div_iff₀ hce).mp hdX])
          (fun h => (hfitY h).elim)
      · simp only [hdX, ↓reduceIte]
        exact hrej_step
          (fun _ => by rw [← hgX_eq]; linarith [(div_lt_iff₀ hce).mp (lt_of_not_ge hdX)])
          (fun h => (hfitY h).elim)
    · simp only [hfitX, hfitY, ↓reduceIte, true_and, false_and]
      by_cases hdY : θ ≤ (f (insert e st.setY) - st.valY) / c e
      · simp only [hdY, ↓reduceIte]
        exact hright_step hfitY
          (by rw [← hgY_eq]; linarith [(le_div_iff₀ hce).mp hdY])
          (fun h => (hfitX h).elim)
      · simp only [hdY, ↓reduceIte]
        exact hrej_step
          (fun h => (hfitX h).elim)
          (fun _ => by rw [← hgY_eq]; linarith [(div_lt_iff₀ hce).mp (lt_of_not_ge hdY)])
    · simp only [hfitX, hfitY, ↓reduceIte, false_and, and_self]
      exact hrej_step (fun h => (hfitX h).elim) (fun h => (hfitY h).elim)

private theorem edlIterPass_preserves
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {c : α → ℝ} {M B ε : ℝ} {V : Finset α}
    (hc_pos : ∀ e ∈ V, 0 < c e)
    (k : ℕ) (es : List α) (hes : ∀ e ∈ es, e ∈ V)
    (scanned : Finset α) (st : EDLState α)
    (hinv : EDLPassInv f c M B ε V k scanned st) :
    EDLPassInv f c M B ε V k (scanned ∪ es.toFinset)
      (edlIterPass f c B k (edlThreshold M B ε k) es st) := by
  induction es generalizing scanned st with
  | nil => simpa [edlIterPass] using hinv
  | cons e es ih =>
    have hU : scanned ∪ (e :: es).toFinset = insert e scanned ∪ es.toFinset := by
      ext x; simp
    rw [hU, edlIterPass]
    exact ih (fun x hx => hes x (List.mem_cons_of_mem e hx)) (insert e scanned) _
      (edlElemStep_preserves hf hc_pos (hes e List.mem_cons_self) hinv)

/-- Every prefix of the outer loop `edlLoop` satisfies `EDLTraceSpec`. -/
theorem edlLoop_traceSpec
    {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε : ℝ} (hB : 0 < B)
    (u : List α) (hc_pos : ∀ e ∈ u.toFinset, 0 < c e) (k : ℕ) :
    EDLTraceSpec f c M B ε u.toFinset k (edlLoop f c M B ε u k) := by
  induction k with
  | zero =>
    exact
      { subX := Finset.empty_subset _
        subY := Finset.empty_subset _
        costX := by simp [edlLoop, EDLState.empty, modularSum, hB.le]
        costY := by simp [edlLoop, EDLState.empty, modularSum, hB.le]
        disj := Finset.disjoint_empty_left _
        valX_eq := h0.symm
        valY_eq := h0.symm
        nodup_elems := List.nodup_nil
        setX_eq := rfl
        setY_eq := rfl
        iter_lt := by simp [edlLoop, EDLState.empty]
        iter_mono := List.Pairwise.nil
        snapshots := by simp [edlLoop, EDLState.empty]
        left_spec := by simp [edlLoop, EDLState.empty]
        right_spec := by simp [edlLoop, EDLState.empty]
        rej_after := by intro j hj; omega }
  | succ k ih =>
    have hpass0 : EDLPassInv f c M B ε u.toFinset k ∅ (edlLoop f c M B ε u k) :=
      { subX := ih.subX, subY := ih.subY, costX := ih.costX, costY := ih.costY,
        disj := ih.disj, valX_eq := ih.valX_eq, valY_eq := ih.valY_eq,
        nodup_elems := ih.nodup_elems, setX_eq := ih.setX_eq, setY_eq := ih.setY_eq,
        iter_le := fun ev hev => (ih.iter_lt ev hev).le,
        iter_mono := ih.iter_mono, snapshots := ih.snapshots,
        left_spec := ih.left_spec, right_spec := ih.right_spec,
        rej_prev := ih.rej_after, rej_cur := by simp }
    have hpass := edlIterPass_preserves hf hc_pos k u
      (fun e he => List.mem_toFinset.mpr he) ∅ (edlLoop f c M B ε u k) hpass0
    simp only [Finset.empty_union] at hpass
    change EDLPassInv f c M B ε u.toFinset k u.toFinset (edlLoop f c M B ε u (k + 1)) at hpass
    have hiter_lt : ∀ ev ∈ (edlLoop f c M B ε u (k + 1)).events, ev.iter < k + 1 :=
      fun ev hev => Nat.lt_succ_of_le (hpass.iter_le ev hev)
    refine
      { subX := hpass.subX, subY := hpass.subY, costX := hpass.costX, costY := hpass.costY,
        disj := hpass.disj, valX_eq := hpass.valX_eq, valY_eq := hpass.valY_eq,
        nodup_elems := hpass.nodup_elems, setX_eq := hpass.setX_eq, setY_eq := hpass.setY_eq,
        iter_lt := hiter_lt, iter_mono := hpass.iter_mono, snapshots := hpass.snapshots,
        left_spec := hpass.left_spec, right_spec := hpass.right_spec, rej_after := ?_ }
    intro j hj e he heX heY
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjk
    · exact hpass.rej_prev j hlt e he heX heY
    · subst hjk
      have hfx : xAfterIter (edlLoop f c M B ε u (j + 1)).events j =
          (edlLoop f c M B ε u (j + 1)).setX := by
        rw [hpass.setX_eq]
        unfold xAfterIter xListOf
        congr 2
        refine List.filter_congr fun ev hev => ?_
        have hle := hpass.iter_le ev hev
        by_cases hs : ev.side = .left <;> simp [hs, hle]
      have hfy : yAfterIter (edlLoop f c M B ε u (j + 1)).events j =
          (edlLoop f c M B ε u (j + 1)).setY := by
        rw [hpass.setY_eq]
        unfold yAfterIter yListOf
        congr 2
        refine List.filter_congr fun ev hev => ?_
        have hle := hpass.iter_le ev hev
        by_cases hs : ev.side = .right <;> simp [hs, hle]
      rw [hfx] at heX ⊢
      rw [hfy] at heY ⊢
      exact hpass.rej_cur e he heX heY

/-- Step 2 (`edlPhase2`) satisfies `EDLTraceSpec` on `xs.toFinset`. -/
theorem edlPhase2_traceSpec
    {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε : ℝ} (hB : 0 < B)
    (xs : List α) (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) :
    EDLTraceSpec f c M B ε xs.toFinset (edlLastIter ε + 1) (edlPhase2 f c M B ε xs) := by
  have h := edlLoop_traceSpec (M := M) (ε := ε) hf h0 hB xs.eraseDups
    (by simpa [List.toFinset_eraseDups] using hc_pos) (edlLastIter ε + 1)
  simpa [edlPhase2, List.toFinset_eraseDups] using h

end TraceSpec

/-! ## Oracle evaluation and `O(n log(1/ε) / ε)` query complexity of `edlQuery` -/

section EDLQueryComplexity

variable {α : Type} [DecidableEq α]

private theorem eval_edlElemStepM
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (i : ℕ) (θ : ℝ) (e : α) (st : EDLState α) :
    (edlElemStepM ValueQuery.ask c B i θ e st).eval oracle =
      edlElemStep (fun S => oracle (.value S)) c B i θ e st := by
  unfold edlElemStepM edlElemStep
  by_cases hmem : e ∈ st.setX ∨ e ∈ st.setY
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    by_cases hfitX : modularSum c st.setX + c e ≤ B <;>
      by_cases hfitY : modularSum c st.setY + c e ≤ B <;>
      simp only [hfitX, hfitY, ↓reduceIte, true_and, false_and, and_false,
        FreeM.eval_bind, FreeM.eval_pure, ValueQuery.eval_ask] <;>
      rfl

private theorem countQueries_edlElemStepM_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (i : ℕ) (θ : ℝ) (e : α) (st : EDLState α) :
    (edlElemStepM ValueQuery.ask c B i θ e st).countQueries oracle ≤ 2 := by
  unfold edlElemStepM
  by_cases hmem : e ∈ st.setX ∨ e ∈ st.setY
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    by_cases hfitX : modularSum c st.setX + c e ≤ B <;>
      by_cases hfitY : modularSum c st.setY + c e ≤ B <;>
      simp [hfitX, hfitY]

private theorem eval_edlIterPassM
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (i : ℕ) (θ : ℝ) (es : List α) (st : EDLState α) :
    (edlIterPassM ValueQuery.ask c B i θ es st).eval oracle =
      edlIterPass (fun S => oracle (.value S)) c B i θ es st := by
  induction es generalizing st with
  | nil => simp [edlIterPassM, edlIterPass]
  | cons e es ih =>
    simp only [edlIterPassM, edlIterPass, FreeM.eval_bind, eval_edlElemStepM]
    exact ih _

private theorem countQueries_edlIterPassM_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (B : ℝ)
    (i : ℕ) (θ : ℝ) (es : List α) (st : EDLState α) :
    (edlIterPassM ValueQuery.ask c B i θ es st).countQueries oracle ≤ 2 * es.length := by
  induction es generalizing st with
  | nil => simp [edlIterPassM]
  | cons e es ih =>
    simp only [edlIterPassM, FreeM.countQueries_bind, List.length_cons]
    have h1 := countQueries_edlElemStepM_le oracle c B i θ e st
    have h2 := ih ((edlElemStepM ValueQuery.ask c B i θ e st).eval oracle)
    omega

private theorem eval_edlLoopM
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (M B ε : ℝ)
    (u : List α) (k : ℕ) :
    (edlLoopM ValueQuery.ask c M B ε u k).eval oracle =
      edlLoop (fun S => oracle (.value S)) c M B ε u k := by
  induction k with
  | zero => simp [edlLoopM, edlLoop]
  | succ k ih =>
    simp only [edlLoopM, edlLoop, FreeM.eval_bind, eval_edlIterPassM, ih]

private theorem countQueries_edlLoopM_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι) (c : α → ℝ) (M B ε : ℝ)
    (u : List α) (k : ℕ) :
    (edlLoopM ValueQuery.ask c M B ε u k).countQueries oracle ≤ 2 * k * u.length := by
  induction k with
  | zero => simp [edlLoopM]
  | succ k ih =>
    simp only [edlLoopM, FreeM.countQueries_bind]
    have h2 := countQueries_edlIterPassM_le oracle c B k (edlThreshold M B ε k) u
      ((edlLoopM ValueQuery.ask c M B ε u k).eval oracle)
    have hmul : 2 * (k + 1) * u.length = 2 * k * u.length + 2 * u.length := by ring
    omega

/-- Evaluating `edlQuery` against `oracle` agrees with pure `edl`. -/
theorem eval_edlQuery
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (xs : List α) (c : α → ℝ) (B ε : ℝ) :
    (edlQuery xs c B ε).eval oracle =
      edl (fun S => oracle (.value S)) c B ε xs := by
  unfold edlQuery edlM edl
  dsimp only
  split_ifs
  · simp
  · simp only [FreeM.eval_bind, FreeM.eval_pure, eval_edlLoopM, eval_la17WithBestM_ask]

/-- Evaluating `edlQuery` against `ValueQuery.oracleOf f` recovers `edl f c B ε xs`. -/
theorem eval_edlQuery_oracleOf
    (f : Finset α → ℝ) (xs : List α) (c : α → ℝ) (B ε : ℝ) :
    (edlQuery xs c B ε).eval (ValueQuery.oracleOf f) = edl f c B ε xs := by
  simpa [ValueQuery.oracleOf] using eval_edlQuery (ValueQuery.oracleOf f) xs c B ε

/-- Exact pointwise linear-in-`n` query bound for `edlQuery`: at most
`(2 * edlLastIter ε + 7) * xs.length` value-oracle queries against any oracle. -/
theorem countQueries_edlQuery_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (xs : List α) (c : α → ℝ) (B ε : ℝ) :
    (edlQuery xs c B ε).countQueries oracle ≤ (2 * edlLastIter ε + 7) * xs.length := by
  unfold edlQuery edlM
  dsimp only
  split_ifs with hemp
  · simp
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure]
    have h1 := countQueries_la17WithBestM_ask_le oracle xs.eraseDups c B
    have h2 := countQueries_edlLoopM_le oracle c
      ((la17WithBestM ValueQuery.ask c B xs.eraseDups).eval oracle).solVal B ε
      xs.eraseDups (edlLastIter ε + 1)
    have hlen : xs.eraseDups.length ≤ xs.length := by
      rw [List.length_eraseDups]
      exact List.toFinset_card_le xs
    have hcomb : 5 * xs.eraseDups.length + 2 * (edlLastIter ε + 1) * xs.eraseDups.length =
        (2 * edlLastIter ε + 7) * xs.eraseDups.length := by ring
    have hmono : (2 * edlLastIter ε + 7) * xs.eraseDups.length ≤
        (2 * edlLastIter ε + 7) * xs.length :=
      Nat.mul_le_mul_left _ hlen
    omega

/-- Uniform `Cslib.Query.UpperBound`: for fixed `ε`, `edlQuery` makes `O(n)` value queries. -/
theorem edlQuery_upperBound (c : α → ℝ) (B ε : ℝ) :
    UpperBound (fun xs : List α => edlQuery xs c B ε) List.length
      (fun n => (2 * edlLastIter ε + 7) * n) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul_left _ h)
    (fun oracle xs => countQueries_edlQuery_le oracle xs c B ε)

/-- Explicit `O(n (1 + log(1/ε)) / ε)` query bound for every `ε ∈ (0, 1)`. -/
theorem countQueries_edlQuery_real_le
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (xs : List α) (c : α → ℝ) (B : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((edlQuery xs c B ε).countQueries oracle : ℝ) ≤
      300 * (xs.length : ℝ) * (1 + Real.log (1 / ε)) / ε := by
  have hnat : ((edlQuery xs c B ε).countQueries oracle : ℝ) ≤
      ((2 * edlLastIter ε + 7 : ℕ) : ℝ) * (xs.length : ℝ) := by
    exact_mod_cast countQueries_edlQuery_le oracle xs c B ε
  have hbound := edlLastIter_real_bound hε0 hε1
  have hmul : ((2 * edlLastIter ε + 7 : ℕ) : ℝ) * (xs.length : ℝ) ≤
      (300 * (1 + Real.log (1 / ε)) / ε) * (xs.length : ℝ) :=
    mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)
  linarith [show (300 * (1 + Real.log (1 / ε)) / ε) * (xs.length : ℝ) =
      300 * (xs.length : ℝ) * (1 + Real.log (1 / ε)) / ε by ring]

/-- Explicit `O(n log(1/ε) / ε)` query bound for every `ε ∈ (0, 1/2]` (`main.tex:511`). -/
theorem countQueries_edlQuery_real_le_half
    (oracle : {ι : Type} → ValueQuery α ℝ ι → ι)
    (xs : List α) (c : α → ℝ) (B : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((edlQuery xs c B ε).countQueries oracle : ℝ) ≤
      650 * (xs.length : ℝ) * Real.log (1 / ε) / ε := by
  have hnat : ((edlQuery xs c B ε).countQueries oracle : ℝ) ≤
      ((2 * edlLastIter ε + 7 : ℕ) : ℝ) * (xs.length : ℝ) := by
    exact_mod_cast countQueries_edlQuery_le oracle xs c B ε
  have hbound := edlLastIter_real_bound_half hε0 hε_half
  have hmul : ((2 * edlLastIter ε + 7 : ℕ) : ℝ) * (xs.length : ℝ) ≤
      (650 * Real.log (1 / ε) / ε) * (xs.length : ℝ) :=
    mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)
  linarith [show (650 * Real.log (1 / ε) / ε) * (xs.length : ℝ) =
      650 * (xs.length : ℝ) * Real.log (1 / ε) / ε by ring]

end EDLQueryComplexity

end Papers.arxiv_2405_12252
