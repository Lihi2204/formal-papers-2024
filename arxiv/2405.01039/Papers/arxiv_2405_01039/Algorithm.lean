module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01039.OracleProcedure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2, Complexity Theorem (`th:complexity`), and Worst-Case Delay (`th:delay`)

This module formalizes Algorithm 2 (Section 3, p. 12) of Yasuko Matsui, Takeshi Naitoh, and
Ping Zhan, *"A first efficient algorithm for enumerating all the extreme points of a bisubmodular
polyhedron"* (`arXiv:2405.01039`), instrumented in `Cslib.Algorithms.Lean.TimeM ℕ` with explicit
working-space accounting, and proves its two headline complexity results:

## Main definitions

* `computeOptVertexM`: Computes the root extreme point `x^*` via eqs. `eq:x^*_1`–`eq:x^*_2` in
  `O(n)` time (`n` oracle calls).
* `algorithm2InitM`: Initialization phase of Algorithm 2 computing `(x^*, d^*, A_R^{x^*})` in
  `O(n^3)` time.
* `algorithm2ReverseProbeM`: Single reverse-traverse candidate test using `computeCapacityM`
  (`≤ 4` oracle queries, `O(n)` ops) and `computeLocalSearchArcM` (`O(n^2)` time & oracle calls),
  without constructing the full Hasse diagram of the candidate vertex.
* `algorithm2StepM`, `algorithm2LoopM`, `algorithm2RunM`: Literal memoryless iterative
  implementation of Algorithm 2 in `TimeM ℕ`, keeping only the current vertex state
  `(xhat, dhat, A_R^{xhat}, idx)` in `O(n^2)` working memory.
* `algorithm2EventCost`: Exact per-event tick cost of Algorithm 2 on `ReverseSearchEvent`.
* `algorithm2WorkingSpace`: Explicit elementary working-memory cell footprint (`10n^2 + 12n + 1`).

## Main results

* `algorithm2RunM_simulates`: Exact output and tick-count equivalence between `algorithm2RunM` and
  `reverseSearchTrace (bisubmodularLocalSearchSystem hf)`.
* `algorithm2_complexity` (**Theorem `th:complexity`**): Algorithm 2 enumerates all extreme points
  of `P_*(f)` without duplicates in `O(n^4 |V|)` time & oracle calls and `O(n^2)` working space.
* `algorithm2_delay` (**Proposition `th:delay`**): The worst-case delay between consecutive
  outputs (as well as initialization and termination) is `O(n^6)`.
-/

public section

namespace Papers.arxiv_2405_01039

open Cslib.Algorithms.Lean Finset Set

section Algorithm2

variable {n : ℕ}

/-! ### `O(n)` root vertex computation (`eq:x^*_1`, `eq:x^*_2`) -/

/-- Auxiliary descending pass computing `optVertex f` from index `k - 1` down to `0`, carrying
`prev = f (tailPos k)` (or `0` when `k = n`). Runs in `2 * k` ticks (`k` oracle queries). -/
noncomputable def computeOptVertexAuxM (f : SignedSubset (Fin n) → ℝ) :
    (k : ℕ) → k ≤ n → ℝ → (Fin n → ℝ) → TimeM ℕ (Fin n → ℝ)
  | 0, _, _, acc => pure acc
  | k + 1, hk, prev, acc => do
    let idx : Fin n := ⟨k, hk⟩
    let cur ← oracleQuery f (tailPos idx)
    TimeM.tick 1
    computeOptVertexAuxM f k (Nat.le_of_lt hk) cur (Function.update acc idx (cur - prev))

/-- Compute the root extreme point `x^* = optVertex f` via eqs. `eq:x^*_1`–`eq:x^*_2` in
`≤ 2 * n + 1` ticks (`n` oracle queries). -/
noncomputable def computeOptVertexM (f : SignedSubset (Fin n) → ℝ) : TimeM ℕ (Fin n → ℝ) := do
  TimeM.tick 1
  computeOptVertexAuxM f n le_rfl 0 (fun _ => 0)

theorem computeOptVertexM_time_le (f : SignedSubset (Fin n) → ℝ) :
    (computeOptVertexM f).time ≤ 2 * n + 1 := by
  have haux : ∀ k (hk : k ≤ n) prev acc,
      (computeOptVertexAuxM f k hk prev acc).time = 2 * k := by
    intro k
    induction k with
    | zero => intro _ _ _; simp [computeOptVertexAuxM, TimeM.time_pure]
    | succ k ih =>
      intro hk prev acc
      simp only [computeOptVertexAuxM, TimeM.time_bind, oracleQuery_time, TimeM.time_tick, ih]
      omega
  simp only [computeOptVertexM, TimeM.time_bind, TimeM.time_tick, haux]
  omega

theorem computeOptVertexM_spec {f : SignedSubset (Fin n) → ℝ} (h0 : f ∅ = 0) :
    (computeOptVertexM f).ret = optVertex f ∧ (computeOptVertexM f).time ≤ 2 * n + 1 := by
  refine ⟨?_, computeOptVertexM_time_le f⟩
  have haux : ∀ k (hk : k ≤ n) prev acc,
      (∀ hkn : k < n, prev = f (tailPos ⟨k, hkn⟩)) →
      (k = n → prev = 0) →
      (∀ i : Fin n, k ≤ i.val → acc i = optVertex f i) →
      (computeOptVertexAuxM f k hk prev acc).ret = optVertex f := by
    intro k
    induction k with
    | zero =>
      intro _ _ acc _ _ hacc
      simp only [computeOptVertexAuxM, TimeM.ret_pure]
      funext i; exact hacc i (Nat.zero_le _)
    | succ k ih =>
      intro hk prev acc hlt heq hacc
      simp only [computeOptVertexAuxM, TimeM.ret_bind, oracleQuery_ret]
      refine ih (Nat.le_of_lt hk) _ _ (fun _ => rfl) (fun h => by omega) fun i hi => ?_
      by_cases hik : i.val = k
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
        subst hi_eq
        simp only [Function.update_self, optVertex_apply]
        by_cases hkn : k + 1 < n
        · have hstrict : strictTailPos (⟨k, hk⟩ : Fin n) = tailPos ⟨k + 1, hkn⟩ := by
            ext r
            · simp only [mem_strictTailPos_pos, mem_tailPos_pos, Fin.lt_def, Fin.le_iff_val_le_val]
              omega
            · simp [strictTailPos_neg, tailPos_neg]
          rw [hlt hkn, hstrict]
        · have hstrict : strictTailPos (⟨k, hk⟩ : Fin n) = ∅ := by
            ext r
            · simp only [mem_strictTailPos_pos, SignedSubset.pos_empty, Finset.notMem_empty,
                iff_false, Fin.lt_def]
              omega
            · simp [strictTailPos_neg, SignedSubset.neg_empty]
          rw [heq (by omega), hstrict, h0]
      · have hne : i ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
        rw [Function.update_of_ne hne]
        exact hacc i (by omega)
  simp only [computeOptVertexM, TimeM.ret_bind]
  exact haux n le_rfl 0 (fun _ => 0) (fun h => absurd h (lt_irrefl n)) (fun _ => rfl)
    (fun i hi => absurd hi (not_le.2 i.isLt))

/-! ### Initialization and single reverse-traverse candidate probe -/

/-- Initialization phase of Algorithm 2: compute `x^*` (`O(n)`) and call Procedure 1 at `x^*`
(`O(n^3)`), producing `(x^*, d^*, A_R^{x^*})`. -/
noncomputable def algorithm2InitM (f : SignedSubset (Fin n) → ℝ) :
    TimeM ℕ ((Fin n → ℝ) × VertexOracleData n × List (Fin n → ℤ)) := do
  let xStar ← computeOptVertexM f
  let res ← procedure1M f xStar
  pure (xStar, res.1, res.2)

theorem algorithm2InitM_time_le (f : SignedSubset (Fin n) → ℝ) :
    (algorithm2InitM f).time ≤ 4 * n ^ 3 + 19 * n ^ 2 + 6 * n + 1 := by
  simp only [algorithm2InitM, TimeM.time_bind, TimeM.time_pure]
  have h1 := computeOptVertexM_time_le f
  have h2 := procedure1M_time_le f (computeOptVertexM f).ret
  omega

theorem algorithm2InitM_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f) :
    (algorithm2InitM f).ret.1 = optVertex f ∧
    (algorithm2InitM f).ret.2.1.IsValid f (optVertex f) ∧
    (algorithm2InitM f).ret.2.2 = reverseArcList f (optVertex f) ∧
    (algorithm2InitM f).time ≤ 4 * n ^ 3 + 19 * n ^ 2 + 6 * n + 1 := by
  have hopt := computeOptVertexM_spec hf.map_empty
  have hproc := procedure1M_spec hf (optVertex_mem_extremePoints hf)
  refine ⟨?_, ?_, ?_, algorithm2InitM_time_le f⟩
  · simp [algorithm2InitM, TimeM.ret_bind, hopt.1]
  · simp only [algorithm2InitM, TimeM.ret_bind, TimeM.ret_pure, hopt.1]
    exact hproc.1
  · simp only [algorithm2InitM, TimeM.ret_bind, TimeM.ret_pure, hopt.1]
    exact hproc.2.1

/-- Reverse-traverse candidate check at current vertex `(xhat, dhat)` along arc `a ∈ A_R^{xhat}`:
1. Evaluate capacity `c = arcCapacity f xhat a` (`≤ 2n + 8` ticks, `≤ 4` oracle queries).
2. Form adjacent vertex `x = xhat + c • a` (`n` ticks).
3. Evaluate `localSearchArc f x` via `computeLocalSearchArcM` (`≤ 20n^2 + 11n` ticks, without
   constructing all of `ℋ(x)`).
4. Test whether `localSearchArc f x = -a` (`n + 1` ticks).
Total cost: `≤ 20 * n^2 + 15 * n + 9` ticks (`O(n^2)`). -/
noncomputable def algorithm2ReverseProbeM (f : SignedSubset (Fin n) → ℝ)
    (xhat : Fin n → ℝ) (dhat : VertexOracleData n) (a : Fin n → ℤ) :
    TimeM ℕ ((Fin n → ℝ) × Bool) := do
  let c ← computeCapacityM f dhat a
  TimeM.tick n
  let x := xhat + c • arcReal a
  let aStarOpt ← computeLocalSearchArcM f x
  TimeM.tick (n + 1)
  let isRev := match aStarOpt with
    | some aStar => decide (aStar = -a)
    | none => false
  pure (x, isRev)

theorem algorithm2ReverseProbeM_time_le (f : SignedSubset (Fin n) → ℝ)
    (xhat : Fin n → ℝ) (dhat : VertexOracleData n) (a : Fin n → ℤ) :
    (algorithm2ReverseProbeM f xhat dhat a).time ≤ 20 * n ^ 2 + 15 * n + 9 := by
  simp only [algorithm2ReverseProbeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have h1 := computeCapacityM_time_le f dhat a
  have h2 := computeLocalSearchArcM_time_le f
    (xhat + (computeCapacityM f dhat a).ret • arcReal a)
  omega

theorem algorithm2ReverseProbeM_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {xhat : Fin n → ℝ} (hxhat : xhat ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {dhat : VertexOracleData n} (hdhat : dhat.IsValid f xhat)
    {a : Fin n → ℤ} (ha : a ∈ reverseArcSet f xhat) :
    (algorithm2ReverseProbeM f xhat dhat a).ret.1 =
      xhat + arcCapacity f xhat a • arcReal a ∧
    ((algorithm2ReverseProbeM f xhat dhat a).ret.2 = true ↔
      localSearchFn f (xhat + arcCapacity f xhat a • arcReal a) = xhat) ∧
    (algorithm2ReverseProbeM f xhat dhat a).time ≤ 20 * n ^ 2 + 15 * n + 9 := by
  classical
  have ⟨haH, haDown⟩ := mem_reverseArcSet_iff.1 ha
  have hcap := (computeCapacityM_spec hf hxhat hdhat haH).1
  set x := xhat + arcCapacity f xhat a • arcReal a
  have hstep := step_along_vertexHasse hf hxhat haH
  have hx_ext : x ∈ extremePoints ℝ (bisubmodularPolyhedron f) := hstep.2.1
  have hneg_H : -a ∈ (vertexHasse f x).arcs := hstep.2.2.2.2.2.1
  have hneg_up : IsUpwardArc (-a) := isUpwardArc_neg_iff.2 haDown
  have hx_ne_opt : x ≠ optVertex f := by
    intro hopt
    exact (no_upward_hasse_iff_eq_optVertex hf hx_ext).2 hopt (-a) hneg_H hneg_up
  have hloc := (computeLocalSearchArcM_spec hf hx_ext).1
  simp only [hx_ne_opt, ↓reduceIte] at hloc
  refine ⟨?_, ?_, algorithm2ReverseProbeM_time_le f xhat dhat a⟩
  · simp [algorithm2ReverseProbeM, TimeM.ret_bind, hcap, x]
  · simp only [algorithm2ReverseProbeM, TimeM.ret_bind, TimeM.ret_pure, hcap]
    change (match (computeLocalSearchArcM f x).ret with
      | some aStar => decide (aStar = -a)
      | none => false) = true ↔ localSearchFn f x = xhat
    rw [hloc]
    simp only [decide_eq_true_eq]
    have hback := (step_neg_arc_eq_self hf hxhat haH).2
    have hgx : localSearchFn f x =
        x + arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x) :=
      localSearchFn_of_ne hx_ne_opt
    constructor
    · intro hEq
      rw [hgx, hEq]; exact hback
    · intro hEq
      rw [hgx] at hEq
      have hpos1 :=
        (step_along_vertexHasse hf hx_ext (localSearchArc_mem_hasse hf hx_ext hx_ne_opt)).1
      have hpos2 := (step_along_vertexHasse hf hx_ext hneg_H).1
      have hmul : arcCapacity f x (localSearchArc f x) • arcReal (localSearchArc f x) =
          arcCapacity f x (-a) • arcReal (-a) := add_left_cancel (hEq.trans hback.symm)
      have hsmul : arcReal (localSearchArc f x) =
          (arcCapacity f x (-a) / arcCapacity f x (localSearchArc f x)) • arcReal (-a) := by
        have hinv := congrArg (fun z => (arcCapacity f x (localSearchArc f x))⁻¹ • z) hmul
        simp only [inv_smul_smul₀ hpos1.ne', smul_smul] at hinv
        simpa [div_eq_inv_mul] using hinv
      exact eq_of_isBidirectedBoundary_smul_eq
        ((vertexHasse f x).valid _ (localSearchArc_mem_hasse hf hx_ext hx_ne_opt))
        ((vertexHasse f x).valid _ hneg_H) (div_pos hpos2 hpos1) hsmul

/-! ### Memoryless iterative Algorithm 2 (`TimeM ℕ`) and space accounting -/

/-- Cached state of the memoryless iterative Algorithm 2 (`O(n^2)` working cells):
current extreme point `xhat`, its `VertexOracleData`, its ordered reverse arc list `A_R^{xhat}`,
and its current scan index `idx`. -/
abbrev Alg2State (n : ℕ) :=
  (Fin n → ℝ) × VertexOracleData n × List (Fin n → ℤ) × ℕ

/-- Explicit working-memory cell footprint of Algorithm 2:
current vertex (`n`) + current `VertexOracleData` (`2n^2 + 3n`) + current `A_R` (`≤ 3n^2`) +
index (`1`) + candidate vertex (`n`) + candidate `VertexOracleData` (`2n^2 + 3n`) + reverse chain
buffer (`4n`) + next `A_R` (`≤ 3n^2`). Total: `10 * n^2 + 12 * n + 1 = O(n^2)` cells (zero
recursion stack and zero storage of previously enumerated vertices). -/
def algorithm2WorkingSpace (n : ℕ) : ℕ :=
  2 * VertexOracleData.spaceCells n + 2 * (3 * n ^ 2) + 6 * n + 1

theorem algorithm2WorkingSpace_eq (n : ℕ) :
    algorithm2WorkingSpace n = 10 * n ^ 2 + 12 * n + 1 := by
  simp only [algorithm2WorkingSpace, VertexOracleData.spaceCells_eq]; ring

theorem algorithm2WorkingSpace_le (n : ℕ) :
    algorithm2WorkingSpace n ≤ 12 * (n + 1) ^ 2 := by
  rw [algorithm2WorkingSpace_eq]; nlinarith

/-- Single step of the memoryless iterative **Algorithm 2** (Section 3, p. 12) in `TimeM ℕ`:
* If `idx < arcsHat.length`, probe `a = arcsHat[idx]` in `O(n^2)` time (`algorithm2ReverseProbeM`).
  - On reverse accept (`a^* = -a`), call Procedure 1 at the new child `x` (`O(n^3)`), emit `x`,
    and descend to `(x, dNew, arcsNew, 0)`.
  - On reverse reject, reuse `(dhat, arcsHat)` in-place and advance to `idx + 1` (`O(n^2)` total).
* Otherwise, evaluate `localSearchArc` from cached `dhat` (`O(n^2)`, zero oracle calls):
  - If `none` (at `x^*`), terminate.
  - If `some aStar`, compute `c` (`≤ 4` oracle queries), step to parent `p = xhat + c • aStar`,
    restore `(dP, arcsP) ← procedure1M f p` (`O(n^3)`), locate `-aStar` in `arcsP` (`≤ n^2 + 1`
    ticks), and resume at `(p, dP, arcsP, arcsP.idxOf (-aStar) + 1)`. -/
noncomputable def algorithm2StepM (f : SignedSubset (Fin n) → ℝ)
    (st : Alg2State n) : TimeM ℕ (Option (Alg2State n) × Option (Fin n → ℝ)) :=
  let (xhat, dhat, arcsHat, idx) := st
  if h : idx < arcsHat.length then do
    let a := arcsHat[idx]
    let probe ← algorithm2ReverseProbeM f xhat dhat a
    if probe.2 then
      let res ← procedure1M f probe.1
      pure (some (probe.1, res.1, res.2, 0), some probe.1)
    else
      pure (some (xhat, dhat, arcsHat, idx + 1), none)
  else do
    let aStarOpt ← computeLocalSearchArcFromDataM dhat
    match aStarOpt with
    | none => pure (none, none)
    | some aStar =>
      let c ← computeCapacityM f dhat aStar
      TimeM.tick n
      let p := xhat + c • arcReal aStar
      let resP ← procedure1M f p
      TimeM.tick (resP.2.length + 1)
      let j := resP.2.idxOf (-aStar)
      pure (some (p, resP.1, resP.2, j + 1), none)

/-- Iterate `algorithm2StepM` for up to `fuel` steps, collecting emitted extreme points in order. -/
noncomputable def algorithm2LoopM (f : SignedSubset (Fin n) → ℝ) :
    ℕ → Alg2State n → TimeM ℕ (List (Fin n → ℝ))
  | 0, _ => pure []
  | fuel + 1, st => do
    let stepRes ← algorithm2StepM f st
    match stepRes.1 with
    | none => pure (stepRes.2.toList)
    | some st' =>
      let rest ← algorithm2LoopM f fuel st'
      pure (stepRes.2.toList ++ rest)

/-- Complete instrumented **Algorithm 2** (Section 3, p. 12): initializes `(x^*, d^*, A_R^{x^*})`,
emits `x^*`, and runs the memoryless iterative loop for `fuel` steps. -/
noncomputable def algorithm2RunM (f : SignedSubset (Fin n) → ℝ) (fuel : ℕ) :
    TimeM ℕ (List (Fin n → ℝ)) := do
  let init ← algorithm2InitM f
  let tail ← algorithm2LoopM f fuel (init.1, init.2.1, init.2.2, 0)
  pure (init.1 :: tail)

/-- Exact per-event tick cost of Algorithm 2 on each `ReverseSearchEvent`, matching
`algorithm2StepM.time` identically on every reachable state. -/
noncomputable def algorithm2EventCost (f : SignedSubset (Fin n) → ℝ) :
    ReverseSearchEvent (Fin n → ℝ) → ℕ
  | .reverseAccept v u idx =>
      let res := (procedure1M f v).ret
      (algorithm2ReverseProbeM f v res.1 (res.2.getD idx 0)).time + (procedure1M f u).time
  | .reverseReject v _ idx =>
      let res := (procedure1M f v).ret
      (algorithm2ReverseProbeM f v res.1 (res.2.getD idx 0)).time
  | .forwardStep v p =>
      let res := (procedure1M f v).ret
      let aStar := (computeLocalSearchArcFromDataM res.1).ret.getD 0
      let resP := procedure1M f p
      (computeLocalSearchArcFromDataM res.1).time +
        (computeCapacityM f res.1 aStar).time + n + resP.time + (resP.ret.2.length + 1)
  | .stop v =>
      let res := (procedure1M f v).ret
      (computeLocalSearchArcFromDataM res.1).time

theorem algorithm2EventCost_reverseReject_le (f : SignedSubset (Fin n) → ℝ)
    (v u : Fin n → ℝ) (idx : ℕ) :
    algorithm2EventCost f (.reverseReject v u idx) ≤ 20 * n ^ 2 + 15 * n + 9 :=
  algorithm2ReverseProbeM_time_le f v _ _

theorem algorithm2EventCost_reverseAccept_le (f : SignedSubset (Fin n) → ℝ)
    (v u : Fin n → ℝ) (idx : ℕ) :
    algorithm2EventCost f (.reverseAccept v u idx) ≤ 4 * n ^ 3 + 39 * n ^ 2 + 19 * n + 9 := by
  simp only [algorithm2EventCost]
  have h1 := algorithm2ReverseProbeM_time_le f v (procedure1M f v).ret.1
    ((procedure1M f v).ret.2.getD idx 0)
  have h2 := procedure1M_time_le f u
  omega

theorem algorithm2EventCost_forwardStep_le {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) (v p : Fin n → ℝ)
    (hp : p ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    algorithm2EventCost f (.forwardStep v p) ≤ 4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9 := by
  simp only [algorithm2EventCost]
  have h1 := computeLocalSearchArcFromDataM_time_le (procedure1M f v).ret.1
  have h2 := computeCapacityM_time_le f (procedure1M f v).ret.1
    ((computeLocalSearchArcFromDataM (procedure1M f v).ret.1).ret.getD 0)
  have h3 := procedure1M_time_le f p
  have hlen : (procedure1M f p).ret.2.length ≤ n ^ 2 := by
    rw [(procedure1M_spec hf hp).2.1]
    exact length_reverseArcList_le f p
  omega

theorem algorithm2EventCost_stop_le (f : SignedSubset (Fin n) → ℝ) (v : Fin n → ℝ) :
    algorithm2EventCost f (.stop v) ≤ 5 * n ^ 2 + 7 * n :=
  computeLocalSearchArcFromDataM_time_le _

/-! ### Exact simulation of Algorithm 1 by Algorithm 2 -/

private lemma idxOf_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {L : List α} {g : α → β} (hinj : ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b)
    {a : α} (ha : a ∈ L) :
    (L.map g).idxOf (g a) = L.idxOf a := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hne : g x ≠ g a := fun h =>
        hxa (hinj x (List.mem_cons_self ..) a ha h)
      have ha_xs : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm hxa)
      have hbeq1 : (g x == g a) = false := beq_false_of_ne hne
      have hbeq2 : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq1, hbeq2]
      rw [ih (fun u hu v hv h => hinj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) h)
        ha_xs]

/-- Exact single-step simulation: on any valid cached state `(v, (procedure1M f v).ret.1,
(procedure1M f v).ret.2, idx)` with `v ∈ P_*(f)`, `algorithm2StepM` produces the exact same
transition and output as `reverseSearchStep (bisubmodularLocalSearchSystem hf) v idx`, with
exact tick count `algorithm2EventCost f ev`. -/
theorem algorithm2StepM_simulates {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {v : Fin n → ℝ} (hv : v ∈ extremePoints ℝ (bisubmodularPolyhedron f)) (idx : ℕ) :
    let S := bisubmodularLocalSearchSystem hf
    let resV := (procedure1M f v).ret
    let stepM := algorithm2StepM f (v, resV.1, resV.2, idx)
    let stepA := reverseSearchStep S v idx
    stepM.ret.2 = stepA.1.output? ∧
    stepM.ret.1 = (stepA.2.map fun q =>
      (q.1, (procedure1M f q.1).ret.1, (procedure1M f q.1).ret.2, q.2)) ∧
    stepM.time = algorithm2EventCost f stepA.1 := by
  classical
  intro S resV stepM stepA
  have ⟨hdV, harcsV, _⟩ := procedure1M_spec hf hv
  have hadjV : S.adj v = (reverseArcList f v).map (fun a => v + arcCapacity f v a • arcReal a) :=
    bisubmodularLocalSearchSystem_adj hf v
  have hlen_eq : (procedure1M f v).ret.2.length = (S.adj v).length := by
    rw [harcsV, hadjV, List.length_map]
  by_cases hlt : idx < (procedure1M f v).ret.2.length
  · have hltS : idx < (S.adj v).length := hlen_eq ▸ hlt
    have hgetD : (procedure1M f v).ret.2.getD idx 0 = (procedure1M f v).ret.2[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have ha_list : (procedure1M f v).ret.2[idx] ∈ reverseArcList f v :=
      harcsV ▸ List.getElem_mem hlt
    have ha_set : (procedure1M f v).ret.2[idx] ∈ reverseArcSet f v :=
      mem_reverseArcList_iff.1 ha_list
    have hu_eq : (S.adj v)[idx] =
        v + arcCapacity f v (procedure1M f v).ret.2[idx] •
          arcReal (procedure1M f v).ret.2[idx] := by
      have hidx_rev : idx < (reverseArcList f v).length := harcsV ▸ hlt
      have h1 : (S.adj v)[idx] =
          ((reverseArcList f v).map (fun b => v + arcCapacity f v b • arcReal b))[idx]'(by
            rw [List.length_map]; exact hidx_rev) := by
        simp only [hadjV]
      have hget : (reverseArcList f v)[idx]'hidx_rev = (procedure1M f v).ret.2[idx] :=
        List.getElem_of_eq harcsV.symm hidx_rev
      rw [h1, List.getElem_map, hget]
    have hprobe := algorithm2ReverseProbeM_spec hf hv hdV ha_set
    have hpar_eq : S.parent (S.adj v)[idx] = localSearchFn f (S.adj v)[idx] :=
      bisubmodularLocalSearchSystem_parent hf _
    have hstepA_eq := reverseSearchStep_of_lt S v hltS
    by_cases hrev :
        (algorithm2ReverseProbeM f v (procedure1M f v).ret.1 (procedure1M f v).ret.2[idx]).ret.2 =
          true
    · have hp : S.parent (S.adj v)[idx] = v := by
        rw [hpar_eq, hu_eq]; exact hprobe.2.1.1 hrev
      have hA : stepA = (.reverseAccept v (S.adj v)[idx] idx, some ((S.adj v)[idx], 0)) := by
        dsimp only [stepA]; rw [hstepA_eq]; simp only [hp, ↓reduceIte]
      have hret1 :
          (algorithm2ReverseProbeM f v (procedure1M f v).ret.1 (procedure1M f v).ret.2[idx]).ret.1 =
            (S.adj v)[idx] :=
        hprobe.1.trans hu_eq.symm
      rw [hA]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hrev, ↓reduceIte,
          TimeM.ret_pure, hret1, ReverseSearchEvent.output?_reverseAccept]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hrev, ↓reduceIte,
          TimeM.ret_pure, hret1, Option.map_some]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.time_bind, hrev, ↓reduceIte,
          TimeM.time_pure, hret1, Nat.add_zero, algorithm2EventCost, hgetD]
    · have hnp : S.parent (S.adj v)[idx] ≠ v := by
        rw [hpar_eq, hu_eq]; intro h; exact hrev (hprobe.2.1.2 h)
      have hA : stepA = (.reverseReject v (S.adj v)[idx] idx, some (v, idx + 1)) := by
        dsimp only [stepA]; rw [hstepA_eq]; simp only [hnp, ↓reduceIte]
      rw [hA]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hrev, Bool.false_eq_true, ↓reduceIte,
          TimeM.ret_pure, ReverseSearchEvent.output?_reverseReject]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hrev, Bool.false_eq_true, ↓reduceIte,
          TimeM.ret_pure, Option.map_some]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.time_bind, hrev, Bool.false_eq_true, ↓reduceIte,
          TimeM.time_pure, Nat.add_zero, algorithm2EventCost, hgetD]
  · have hnotS : ¬ idx < (S.adj v).length := hlen_eq ▸ hlt
    have hstepA_eq := reverseSearchStep_of_not_lt S v hnotS
    have hloc := computeLocalSearchArcFromDataM_spec hf hv hdV
    have hroot_eq : S.root = optVertex f := bisubmodularLocalSearchSystem_root hf
    by_cases hopt : v = optVertex f
    · have hloc' : (computeLocalSearchArcFromDataM (procedure1M f v).ret.1).ret = none := by
        rw [hloc]; simp only [hopt, ↓reduceIte]
      have hA : stepA = (.stop v, none) := by
        dsimp only [stepA]; rw [hstepA_eq, hroot_eq]; simp only [hopt, ↓reduceIte]
      rw [hA]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hloc', TimeM.ret_pure,
          ReverseSearchEvent.output?_stop]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hloc', TimeM.ret_pure,
          Option.map_none]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.time_bind, hloc', TimeM.time_pure,
          Nat.add_zero, algorithm2EventCost]
    · have hloc' :
          (computeLocalSearchArcFromDataM (procedure1M f v).ret.1).ret =
            some (localSearchArc f v) := by
        rw [hloc]; simp only [hopt, ↓reduceIte]
      have hp_eq : S.parent v = localSearchFn f v := bisubmodularLocalSearchSystem_parent hf v
      have hA : stepA =
          (.forwardStep v (localSearchFn f v),
            some (localSearchFn f v, (S.adj (localSearchFn f v)).idxOf v + 1)) := by
        dsimp only [stepA]; rw [hstepA_eq, hroot_eq, hp_eq]; simp only [hopt, ↓reduceIte]
      set aStar := localSearchArc f v
      have haStar_H : aStar ∈ (vertexHasse f v).arcs := localSearchArc_mem_hasse hf hv hopt
      have hcap := (computeCapacityM_spec hf hv hdV haStar_H).1
      have hp_val : v + arcCapacity f v aStar • arcReal aStar = localSearchFn f v :=
        (localSearchFn_of_ne hopt).symm
      set p := localSearchFn f v
      have hp_ext : p ∈ extremePoints ℝ (bisubmodularPolyhedron f) :=
        localSearchFn_mem_extremePoints hf hv
      have ⟨_, harcsP, _⟩ := procedure1M_spec hf hp_ext
      have hidx_eq : (procedure1M f p).ret.2.idxOf (-aStar) = (S.adj p).idxOf v := by
        rw [harcsP, bisubmodularLocalSearchSystem_adj hf p]
        have hneg_mem : -aStar ∈ reverseArcList f p :=
          mem_reverseArcList_iff.2 (neg_localSearchArc_mem_reverseArcSet hf hv hopt)
        have hback : p + arcCapacity f p (-aStar) • arcReal (-aStar) = v := by
          have hrev := (step_neg_arc_eq_self hf hv haStar_H).2
          rwa [hp_val] at hrev
        have hinj : ∀ a₁ ∈ reverseArcList f p, ∀ a₂ ∈ reverseArcList f p,
            p + arcCapacity f p a₁ • arcReal a₁ = p + arcCapacity f p a₂ • arcReal a₂ →
              a₁ = a₂ := by
          intro a₁ ha₁ a₂ ha₂ heq
          have ha₁H := (mem_reverseArcSet_iff.1 (mem_reverseArcList_iff.1 ha₁)).1
          have ha₂H := (mem_reverseArcSet_iff.1 (mem_reverseArcList_iff.1 ha₂)).1
          have hpos₁ := (step_along_vertexHasse hf hp_ext ha₁H).1
          have hpos₂ := (step_along_vertexHasse hf hp_ext ha₂H).1
          have hmul : arcCapacity f p a₁ • arcReal a₁ = arcCapacity f p a₂ • arcReal a₂ :=
            add_left_cancel heq
          have hsmul : arcReal a₁ = (arcCapacity f p a₂ / arcCapacity f p a₁) • arcReal a₂ := by
            have hinv := congrArg (fun z => (arcCapacity f p a₁)⁻¹ • z) hmul
            simp only [inv_smul_smul₀ hpos₁.ne', smul_smul] at hinv
            simpa [div_eq_inv_mul] using hinv
          exact eq_of_isBidirectedBoundary_smul_eq ((vertexHasse f p).valid _ ha₁H)
            ((vertexHasse f p).valid _ ha₂H) (div_pos hpos₂ hpos₁) hsmul
        rw [← hback]
        exact (idxOf_map_injective hinj hneg_mem).symm
      rw [hA]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hloc', TimeM.ret_pure,
          ReverseSearchEvent.output?_forwardStep]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hloc', hcap, hp_val,
          TimeM.ret_pure, Option.map_some, hidx_eq]
      · dsimp only [stepM, algorithm2StepM, resV]
        simp only [hlt, ↓reduceDIte, TimeM.time_bind, hloc', hcap, hp_val,
          TimeM.time_tick, TimeM.time_pure, Nat.add_zero, algorithm2EventCost, Option.getD_some]
        ring

/-- Exact multi-step simulation of `reverseSearchIter` by `algorithm2LoopM`. -/
theorem algorithm2LoopM_simulates {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    (fuel : ℕ) :
    ∀ {v : Fin n → ℝ}, v ∈ extremePoints ℝ (bisubmodularPolyhedron f) → ∀ idx : ℕ,
      let S := bisubmodularLocalSearchSystem hf
      let resV := (procedure1M f v).ret
      let loopM := algorithm2LoopM f fuel (v, resV.1, resV.2, idx)
      let trace := reverseSearchIter S fuel v idx
      loopM.ret = trace.filterMap ReverseSearchEvent.output? ∧
      loopM.time = (trace.map (algorithm2EventCost f)).sum := by
  classical
  induction fuel with
  | zero =>
    intro v _ idx
    simp [algorithm2LoopM, TimeM.ret_pure, TimeM.time_pure, reverseSearchIter_zero]
  | succ fuel ih =>
    intro v hv idx
    dsimp only
    set S := bisubmodularLocalSearchSystem hf
    have hsim := algorithm2StepM_simulates hf hv idx
    have hvS : v ∈ S.verts := by
      rw [bisubmodularLocalSearchSystem_verts hf]; exact (Set.Finite.mem_toFinset _).2 hv
    rw [reverseSearchIter_succ]
    cases hA : reverseSearchStep S v idx with
    | mk ev next =>
      rcases hsim with ⟨hret2, hret1, htime⟩
      rw [hA] at hret2 hret1 htime
      dsimp only at hret2 hret1 htime
      cases next with
      | none =>
        simp only [Option.map_none] at hret1
        simp only [algorithm2LoopM, TimeM.ret_bind, TimeM.time_bind, hret1, hret2, htime,
          TimeM.ret_pure, TimeM.time_pure, List.filterMap_cons, List.filterMap_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        cases ev.output? <;> simp
      | some q =>
        rcases q with ⟨v', idx'⟩
        simp only [Option.map_some] at hret1
        have hv'S : v' ∈ S.verts := reverseSearchStep_mem_verts S hvS idx hA
        have hv' : v' ∈ extremePoints ℝ (bisubmodularPolyhedron f) := by
          rw [bisubmodularLocalSearchSystem_verts hf] at hv'S
          exact (Set.Finite.mem_toFinset _).1 hv'S
        have hih := ih hv' idx'
        simp only [algorithm2LoopM, TimeM.ret_bind, TimeM.time_bind, hret1, hret2, htime,
          TimeM.ret_pure, TimeM.time_pure, List.filterMap_cons, List.map_cons, List.sum_cons,
          Nat.add_zero, hih.1, hih.2, and_true]
        cases ev.output? <;> simp

/-- Complete simulation theorem for `algorithm2RunM`: for any fuel `K` at least the trace length,
`algorithm2RunM f K` outputs `reverseSearchOutputs (bisubmodularLocalSearchSystem hf)` in exact
time `(algorithm2InitM f).time + ((reverseSearchTrace S).map (algorithm2EventCost f)).sum`. -/
theorem algorithm2RunM_simulates {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {K : ℕ} (hK : (reverseSearchTrace (bisubmodularLocalSearchSystem hf)).length ≤ K) :
    let S := bisubmodularLocalSearchSystem hf
    (algorithm2RunM f K).ret = reverseSearchOutputs S ∧
    (algorithm2RunM f K).time =
      (algorithm2InitM f).time + ((reverseSearchTrace S).map (algorithm2EventCost f)).sum := by
  intro S
  have hinit := algorithm2InitM_spec hf
  have hopt_ext : optVertex f ∈ extremePoints ℝ (bisubmodularPolyhedron f) :=
    optVertex_mem_extremePoints hf
  have hloop := algorithm2LoopM_simulates hf K hopt_ext 0
  have htrace : reverseSearchIter S K (optVertex f) 0 = reverseSearchTrace S := by
    have h := reverseSearchIter_eq_reverseSearchTrace_of_length_le S hK
    rwa [bisubmodularLocalSearchSystem_root hf] at h
  have hinit_eq : (algorithm2InitM f).ret =
      (optVertex f, (procedure1M f (optVertex f)).ret.1, (procedure1M f (optVertex f)).ret.2) := by
    simp [algorithm2InitM, TimeM.ret_bind, (computeOptVertexM_spec hf.map_empty).1]
  simp only [algorithm2RunM, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
    hinit_eq, Nat.add_zero]
  refine ⟨?_, ?_⟩
  · rw [reverseSearchOutputs_eq, bisubmodularLocalSearchSystem_root hf, hloop.1, htrace]
  · rw [hloop.2, htrace]

/-! ### Main Complexity Theorems (`th:complexity` and `th:delay`) -/

private theorem sum_map_le_sum_map {α : Type*} {L : List α} {c₁ c₂ : α → ℕ}
    (h : ∀ x ∈ L, c₁ x ≤ c₂ x) : (L.map c₁).sum ≤ (L.map c₂).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Theorem `th:complexity`** (Matsui–Naitoh–Zhan, Section 3):
Algorithm 2 enumerates all extreme points of a bisubmodular polyhedron `P_*(f)` without duplicates
in `O(n^4 |V|)` time and oracle calls (explicitly `≤ 20 * (n + 1)^4 * |V|` ticks) and `O(n^2)`
working space (explicitly `≤ 12 * (n + 1)^2` elementary cells). -/
theorem algorithm2_complexity {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {K : ℕ} (hK : (reverseSearchTrace (bisubmodularLocalSearchSystem hf)).length ≤ K) :
    let V := (finite_extremePoints_bisubmodularPolyhedron hf).toFinset
    (algorithm2RunM f K).ret.Nodup ∧
    (∀ x : Fin n → ℝ, x ∈ (algorithm2RunM f K).ret ↔
      x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) ∧
    (algorithm2RunM f K).ret.length = V.card ∧
    (algorithm2RunM f K).time ≤ 20 * (n + 1) ^ 4 * V.card ∧
    algorithm2WorkingSpace n ≤ 12 * (n + 1) ^ 2 := by
  intro V
  set S := bisubmodularLocalSearchSystem hf
  have hsim := algorithm2RunM_simulates hf hK
  have hV_eq : S.verts = V := bisubmodularLocalSearchSystem_verts hf
  have hV_pos : 1 ≤ V.card := by
    rw [Finset.one_le_card]
    exact ⟨optVertex f, (Set.Finite.mem_toFinset _).2 (optVertex_mem_extremePoints hf)⟩
  refine ⟨?_, ?_, ?_, ?_, algorithm2WorkingSpace_le n⟩
  · rw [hsim.1]; exact nodup_reverseSearchOutputs S
  · intro x
    rw [hsim.1, mem_reverseSearchOutputs_iff, hV_eq, Set.Finite.mem_toFinset]
  · rw [hsim.1, length_reverseSearchOutputs, hV_eq]
  · -- Replace forward-step cost by its uniform `O(n^3)` cap on non-extreme vertices so
    -- `totalCost_reverseSearchTrace_le` applies directly.
    classical
    let cost' : ReverseSearchEvent (Fin n → ℝ) → ℕ := fun ev =>
      match ev with
      | .forwardStep v p =>
          if p ∈ extremePoints ℝ (bisubmodularPolyhedron f) then algorithm2EventCost f ev
          else 4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9
      | _ => algorithm2EventCost f ev
    have hle_cost' : ∀ ev ∈ reverseSearchTrace S, algorithm2EventCost f ev ≤ cost' ev := by
      intro ev hev
      cases ev with
      | reverseAccept v u idx => exact le_rfl
      | reverseReject v u idx => exact le_rfl
      | stop v => exact le_rfl
      | forwardStep v p =>
        have hpS := forwardStep_mem_verts_of_mem_reverseSearchTrace S hev
        rw [hV_eq] at hpS
        have hp_ext := (Set.Finite.mem_toFinset _).1 hpS
        simp [cost', hp_ext]
    have hsum_le : ((reverseSearchTrace S).map (algorithm2EventCost f)).sum ≤
        ((reverseSearchTrace S).map cost').sum :=
      sum_map_le_sum_map hle_cost'
    have htrace_le := totalCost_reverseSearchTrace_le S cost' (n ^ 2)
      (4 * n ^ 3 + 39 * n ^ 2 + 19 * n + 9)
      (20 * n ^ 2 + 15 * n + 9)
      (4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9)
      (5 * n ^ 2 + 7 * n)
      (fun x _ => by
        rw [bisubmodularLocalSearchSystem_adj hf, List.length_map]
        exact length_reverseArcList_le f x)
      (fun v u idx => algorithm2EventCost_reverseAccept_le f v u idx)
      (fun v u idx => algorithm2EventCost_reverseReject_le f v u idx)
      (fun v p => by
        dsimp only [cost']
        split_ifs with hp
        · exact algorithm2EventCost_forwardStep_le hf v p hp
        · exact le_rfl)
      (algorithm2EventCost_stop_le f S.root)
    have hinit_le := algorithm2InitM_time_le f
    have hsim2 : (algorithm2RunM f K).time =
        (algorithm2InitM f).time + ((reverseSearchTrace S).map (algorithm2EventCost f)).sum :=
      hsim.2
    rw [hsim2]
    rw [hV_eq] at htrace_le
    have hpoly :
        V.card * (n ^ 2 * (20 * n ^ 2 + 15 * n + 9) +
          (4 * n ^ 3 + 39 * n ^ 2 + 19 * n + 9) +
          (4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9)) +
        (5 * n ^ 2 + 7 * n) + (4 * n ^ 3 + 19 * n ^ 2 + 6 * n + 1) ≤
        20 * (n + 1) ^ 4 * V.card := by
      have h1 : 5 * n ^ 2 + 7 * n + (4 * n ^ 3 + 19 * n ^ 2 + 6 * n + 1) ≤
          V.card * (4 * n ^ 3 + 24 * n ^ 2 + 13 * n + 1) := by nlinarith
      have h2 : n ^ 2 * (20 * n ^ 2 + 15 * n + 9) +
          (4 * n ^ 3 + 39 * n ^ 2 + 19 * n + 9) +
          (4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9) +
          (4 * n ^ 3 + 24 * n ^ 2 + 13 * n + 1) ≤ 20 * (n + 1) ^ 4 := by
        nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]
      nlinarith
    omega

/-- **Proposition `th:delay`** (Matsui–Naitoh–Zhan, Section 3):
Both the initial delay before outputting `x^*` and the worst-case delay between any two
consecutive outputs (and from the last output to termination) of Algorithm 2 are `O(n^6)`
(explicitly `≤ 20 * (n + 1)^6` ticks). -/
theorem algorithm2_delay {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f) :
    (algorithm2InitM f).time ≤ 20 * (n + 1) ^ 6 ∧
    maxDelayCost (algorithm2EventCost f)
      (reverseSearchTrace (bisubmodularLocalSearchSystem hf)) ≤ 20 * (n + 1) ^ 6 := by
  classical
  set S := bisubmodularLocalSearchSystem hf
  have hV_eq : S.verts = (finite_extremePoints_bisubmodularPolyhedron hf).toFinset :=
    bisubmodularLocalSearchSystem_verts hf
  refine ⟨?_, ?_⟩
  · have hinit := algorithm2InitM_time_le f
    have hpow : 4 * n ^ 3 + 19 * n ^ 2 + 6 * n + 1 ≤ 20 * (n + 1) ^ 6 := by
      nlinarith [sq_nonneg n, sq_nonneg (n ^ 2), sq_nonneg (n ^ 3)]
    omega
  · let cost' : ReverseSearchEvent (Fin n → ℝ) → ℕ := fun ev =>
      match ev with
      | .forwardStep v p =>
          if p ∈ extremePoints ℝ (bisubmodularPolyhedron f) then algorithm2EventCost f ev
          else 4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9
      | _ => algorithm2EventCost f ev
    have hle_cost' : ∀ ev ∈ reverseSearchTrace S, algorithm2EventCost f ev ≤ cost' ev := by
      intro ev hev
      cases ev with
      | reverseAccept v u idx => exact le_rfl
      | reverseReject v u idx => exact le_rfl
      | stop v => exact le_rfl
      | forwardStep v p =>
        have hpS := forwardStep_mem_verts_of_mem_reverseSearchTrace S hev
        rw [hV_eq] at hpS
        have hp_ext := (Set.Finite.mem_toFinset _).1 hpS
        simp [cost', hp_ext]
    have hdelay_mono : maxDelayCost (algorithm2EventCost f) (reverseSearchTrace S) ≤
        maxDelayCost cost' (reverseSearchTrace S) :=
      maxDelayCost_le_of_forall_le hle_cost'
    have hdelay_le := maxDelay_reverseSearchTrace_le S cost' (n ^ 2)
      (4 * n ^ 3 + 39 * n ^ 2 + 19 * n + 9)
      (20 * n ^ 2 + 15 * n + 9)
      (4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9)
      (5 * n ^ 2 + 7 * n)
      (fun x _ => by
        rw [bisubmodularLocalSearchSystem_adj hf, List.length_map]
        exact length_reverseArcList_le f x)
      (fun v u idx => algorithm2EventCost_reverseAccept_le f v u idx)
      (fun v u idx => algorithm2EventCost_reverseReject_le f v u idx)
      (fun v p => by
        dsimp only [cost']
        split_ifs with hp
        · exact algorithm2EventCost_forwardStep_le hf v p hp
        · exact le_rfl)
      (algorithm2EventCost_stop_le f S.root)
    rw [bisubmodularLocalSearchSystem_maxDepth hf] at hdelay_le
    have hpoly :
        n ^ 2 * (n ^ 2 * (20 * n ^ 2 + 15 * n + 9) +
          (4 * n ^ 3 + 25 * n ^ 2 + 14 * n + 9)) +
        n ^ 2 * (20 * n ^ 2 + 15 * n + 9) +
        (4 * n ^ 3 + 39 * n ^ 2 + 19 * n + 9) +
        (5 * n ^ 2 + 7 * n) ≤ 20 * (n + 1) ^ 6 := by
      have h1 : (n + 1) ^ 6 =
          n ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 + 15 * n ^ 2 + 6 * n + 1 := by ring
      rw [h1]
      nlinarith [sq_nonneg n, sq_nonneg (n ^ 2), sq_nonneg (n ^ 3)]
    omega

end Algorithm2

end Papers.arxiv_2405_01039
