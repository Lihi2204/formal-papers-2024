module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Chou, "Finding the Center and
   Centroid of a Graph with Multiple Sources", arXiv:2408.13688,
   https://arxiv.org/abs/2408.13688. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13688.Dijkstra
import Mathlib.Tactic.Linarith

/-!
# Primitives for Alternating Multi-Source Graph Search

This module provides `Option W` ↔ `WithTop W` extended-weight arithmetic over an arbitrary
ordered commutative monoid `W` (covering `ℕ`, `ℚ≥0`, `ℝ≥0`, `ℚ`, `ℝ`), single-source search state
`SingleState`, edge relaxation `relaxSingle`, deterministic priority-queue minimum extraction
`pickMin` (parameterized by an arbitrary tie-breaking order), and round-robin source scheduling
`nextActiveSource`, shared by the center, centroid, and A* algorithms in
`Papers.arxiv_2408_13688`.

## Main definitions

* `Papers.arxiv_2408_13688.toENat`, `optMin`, `optMax`, `optAdd`, `optLt`, `optFinSup`,
  `optFinSum`: extended-weight arithmetic bridging `Option W` and `WithTop W`.
* `Papers.arxiv_2408_13688.SingleState`: per-source Dijkstra / A* state over weights `W`.
* `Papers.arxiv_2408_13688.relaxSingle`: edge relaxation matching `WeightedDigraph.relax`.
* `Papers.arxiv_2408_13688.pickMinBy`: minimum-key unvisited vertex extraction over any key
  function (used with `distEst` for Dijkstra and `g + h` for A*).
* `Papers.arxiv_2408_13688.nextActiveSource`: round-robin active source selector.

## Main results

* `Papers.arxiv_2408_13688.toWithTop_relaxSingle`: exact agreement between `relaxSingle` and
  `WeightedDigraph.relax`.
* `Papers.arxiv_2408_13688.inv_initSingleState`, `Papers.arxiv_2408_13688.inv_step_relaxSingle`:
  maintenance of `WeightedDigraph.DijkstraInv`.
* `Papers.arxiv_2408_13688.pickMinBy_eq_none`, `Papers.arxiv_2408_13688.pickMinBy_eq_some`:
  soundness and minimality of extracted vertices for any complete tie-breaking order.
* `Papers.arxiv_2408_13688.nextActiveSource_some`,
  `Papers.arxiv_2408_13688.nextActiveSource_none`: correctness of round-robin source selection.
-/

public section

namespace Papers.arxiv_2408_13688

/-! ### Extended-Weight Helpers (`Option W` ↔ `WithTop W`) -/

/-- Interpret `Option ℕ` as `ℕ∞` (`none ↦ ⊤`, `some d ↦ d`). -/
abbrev toENat : Option ℕ → ℕ∞ := toWithTop

theorem toENat_none : toENat none = ⊤ := rfl

theorem toENat_some (d : ℕ) : toENat (some d) = (d : ℕ∞) := rfl

theorem toENat_ne_top_iff_isSome (a : Option ℕ) : toENat a ≠ ⊤ ↔ a.isSome :=
  toWithTop_ne_top_iff_isSome a

/-- Minimum in `Option W` where `none` represents `⊤`. -/
@[expose] def optMin {W : Type*} [Min W] : Option W → Option W → Option W
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Maximum in `Option W` where `none` represents `⊤`. -/
@[expose] def optMax {W : Type*} [Max W] : Option W → Option W → Option W
  | none, _ => none
  | _, none => none
  | some a, some b => some (max a b)

/-- Addition in `Option W` where `none` represents `⊤`. -/
@[expose] def optAdd {W : Type*} [Add W] : Option W → Option W → Option W
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

/-- Strict comparison in `Option W` where `none` represents `⊤`. -/
@[expose] def optLt {W : Type*} [LT W] [DecidableLT W] : Option W → Option W → Bool
  | some a, some b => decide (a < b)
  | some _, none => true
  | none, _ => false

theorem toWithTop_optMin {W : Type*} [LinearOrder W] (a b : Option W) :
    toWithTop (optMin a b) = min (toWithTop a) (toWithTop b) := by
  cases a <;> cases b <;> simp [optMin]

theorem toENat_optMin (a b : Option ℕ) : toENat (optMin a b) = min (toENat a) (toENat b) :=
  toWithTop_optMin a b

theorem toWithTop_optMax {W : Type*} [LinearOrder W] (a b : Option W) :
    toWithTop (optMax a b) = max (toWithTop a) (toWithTop b) := by
  cases a <;> cases b <;> simp [optMax]

theorem toENat_optMax (a b : Option ℕ) : toENat (optMax a b) = max (toENat a) (toENat b) :=
  toWithTop_optMax a b

@[simp]
theorem optAdd_none_left {W : Type*} [Add W] (b : Option W) : optAdd none b = none := rfl

@[simp]
theorem optAdd_none_right {W : Type*} [Add W] (a : Option W) : optAdd a none = none := by
  cases a <;> rfl

@[simp]
theorem optAdd_some_some {W : Type*} [Add W] (a b : W) :
    optAdd (some a) (some b) = some (a + b) := rfl

@[simp]
theorem optAdd_some_zero {W : Type*} [AddMonoid W] (a : Option W) : optAdd a (some 0) = a := by
  cases a with
  | none => rfl
  | some x => simp [optAdd]

theorem toWithTop_optAdd {W : Type*} [AddCommMonoid W] (a b : Option W) :
    toWithTop (optAdd a b) = toWithTop a + toWithTop b := by
  cases a <;> cases b <;> simp [optAdd, WithTop.coe_add]

theorem toENat_optAdd (a b : Option ℕ) : toENat (optAdd a b) = toENat a + toENat b :=
  toWithTop_optAdd a b

theorem optLt_eq_true_iff {W : Type*} [LinearOrder W] (a b : Option W) :
    optLt a b = true ↔ toWithTop a < toWithTop b := by
  cases a <;> cases b <;> simp [optLt]

theorem optLt_eq_false_iff {W : Type*} [LinearOrder W] (a b : Option W) :
    optLt a b = false ↔ toWithTop b ≤ toWithTop a := by
  rw [Bool.eq_false_iff, ne_eq, optLt_eq_true_iff, not_lt]

/-- Maximum of `f i` over all `i : Fin k` in `Option W` (returning `some 0` when `k = 0`). -/
@[expose] def optFinSup {W : Type*} [Max W] [Zero W] {k : ℕ} (f : Fin k → Option W) :
    Option W :=
  if hk : 0 < k then
    (List.finRange k).foldl (fun acc i ↦ optMax acc (f i)) (f ⟨0, hk⟩)
  else
    some 0

private theorem foldl_optMax_spec {W : Type*} [LinearOrder W] {k : ℕ} (f : Fin k → Option W) :
    ∀ (l : List (Fin k)) (init : Option W),
      (toWithTop init ≤ toWithTop (l.foldl (fun acc i ↦ optMax acc (f i)) init) ∧
        ∀ i ∈ l, toWithTop (f i) ≤ toWithTop (l.foldl (fun acc i ↦ optMax acc (f i)) init)) ∧
      (∀ M : WithTop W, toWithTop init ≤ M → (∀ i ∈ l, toWithTop (f i) ≤ M) →
        toWithTop (l.foldl (fun acc i ↦ optMax acc (f i)) init) ≤ M)
  | [], init => ⟨⟨le_rfl, fun _ h ↦ by simp at h⟩, fun _ h _ ↦ h⟩
  | a :: l, init => by
    have ih := foldl_optMax_spec f l (optMax init (f a))
    have hmax : toWithTop (optMax init (f a)) = max (toWithTop init) (toWithTop (f a)) :=
      toWithTop_optMax init (f a)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (le_max_left _ _).trans (hmax ▸ ih.1.1)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hil
      · exact (le_max_right _ _).trans (hmax ▸ ih.1.1)
      · exact ih.1.2 i hil
    · intro M hinit hall
      refine ih.2 M ?_ (fun i hi ↦ hall i (List.mem_cons_of_mem a hi))
      rw [hmax]
      exact max_le hinit (hall a List.mem_cons_self)

theorem toWithTop_optFinSup {W : Type*} [LinearOrder W] [Zero W] {k : ℕ} [NeZero k]
    (f : Fin k → Option W) :
    toWithTop (optFinSup f) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ toWithTop (f i)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  simp only [optFinSup, hk, ↓reduceDIte]
  have hspec := foldl_optMax_spec f (List.finRange k) (f ⟨0, hk⟩)
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ hspec.1.2 i (List.mem_finRange i))
  refine hspec.2 _ (Finset.le_sup' (fun j ↦ toWithTop (f j)) (Finset.mem_univ ⟨0, hk⟩))
    (fun i _ ↦ Finset.le_sup' (fun j ↦ toWithTop (f j)) (Finset.mem_univ i))

theorem toENat_optFinSup {k : ℕ} (f : Fin k → Option ℕ) :
    toENat (optFinSup f) = Finset.univ.sup (fun i : Fin k ↦ toENat (f i)) := by
  by_cases hk : k = 0
  · subst hk
    simp [optFinSup]; rfl
  · have : NeZero k := ⟨hk⟩
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
    exact toWithTop_optFinSup f

/-- Sum of `f i` over all `i : Fin k` in `Option W`. -/
@[expose] def optFinSum {W : Type*} [Add W] [Zero W] {k : ℕ} (f : Fin k → Option W) :
    Option W :=
  (List.finRange k).foldl (fun acc i ↦ optAdd acc (f i)) (some 0)

theorem toWithTop_optFinSum {W : Type*} [AddCommMonoid W] {k : ℕ} (f : Fin k → Option W) :
    toWithTop (optFinSum f) = ∑ i : Fin k, toWithTop (f i) := by
  have hfold : ∀ (l : List (Fin k)) (init : Option W),
      toWithTop (l.foldl (fun acc i ↦ optAdd acc (f i)) init) =
        toWithTop init + (l.map fun i ↦ toWithTop (f i)).sum := by
    intro l
    induction l with
    | nil =>
      intro init
      simp
    | cons a l ih =>
      intro init
      rw [List.foldl_cons, ih, toWithTop_optAdd, List.map_cons, List.sum_cons, add_assoc]
  rw [optFinSum, hfold, toWithTop_some, WithTop.coe_zero, zero_add]
  have hsum : (List.finRange k).toFinset.sum (fun i ↦ toWithTop (f i)) =
      ((List.finRange k).map fun i ↦ toWithTop (f i)).sum :=
    List.sum_toFinset _ (List.nodup_finRange k)
  rw [← hsum, List.toFinset_finRange]

theorem toENat_optFinSum {k : ℕ} (f : Fin k → Option ℕ) :
    toENat (optFinSum f) = ∑ i : Fin k, toENat (f i) :=
  toWithTop_optFinSum f

/-! ### Single-Source Search Primitives -/

/-- State of a single Dijkstra or A* run on `Fin n` with weights in `W`. -/
@[ext]
structure SingleState (n : ℕ) (W : Type*) where
  /-- Whether vertex `v` has been extracted (marked visited). -/
  visited : Fin n → Bool
  /-- Current tentative distance `g(v)` (`none` for `∞`, `some d` for finite distance `d`). -/
  distEst : Fin n → Option W
  /-- Whether this run has terminated. -/
  terminated : Bool
  /-- Number of vertices extracted by this run so far. -/
  extractions : ℕ

/-- The `Finset` of visited vertices of a `SingleState`. -/
def SingleState.visitedSet {n : ℕ} {W : Type*} (s : SingleState n W) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ s.visited v = true

theorem SingleState.mem_visitedSet_iff {n : ℕ} {W : Type*} (s : SingleState n W) (v : Fin n) :
    v ∈ s.visitedSet ↔ s.visited v = true := by
  simp [SingleState.visitedSet]

theorem SingleState.notMem_visitedSet_iff {n : ℕ} {W : Type*} (s : SingleState n W) (v : Fin n) :
    v ∉ s.visitedSet ↔ s.visited v = false := by
  simp [SingleState.visitedSet]

/-- Initial single-source state from `src`: distance `0` at `src`, `∞` elsewhere, empty visited
set, active, `0` extractions. -/
@[expose] def initSingleState {n : ℕ} {W : Type*} [Zero W] (src : Fin n) : SingleState n W where
  visited _ := false
  distEst v := if v = src then some 0 else none
  terminated := false
  extractions := 0

@[simp] theorem initSingleState_visited {n : ℕ} {W : Type*} [Zero W] (src v : Fin n) :
    (initSingleState (W := W) src).visited v = false := rfl

@[simp] theorem initSingleState_distEst {n : ℕ} {W : Type*} [Zero W] (src v : Fin n) :
    (initSingleState (W := W) src).distEst v = if v = src then some 0 else none := rfl

@[simp] theorem initSingleState_terminated {n : ℕ} {W : Type*} [Zero W] (src : Fin n) :
    (initSingleState (W := W) src).terminated = false := rfl

@[simp] theorem initSingleState_extractions {n : ℕ} {W : Type*} [Zero W] (src : Fin n) :
    (initSingleState (W := W) src).extractions = 0 := rfl

theorem SingleState.visitedSet_init {n : ℕ} {W : Type*} [Zero W] (src : Fin n) :
    (initSingleState (W := W) src).visitedSet = ∅ := by
  ext v
  simp [SingleState.visitedSet, initSingleState]

theorem SingleState.visitedSet_withTerminated {n : ℕ} {W : Type*} (run : SingleState n W)
    (t : Bool) :
    { run with terminated := t }.visitedSet = run.visitedSet := by
  simp [SingleState.visitedSet]

theorem SingleState.visitedSet_insert {n : ℕ} {W : Type*} (run : SingleState n W) (u : Fin n)
    (D' : Fin n → Option W) (t' : Bool) (e' : ℕ) :
    SingleState.visitedSet
      { visited := fun v ↦ if v = u then true else run.visited v
        distEst := D'
        terminated := t'
        extractions := e' } = insert u run.visitedSet := by
  ext v
  by_cases hv : v = u
  · subst hv
    simp [SingleState.visitedSet]
  · simp [SingleState.visitedSet, hv]

theorem SingleState.card_visitedSet_lt_of_notMem {n : ℕ} {W : Type*} (run : SingleState n W)
    {u : Fin n} (hu : u ∉ run.visitedSet) : run.visitedSet.card < n := by
  have hle : (insert u run.visitedSet).card ≤ n := by
    calc
      (insert u run.visitedSet).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  rw [Finset.card_insert_of_notMem hu] at hle
  omega

/-- Relaxation of all edges out of `u` (at finite distance `du`). -/
@[expose] def relaxSingle {n : ℕ} {W : Type*} [Add W] [Min W] (G : WeightedDigraph n W)
    (D : Fin n → Option W) (u : Fin n) (du : W) (v : Fin n) : Option W :=
  match G.weight u v with
  | none => D v
  | some c => optMin (D v) (some (du + c))

theorem relaxSingle_of_none {n : ℕ} {W : Type*} [Add W] [Min W] (G : WeightedDigraph n W)
    (D : Fin n → Option W) {u v : Fin n} (du : W) (h : G.weight u v = none) :
    relaxSingle G D u du v = D v := by
  simp [relaxSingle, h]

theorem relaxSingle_of_some {n : ℕ} {W : Type*} [Add W] [Min W] (G : WeightedDigraph n W)
    (D : Fin n → Option W) {u v : Fin n} (du c : W) (h : G.weight u v = some c) :
    relaxSingle G D u du v = optMin (D v) (some (du + c)) := by
  simp [relaxSingle, h]

theorem toWithTop_relaxSingle_le {n : ℕ} {W : Type*} [Add W] [LinearOrder W]
    (G : WeightedDigraph n W) (D : Fin n → Option W) (u : Fin n) (du : W) (v : Fin n) :
    toWithTop (relaxSingle G D u du v) ≤ toWithTop (D v) := by
  cases h : G.weight u v with
  | none => rw [relaxSingle_of_none G D du h]
  | some c => rw [relaxSingle_of_some G D du c h, toWithTop_optMin]; exact min_le_left _ _

theorem toENat_relaxSingle_le {n : ℕ} (G : WeightedDigraph n ℕ) (D : Fin n → Option ℕ)
    (u : Fin n) (du : ℕ) (v : Fin n) :
    toENat (relaxSingle G D u du v) ≤ toENat (D v) :=
  toWithTop_relaxSingle_le G D u du v

/-- `relaxSingle` agrees with `WeightedDigraph.relax` under `toWithTop`. -/
theorem toWithTop_relaxSingle {n : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    (G : WeightedDigraph n W) (D : Fin n → Option W) {u : Fin n} {du : W}
    (hdu : D u = some du) (v : Fin n) :
    toWithTop (relaxSingle G D u du v) = G.relax (fun x ↦ toWithTop (D x)) u v := by
  cases h : G.weight u v with
  | none => rw [relaxSingle_of_none G D du h, G.relax_of_none _ h]
  | some c =>
    rw [relaxSingle_of_some G D du c h, G.relax_of_some _ h, toWithTop_optMin, toWithTop_some,
      WithTop.coe_add, hdu, toWithTop_some]

/-- `relaxSingle` agrees with `Cslib.Algorithms.Dijkstra.Instance.relax` under `toENat`. -/
theorem toENat_relaxSingle {n : ℕ} (G : WeightedDigraph n ℕ) (s : Fin n)
    (D : Fin n → Option ℕ) {u : Fin n} {du : ℕ} (hdu : D u = some du) (v : Fin n) :
    toENat (relaxSingle G D u du v) =
      (G.toDijkstraInstance s).relax (fun x ↦ toENat (D x)) u v := by
  refine Eq.trans ?_ (G.toDijkstraInstance_relax s (fun x ↦ toENat (D x)) u v).symm
  cases h : G.weight u v with
  | none => exact congrArg toENat (relaxSingle_of_none G D du h)
  | some c =>
    rw [relaxSingle_of_some G D du c h, toENat_optMin, hdu, toENat_some, toENat_some, Nat.cast_add]

/-- Initialization of a `SingleState` satisfies `WeightedDigraph.DijkstraInv`. -/
theorem inv_initSingleState {n : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights) (s : Fin n) :
    G.DijkstraInv s (initSingleState (W := W) s).visitedSet
      (fun v ↦ toWithTop ((initSingleState (W := W) s).distEst v)) := by
  have hset : (initSingleState (W := W) s).visitedSet = ∅ := SingleState.visitedSet_init s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [initSingleState]
  · intro v
    by_cases hv : v = s
    · subst hv
      simp [initSingleState, G.dist_self hnn v]
    · simp [initSingleState, hv]
  · intro v hv
    exact absurd (hset ▸ hv) (Finset.notMem_empty v)
  · intro a ha
    exact absurd (hset ▸ ha) (Finset.notMem_empty a)

/-- Applying `relaxSingle` after extracting a minimum unvisited vertex preserves
`WeightedDigraph.DijkstraInv`. -/
theorem inv_step_relaxSingle {n : ℕ} {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {G : WeightedDigraph n W} (hnn : G.HasNonnegWeights)
    {s : Fin n} {run : SingleState n W}
    (hinv : G.DijkstraInv s run.visitedSet (fun v ↦ toWithTop (run.distEst v)))
    {u : Fin n} {du : W} (hu : u ∉ run.visitedSet) (hdu : run.distEst u = some du)
    (hmin : ∀ x ∉ run.visitedSet, toWithTop (run.distEst u) ≤ toWithTop (run.distEst x)) :
    G.DijkstraInv s (insert u run.visitedSet)
      (fun v ↦ toWithTop (relaxSingle G run.distEst u du v)) := by
  have hstep := inv_step_relax hnn hinv hu hmin
  have hfun : (fun v : Fin n ↦ toWithTop (relaxSingle G run.distEst u du v)) =
      G.relax (fun x ↦ toWithTop (run.distEst x)) u :=
    funext fun v ↦ toWithTop_relaxSingle G run.distEst hdu v
  rw [hfun]
  exact hstep

/-! ### Deterministic Minimum-Key Extraction (`pickMinBy` / `pickMin`) -/

/-- One fold step of `pickMinBy`: if `v` is unvisited and has finite `key v = some kv`, update
the current best `(u, ku)` when `kv < ku` (or when no candidate has been seen yet). -/
@[expose] def pickMinStep {n : ℕ} {W : Type*} [LT W] [DecidableLT W]
    (visited : Fin n → Bool) (key : Fin n → Option W)
    (acc : Option (Fin n × W)) (v : Fin n) : Option (Fin n × W) :=
  if visited v then acc
  else
    match key v with
    | none => acc
    | some kv =>
      match acc with
      | none => some (v, kv)
      | some (_, bestK) => if kv < bestK then some (v, kv) else acc

/-- Pick an unvisited vertex minimizing a key `key : Fin n → Option W`, breaking ties by earliest
appearance in `order`. Returns `none` iff every unvisited vertex in `order` has key `none` (`∞`). -/
@[expose] def pickMinBy {n : ℕ} {W : Type*} [LT W] [DecidableLT W] (order : List (Fin n))
    (visited : Fin n → Bool) (key : Fin n → Option W) : Option (Fin n × W) :=
  order.foldl (pickMinStep visited key) none

/-- Dijkstra minimum-distance extraction: `pickMinBy` with `key = distEst`. -/
@[expose] def pickMin {n : ℕ} {W : Type*} [LT W] [DecidableLT W] (order : List (Fin n))
    (visited : Fin n → Bool) (distEst : Fin n → Option W) : Option (Fin n × W) :=
  pickMinBy order visited distEst

private theorem pickMinStep_spec {n : ℕ} {W : Type*} [LinearOrder W]
    (visited : Fin n → Bool) (key : Fin n → Option W)
    (acc : Option (Fin n × W)) (a : Fin n)
    (hacc : ∀ u k, acc = some (u, k) → visited u = false ∧ key u = some k) :
    let acc' := pickMinStep visited key acc a
    (∀ u k, acc' = some (u, k) → visited u = false ∧ key u = some k) ∧
    (acc' = none → acc = none ∧ (visited a = false → key a = none)) ∧
    (∀ u k, acc' = some (u, k) →
      (∀ u₀ k₀, acc = some (u₀, k₀) → k ≤ k₀) ∧
      (visited a = false → toWithTop (some k) ≤ toWithTop (key a))) := by
  unfold pickMinStep
  cases hva : visited a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hka : key a with
    | none =>
      refine ⟨hacc, fun h ↦ ⟨h, fun _ ↦ rfl⟩, fun u k hu ↦ ⟨fun u₀ k₀ h₀ ↦ ?_, fun _ ↦ by simp⟩⟩
      rw [h₀] at hu
      exact (Prod.mk.inj (Option.some.inj hu)).2.ge
    | some ka =>
      cases hacc_eq : acc with
      | none =>
        refine ⟨fun u k hu ↦ ?_, fun h ↦ by simp at h, fun u k hu ↦ ?_⟩
        · rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
          exact ⟨hva, hka⟩
        · rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
          exact ⟨fun _ _ h₀ ↦ by simp at h₀, fun _ ↦ le_rfl⟩
      | some p =>
        rcases p with ⟨u₁, k₁⟩
        by_cases hlt : ka < k₁
        · simp only [hlt, ↓reduceIte]
          refine ⟨fun u k hu ↦ ?_, fun h ↦ by simp at h, fun u k hu ↦ ?_⟩
          · rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
            exact ⟨hva, hka⟩
          · rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
            refine ⟨fun u₀ k₀ h₀ ↦ ?_, fun _ ↦ le_rfl⟩
            rcases Prod.mk.inj (Option.some.inj h₀) with ⟨rfl, rfl⟩
            exact le_of_lt hlt
        · simp only [hlt, ↓reduceIte]
          refine ⟨fun u k hu ↦ hacc u k (hacc_eq ▸ hu), fun h ↦ by simp at h, fun u k hu ↦ ?_⟩
          rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
          refine ⟨fun u₀ k₀ h₀ ↦ ?_, fun _ ↦ WithTop.coe_le_coe.mpr (le_of_not_gt hlt)⟩
          rcases Prod.mk.inj (Option.some.inj h₀) with ⟨rfl, rfl⟩
          exact le_rfl
  · simp only [↓reduceIte]
    refine ⟨hacc, fun h ↦ ⟨h, fun h' ↦ by simp at h'⟩, fun u k hu ↦ ⟨fun u₀ k₀ h₀ ↦ ?_, fun h' ↦ by
      simp at h'⟩⟩
    rw [h₀] at hu
    exact (Prod.mk.inj (Option.some.inj hu)).2.ge

private theorem pickMinBy_foldl_spec {n : ℕ} {W : Type*} [LinearOrder W]
    (l : List (Fin n)) (visited : Fin n → Bool) (key : Fin n → Option W)
    (init : Option (Fin n × W))
    (hinit : ∀ u k, init = some (u, k) → visited u = false ∧ key u = some k) :
    let res := l.foldl (pickMinStep visited key) init
    (res = none → init = none ∧ ∀ v ∈ l, visited v = false → key v = none) ∧
    (∀ u k, res = some (u, k) →
      visited u = false ∧ key u = some k ∧
      (∀ u₀ k₀, init = some (u₀, k₀) → k ≤ k₀) ∧
      (∀ v ∈ l, visited v = false → toWithTop (some k) ≤ toWithTop (key v))) := by
  induction l generalizing init with
  | nil =>
    refine ⟨fun h ↦ ⟨h, fun _ hv ↦ by simp at hv⟩, fun u k hu ↦ ?_⟩
    obtain ⟨hvis, hkey⟩ := hinit u k hu
    refine ⟨hvis, hkey, fun u₀ k₀ h₀ ↦ ?_, fun _ hv ↦ by simp at hv⟩
    rw [h₀] at hu
    exact (Prod.mk.inj (Option.some.inj hu)).2.ge
  | cons a l ih =>
    simp only [List.foldl_cons]
    obtain ⟨hacc', hstep_none, hstep_some⟩ := pickMinStep_spec visited key init a hinit
    obtain ⟨hnone, hsome⟩ := ih (pickMinStep visited key init a) hacc'
    refine ⟨fun hres ↦ ?_, fun u k hres ↦ ?_⟩
    · obtain ⟨hinit'_none, hall⟩ := hnone hres
      obtain ⟨hinit_none, ha_none⟩ := hstep_none hinit'_none
      refine ⟨hinit_none, fun v hv hvv ↦ ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvl
      · exact ha_none hvv
      · exact hall v hvl hvv
    · obtain ⟨hvis, hkey, hle_acc', hle_l⟩ := hsome u k hres
      refine ⟨hvis, hkey, ?_, ?_⟩
      · intro u₀ k₀ h₀
        cases hacc_eq : pickMinStep visited key init a with
        | none =>
          obtain ⟨hinit_none, _⟩ := hstep_none hacc_eq
          rw [hinit_none] at h₀
          simp at h₀
        | some p =>
          exact (hle_acc' p.1 p.2 hacc_eq).trans ((hstep_some p.1 p.2 hacc_eq).1 u₀ k₀ h₀)
      · intro v hv hvv
        rcases List.mem_cons.mp hv with rfl | hvl
        · cases hacc_eq : pickMinStep visited key init v with
          | none =>
            obtain ⟨_, ha_none⟩ := hstep_none hacc_eq
            simp [ha_none hvv]
          | some p =>
            exact (WithTop.coe_le_coe.mpr (hle_acc' p.1 p.2 hacc_eq)).trans
              ((hstep_some p.1 p.2 hacc_eq).2 hvv)
        · exact hle_l v hvl hvv

/-- If `order` lists all vertices of `Fin n`, `pickMinBy` returns `none` iff every unvisited
vertex has key `none` (`∞`). -/
theorem pickMinBy_eq_none {n : ℕ} {W : Type*} [LinearOrder W]
    {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {key : Fin n → Option W}
    (hnone : pickMinBy order visited key = none) (v : Fin n) (hv : visited v = false) :
    key v = none :=
  ((pickMinBy_foldl_spec order visited key none (fun _ _ h ↦ by simp at h)).1 hnone).2
    v (hord v) hv

/-- If `order` lists all vertices of `Fin n` and `pickMinBy` returns `some (u, ku)`, then `u` is
unvisited, `key u = some ku`, and `u` minimizes `key` over all unvisited vertices. -/
theorem pickMinBy_eq_some {n : ℕ} {W : Type*} [LinearOrder W]
    {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {key : Fin n → Option W} {u : Fin n} {ku : W}
    (hsome : pickMinBy order visited key = some (u, ku)) :
    visited u = false ∧ key u = some ku ∧
      ∀ v : Fin n, visited v = false → toWithTop (key u) ≤ toWithTop (key v) := by
  obtain ⟨hvis, hkey, _, hmin⟩ :=
    (pickMinBy_foldl_spec order visited key none (fun _ _ h ↦ by simp at h)).2 u ku hsome
  refine ⟨hvis, hkey, fun v hv ↦ ?_⟩
  rw [hkey]
  exact hmin v (hord v) hv

/-- Any `(u, ku)` returned by `pickMinBy` has `key u = some ku`, even without assuming `order`
contains every vertex. -/
theorem pickMinBy_key_eq {n : ℕ} {W : Type*} [LinearOrder W] {order : List (Fin n)}
    {visited : Fin n → Bool} {key : Fin n → Option W} {u : Fin n} {ku : W}
    (hsome : pickMinBy order visited key = some (u, ku)) :
    key u = some ku :=
  ((pickMinBy_foldl_spec order visited key none (fun _ _ h ↦ by simp at h)).2 u ku hsome).2.1

/-- Specialization of `pickMinBy_eq_none` to `pickMin`. -/
theorem pickMin_eq_none {n : ℕ} {W : Type*} [LinearOrder W]
    {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {distEst : Fin n → Option W}
    (hnone : pickMin order visited distEst = none) (v : Fin n) (hv : visited v = false) :
    distEst v = none :=
  pickMinBy_eq_none hord hnone v hv

/-- Specialization of `pickMinBy_eq_some` to `pickMin`. -/
theorem pickMin_eq_some {n : ℕ} {W : Type*} [LinearOrder W]
    {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {distEst : Fin n → Option W} {u : Fin n} {du : W}
    (hsome : pickMin order visited distEst = some (u, du)) :
    visited u = false ∧ distEst u = some du ∧
      ∀ v : Fin n, visited v = false → toWithTop (distEst u) ≤ toWithTop (distEst v) :=
  pickMinBy_eq_some hord hsome

/-! ### Intersection Check and Round-Robin Source Scheduler -/

/-- Check whether vertex `v` has been visited by all `k` sources. -/
@[expose] def isIntersection {n k : ℕ} {W : Type*} (runs : Fin k → SingleState n W)
    (v : Fin n) : Bool :=
  (List.finRange k).all fun i ↦ (runs i).visited v

theorem isIntersection_eq_true_iff {n k : ℕ} {W : Type*} (runs : Fin k → SingleState n W)
    (v : Fin n) :
    isIntersection runs v = true ↔ ∀ i : Fin k, (runs i).visited v = true := by
  simp [isIntersection]

/-- Check whether all `k` runs have terminated. -/
@[expose] def allTerminated {n k : ℕ} {W : Type*} (runs : Fin k → SingleState n W) : Bool :=
  (List.finRange k).all fun i ↦ (runs i).terminated

theorem allTerminated_eq_true_iff {n k : ℕ} {W : Type*} (runs : Fin k → SingleState n W) :
    allTerminated runs = true ↔ ∀ i : Fin k, (runs i).terminated = true := by
  simp [allTerminated]

/-- Helper loop for `nextActiveSource`. -/
@[expose] def nextActiveSourceGo {n k : ℕ} {W : Type*} (hk : k ≠ 0)
    (runs : Fin k → SingleState n W) : ℕ → ℕ → Option (Fin k)
  | 0, _ => none
  | fuel + 1, idx =>
    let i : Fin k := ⟨idx % k, Nat.mod_lt idx (Nat.pos_of_ne_zero hk)⟩
    if !(runs i).terminated then some i
    else nextActiveSourceGo hk runs fuel (idx + 1)

/-- Find the next non-terminated source in round-robin order starting from `cursor`. -/
@[expose] def nextActiveSource {n k : ℕ} {W : Type*} (runs : Fin k → SingleState n W)
    (cursor : ℕ) : Option (Fin k) :=
  if hk : k = 0 then none
  else nextActiveSourceGo hk runs k cursor

private theorem nextActiveSourceGo_spec {n k : ℕ} {W : Type*} (hk : k ≠ 0)
    (runs : Fin k → SingleState n W) :
    ∀ (fuel idx : ℕ),
      (∀ i, nextActiveSourceGo hk runs fuel idx = some i → (runs i).terminated = false) ∧
      (nextActiveSourceGo hk runs fuel idx = none →
        ∀ j : ℕ, j < fuel →
          (runs ⟨(idx + j) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩).terminated = true)
  | 0, _ => ⟨fun _ h ↦ by simp [nextActiveSourceGo] at h, fun _ _ hj ↦ by omega⟩
  | fuel + 1, idx => by
    constructor
    · intro i hi
      unfold nextActiveSourceGo at hi
      cases ht : (runs ⟨idx % k, Nat.mod_lt idx (Nat.pos_of_ne_zero hk)⟩).terminated
      · simp only [ht, Bool.not_false, ↓reduceIte, Option.some.injEq] at hi
        exact hi ▸ ht
      · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hi
        exact (nextActiveSourceGo_spec hk runs fuel (idx + 1)).1 i hi
    · intro hnone j hj
      unfold nextActiveSourceGo at hnone
      cases ht : (runs ⟨idx % k, Nat.mod_lt idx (Nat.pos_of_ne_zero hk)⟩).terminated
      · simp [ht] at hnone
      · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone
        rcases j with _ | j'
        · simpa using ht
        · have hrec := (nextActiveSourceGo_spec hk runs fuel (idx + 1)).2 hnone j' (by omega)
          have heq : (idx + 1 + j') % k = (idx + (j' + 1)) % k := by
            congr 1
            omega
          simpa only [heq] using hrec

theorem nextActiveSource_some {n k : ℕ} {W : Type*} {runs : Fin k → SingleState n W}
    {cursor : ℕ} {i : Fin k} (h : nextActiveSource runs cursor = some i) :
    (runs i).terminated = false := by
  unfold nextActiveSource at h
  split_ifs at h with hk
  exact (nextActiveSourceGo_spec hk runs k cursor).1 i h

theorem nextActiveSource_none {n k : ℕ} {W : Type*} {runs : Fin k → SingleState n W}
    {cursor : ℕ} (h : nextActiveSource runs cursor = none) (i : Fin k) :
    (runs i).terminated = true := by
  unfold nextActiveSource at h
  split_ifs at h with hk
  · exact Fin.elim0 (hk ▸ i)
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hall := (nextActiveSourceGo_spec hk runs k cursor).2 h
    let j : ℕ := (i.val + k - cursor % k) % k
    have hj : j < k := Nat.mod_lt _ hpos
    have hmod : (cursor + j) % k = i.val := by
      have hcm : cursor % k < k := Nat.mod_lt _ hpos
      have h1 : (cursor + j) % k = (cursor % k + (i.val + k - cursor % k)) % k := by
        simp only [j, Nat.add_mod, Nat.mod_mod]
      rw [h1]
      have h2 : cursor % k + (i.val + k - cursor % k) = i.val + k := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hfin : (⟨(cursor + j) % k, Nat.mod_lt _ hpos⟩ : Fin k) = i := Fin.ext hmod
    simpa only [hfin] using hall j hj

/-- Termination measure for `k` single-source runs: strictly decreases whenever an active source
either visits a new vertex or flips `terminated` from `false` to `true`. -/
def runsMeasure {n k : ℕ} {W : Type*} (runs : Fin k → SingleState n W) : ℕ :=
  ∑ i : Fin k, ((n - (runs i).visitedSet.card) + if (runs i).terminated then 0 else 1)

theorem runsMeasure_init {n k : ℕ} {W : Type*} [Zero W] (sources : Fin k → Fin n) :
    runsMeasure (fun i ↦ initSingleState (W := W) (sources i)) = k * (n + 1) := by
  unfold runsMeasure
  have hterm : ∀ i : Fin k, (initSingleState (W := W) (sources i)).terminated = false :=
    fun _ ↦ rfl
  simp only [SingleState.visitedSet_init, Finset.card_empty, Nat.sub_zero, hterm,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem runsMeasure_update_lt {n k : ℕ} {W : Type*} (runs : Fin k → SingleState n W)
    (i : Fin k) (run' : SingleState n W)
    (hlt : (n - run'.visitedSet.card) + (if run'.terminated then 0 else 1) <
      (n - (runs i).visitedSet.card) + (if (runs i).terminated then 0 else 1)) :
    runsMeasure (Function.update runs i run') < runsMeasure runs := by
  unfold runsMeasure
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simpa using hlt.le
    · simp [hj]
  · simpa using hlt

theorem runsMeasure_eq_zero_imp_terminated {n k : ℕ} {W : Type*}
    {runs : Fin k → SingleState n W} (h0 : runsMeasure runs = 0) (i : Fin k) :
    (runs i).terminated = true := by
  by_contra hnt
  have hfalse : (runs i).terminated = false := Bool.eq_false_iff.mpr hnt
  have hle := Finset.single_le_sum
    (f := fun j : Fin k ↦ (n - (runs j).visitedSet.card) + if (runs j).terminated then 0 else 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hle
  rw [runsMeasure] at h0
  omega

end Papers.arxiv_2408_13688
