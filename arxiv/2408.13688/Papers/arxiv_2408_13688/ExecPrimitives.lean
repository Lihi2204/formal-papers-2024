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
# Computable Primitives for Alternating Multi-Source Graph Search

This module provides computable `Option ℕ` arithmetic (interpreting `none` as `⊤` in `ℕ∞`),
single-source search state `SingleState`, edge relaxation `relaxSingle`, deterministic
priority-queue minimum extraction `pickMin` (parameterized by an arbitrary tie-breaking order),
and round-robin source scheduling `nextActiveSource`, shared by the center, centroid, and A*
algorithms in `Papers.arxiv_2408_13688`.

## Main definitions

* `Papers.arxiv_2408_13688.toENat`, `optMin`, `optMax`, `optAdd`, `optLt`, `optFinSup`,
  `optFinSum`: computable extended-natural arithmetic bridging `Option ℕ` and `ℕ∞`.
* `Papers.arxiv_2408_13688.SingleState`: executable per-source Dijkstra / A* state.
* `Papers.arxiv_2408_13688.relaxSingle`: computable relaxation matching
  `Cslib.Algorithms.Dijkstra.Instance.relax`.
* `Papers.arxiv_2408_13688.pickMinBy`: minimum-key unvisited vertex extraction over any
  computable key function (used with `distEst` for Dijkstra and `g + h` for A*).
* `Papers.arxiv_2408_13688.nextActiveSource`: round-robin active source selector.

## Main results

* `Papers.arxiv_2408_13688.toENat_relaxSingle`: exact agreement between computable relaxation
  and `Cslib.Algorithms.Dijkstra.Instance.relax`.
* `Papers.arxiv_2408_13688.pickMinBy_eq_none`, `Papers.arxiv_2408_13688.pickMinBy_eq_some`:
  soundness and minimality of extracted vertices for any complete tie-breaking order.
* `Papers.arxiv_2408_13688.nextActiveSource_some`,
  `Papers.arxiv_2408_13688.nextActiveSource_none`: correctness of round-robin source selection.
-/

public section

namespace Papers.arxiv_2408_13688

open Cslib.Algorithms.Dijkstra

/-! ### Computable Extended-Nat Helpers (`Option ℕ` ↔ `ℕ∞`) -/

/-- Interpret `Option ℕ` as `ℕ∞` (`none ↦ ⊤`, `some d ↦ d`). -/
@[expose] def toENat : Option ℕ → ℕ∞
  | none => ⊤
  | some d => (d : ℕ∞)

/-- Computable minimum in `Option ℕ` where `none` represents `∞`. -/
@[expose] def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Computable maximum in `Option ℕ` where `none` represents `∞`. -/
@[expose] def optMax : Option ℕ → Option ℕ → Option ℕ
  | none, _ => none
  | _, none => none
  | some a, some b => some (max a b)

/-- Computable addition in `Option ℕ` where `none` represents `∞`. -/
@[expose] def optAdd : Option ℕ → Option ℕ → Option ℕ
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

/-- Computable strict comparison in `Option ℕ` where `none` represents `∞`. -/
@[expose] def optLt : Option ℕ → Option ℕ → Bool
  | some a, some b => decide (a < b)
  | some _, none => true
  | none, _ => false

@[simp]
theorem toENat_none : toENat none = ⊤ := rfl

@[simp]
theorem toENat_some (d : ℕ) : toENat (some d) = (d : ℕ∞) := rfl

theorem toENat_ne_top_iff_isSome (a : Option ℕ) : toENat a ≠ ⊤ ↔ a.isSome := by
  cases a <;> simp [toENat]

theorem toENat_optMin (a b : Option ℕ) : toENat (optMin a b) = min (toENat a) (toENat b) := by
  cases a <;> cases b <;> simp [optMin, toENat, Nat.mono_cast.map_min]

theorem toENat_optMax (a b : Option ℕ) : toENat (optMax a b) = max (toENat a) (toENat b) := by
  cases a <;> cases b <;> simp [optMax, toENat, Nat.mono_cast.map_max]

@[simp]
theorem optAdd_none_left (b : Option ℕ) : optAdd none b = none := rfl

@[simp]
theorem optAdd_none_right (a : Option ℕ) : optAdd a none = none := by
  cases a <;> rfl

@[simp]
theorem optAdd_some_some (a b : ℕ) : optAdd (some a) (some b) = some (a + b) := rfl

@[simp]
theorem optAdd_some_zero (a : Option ℕ) : optAdd a (some 0) = a := by
  cases a <;> rfl

theorem toENat_optAdd (a b : Option ℕ) : toENat (optAdd a b) = toENat a + toENat b := by
  cases a <;> cases b <;> simp [optAdd, toENat]

theorem optLt_eq_true_iff (a b : Option ℕ) : optLt a b = true ↔ toENat a < toENat b := by
  cases a <;> cases b <;> simp [optLt, toENat]

theorem optLt_eq_false_iff (a b : Option ℕ) : optLt a b = false ↔ toENat b ≤ toENat a := by
  rw [Bool.eq_false_iff, ne_eq, optLt_eq_true_iff, not_lt]

/-- Computable maximum of `f i` over all `i : Fin k` in `Option ℕ`. -/
@[expose] def optFinSup {k : ℕ} (f : Fin k → Option ℕ) : Option ℕ :=
  (List.finRange k).foldl (fun acc i ↦ optMax acc (f i)) (some 0)

theorem toENat_optFinSup {k : ℕ} (f : Fin k → Option ℕ) :
    toENat (optFinSup f) = Finset.univ.sup (fun i : Fin k ↦ toENat (f i)) := by
  have hfold : ∀ (l : List (Fin k)) (init : Option ℕ),
      toENat (l.foldl (fun acc i ↦ optMax acc (f i)) init) =
        max (toENat init) (l.toFinset.sup fun i ↦ toENat (f i)) := by
    intro l
    induction l with
    | nil =>
      intro init
      simp
    | cons a l ih =>
      intro init
      rw [List.foldl_cons, ih, toENat_optMax, List.toFinset_cons, Finset.sup_insert]
      exact max_assoc (toENat init) (toENat (f a)) _
  rw [optFinSup, hfold, toENat_some, Nat.cast_zero, List.toFinset_finRange]
  exact max_eq_right zero_le

/-- Computable sum of `f i` over all `i : Fin k` in `Option ℕ`. -/
@[expose] def optFinSum {k : ℕ} (f : Fin k → Option ℕ) : Option ℕ :=
  (List.finRange k).foldl (fun acc i ↦ optAdd acc (f i)) (some 0)

theorem toENat_optFinSum {k : ℕ} (f : Fin k → Option ℕ) :
    toENat (optFinSum f) = ∑ i : Fin k, toENat (f i) := by
  have hfold : ∀ (l : List (Fin k)) (init : Option ℕ),
      toENat (l.foldl (fun acc i ↦ optAdd acc (f i)) init) =
        toENat init + (l.map fun i ↦ toENat (f i)).sum := by
    intro l
    induction l with
    | nil =>
      intro init
      simp
    | cons a l ih =>
      intro init
      rw [List.foldl_cons, ih, toENat_optAdd, List.map_cons, List.sum_cons, add_assoc]
  rw [optFinSum, hfold, toENat_some, Nat.cast_zero, zero_add]
  have hsum : (List.finRange k).toFinset.sum (fun i ↦ toENat (f i)) =
      ((List.finRange k).map fun i ↦ toENat (f i)).sum :=
    List.sum_toFinset _ (List.nodup_finRange k)
  rw [← hsum, List.toFinset_finRange]

/-! ### Computable Single-Source Search Primitives -/

/-- Executable state of a single Dijkstra or A* run on `Fin n`. -/
@[ext]
structure SingleState (n : ℕ) where
  /-- Whether vertex `v` has been extracted (marked visited). -/
  visited : Fin n → Bool
  /-- Current tentative distance `g(v)` (`none` for `∞`, `some d` for finite distance `d`). -/
  distEst : Fin n → Option ℕ
  /-- Whether this run has terminated. -/
  terminated : Bool
  /-- Number of vertices extracted by this run so far. -/
  extractions : ℕ

/-- The `Finset` of visited vertices of a `SingleState`. -/
def SingleState.visitedSet {n : ℕ} (s : SingleState n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ s.visited v = true

theorem SingleState.mem_visitedSet_iff {n : ℕ} (s : SingleState n) (v : Fin n) :
    v ∈ s.visitedSet ↔ s.visited v = true := by
  simp [SingleState.visitedSet]

theorem SingleState.notMem_visitedSet_iff {n : ℕ} (s : SingleState n) (v : Fin n) :
    v ∉ s.visitedSet ↔ s.visited v = false := by
  simp [SingleState.visitedSet]

/-- Initial single-source state from `src`: distance `0` at `src`, `∞` elsewhere, empty visited
set, active, `0` extractions. -/
@[expose] def initSingleState {n : ℕ} (src : Fin n) : SingleState n where
  visited _ := false
  distEst v := if v = src then some 0 else none
  terminated := false
  extractions := 0

@[simp] theorem initSingleState_visited {n : ℕ} (src v : Fin n) :
    (initSingleState src).visited v = false := rfl

@[simp] theorem initSingleState_distEst {n : ℕ} (src v : Fin n) :
    (initSingleState src).distEst v = if v = src then some 0 else none := rfl

@[simp] theorem initSingleState_terminated {n : ℕ} (src : Fin n) :
    (initSingleState src).terminated = false := rfl

@[simp] theorem initSingleState_extractions {n : ℕ} (src : Fin n) :
    (initSingleState src).extractions = 0 := rfl

theorem SingleState.visitedSet_init {n : ℕ} (src : Fin n) :
    (initSingleState src).visitedSet = ∅ := by
  ext v
  simp [SingleState.visitedSet, initSingleState]

theorem SingleState.visitedSet_withTerminated {n : ℕ} (run : SingleState n) (t : Bool) :
    { run with terminated := t }.visitedSet = run.visitedSet := by
  rfl

theorem SingleState.visitedSet_insert {n : ℕ} (run : SingleState n) (u : Fin n)
    (D' : Fin n → Option ℕ) (t' : Bool) (e' : ℕ) :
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

theorem SingleState.card_visitedSet_lt_of_notMem {n : ℕ} (run : SingleState n) {u : Fin n}
    (hu : u ∉ run.visitedSet) : run.visitedSet.card < n := by
  have hle : (insert u run.visitedSet).card ≤ n := by
    calc
      (insert u run.visitedSet).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  rw [Finset.card_insert_of_notMem hu] at hle
  omega

/-- Computable relaxation of all edges out of `u` (at finite distance `du`). -/
@[expose] def relaxSingle {n : ℕ} (G : WeightedDigraph n) (D : Fin n → Option ℕ)
    (u : Fin n) (du : ℕ) (v : Fin n) : Option ℕ :=
  match G.weight u v with
  | none => D v
  | some c => optMin (D v) (some (du + c))

theorem relaxSingle_of_none {n : ℕ} (G : WeightedDigraph n) (D : Fin n → Option ℕ)
    {u v : Fin n} (du : ℕ) (h : G.weight u v = none) :
    relaxSingle G D u du v = D v := by
  simp [relaxSingle, h]

theorem relaxSingle_of_some {n : ℕ} (G : WeightedDigraph n) (D : Fin n → Option ℕ)
    {u v : Fin n} (du c : ℕ) (h : G.weight u v = some c) :
    relaxSingle G D u du v = optMin (D v) (some (du + c)) := by
  simp [relaxSingle, h]

theorem toENat_relaxSingle_le {n : ℕ} (G : WeightedDigraph n) (D : Fin n → Option ℕ)
    (u : Fin n) (du : ℕ) (v : Fin n) :
    toENat (relaxSingle G D u du v) ≤ toENat (D v) := by
  cases h : G.weight u v with
  | none => rw [relaxSingle_of_none G D du h]
  | some c => rw [relaxSingle_of_some G D du c h, toENat_optMin]; exact min_le_left _ _

/-- `relaxSingle` agrees with `Cslib.Algorithms.Dijkstra.Instance.relax` under `toENat`. -/
theorem toENat_relaxSingle {n : ℕ} (G : WeightedDigraph n) (s : Fin n)
    (D : Fin n → Option ℕ) {u : Fin n} {du : ℕ} (hdu : D u = some du) (v : Fin n) :
    toENat (relaxSingle G D u du v) =
      (G.toDijkstraInstance s).relax (fun x ↦ toENat (D x)) u v := by
  refine Eq.trans ?_ (G.toDijkstraInstance_relax s (fun x ↦ toENat (D x)) u v).symm
  cases h : G.weight u v with
  | none => exact congrArg toENat (relaxSingle_of_none G D du h)
  | some c =>
    rw [relaxSingle_of_some G D du c h, toENat_optMin, hdu, toENat_some, toENat_some, Nat.cast_add]

/-- Initialization of a `SingleState` satisfies `Cslib.Algorithms.Dijkstra.Instance.Inv`. -/
theorem inv_initSingleState {n : ℕ} (G : WeightedDigraph n) (s : Fin n) :
    (G.toDijkstraInstance s).Inv (initSingleState s).visitedSet
      (fun v ↦ toENat ((initSingleState s).distEst v)) := by
  have h0 := Instance.Inv.init (G.toDijkstraInstance s)
  have hfun : ∀ v : Fin n, toENat ((initSingleState s).distEst v) =
      Function.update (fun _ : Fin n ↦ (⊤ : ℕ∞)) s 0 v := by
    intro v
    by_cases hv : v = s
    · subst hv; simp [initSingleState]
    · simp [initSingleState, hv]
  have hset : (initSingleState s).visitedSet = ∅ := SingleState.visitedSet_init s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hfun s).trans h0.source
  · intro v; exact (h0.dist_le v).trans_eq (hfun v).symm
  · intro v hv; exact absurd (hset ▸ hv) (Finset.notMem_empty v)
  · intro a ha; exact absurd (hset ▸ ha) (Finset.notMem_empty a)
  · intro v hv
    have h1 := h0.bound v (fun h ↦ hv ((hfun v).trans h))
    exact (hfun v).trans_le (h1.trans_eq (by rw [hset]; rfl))

/-- Applying `relaxSingle` after extracting a minimum unvisited vertex preserves
`Cslib.Algorithms.Dijkstra.Instance.Inv`. -/
theorem inv_step_relaxSingle {n : ℕ} {G : WeightedDigraph n} {s : Fin n} {run : SingleState n}
    (hinv : (G.toDijkstraInstance s).Inv run.visitedSet (fun v ↦ toENat (run.distEst v)))
    {u : Fin n} {du : ℕ} (hu : u ∉ run.visitedSet) (hdu : run.distEst u = some du)
    (hmin : ∀ x ∉ run.visitedSet, toENat (run.distEst u) ≤ toENat (run.distEst x)) :
    (G.toDijkstraInstance s).Inv (insert u run.visitedSet)
      (fun v ↦ toENat (relaxSingle G run.distEst u du v)) := by
  have hfin : toENat (run.distEst u) ≠ ⊤ := by simp [hdu]
  have hstep := hinv.step (G.toDijkstraInstance s) hu hmin hfin
  have hfun : ∀ v : Fin n, toENat (relaxSingle G run.distEst u du v) =
      (G.toDijkstraInstance s).relax (fun x ↦ toENat (run.distEst x)) u v :=
    fun v ↦ toENat_relaxSingle G s run.distEst hdu v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hfun s).trans hstep.source
  · intro v; exact (hstep.dist_le v).trans_eq (hfun v).symm
  · intro v hv; exact (hfun v).trans (hstep.eq_of_mem v hv)
  · intro a ha b hb c he
    exact (hfun b).trans_le
      ((hstep.relaxed a ha b hb c he).trans_eq (congrArg (· + (c : ℕ∞)) (hfun a).symm))
  · intro v hv
    exact (hfun v).trans_le (hstep.bound v (fun h ↦ hv ((hfun v).trans h)))

/-! ### Deterministic Minimum-Key Extraction (`pickMinBy` / `pickMin`) -/

/-- One fold step of `pickMinBy`: if `v` is unvisited and has finite `key v = some kv`, update
the current best `(u, ku)` when `kv < ku` (or when no candidate has been seen yet). -/
@[expose] def pickMinStep {n : ℕ} (visited : Fin n → Bool) (key : Fin n → Option ℕ)
    (acc : Option (Fin n × ℕ)) (v : Fin n) : Option (Fin n × ℕ) :=
  if visited v then acc
  else
    match key v with
    | none => acc
    | some kv =>
      match acc with
      | none => some (v, kv)
      | some (_, bestK) => if kv < bestK then some (v, kv) else acc

/-- Pick an unvisited vertex minimizing a computable key `key : Fin n → Option ℕ`, breaking ties
by earliest appearance in `order`. Returns `none` iff every unvisited vertex in `order` has key
`none` (`∞`). -/
@[expose] def pickMinBy {n : ℕ} (order : List (Fin n)) (visited : Fin n → Bool)
    (key : Fin n → Option ℕ) : Option (Fin n × ℕ) :=
  order.foldl (pickMinStep visited key) none

/-- Dijkstra minimum-distance extraction: `pickMinBy` with `key = distEst`. -/
@[expose] def pickMin {n : ℕ} (order : List (Fin n)) (visited : Fin n → Bool)
    (distEst : Fin n → Option ℕ) : Option (Fin n × ℕ) :=
  pickMinBy order visited distEst

private theorem pickMinStep_spec {n : ℕ} (visited : Fin n → Bool) (key : Fin n → Option ℕ)
    (acc : Option (Fin n × ℕ)) (a : Fin n)
    (hacc : ∀ u k, acc = some (u, k) → visited u = false ∧ key u = some k) :
    let acc' := pickMinStep visited key acc a
    (∀ u k, acc' = some (u, k) → visited u = false ∧ key u = some k) ∧
    (acc' = none → acc = none ∧ (visited a = false → key a = none)) ∧
    (∀ u k, acc' = some (u, k) →
      (∀ u₀ k₀, acc = some (u₀, k₀) → k ≤ k₀) ∧
      (visited a = false → toENat (some k) ≤ toENat (key a))) := by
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
            exact Nat.le_of_lt hlt
        · simp only [hlt, ↓reduceIte]
          refine ⟨fun u k hu ↦ hacc u k (hacc_eq ▸ hu), fun h ↦ by simp at h, fun u k hu ↦ ?_⟩
          rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
          refine ⟨fun u₀ k₀ h₀ ↦ ?_, fun _ ↦ Nat.cast_le.mpr (Nat.le_of_not_lt hlt)⟩
          rcases Prod.mk.inj (Option.some.inj h₀) with ⟨rfl, rfl⟩
          exact le_rfl
  · simp only [↓reduceIte]
    refine ⟨hacc, fun h ↦ ⟨h, fun h' ↦ by simp at h'⟩, fun u k hu ↦ ⟨fun u₀ k₀ h₀ ↦ ?_, fun h' ↦ by
      simp at h'⟩⟩
    rw [h₀] at hu
    exact (Prod.mk.inj (Option.some.inj hu)).2.ge

private theorem pickMinBy_foldl_spec {n : ℕ} (l : List (Fin n)) (visited : Fin n → Bool)
    (key : Fin n → Option ℕ) (init : Option (Fin n × ℕ))
    (hinit : ∀ u k, init = some (u, k) → visited u = false ∧ key u = some k) :
    let res := l.foldl (pickMinStep visited key) init
    (res = none → init = none ∧ ∀ v ∈ l, visited v = false → key v = none) ∧
    (∀ u k, res = some (u, k) →
      visited u = false ∧ key u = some k ∧
      (∀ u₀ k₀, init = some (u₀, k₀) → k ≤ k₀) ∧
      (∀ v ∈ l, visited v = false → toENat (some k) ≤ toENat (key v))) := by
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
            exact (Nat.cast_le.mpr (hle_acc' p.1 p.2 hacc_eq)).trans
              ((hstep_some p.1 p.2 hacc_eq).2 hvv)
        · exact hle_l v hvl hvv

/-- If `order` lists all vertices of `Fin n`, `pickMinBy` returns `none` iff every unvisited
vertex has key `none` (`∞`). -/
theorem pickMinBy_eq_none {n : ℕ} {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {key : Fin n → Option ℕ}
    (hnone : pickMinBy order visited key = none) (v : Fin n) (hv : visited v = false) :
    key v = none :=
  ((pickMinBy_foldl_spec order visited key none (fun _ _ h ↦ by simp at h)).1 hnone).2
    v (hord v) hv

/-- If `order` lists all vertices of `Fin n` and `pickMinBy` returns `some (u, ku)`, then `u` is
unvisited, `key u = some ku`, and `u` minimizes `key` over all unvisited vertices. -/
theorem pickMinBy_eq_some {n : ℕ} {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {key : Fin n → Option ℕ} {u : Fin n} {ku : ℕ}
    (hsome : pickMinBy order visited key = some (u, ku)) :
    visited u = false ∧ key u = some ku ∧
      ∀ v : Fin n, visited v = false → toENat (key u) ≤ toENat (key v) := by
  obtain ⟨hvis, hkey, _, hmin⟩ :=
    (pickMinBy_foldl_spec order visited key none (fun _ _ h ↦ by simp at h)).2 u ku hsome
  refine ⟨hvis, hkey, fun v hv ↦ ?_⟩
  rw [hkey]
  exact hmin v (hord v) hv

/-- Any `(u, ku)` returned by `pickMinBy` has `key u = some ku`, even without assuming `order`
contains every vertex. -/
theorem pickMinBy_key_eq {n : ℕ} {order : List (Fin n)}
    {visited : Fin n → Bool} {key : Fin n → Option ℕ} {u : Fin n} {ku : ℕ}
    (hsome : pickMinBy order visited key = some (u, ku)) :
    key u = some ku :=
  ((pickMinBy_foldl_spec order visited key none (fun _ _ h ↦ by simp at h)).2 u ku hsome).2.1

/-- Specialization of `pickMinBy_eq_none` to `pickMin`. -/
theorem pickMin_eq_none {n : ℕ} {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {distEst : Fin n → Option ℕ}
    (hnone : pickMin order visited distEst = none) (v : Fin n) (hv : visited v = false) :
    distEst v = none :=
  pickMinBy_eq_none hord hnone v hv

/-- Specialization of `pickMinBy_eq_some` to `pickMin`. -/
theorem pickMin_eq_some {n : ℕ} {order : List (Fin n)} (hord : ∀ v : Fin n, v ∈ order)
    {visited : Fin n → Bool} {distEst : Fin n → Option ℕ} {u : Fin n} {du : ℕ}
    (hsome : pickMin order visited distEst = some (u, du)) :
    visited u = false ∧ distEst u = some du ∧
      ∀ v : Fin n, visited v = false → toENat (distEst u) ≤ toENat (distEst v) :=
  pickMinBy_eq_some hord hsome

/-! ### Intersection Check and Round-Robin Source Scheduler -/

/-- Check whether vertex `v` has been visited by all `k` sources. -/
@[expose] def isIntersection {n k : ℕ} (runs : Fin k → SingleState n) (v : Fin n) : Bool :=
  (List.finRange k).all fun i ↦ (runs i).visited v

theorem isIntersection_eq_true_iff {n k : ℕ} (runs : Fin k → SingleState n) (v : Fin n) :
    isIntersection runs v = true ↔ ∀ i : Fin k, (runs i).visited v = true := by
  simp [isIntersection]

/-- Check whether all `k` runs have terminated. -/
@[expose] def allTerminated {n k : ℕ} (runs : Fin k → SingleState n) : Bool :=
  (List.finRange k).all fun i ↦ (runs i).terminated

theorem allTerminated_eq_true_iff {n k : ℕ} (runs : Fin k → SingleState n) :
    allTerminated runs = true ↔ ∀ i : Fin k, (runs i).terminated = true := by
  simp [allTerminated]

/-- Helper loop for `nextActiveSource`. -/
@[expose] def nextActiveSourceGo {n k : ℕ} (hk : k ≠ 0) (runs : Fin k → SingleState n) :
    ℕ → ℕ → Option (Fin k)
  | 0, _ => none
  | fuel + 1, idx =>
    let i : Fin k := ⟨idx % k, Nat.mod_lt idx (Nat.pos_of_ne_zero hk)⟩
    if !(runs i).terminated then some i
    else nextActiveSourceGo hk runs fuel (idx + 1)

/-- Find the next non-terminated source in round-robin order starting from `cursor`. -/
@[expose] def nextActiveSource {n k : ℕ} (runs : Fin k → SingleState n) (cursor : ℕ) :
    Option (Fin k) :=
  if hk : k = 0 then none
  else nextActiveSourceGo hk runs k cursor

private theorem nextActiveSourceGo_spec {n k : ℕ} (hk : k ≠ 0) (runs : Fin k → SingleState n) :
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

theorem nextActiveSource_some {n k : ℕ} {runs : Fin k → SingleState n} {cursor : ℕ} {i : Fin k}
    (h : nextActiveSource runs cursor = some i) :
    (runs i).terminated = false := by
  unfold nextActiveSource at h
  split_ifs at h with hk
  exact (nextActiveSourceGo_spec hk runs k cursor).1 i h

theorem nextActiveSource_none {n k : ℕ} {runs : Fin k → SingleState n} {cursor : ℕ}
    (h : nextActiveSource runs cursor = none) (i : Fin k) :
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
def runsMeasure {n k : ℕ} (runs : Fin k → SingleState n) : ℕ :=
  ∑ i : Fin k, ((n - (runs i).visitedSet.card) + if (runs i).terminated then 0 else 1)

theorem runsMeasure_init {n k : ℕ} (sources : Fin k → Fin n) :
    runsMeasure (fun i ↦ initSingleState (sources i)) = k * (n + 1) := by
  unfold runsMeasure
  have hterm : ∀ i : Fin k, (initSingleState (sources i)).terminated = false := fun _ ↦ rfl
  simp only [SingleState.visitedSet_init, Finset.card_empty, Nat.sub_zero, hterm,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem runsMeasure_update_lt {n k : ℕ} (runs : Fin k → SingleState n) (i : Fin k)
    (run' : SingleState n)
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

theorem runsMeasure_eq_zero_imp_terminated {n k : ℕ} {runs : Fin k → SingleState n}
    (h0 : runsMeasure runs = 0) (i : Fin k) :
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
