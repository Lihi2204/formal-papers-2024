module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Bhoumik, Ritajit Majumdar,
   Susmita Sur-Kolay, "Resource-aware scheduling of multiple quantum circuits on a hardware
   device", arXiv:2407.08930, https://arxiv.org/abs/2407.08930. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2407_08930.CompatGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Maximal Clique Heuristic (Algorithm 4, Lemma 5, Appendix F)

This module formalizes Section 4.2 and Appendix F of *Resource-aware scheduling of multiple
quantum circuits on a hardware device* (`arXiv:2407.08930`,
`main.tex`):

- **Counterexamples to literal Algorithm 4 pseudocode (`main.tex:378-455`)**:
  - `alg4_literal_triangle_not_maximal`: literal lines 419 and 432 (`l_u ∈ selected_layouts` /
    `l_v ∈ selected_layouts`) reject valid extensions and fail to output a maximal clique on `K₃`.
  - `alg4_literal_zero_weight_empty`: on a 1-edge compatibility graph produced by Algorithm 3,
    inverted edge weight is `0`, so literal line 449 (`weight > max_clique_weight` with
    `max_clique_weight = 0`) returns `∅`.
  - `alg4_edgeless_time_counterexample`: `|V| · |E| + |E| log |E| = 0 < |V|` when `|E| = 0`.
- **Repaired Algorithm 4 and Lemma 5 (`thm:selection_process`, `main.tex:459-462, 665-675`)**:
  - `WeightedEdge`, `greedyCliqueStepM`, `greedyCliqueScanM`, `greedyCliqueComponentM`, and
    `selectionProcessM` in `TimeM ℕ`, reusing `Cslib.Algorithms.Lean.TimeM.mergeSort` for
    descending-weight edge sorting.
  - `greedyCliqueComponentM_isMaximalClique` and `selectionProcessM_isMaximalClique`: every
    component pass and the overall heuristic output a genuine maximal clique (`Maximal G.IsClique`,
    and hence a maximal valid simultaneous hardware schedule on `compatibilityGraph`).
  - `selectionProcessM_time_le` and `selectionProcessM_time_le_of_edges_pos`: exact complexity
    bounds using Mathlib's `ConnectedComponent` partitions together with Appendix E Lemma
    `app:lemma_a` and repaired Lemma `app:lemma_b`, yielding
    `O(|V| + |V| · |E| + |E| log |E|)` generally and `O(|V| · |E| + |E| log |E|)` for `|E| ≥ 1`.

All declarations live in `namespace Papers.arxiv_2407_08930` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_08930

open Cslib.Algorithms.Lean
open scoped Cslib.Algorithms.Lean.TimeM

section Algorithm4Counterexamples

/-- Literal edge-processing step of Algorithm 4 (`main.tex:400-444`), tracking `selectedCircuits`
and `selectedLayouts` with the literal lines 419 and 432 (`l_u ∈ selectedLayouts` /
`l_v ∈ selectedLayouts`). -/
def alg4LiteralStep {C L : Type*} [DecidableEq C] [DecidableEq L]
    (adj : C × L → C × L → Bool)
    (state : List (C × L)) (e : (C × L) × (C × L)) : List (C × L) :=
  let u := e.1
  let v := e.2
  let selC := state.map Prod.fst
  let selL := state.map Prod.snd
  if state.isEmpty then
    [u, v]
  else if u.1 ∈ selC ∧ v.1 ∈ selC then
    state
  else if u.1 ∉ selC ∧ v.1 ∉ selC then
    if state.all (fun w ↦ adj u w && adj v w) then u :: v :: state else state
  else if u.1 ∉ selC ∧ u.2 ∈ selL then
    if state.all (fun w ↦ adj u w) then u :: state else state
  else if v.1 ∉ selC ∧ v.2 ∈ selL then
    if state.all (fun w ↦ adj v w) then v :: state else state
  else
    state

/-- **Counterexample 1 to literal Algorithm 4 (`main.tex:419, 432`)**:
On a triangle `K₃` of three circuits `0, 1, 2` with pairwise distinct layouts `0, 1, 2`,
literal Algorithm 4 selects the first edge `((0, 0), (1, 1))` and then rejects both remaining
edges because `2 ∉ {0, 1}` fails the literal `l_u ∈ selected_layouts` / `l_v ∈ selected_layouts`
guards. It terminates with a 2-vertex non-maximal clique instead of the 3-vertex clique. -/
theorem alg4_literal_triangle_not_maximal :
    let adj : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → Bool := fun u v ↦ decide (u.1 ≠ v.1)
    let edges : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
      [((0, 0), (1, 1)), ((0, 0), (2, 2)), ((1, 1), (2, 2))]
    let out := edges.foldl (alg4LiteralStep adj) []
    out.length = 2 ∧ (2, 2) ∉ out ∧ ∀ w ∈ out, adj (2, 2) w = true := by
  decide

/-- **Counterexample 2 to literal Algorithm 4 (`main.tex:345, 390, 449`)**:
On a 2-circuit, 1-edge compatibility graph produced by Algorithm 3, `max_weight = w₀(e)`, so
inverted edge weight is `w(e) = 0`. Literal line 449 tests strict `weight > max_clique_weight`
with `max_clique_weight = 0`, which evaluates to `false`, leaving `max_clique = ∅`. -/
theorem alg4_literal_zero_weight_empty :
    ∃ (inst : SchedulingInstance (Fin 2) (Fin 2) (Fin 2))
      (u v : CompatVertex inst),
      (compatibilityGraph inst).Adj u v ∧
      compatEdgeWeight inst {s(u, v)} s(u, v) = 0 ∧
      ¬ (0 < compatEdgeWeight inst {s(u, v)} s(u, v)) := by
  let qbs : Fin 2 → Finset (Fin 2)
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
  let inst : SchedulingInstance (Fin 2) (Fin 2) (Fin 2) :=
    { hardware := pathGraph 2
      buffer := 1
      qubits := qbs
      feasible := fun i ↦ {i}
      score := fun _ _ ↦ 1 / 2
      normArea := fun _ ↦ 1
      score_nonneg := fun _ _ ↦ by norm_num
      score_le_one := fun _ _ ↦ by norm_num
      normArea_pos := fun _ ↦ zero_lt_one
      normArea_le_one := fun _ ↦ le_rfl }
  let u : CompatVertex inst := ⟨0, 0, Finset.mem_singleton_self 0⟩
  let v : CompatVertex inst := ⟨1, 1, Finset.mem_singleton_self 1⟩
  have hadj : (compatibilityGraph inst).Adj u v := by
    rw [compatibilityGraph_adj_iff]
    refine ⟨by decide, ?_⟩
    rw [isBNonOverlapping_iff]
    intro a ha b hb
    have ha' : a = 0 := by simpa [inst, qbs, u] using ha
    have hb' : b = 1 := by simpa [inst, qbs, v] using hb
    subst ha' hb'
    have hp : (pathGraph 2).Adj 0 1 := pathGraph_adj_iff.2 (Or.inl rfl)
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hp]
    exact le_rfl
  have hw0 : compatEdgeWeight inst {s(u, v)} s(u, v) = 0 :=
    compatEdgeWeight_singleton inst s(u, v)
  exact ⟨inst, u, v, hadj, hw0, by linarith⟩

/-- **Counterexample 3 to Lemma 5 / Appendix F (`main.tex:461, 674`)**:
When `|E| = 0` and `|V| ≥ 1`, the simplified expression `|V| · |E| + |E| log |E|` evaluates to
`0`, which cannot bound the `Θ(|V|)` BFS cost of enumerating connected components. -/
theorem alg4_edgeless_time_counterexample :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ≤ C * ((n : ℝ) * (0 : ℝ) + (0 : ℝ) * Real.log (0 : ℝ)) := by
  rintro ⟨C, hC⟩
  have h := hC 1 le_rfl
  simp at h
  linarith

end Algorithm4Counterexamples

section Algorithm4AndLemma5

/-- A weighted undirected edge `(u, v)` with weight `weight : W` ordered descending by `weight`
(so `Cslib.Algorithms.Lean.TimeM.mergeSort` sorts edges in descending weight order,
`main.tex:394`). -/
@[ext]
structure WeightedEdge (V W : Type) where
  /-- First endpoint of the edge. -/
  u : V
  /-- Second endpoint of the edge. -/
  v : V
  /-- Edge weight (used for descending greedy order). -/
  weight : W

/-- Descending-weight lexicographic `LinearOrder` on `WeightedEdge V W` so that
`Cslib.Algorithms.Lean.TimeM.mergeSort` orders edges in descending order of `weight`. -/
instance instLinearOrderWeightedEdge {V W : Type} [LinearOrder V] [LinearOrder W] :
    LinearOrder (WeightedEdge V W) :=
  LinearOrder.lift'
    (fun e : WeightedEdge V W ↦ toLex (OrderDual.toDual e.weight, toLex (e.u, e.v)))
    (fun a b h ↦ by
      have h1 := ofLex_inj.2 h
      have hw : a.weight = b.weight :=
        OrderDual.ofDual_inj.1 (congrArg OrderDual.ofDual (Prod.mk.inj h1).1)
      have h2 := ofLex_inj.2 (Prod.mk.inj h1).2
      exact WeightedEdge.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2 hw)

/-- Linear membership check in `TimeM ℕ Bool` taking `S.length` ticks. -/
def memListM {V : Type*} [DecidableEq V] (x : V) : List V → TimeM ℕ Bool
  | [] => ⟨false, 0⟩
  | y :: ys =>
      let rest := memListM x ys
      ⟨decide (x = y) || rest.ret, 1 + rest.time⟩

/-- Correctness of `memListM`. -/
theorem memListM_ret {V : Type*} [DecidableEq V] (x : V) (S : List V) :
    ⟪memListM x S⟫ = true ↔ x ∈ S := by
  induction S with
  | nil => simp [memListM]
  | cons y ys ih =>
    simp only [memListM, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]

/-- Exact time cost of `memListM`. -/
theorem memListM_time {V : Type*} [DecidableEq V] (x : V) (S : List V) :
    (memListM x S).time = S.length := by
  induction S with
  | nil => simp [memListM]
  | cons y ys ih =>
    simp only [memListM, List.length_cons, ih]
    omega

/-- Checks whether `u` is adjacent to every vertex in `S`, charging `S.length` ticks. -/
def adjAllM {V : Type*} (adj : V → V → Bool) (u : V) : List V → TimeM ℕ Bool
  | [] => ⟨true, 0⟩
  | w :: ws =>
      let rest := adjAllM adj u ws
      ⟨adj u w && rest.ret, 1 + rest.time⟩

/-- Correctness of `adjAllM`. -/
theorem adjAllM_ret {V : Type*} (adj : V → V → Bool) (u : V) (S : List V) :
    ⟪adjAllM adj u S⟫ = true ↔ ∀ w ∈ S, adj u w = true := by
  induction S with
  | nil => simp [adjAllM]
  | cons w ws ih =>
    simp only [adjAllM, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- Exact time cost of `adjAllM`. -/
theorem adjAllM_time {V : Type*} (adj : V → V → Bool) (u : V) (S : List V) :
    (adjAllM adj u S).time = S.length := by
  induction S with
  | nil => simp [adjAllM]
  | cons w ws ih =>
    simp only [adjAllM, List.length_cons, ih]
    omega

/-- **Repaired single-edge greedy step of Algorithm 4 (`main.tex:396-446, 457`)**:
given current clique `S` and edge `(u, v)`, adds both endpoints if `S = []`, adds both if
neither is in `S` and both are adjacent to all of `S`, or adds the missing endpoint if the other
is already in `S` and the missing one is adjacent to all of `S`. -/
def greedyCliqueStepM {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (u v : V) : TimeM ℕ (List V) :=
  if S.isEmpty then
    ⟨[u, v], 1⟩
  else
    let uIn := memListM u S
    let vIn := memListM v S
    if uIn.ret && vIn.ret then
      ⟨S, 1 + uIn.time + vIn.time⟩
    else if !uIn.ret && !vIn.ret then
      let au := adjAllM adj u S
      let av := adjAllM adj v S
      ⟨if au.ret && av.ret then u :: v :: S else S,
        1 + uIn.time + vIn.time + au.time + av.time⟩
    else if !uIn.ret && vIn.ret then
      let au := adjAllM adj u S
      ⟨if au.ret then u :: S else S, 1 + uIn.time + vIn.time + au.time⟩
    else
      let av := adjAllM adj v S
      ⟨if av.ret then v :: S else S, 1 + uIn.time + vIn.time + av.time⟩

/-- `greedyCliqueStepM` is monotone: every vertex in `S` remains in the updated list. -/
theorem greedyCliqueStepM_subset {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (u v : V) :
    ∀ w ∈ S, w ∈ ⟪greedyCliqueStepM adj S u v⟫ := by
  intro w hw
  unfold greedyCliqueStepM
  dsimp only
  split_ifs with h1
  · exfalso
    cases S with
    | nil => simp at hw
    | cons _ _ => simp at h1
  all_goals dsimp only; simp [hw]

/-- `greedyCliqueStepM` preserves the clique, `Nodup`, and component-containment invariants. -/
theorem greedyCliqueStepM_preserves {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    {Cset : Set V} {S : List V} {u v : V}
    (hS_clique : G.IsClique (S.toFinset : Set V))
    (hS_nodup : S.Nodup)
    (hS_sub : ∀ w ∈ S, w ∈ Cset)
    (huv : G.Adj u v) (huC : u ∈ Cset) (hvC : v ∈ Cset) :
    let S' := ⟪greedyCliqueStepM adj S u v⟫
    G.IsClique (S'.toFinset : Set V) ∧ S'.Nodup ∧ (∀ w ∈ S', w ∈ Cset) := by
  intro S'
  have hne_uv : u ≠ v := huv.ne
  unfold S' greedyCliqueStepM
  by_cases hemp : S.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huv.symm
      · exact absurd rfl hab
    · simp [hne_uv]
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
  · rw [ite_eq_right (fun hc ↦ absurd hc hemp)]
    by_cases hboth : (⟪memListM u S⟫ && ⟪memListM v S⟫) = true
    · simp only [hboth, ↓reduceIte]
      exact ⟨hS_clique, hS_nodup, hS_sub⟩
    · rw [ite_eq_right (fun hc ↦ absurd hc hboth)]
      dsimp only
      by_cases hneither : (!⟪memListM u S⟫ && !⟪memListM v S⟫) = true
      · simp only [hneither, ↓reduceIte]
        have huNot : u ∉ S := by
          have := (Bool.and_eq_true _ _).mp hneither
          intro hm; have ht := (memListM_ret u S).2 hm; simp [ht] at this
        have hvNot : v ∉ S := by
          have := (Bool.and_eq_true _ _).mp hneither
          intro hm; have ht := (memListM_ret v S).2 hm; simp [ht] at this
        split_ifs with hall
        · have hall' := (Bool.and_eq_true _ _).mp hall
          have hau : ∀ w ∈ S, G.Adj u w :=
            fun w hw ↦ (hadj u w).1 ((adjAllM_ret adj u S).1 hall'.1 w hw)
          have hav : ∀ w ∈ S, G.Adj v w :=
            fun w hw ↦ (hadj v w).1 ((adjAllM_ret adj v S).1 hall'.2 w hw)
          refine ⟨?_, ?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at ha hb
            rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
            · exact absurd rfl hab
            · exact huv
            · exact hau b hb
            · exact huv.symm
            · exact absurd rfl hab
            · exact hav b hb
            · exact (hau a ha).symm
            · exact (hav a ha).symm
            · exact hS_clique (by simpa using ha) (by simpa using hb) hab
          · simp [List.nodup_cons, hne_uv, huNot, hvNot, hS_nodup]
          · intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | rfl | hw
            · exact huC
            · exact hvC
            · exact hS_sub w hw
        · exact ⟨hS_clique, hS_nodup, hS_sub⟩
      · rw [ite_eq_right (fun hc ↦ absurd hc hneither)]
        by_cases huOnly : (!⟪memListM u S⟫ && ⟪memListM v S⟫) = true
        · simp only [huOnly, ↓reduceIte]
          have huNot : u ∉ S := by
            have := (Bool.and_eq_true _ _).mp huOnly
            intro hm; have ht := (memListM_ret u S).2 hm; simp [ht] at this
          split_ifs with hau
          · have hau' : ∀ w ∈ S, G.Adj u w :=
              fun w hw ↦ (hadj u w).1 ((adjAllM_ret adj u S).1 hau w hw)
            refine ⟨?_, ?_, ?_⟩
            · intro a ha b hb hab
              simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at ha hb
              rcases ha with rfl | ha <;> rcases hb with rfl | hb
              · exact absurd rfl hab
              · exact hau' b hb
              · exact (hau' a ha).symm
              · exact hS_clique (by simpa using ha) (by simpa using hb) hab
            · simp [List.nodup_cons, huNot, hS_nodup]
            · intro w hw
              simp only [List.mem_cons] at hw
              rcases hw with rfl | hw
              · exact huC
              · exact hS_sub w hw
          · exact ⟨hS_clique, hS_nodup, hS_sub⟩
        · rw [ite_eq_right (fun hc ↦ absurd hc huOnly)]
          dsimp only
          have hvNot : v ∉ S := by
            intro hvM
            have hvt : ⟪memListM v S⟫ = true := (memListM_ret v S).2 hvM
            cases hut : ⟪memListM u S⟫ with
            | true => exact hboth (by simp [hut, hvt])
            | false => exact huOnly (by simp [hut, hvt])
          split_ifs with hav
          · have hav' : ∀ w ∈ S, G.Adj v w :=
              fun w hw ↦ (hadj v w).1 ((adjAllM_ret adj v S).1 hav w hw)
            refine ⟨?_, ?_, ?_⟩
            · intro a ha b hb hab
              simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at ha hb
              rcases ha with rfl | ha <;> rcases hb with rfl | hb
              · exact absurd rfl hab
              · exact hav' b hb
              · exact (hav' a ha).symm
              · exact hS_clique (by simpa using ha) (by simpa using hb) hab
            · simp [List.nodup_cons, hvNot, hS_nodup]
            · intro w hw
              simp only [List.mem_cons] at hw
              rcases hw with rfl | hw
              · exact hvC
              · exact hS_sub w hw
          · exact ⟨hS_clique, hS_nodup, hS_sub⟩

/-- Key maximality step lemma: if `x ∉ S`, `y` is adjacent to every other vertex in `S` (or
already in `S`), and `x` is adjacent to every vertex in `S`, then processing either `(x, y)` or
`(y, x)` inserts `x` into `S`. -/
private theorem mem_greedyCliqueStepM_of_adj_all {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    {S : List V} {u v x : V}
    (hx_mem_pair : x = u ∨ x = v) (hx_not : x ∉ S)
    (hx_all : ∀ w ∈ S, G.Adj x w)
    (hu_all : ∀ w ∈ S, w ≠ u → G.Adj u w)
    (hv_all : ∀ w ∈ S, w ≠ v → G.Adj v w) :
    x ∈ ⟪greedyCliqueStepM adj S u v⟫ := by
  unfold greedyCliqueStepM
  by_cases hemp : S.isEmpty = true
  · simp only [hemp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    exact hx_mem_pair
  · rw [ite_eq_right (fun hc ↦ absurd hc hemp)]
    dsimp only
    have hx_false : ⟪memListM x S⟫ = false :=
      Bool.eq_false_iff.2 fun h ↦ hx_not ((memListM_ret x S).1 h)
    rcases hx_mem_pair with rfl | rfl
    · simp only [hx_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte]
      cases hvt : ⟪memListM v S⟫ with
      | false =>
        have hv_not : v ∉ S := fun hm ↦ by
          have ht := (memListM_ret v S).2 hm; rw [hvt] at ht; exact Bool.false_ne_true ht
        have hau : ⟪adjAllM adj x S⟫ = true :=
          (adjAllM_ret adj x S).2 fun w hw ↦ (hadj x w).2 (hx_all w hw)
        have hav : ⟪adjAllM adj v S⟫ = true :=
          (adjAllM_ret adj v S).2 fun w hw ↦
            (hadj v w).2 (hv_all w hw fun heq ↦ hv_not (heq ▸ hw))
        simp [hau, hav]
      | true =>
        have hau : ⟪adjAllM adj x S⟫ = true :=
          (adjAllM_ret adj x S).2 fun w hw ↦ (hadj x w).2 (hx_all w hw)
        simp [hau]
    · simp only [hx_false, Bool.and_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      cases hut : ⟪memListM u S⟫ with
      | false =>
        have hu_not : u ∉ S := fun hm ↦ by
          have ht := (memListM_ret u S).2 hm; rw [hut] at ht; exact Bool.false_ne_true ht
        have hau : ⟪adjAllM adj u S⟫ = true :=
          (adjAllM_ret adj u S).2 fun w hw ↦
            (hadj u w).2 (hu_all w hw fun heq ↦ hu_not (heq ▸ hw))
        have hav : ⟪adjAllM adj x S⟫ = true :=
          (adjAllM_ret adj x S).2 fun w hw ↦ (hadj x w).2 (hx_all w hw)
        simp [hau, hav]
      | true =>
        have hav : ⟪adjAllM adj x S⟫ = true :=
          (adjAllM_ret adj x S).2 fun w hw ↦ (hadj x w).2 (hx_all w hw)
        simp [hav]

/-- Time bound for `greedyCliqueStepM`: at most `4 * S.length + 1` ticks. -/
theorem greedyCliqueStepM_time_le {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (u v : V) :
    (greedyCliqueStepM adj S u v).time ≤ 4 * S.length + 1 := by
  unfold greedyCliqueStepM
  dsimp only
  split_ifs
  all_goals dsimp only; try rw [memListM_time, memListM_time]; try rw [adjAllM_time, adjAllM_time]
  all_goals try rw [adjAllM_time]
  all_goals omega

/-- Greedy scan of a sorted edge list `es`, starting from accumulator clique `S`. -/
def greedyCliqueScanM {V W : Type} [DecidableEq V] (adj : V → V → Bool) :
    List V → List (WeightedEdge V W) → TimeM ℕ (List V)
  | S, [] => ⟨S, 0⟩
  | S, e :: es =>
      let step := greedyCliqueStepM adj S e.u e.v
      let rest := greedyCliqueScanM adj step.ret es
      ⟨rest.ret, step.time + rest.time⟩

/-- `greedyCliqueScanM` is monotone in its vertex list. -/
theorem greedyCliqueScanM_subset {V W : Type} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (es : List (WeightedEdge V W)) :
    ∀ w ∈ S, w ∈ ⟪greedyCliqueScanM adj S es⟫ := by
  induction es generalizing S with
  | nil => intro w hw; exact hw
  | cons e es ih =>
    intro w hw
    exact ih _ w (greedyCliqueStepM_subset adj S e.u e.v w hw)

/-- `greedyCliqueScanM` preserves clique, `Nodup`, and component containment, and is nonempty
whenever `es ≠ []`. -/
theorem greedyCliqueScanM_preserves {V W : Type} [DecidableEq V] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    {Cset : Set V} (S : List V) (es : List (WeightedEdge V W))
    (hS_clique : G.IsClique (S.toFinset : Set V))
    (hS_nodup : S.Nodup)
    (hS_sub : ∀ w ∈ S, w ∈ Cset)
    (hes : ∀ e ∈ es, G.Adj e.u e.v ∧ e.u ∈ Cset ∧ e.v ∈ Cset) :
    let S' := ⟪greedyCliqueScanM adj S es⟫
    G.IsClique (S'.toFinset : Set V) ∧ S'.Nodup ∧ (∀ w ∈ S', w ∈ Cset) ∧
      (es ≠ [] → S' ≠ []) := by
  induction es generalizing S with
  | nil => exact ⟨hS_clique, hS_nodup, hS_sub, fun h ↦ absurd rfl h⟩
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have hstep := greedyCliqueStepM_preserves hadj hS_clique hS_nodup hS_sub he.1 he.2.1 he.2.2
    have hih := ih ⟪greedyCliqueStepM adj S e.u e.v⟫ hstep.1 hstep.2.1 hstep.2.2
      (fun e' he' ↦ hes e' (List.mem_cons_of_mem e he'))
    refine ⟨hih.1, hih.2.1, hih.2.2.1, fun _ ↦ ?_⟩
    have hne_step : ⟪greedyCliqueStepM adj S e.u e.v⟫ ≠ [] := by
      unfold greedyCliqueStepM
      dsimp only
      split_ifs with h1
      all_goals dsimp only
      all_goals first | exact List.cons_ne_nil _ _ | (intro hnil; subst hnil; simp at h1)
    cases hst : ⟪greedyCliqueStepM adj S e.u e.v⟫ with
    | nil => exact absurd hst hne_step
    | cons a as =>
      have ha : a ∈ ⟪greedyCliqueScanM adj (a :: as) es⟫ :=
        greedyCliqueScanM_subset adj (a :: as) es a List.mem_cons_self
      intro hnil
      simp only [greedyCliqueScanM, hst] at hnil
      rw [hnil] at ha
      simp at ha

/-- Maximality invariant of `greedyCliqueScanM`: if an edge `e ∈ es` has endpoints `{x, y}` where
`x` is adjacent to every vertex of `S_final` and `y ∈ S_final`, then `x ∈ S_final`. -/
private theorem mem_greedyCliqueScanM_of_edge {V W : Type} [DecidableEq V] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (S : List V) (es : List (WeightedEdge V W))
    {e : WeightedEdge V W} (he : e ∈ es) {x y : V}
    (hxy : (x = e.u ∧ y = e.v) ∨ (x = e.v ∧ y = e.u))
    (hfinal_clique : G.IsClique (⟪greedyCliqueScanM adj S es⟫.toFinset : Set V))
    (hy_final : y ∈ ⟪greedyCliqueScanM adj S es⟫)
    (hx_all : ∀ w ∈ ⟪greedyCliqueScanM adj S es⟫, G.Adj x w) :
    x ∈ ⟪greedyCliqueScanM adj S es⟫ := by
  induction es generalizing S with
  | nil => simp at he
  | cons e0 es ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | he_tail
    · by_cases hxS : x ∈ S
      · exact greedyCliqueScanM_subset adj _ es x (greedyCliqueStepM_subset adj S e.u e.v x hxS)
      · have hS_sub_final : ∀ w ∈ S, w ∈ ⟪greedyCliqueScanM adj S (e :: es)⟫ :=
          greedyCliqueScanM_subset adj S (e :: es)
        have hx_S : ∀ w ∈ S, G.Adj x w := fun w hw ↦ hx_all w (hS_sub_final w hw)
        have hy_S : ∀ w ∈ S, w ≠ y → G.Adj y w := fun w hw hne ↦
          hfinal_clique (by simpa using hy_final) (by simpa using hS_sub_final w hw) hne.symm
        have hx_step : x ∈ ⟪greedyCliqueStepM adj S e.u e.v⟫ := by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact mem_greedyCliqueStepM_of_adj_all hadj (Or.inl rfl) hxS hx_S
              (fun w hw _ ↦ hx_S w hw) hy_S
          · exact mem_greedyCliqueStepM_of_adj_all hadj (Or.inr rfl) hxS hx_S
              hy_S (fun w hw _ ↦ hx_S w hw)
        exact greedyCliqueScanM_subset adj _ es x hx_step
    · exact ih _ he_tail hfinal_clique hy_final hx_all

/-- Time bound for `greedyCliqueScanM`: when every intermediate clique stays inside a finite
component of size `V_g`, total scan time is at most `(4 * V_g + 1) * es.length`. -/
theorem greedyCliqueScanM_time_le {V W : Type} [DecidableEq V] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    {Cset : Set V} {Vg : ℕ} (hCfin : Cset.Finite) (hVg : Cset.ncard ≤ Vg)
    (S : List V) (es : List (WeightedEdge V W))
    (hS_clique : G.IsClique (S.toFinset : Set V))
    (hS_nodup : S.Nodup)
    (hS_sub : ∀ w ∈ S, w ∈ Cset)
    (hes : ∀ e ∈ es, G.Adj e.u e.v ∧ e.u ∈ Cset ∧ e.v ∈ Cset) :
    (greedyCliqueScanM adj S es).time ≤ (4 * Vg + 1) * es.length := by
  induction es generalizing S with
  | nil => simp [greedyCliqueScanM]
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have hstep_pres := greedyCliqueStepM_preserves hadj hS_clique hS_nodup hS_sub he.1 he.2.1 he.2.2
    have hrest := ih ⟪greedyCliqueStepM adj S e.u e.v⟫ hstep_pres.1 hstep_pres.2.1
      hstep_pres.2.2 (fun e' he' ↦ hes e' (List.mem_cons_of_mem e he'))
    have hS_len : S.length ≤ Vg := by
      have hsub : (S.toFinset : Set V) ⊆ Cset := fun w hw ↦ hS_sub w (List.mem_toFinset.1 hw)
      have hcard : S.toFinset.card ≤ Cset.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub hCfin
      rw [List.toFinset_card_of_nodup hS_nodup] at hcard
      exact hcard.trans hVg
    have hst := greedyCliqueStepM_time_le adj S e.u e.v
    simp only [greedyCliqueScanM, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- **Repaired per-component Algorithm 4 (`main.tex:391-452`)** using
`Cslib.Algorithms.Lean.TimeM.mergeSort`:
- If `compEdges = []`, returns `compVerts.take 1` (handling isolated vertices in `1` tick).
- Otherwise sorts `compEdges` in descending weight order via `mergeSort`, runs `greedyCliqueScanM`,
  and charges `compEdges.length` ticks to sum the clique's edge weights (`main.tex:448, 670`). -/
def greedyCliqueComponentM {V W : Type} [LinearOrder V] [LinearOrder W]
    (adj : V → V → Bool) (compVerts : List V) (compEdges : List (WeightedEdge V W)) :
    TimeM ℕ (List V) :=
  if compEdges.isEmpty then
    ⟨compVerts.take 1, 1⟩
  else
    let sorted := TimeM.mergeSort compEdges
    let scan := greedyCliqueScanM adj [] sorted.ret
    ⟨scan.ret, sorted.time + scan.time + compEdges.length⟩

/-- **Correctness of repaired per-component Algorithm 4**:
on any connected component `c` of `G`, `greedyCliqueComponentM` returns a genuine **maximal
clique** of `G` (`Maximal G.IsClique`). -/
theorem greedyCliqueComponentM_isMaximalClique {V W : Type} [LinearOrder V] [LinearOrder W]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (c : G.ConnectedComponent)
    (compVerts : List V) (compEdges : List (WeightedEdge V W))
    (hV_ne : compVerts ≠ []) (hV_mem : ∀ v ∈ compVerts, v ∈ c.supp)
    (hE_valid : ∀ e ∈ compEdges, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp)
    (hE_complete : ∀ u ∈ c.supp, ∀ v ∈ c.supp, G.Adj u v →
      ∃ e ∈ compEdges, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)) :
    Maximal G.IsClique (⟪greedyCliqueComponentM adj compVerts compEdges⟫.toFinset : Set V) := by
  unfold greedyCliqueComponentM
  by_cases hemp : compEdges.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hE_nil : compEdges = [] := List.isEmpty_iff.1 hemp
    cases compVerts with
    | nil => exact absurd rfl hV_ne
    | cons v0 vs =>
      have hv0 : v0 ∈ c.supp := hV_mem v0 List.mem_cons_self
      have hset : ((v0 :: vs).take 1).toFinset = {v0} := by simp
      rw [hset, Finset.coe_singleton]
      refine ⟨SimpleGraph.isClique_singleton v0, fun T hT hsub ↦ ?_⟩
      intro x hx
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hv0T : v0 ∈ T := hsub (Set.mem_singleton v0)
      have hadj_xv : G.Adj x v0 := hT hx hv0T hne
      have hx_c : x ∈ c.supp := by
        have hmem : v0 ∈ c := hv0
        have heq : G.connectedComponentMk x = c := by
          rw [← hmem]
          exact SimpleGraph.ConnectedComponent.sound hadj_xv.reachable
        exact heq
      obtain ⟨e, he, _⟩ := hE_complete x hx_c v0 hv0 hadj_xv
      rw [hE_nil] at he
      simp at he
  · rw [ite_eq_right (fun hc ↦ absurd hc hemp)]
    dsimp only
    have hE_ne : compEdges ≠ [] := fun h ↦ hemp (by simp [h])
    have hperm := TimeM.mergeSort_perm compEdges
    have hsort_ne : ⟪TimeM.mergeSort compEdges⟫ ≠ [] := fun h ↦
      hE_ne (List.Perm.nil_eq (h ▸ hperm)).symm
    have hsort_valid : ∀ e ∈ ⟪TimeM.mergeSort compEdges⟫,
        G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp :=
      fun e he ↦ hE_valid e (hperm.mem_iff.1 he)
    have hpres := greedyCliqueScanM_preserves hadj [] ⟪TimeM.mergeSort compEdges⟫
      (by simp) List.nodup_nil (fun _ h ↦ by simp at h) hsort_valid
    refine ⟨hpres.1, fun T hT hsub ↦ ?_⟩
    intro x hx
    by_contra hxnot
    have hS_ne : ⟪greedyCliqueScanM adj [] ⟪TimeM.mergeSort compEdges⟫⟫ ≠ [] := hpres.2.2.2 hsort_ne
    cases hS : ⟪greedyCliqueScanM adj [] ⟪TimeM.mergeSort compEdges⟫⟫ with
    | nil => exact absurd hS hS_ne
    | cons y ys =>
      have hy_mem : y ∈ ⟪greedyCliqueScanM adj [] ⟪TimeM.mergeSort compEdges⟫⟫ := by
        rw [hS]; exact List.mem_cons_self
      have hy_c : y ∈ c.supp := hpres.2.2.1 y hy_mem
      have hx_all : ∀ w ∈ ⟪greedyCliqueScanM adj [] ⟪TimeM.mergeSort compEdges⟫⟫, G.Adj x w := by
        intro w hw
        have hwT : w ∈ T := hsub (by simpa using hw)
        have hxw : x ≠ w := fun heq ↦ hxnot (by simpa [heq] using hw)
        exact hT hx hwT hxw
      have hadj_xy : G.Adj x y := hx_all y hy_mem
      have hx_c : x ∈ c.supp := by
        have hmem : y ∈ c := hy_c
        have heq : G.connectedComponentMk x = c := by
          rw [← hmem]
          exact SimpleGraph.ConnectedComponent.sound hadj_xy.reachable
        exact heq
      obtain ⟨e, he, hpair⟩ := hE_complete x hx_c y hy_c hadj_xy
      have he_sorted : e ∈ ⟪TimeM.mergeSort compEdges⟫ := hperm.mem_iff.2 he
      have hx_in : x ∈ ⟪greedyCliqueScanM adj [] ⟪TimeM.mergeSort compEdges⟫⟫ :=
        mem_greedyCliqueScanM_of_edge hadj [] ⟪TimeM.mergeSort compEdges⟫ he_sorted
          (by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1.symm, h2.symm⟩
              · exact Or.inr ⟨h2.symm, h1.symm⟩)
          hpres.1 hy_mem hx_all
      exact hxnot (by simpa using hx_in)

/-- Time bound for `greedyCliqueComponentM` on a finite component `c`:
`≤ 1 + |E_c| * Nat.clog 2 |E_c| + (4 * |V_c| + 2) * |E_c|`. -/
theorem greedyCliqueComponentM_time_le {V W : Type} [LinearOrder V] [LinearOrder W]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (c : G.ConnectedComponent) (hCfin : c.supp.Finite)
    (compVerts : List V) (compEdges : List (WeightedEdge V W))
    (hE_valid : ∀ e ∈ compEdges, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp) :
    (greedyCliqueComponentM adj compVerts compEdges).time ≤
      1 + compEdges.length * Nat.clog 2 compEdges.length +
        (4 * c.supp.ncard + 2) * compEdges.length := by
  unfold greedyCliqueComponentM
  by_cases hemp : compEdges.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    omega
  · rw [ite_eq_right (fun hc ↦ absurd hc hemp)]
    dsimp only
    have hsort_t := TimeM.mergeSort_time compEdges
    have hsort_len := TimeM.mergeSort_same_length compEdges
    have hperm := TimeM.mergeSort_perm compEdges
    have hsort_valid : ∀ e ∈ ⟪TimeM.mergeSort compEdges⟫,
        G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp :=
      fun e he ↦ hE_valid e (hperm.mem_iff.1 he)
    have hscan_t := greedyCliqueScanM_time_le hadj hCfin (le_rfl : c.supp.ncard ≤ c.supp.ncard) []
      ⟪TimeM.mergeSort compEdges⟫ (by simp) List.nodup_nil (fun _ h ↦ by simp at h) hsort_valid
    rw [hsort_len] at hscan_t
    have hlin : (4 * c.supp.ncard + 1) * compEdges.length + compEdges.length =
        (4 * c.supp.ncard + 2) * compEdges.length := by ring
    omega

/-- Auxiliary loop over connected components for `selectionProcessM`. -/
def selectionProcessGo {V W : Type} [LinearOrder V] [LinearOrder W]
    (G : SimpleGraph V) (adj : V → V → Bool)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W) :
    List G.ConnectedComponent → Option (List V × W) → TimeM ℕ (Option (List V × W))
  | [], best => ⟨best, 0⟩
  | c :: cs, best =>
      let res := greedyCliqueComponentM adj (compVerts c) (compEdges c)
      let w := cliqueWeight res.ret
      let best' := match best with
        | none => some (res.ret, w)
        | some (bS, bW) => if bW < w then some (res.ret, w) else some (bS, bW)
      let rest := selectionProcessGo G adj compVerts compEdges cliqueWeight cs best'
      ⟨rest.ret, res.time + rest.time⟩

/-- **Full Repaired Algorithm 4 (`alg:selection_process`, `main.tex:378-455`)** across all
connected components:
1. Decomposes `G` into connected components via BFS (`|V| + |E|` ticks, `main.tex:668`).
2. Runs `greedyCliqueComponentM` on every connected component.
3. Selects the highest-weight maximal clique across components (initializing with `Option` so
   weight-`0` cliques are never discarded). -/
def selectionProcessM {V W : Type} [LinearOrder V] [LinearOrder W]
    (G : SimpleGraph V) (adj : V → V → Bool)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W)
    (comps : List G.ConnectedComponent) (numVerts numEdges : ℕ) :
    TimeM ℕ (Option (List V)) :=
  let ans := selectionProcessGo G adj compVerts compEdges cliqueWeight comps none
  ⟨ans.ret.map Prod.fst, numVerts + numEdges + ans.time⟩

private theorem selectionProcessGo_ret {V W : Type} [LinearOrder V] [LinearOrder W]
    (G : SimpleGraph V) (adj : V → V → Bool)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W)
    (comps : List G.ConnectedComponent) (best : Option (List V × W))
    {P : List V → Prop}
    (hbest : ∀ p, best = some p → P p.1)
    (hcomps : ∀ c ∈ comps, P ⟪greedyCliqueComponentM adj (compVerts c) (compEdges c)⟫) :
    (∀ p, (selectionProcessGo G adj compVerts compEdges cliqueWeight comps best).ret = some p →
      P p.1) ∧
    ((best.isSome ∨ comps ≠ []) →
      (selectionProcessGo G adj compVerts compEdges cliqueWeight comps best).ret.isSome) := by
  induction comps generalizing best with
  | nil =>
    refine ⟨hbest, fun h ↦ ?_⟩
    rcases h with hb | hc
    · exact hb
    · exact absurd rfl hc
  | cons c cs ih =>
    simp only [selectionProcessGo]
    cases best with
    | none =>
      have hih := ih (some (⟪greedyCliqueComponentM adj (compVerts c) (compEdges c)⟫,
          cliqueWeight ⟪greedyCliqueComponentM adj (compVerts c) (compEdges c)⟫))
        (fun p hp ↦ by
          simp only [Option.some.injEq] at hp
          subst hp
          exact hcomps c List.mem_cons_self)
        (fun c' hc' ↦ hcomps c' (List.mem_cons_of_mem c hc'))
      exact ⟨hih.1, fun _ ↦ hih.2 (Or.inl rfl)⟩
    | some b =>
      rcases b with ⟨bS, bW⟩
      dsimp only
      split_ifs
      · have hih := ih (some (⟪greedyCliqueComponentM adj (compVerts c) (compEdges c)⟫,
            cliqueWeight ⟪greedyCliqueComponentM adj (compVerts c) (compEdges c)⟫))
          (fun p hp ↦ by
            simp only [Option.some.injEq] at hp
            subst hp
            exact hcomps c List.mem_cons_self)
          (fun c' hc' ↦ hcomps c' (List.mem_cons_of_mem c hc'))
        exact ⟨hih.1, fun _ ↦ hih.2 (Or.inl rfl)⟩
      · have hih := ih (some (bS, bW))
          (fun p hp ↦ by
            simp only [Option.some.injEq] at hp
            subst hp
            exact hbest (bS, bW) rfl)
          (fun c' hc' ↦ hcomps c' (List.mem_cons_of_mem c hc'))
        exact ⟨hih.1, fun _ ↦ hih.2 (Or.inl rfl)⟩

private theorem selectionProcessGo_time {V W : Type} [LinearOrder V] [LinearOrder W]
    (G : SimpleGraph V) (adj : V → V → Bool)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W)
    (comps : List G.ConnectedComponent) (best : Option (List V × W)) :
    (selectionProcessGo G adj compVerts compEdges cliqueWeight comps best).time =
      (comps.map fun c ↦ (greedyCliqueComponentM adj (compVerts c) (compEdges c)).time).sum := by
  induction comps generalizing best with
  | nil => simp [selectionProcessGo]
  | cons c cs ih =>
    simp only [selectionProcessGo, List.map_cons, List.sum_cons, ih]

/-- Helper: for a duplicate-free list `l`, `(l.map f).sum = ∑ x ∈ l.toFinset, f x`. -/
private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] (f : α → ℕ)
    {l : List α} (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.2 hl.1), ih hl.2]

/-- **Lemma 5 Correctness (`thm:selection_process`, `main.tex:459-462`)**:
On any graph `G` with nonempty component list `comps`, repaired Algorithm 4 returns `some S`
where `S` is a genuine **maximal clique** in `G` (`Maximal G.IsClique`). -/
theorem selectionProcessM_isMaximalClique {V W : Type} [LinearOrder V] [LinearOrder W]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W) (comps : List G.ConnectedComponent) (numVerts numEdges : ℕ)
    (hcomps_ne : comps ≠ [])
    (hV_ne : ∀ c ∈ comps, compVerts c ≠ [])
    (hV_mem : ∀ c ∈ comps, ∀ v ∈ compVerts c, v ∈ c.supp)
    (hE_valid : ∀ c ∈ comps, ∀ e ∈ compEdges c, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp)
    (hE_complete : ∀ c ∈ comps, ∀ u ∈ c.supp, ∀ v ∈ c.supp, G.Adj u v →
      ∃ e ∈ compEdges c, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)) :
    ∃ S, ⟪selectionProcessM G adj compVerts compEdges cliqueWeight comps numVerts numEdges⟫ =
      some S ∧ Maximal G.IsClique (S.toFinset : Set V) := by
  unfold selectionProcessM
  dsimp only
  have hgo := selectionProcessGo_ret G adj compVerts compEdges cliqueWeight comps none
    (P := fun S ↦ Maximal G.IsClique (S.toFinset : Set V))
    (fun _ h ↦ by simp at h)
    (fun c hc ↦ greedyCliqueComponentM_isMaximalClique hadj c (compVerts c) (compEdges c)
      (hV_ne c hc) (hV_mem c hc) (hE_valid c hc) (hE_complete c hc))
  have hsome := hgo.2 (Or.inr hcomps_ne)
  cases hres : (selectionProcessGo G adj compVerts compEdges cliqueWeight comps none).ret with
  | none => simp [hres] at hsome
  | some p => exact ⟨p.1, by simp, hgo.1 p hres⟩

/-- **Specialization of Lemma 5 to the compatibility graph (`main.tex:359, 457-462`)**:
Running repaired Algorithm 4 on `compatibilityGraph inst` yields a **maximal valid simultaneous
hardware schedule** (pairwise distinct circuits, pairwise `b`-non-overlapping layouts, and no
further compatible `(circuit, layout)` can be added). -/
theorem compatibilityGraph_selectionProcessM_isMaximalSchedule {V C L W : Type}
    {inst : SchedulingInstance V C L} [LinearOrder C] [LinearOrder L] [LinearOrder W]
    {adj : CompatVertex inst → CompatVertex inst → Bool}
    (hadj : ∀ a b, adj a b = true ↔ (compatibilityGraph inst).Adj a b)
    (compVerts : (compatibilityGraph inst).ConnectedComponent → List (CompatVertex inst))
    (compEdges : (compatibilityGraph inst).ConnectedComponent →
      List (WeightedEdge (CompatVertex inst) W))
    (cliqueWeight : List (CompatVertex inst) → W)
    (comps : List (compatibilityGraph inst).ConnectedComponent) (numVerts numEdges : ℕ)
    (hcomps_ne : comps ≠ [])
    (hV_ne : ∀ c ∈ comps, compVerts c ≠ [])
    (hV_mem : ∀ c ∈ comps, ∀ v ∈ compVerts c, v ∈ c.supp)
    (hE_valid : ∀ c ∈ comps, ∀ e ∈ compEdges c,
      (compatibilityGraph inst).Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp)
    (hE_complete : ∀ c ∈ comps, ∀ u ∈ c.supp, ∀ v ∈ c.supp, (compatibilityGraph inst).Adj u v →
      ∃ e ∈ compEdges c, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)) :
    ∃ S, ⟪selectionProcessM (compatibilityGraph inst) adj compVerts compEdges cliqueWeight
        comps numVerts numEdges⟫ = some S ∧
      Maximal (IsValidParallelSchedule inst) (S.toFinset : Set (CompatVertex inst)) := by
  have heq : IsValidParallelSchedule inst = (compatibilityGraph inst).IsClique :=
    funext fun S ↦ propext (isValidParallelSchedule_iff_isClique inst S)
  rw [heq]
  exact selectionProcessM_isMaximalClique hadj compVerts compEdges cliqueWeight comps numVerts
    numEdges hcomps_ne hV_ne hV_mem hE_valid hE_complete

/-- **Lemma 5 Complexity (`thm:selection_process`, `main.tex:459-462, 665-675`)**:
Using Mathlib's connected-component vertex and edge partitions together with Appendix E Lemma
`app:lemma_a` (`sum_mul_clog_le_sum_mul_clog_sum`) and Repaired Lemma `app:lemma_b`
(`sum_mul_le_mul_sum_nat`), repaired Algorithm 4 runs in time at most
`2 * |V| + 3 * |E| + 4 * |V| * |E| + |E| * Nat.clog 2 |E|`. -/
theorem selectionProcessM_time_le {V W : Type} [Finite V] [LinearOrder V] [LinearOrder W]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W) (comps : List G.ConnectedComponent)
    (hcomps_nodup : comps.Nodup)
    (hE_valid : ∀ c ∈ comps, ∀ e ∈ compEdges c, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp)
    (hE_len : ∀ c ∈ comps, (compEdges c).length = c.toSimpleGraph.edgeSet.ncard) :
    (selectionProcessM G adj compVerts compEdges cliqueWeight comps
      (Nat.card V) G.edgeSet.ncard).time ≤
      2 * Nat.card V + 3 * G.edgeSet.ncard + 4 * Nat.card V * G.edgeSet.ncard +
        G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  unfold selectionProcessM
  dsimp only
  rw [selectionProcessGo_time]
  let S : Finset G.ConnectedComponent := comps.toFinset
  have hsum_eq :
      (comps.map fun c ↦ (greedyCliqueComponentM adj (compVerts c) (compEdges c)).time).sum =
      ∑ c ∈ S, (greedyCliqueComponentM adj (compVerts c) (compEdges c)).time :=
    list_sum_map_eq_finset_sum _ hcomps_nodup
  rw [hsum_eq]
  have hcomp_bound : ∀ c ∈ S, (greedyCliqueComponentM adj (compVerts c) (compEdges c)).time ≤
      1 + c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard +
        (4 * c.supp.ncard + 2) * c.toSimpleGraph.edgeSet.ncard := fun c hc ↦ by
    have hc' : c ∈ comps := List.mem_toFinset.1 hc
    have h := greedyCliqueComponentM_time_le hadj c (Set.toFinite c.supp)
      (compVerts c) (compEdges c) (hE_valid c hc')
    rwa [hE_len c hc'] at h
  have hsumV : ∑ c : G.ConnectedComponent, c.supp.ncard = Nat.card V :=
    SimpleGraph.sum_connectedComponent_ncard_supp G
  have hsumE : ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = G.edgeSet.ncard :=
    SimpleGraph.sum_connectedComponent_ncard_edgeSet G
  have h1_le_V : S.card ≤ Nat.card V := by
    have hpos : ∀ c : G.ConnectedComponent, 1 ≤ c.supp.ncard := fun c ↦
      (Set.ncard_pos (Set.toFinite _)).2 c.nonempty_supp
    calc
      S.card = ∑ _c ∈ S, 1 := by simp
      _ ≤ ∑ c ∈ S, c.supp.ncard := Finset.sum_le_sum fun c _ ↦ hpos c
      _ ≤ ∑ c : G.ConnectedComponent, c.supp.ncard :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = Nat.card V := hsumV
  -- Apply Appendix E Lemma `app:lemma_a` and repaired Lemma `app:lemma_b`.
  have hlemmaA : ∑ c : G.ConnectedComponent,
      c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard ≤
      G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard := by
    have h := sum_mul_clog_le_sum_mul_clog_sum (Finset.univ : Finset G.ConnectedComponent)
      (fun c : G.ConnectedComponent ↦ c.toSimpleGraph.edgeSet.ncard)
    rwa [hsumE] at h
  have hlemmaB : ∑ c : G.ConnectedComponent, c.supp.ncard * c.toSimpleGraph.edgeSet.ncard ≤
      Nat.card V * G.edgeSet.ncard := by
    have h := sum_mul_le_mul_sum_nat (Finset.univ : Finset G.ConnectedComponent)
      (fun c : G.ConnectedComponent ↦ c.toSimpleGraph.edgeSet.ncard)
      (fun c : G.ConnectedComponent ↦ c.supp.ncard)
    rwa [hsumV, hsumE] at h
  have hsubA : ∑ c ∈ S,
      c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard ≤
      ∑ c : G.ConnectedComponent,
      c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsubB : ∑ c ∈ S, c.supp.ncard * c.toSimpleGraph.edgeSet.ncard ≤
      ∑ c : G.ConnectedComponent, c.supp.ncard * c.toSimpleGraph.edgeSet.ncard :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsubE : ∑ c ∈ S, c.toSimpleGraph.edgeSet.ncard ≤
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum_step : ∑ c ∈ S, (greedyCliqueComponentM adj (compVerts c) (compEdges c)).time ≤
      S.card +
        G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard +
        4 * (Nat.card V * G.edgeSet.ncard) +
        2 * G.edgeSet.ncard := by
    have hsplit : ∑ c ∈ S,
        (1 + c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard +
          (4 * c.supp.ncard + 2) * c.toSimpleGraph.edgeSet.ncard) =
        S.card +
          (∑ c ∈ S, c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard) +
          4 * (∑ c ∈ S, c.supp.ncard * c.toSimpleGraph.edgeSet.ncard) +
          2 * (∑ c ∈ S, c.toSimpleGraph.edgeSet.ncard) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_mul,
        mul_assoc, ← Finset.mul_sum]
      ring
    have hle1 := Finset.sum_le_sum hcomp_bound
    rw [hsplit] at hle1
    have hA : ∑ c ∈ S, c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard ≤
        G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard := hsubA.trans hlemmaA
    have hB : ∑ c ∈ S, c.supp.ncard * c.toSimpleGraph.edgeSet.ncard ≤
        Nat.card V * G.edgeSet.ncard := hsubB.trans hlemmaB
    have hE : ∑ c ∈ S, c.toSimpleGraph.edgeSet.ncard ≤ G.edgeSet.ncard := hsumE ▸ hsubE
    omega
  have h4assoc : 4 * Nat.card V * G.edgeSet.ncard = 4 * (Nat.card V * G.edgeSet.ncard) :=
    Nat.mul_assoc 4 (Nat.card V) G.edgeSet.ncard
  omega

/-- **Corollary (`thm:selection_process`, `main.tex:461, 674` when `1 ≤ |E|`)**:
Whenever the compatibility graph has at least one edge (`1 ≤ |E|`, which implies `1 ≤ |V|`),
Algorithm 4's runtime simplifies to `≤ 9 * |V| * |E| + |E| * Nat.clog 2 |E| =
O(|V| · |E| + |E| log |E|)`. -/
theorem selectionProcessM_time_le_of_edges_pos {V W : Type} [Finite V] [LinearOrder V]
    [LinearOrder W] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W) (comps : List G.ConnectedComponent)
    (hcomps_nodup : comps.Nodup)
    (hE_valid : ∀ c ∈ comps, ∀ e ∈ compEdges c, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp)
    (hE_len : ∀ c ∈ comps, (compEdges c).length = c.toSimpleGraph.edgeSet.ncard)
    (hE_pos : 1 ≤ G.edgeSet.ncard) :
    (selectionProcessM G adj compVerts compEdges cliqueWeight comps
      (Nat.card V) G.edgeSet.ncard).time ≤
      9 * Nat.card V * G.edgeSet.ncard + G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard := by
  have hbase := selectionProcessM_time_le hadj compVerts compEdges cliqueWeight comps
    hcomps_nodup hE_valid hE_len
  have hV_pos : 1 ≤ Nat.card V := by
    have hne : G.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
    obtain ⟨e, _⟩ := hne
    induction e using Sym2.ind with
    | _ u _ =>
      have : Nonempty V := ⟨u⟩
      exact Nat.card_pos
  have hV_le : Nat.card V ≤ Nat.card V * G.edgeSet.ncard :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hE_le : G.edgeSet.ncard ≤ Nat.card V * G.edgeSet.ncard :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h9 : 9 * Nat.card V * G.edgeSet.ncard = 9 * (Nat.card V * G.edgeSet.ncard) :=
    Nat.mul_assoc 9 (Nat.card V) G.edgeSet.ncard
  have h4 : 4 * Nat.card V * G.edgeSet.ncard = 4 * (Nat.card V * G.edgeSet.ncard) :=
    Nat.mul_assoc 4 (Nat.card V) G.edgeSet.ncard
  omega

/-- Upper bound `Nat.clog 2 m ≤ Real.log m / Real.log 2 + 1` for every `m ≥ 1`. -/
private theorem nat_clog_two_le_real_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · have hm2 : 2 ≤ m := by omega
    have hk_pos : 1 ≤ Nat.clog 2 m := by
      have : 0 < Nat.clog 2 m := Nat.clog_pos (by omega : 1 < 2) (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      have hpred : Nat.clog 2 m - 1 < Nat.clog 2 m := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).1 hpred
    have hltR : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hlt
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 m - 1) := by positivity
    have hlog := Real.log_lt_log hpow_pos hltR
    rw [Real.log_pow] at hlog
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.log (m : ℝ) / Real.log 2 :=
      (lt_div_iff₀ hlog2).2 hlog
    have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    linarith

/-- **Real-logarithm form of Lemma 5 Complexity (`thm:selection_process`, `main.tex:461, 674`)**:
Whenever `1 ≤ |E|`, Algorithm 4's runtime is bounded by
`10 * |V| * |E| + |E| * (Real.log |E| / Real.log 2) = O(|V| · |E| + |E| log |E|)`. -/
theorem selectionProcessM_time_le_real_log {V W : Type} [Finite V] [LinearOrder V]
    [LinearOrder W] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (compVerts : G.ConnectedComponent → List V)
    (compEdges : G.ConnectedComponent → List (WeightedEdge V W))
    (cliqueWeight : List V → W) (comps : List G.ConnectedComponent)
    (hcomps_nodup : comps.Nodup)
    (hE_valid : ∀ c ∈ comps, ∀ e ∈ compEdges c, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp)
    (hE_len : ∀ c ∈ comps, (compEdges c).length = c.toSimpleGraph.edgeSet.ncard)
    (hE_pos : 1 ≤ G.edgeSet.ncard) :
    ((selectionProcessM G adj compVerts compEdges cliqueWeight comps
      (Nat.card V) G.edgeSet.ncard).time : ℝ) ≤
      10 * (Nat.card V : ℝ) * (G.edgeSet.ncard : ℝ) +
        (G.edgeSet.ncard : ℝ) * (Real.log (G.edgeSet.ncard : ℝ) / Real.log 2) := by
  have hnat := selectionProcessM_time_le_of_edges_pos hadj compVerts compEdges cliqueWeight comps
    hcomps_nodup hE_valid hE_len hE_pos
  have hnatR : ((selectionProcessM G adj compVerts compEdges cliqueWeight comps
      (Nat.card V) G.edgeSet.ncard).time : ℝ) ≤
      9 * (Nat.card V : ℝ) * (G.edgeSet.ncard : ℝ) +
        (G.edgeSet.ncard : ℝ) * (Nat.clog 2 G.edgeSet.ncard : ℝ) := by
    exact_mod_cast hnat
  have hclog := nat_clog_two_le_real_log hE_pos
  have hV_pos : (1 : ℝ) ≤ (Nat.card V : ℝ) := by
    have hne : G.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
    obtain ⟨e, _⟩ := hne
    induction e using Sym2.ind with
    | _ u _ =>
      have : Nonempty V := ⟨u⟩
      exact_mod_cast (Nat.card_pos (α := V))
  have hE_nonneg : (0 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hclog hE_nonneg
  nlinarith

/-- **Unconditional non-degenerate witness for Algorithm 4 (`selectionProcessM`)**:
on the 5-vertex 2-component graph `K₃ ⊔ K₂` (`{0, 1, 2}` triangle plus `{3, 4}` edge), the
hypotheses of `selectionProcessM_isMaximalClique` and `selectionProcessM_time_le_of_edges_pos`
are jointly inhabited and `selectionProcessM` outputs the 3-vertex maximal clique `{0, 1, 2}`. -/
theorem selectionProcessM_nonvacuity_witness :
    let G : SimpleGraph (Fin 5) :=
      { Adj := fun a b ↦ a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    ∃ (adj : Fin 5 → Fin 5 → Bool)
      (compVerts : G.ConnectedComponent → List (Fin 5))
      (compEdges : G.ConnectedComponent → List (WeightedEdge (Fin 5) ℕ))
      (comps : List G.ConnectedComponent) (S : List (Fin 5)),
      (∀ a b, adj a b = true ↔ G.Adj a b) ∧
      comps.Nodup ∧ comps ≠ [] ∧
      ⟪selectionProcessM G adj compVerts compEdges List.length comps
        (Nat.card (Fin 5)) G.edgeSet.ncard⟫ = some S ∧
      Maximal G.IsClique (S.toFinset : Set (Fin 5)) ∧
      S.toFinset.card = 3 := by
  classical
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun a b ↦ a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let adj : Fin 5 → Fin 5 → Bool :=
    fun a b ↦ decide (a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val)))
  have hadj : ∀ a b, adj a b = true ↔ G.Adj a b := fun a b ↦ by
    simp [adj, G]
  let c0 : G.ConnectedComponent := G.connectedComponentMk 0
  let c3 : G.ConnectedComponent := G.connectedComponentMk 3
  have hc03 : c0 ≠ c3 := by
    intro heq
    have hreach : G.Reachable 0 3 := SimpleGraph.ConnectedComponent.exact heq
    obtain ⟨p⟩ := hreach
    have hstay : ∀ {u v : Fin 5} (q : G.Walk u v), u.val < 3 → v.val < 3 := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u w v h _ ih =>
        intro hu
        apply ih
        rcases h.2 with ⟨_, hw⟩ | ⟨hu3, _⟩
        · exact hw
        · omega
    have := hstay p (by decide)
    simp at this
  have hsupp0 : ∀ v : Fin 5, v ∈ c0.supp ↔ v.val < 3 := fun v ↦ by
    constructor
    · intro hv
      have hreach : G.Reachable 0 v := SimpleGraph.ConnectedComponent.exact hv.symm
      obtain ⟨p⟩ := hreach
      have hstay : ∀ {u w : Fin 5} (q : G.Walk u w), u.val < 3 → w.val < 3 := by
        intro u w q
        induction q with
        | nil => exact id
        | @cons u x w h _ ih =>
          intro hu
          apply ih
          rcases h.2 with ⟨_, hx⟩ | ⟨hu3, _⟩
          · exact hx
          · omega
      exact hstay p (by decide)
    · intro hv
      by_cases h0 : v = 0
      · subst h0; rfl
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable ⟨h0, Or.inl ⟨hv, by decide⟩⟩)
  have hsupp3 : ∀ v : Fin 5, v ∈ c3.supp ↔ 3 ≤ v.val := fun v ↦ by
    constructor
    · intro hv
      have hreach : G.Reachable 3 v := SimpleGraph.ConnectedComponent.exact hv.symm
      obtain ⟨p⟩ := hreach
      have hstay : ∀ {u w : Fin 5} (q : G.Walk u w), 3 ≤ u.val → 3 ≤ w.val := by
        intro u w q
        induction q with
        | nil => exact id
        | @cons u x w h _ ih =>
          intro hu
          apply ih
          rcases h.2 with ⟨hu3, _⟩ | ⟨_, hx⟩
          · omega
          · exact hx
      exact hstay p (by decide)
    · intro hv
      by_cases h3 : v = 3
      · subst h3; rfl
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable ⟨h3, Or.inr ⟨hv, by decide⟩⟩)
  let compVerts : G.ConnectedComponent → List (Fin 5) := fun c ↦
    if c = c0 then [0, 1, 2] else [3, 4]
  let compEdges : G.ConnectedComponent → List (WeightedEdge (Fin 5) ℕ) := fun c ↦
    if c = c0 then [⟨0, 1, 10⟩, ⟨0, 2, 8⟩, ⟨1, 2, 5⟩] else [⟨3, 4, 2⟩]
  let comps : List G.ConnectedComponent := [c0, c3]
  have hcomps_nd : comps.Nodup := by simp [comps, hc03]
  have hV_ne : ∀ c ∈ comps, compVerts c ≠ [] := by
    intro c hc
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [compVerts, hc03.symm]
  have hV_mem : ∀ c ∈ comps, ∀ v ∈ compVerts c, v ∈ c.supp := by
    intro c hc v hv
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [compVerts, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [hsupp0]
      rcases hv with rfl | rfl | rfl <;> decide
    · simp only [compVerts, hc03.symm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
      rw [hsupp3]
      rcases hv with rfl | rfl <;> decide
  have hE_valid : ∀ c ∈ comps, ∀ e ∈ compEdges c, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp := by
    intro c hc e he
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [compEdges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        exact ⟨⟨by decide, Or.inl ⟨by decide, by decide⟩⟩,
          (hsupp0 _).2 (by decide), (hsupp0 _).2 (by decide)⟩
    · simp only [compEdges, hc03.symm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      exact ⟨⟨by decide, Or.inr ⟨by decide, by decide⟩⟩,
        (hsupp3 _).2 (by decide), (hsupp3 _).2 (by decide)⟩
  have hE_complete : ∀ c ∈ comps, ∀ u ∈ c.supp, ∀ v ∈ c.supp, G.Adj u v →
      ∃ e ∈ compEdges c, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u) := by
    intro c hc u hu v hv huv
    simp only [comps, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [hsupp0] at hu hv
      have hne := huv.1
      fin_cases u <;> fin_cases v <;> dsimp at hu hv hne ⊢
      all_goals try exact absurd rfl hne
      all_goals try omega
      · exact ⟨⟨0, 1, 10⟩, by simp [compEdges], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨0, 2, 8⟩, by simp [compEdges], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨0, 1, 10⟩, by simp [compEdges], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨1, 2, 5⟩, by simp [compEdges], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨0, 2, 8⟩, by simp [compEdges], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨1, 2, 5⟩, by simp [compEdges], Or.inr ⟨rfl, rfl⟩⟩
    · rw [hsupp3] at hu hv
      have hne := huv.1
      fin_cases u <;> fin_cases v <;> dsimp at hu hv hne ⊢
      all_goals try exact absurd rfl hne
      all_goals try omega
      · exact ⟨⟨3, 4, 2⟩, by simp [compEdges, hc03.symm], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨3, 4, 2⟩, by simp [compEdges, hc03.symm], Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨S, hret, hmax⟩ := selectionProcessM_isMaximalClique hadj compVerts compEdges List.length
    comps (Nat.card (Fin 5)) G.edgeSet.ncard (by simp [comps]) hV_ne hV_mem hE_valid hE_complete
  have hcard : S.toFinset.card = 3 := by
    have hc0_max := greedyCliqueComponentM_isMaximalClique hadj c0 (compVerts c0) (compEdges c0)
      (hV_ne c0 (by simp [comps])) (hV_mem c0 (by simp [comps]))
      (hE_valid c0 (by simp [comps])) (hE_complete c0 (by simp [comps]))
    have hc3_max := greedyCliqueComponentM_isMaximalClique hadj c3 (compVerts c3) (compEdges c3)
      (hV_ne c3 (by simp [comps])) (hV_mem c3 (by simp [comps]))
      (hE_valid c3 (by simp [comps])) (hE_complete c3 (by simp [comps]))
    have h0_eq :
        ⟪greedyCliqueComponentM adj (compVerts c0) (compEdges c0)⟫.toFinset = {0, 1, 2} := by
      have hsub0 :
          ∀ w ∈ ⟪greedyCliqueComponentM adj (compVerts c0) (compEdges c0)⟫, w ∈ c0.supp := by
        unfold greedyCliqueComponentM
        simp only [compEdges, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hperm := TimeM.mergeSort_perm ([⟨0, 1, 10⟩, ⟨0, 2, 8⟩, ⟨1, 2, 5⟩] :
          List (WeightedEdge (Fin 5) ℕ))
        have hv : ∀ e ∈ ⟪TimeM.mergeSort ([⟨0, 1, 10⟩, ⟨0, 2, 8⟩, ⟨1, 2, 5⟩] :
            List (WeightedEdge (Fin 5) ℕ))⟫,
            G.Adj e.u e.v ∧ e.u ∈ c0.supp ∧ e.v ∈ c0.supp :=
          fun e he ↦ hE_valid c0 (by simp [comps]) e
            (by simpa [compEdges] using hperm.mem_iff.1 he)
        exact (greedyCliqueScanM_preserves hadj [] _ (by simp) List.nodup_nil
          (fun _ h ↦ by simp at h) hv).2.2.1
      have hsub_tri : (⟪greedyCliqueComponentM adj (compVerts c0) (compEdges c0)⟫.toFinset :
          Set (Fin 5)) ⊆ {0, 1, 2} := by
        intro w hw
        have hwc := (hsupp0 w).1 (hsub0 w (List.mem_toFinset.1 hw))
        fin_cases w <;> simp_all
      have htri_clique : G.IsClique ({0, 1, 2} : Set (Fin 5)) := by
        intro a ha b hb hab
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        refine ⟨hab, Or.inl ⟨?_, ?_⟩⟩
        · rcases ha with rfl | rfl | rfl <;> decide
        · rcases hb with rfl | rfl | rfl <;> decide
      have hsup := hc0_max.2 htri_clique hsub_tri
      ext w
      constructor
      · intro hw; simpa using hsub_tri (Finset.mem_coe.2 hw)
      · intro hw; exact Finset.mem_coe.1 (hsup (by simpa using hw))
    have h3_eq :
        ⟪greedyCliqueComponentM adj (compVerts c3) (compEdges c3)⟫.toFinset = {3, 4} := by
      have hsub3 :
          ∀ w ∈ ⟪greedyCliqueComponentM adj (compVerts c3) (compEdges c3)⟫, w ∈ c3.supp := by
        unfold greedyCliqueComponentM
        simp only [compEdges, hc03.symm, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte]
        have hperm := TimeM.mergeSort_perm ([⟨3, 4, 2⟩] : List (WeightedEdge (Fin 5) ℕ))
        have hv : ∀ e ∈ ⟪TimeM.mergeSort ([⟨3, 4, 2⟩] : List (WeightedEdge (Fin 5) ℕ))⟫,
            G.Adj e.u e.v ∧ e.u ∈ c3.supp ∧ e.v ∈ c3.supp :=
          fun e he ↦ hE_valid c3 (by simp [comps]) e
            (by simpa [compEdges, hc03.symm] using hperm.mem_iff.1 he)
        exact (greedyCliqueScanM_preserves hadj [] _ (by simp) List.nodup_nil
          (fun _ h ↦ by simp at h) hv).2.2.1
      have hsub_e : (⟪greedyCliqueComponentM adj (compVerts c3) (compEdges c3)⟫.toFinset :
          Set (Fin 5)) ⊆ {3, 4} := by
        intro w hw
        have hwc := (hsupp3 w).1 (hsub3 w (List.mem_toFinset.1 hw))
        fin_cases w <;> simp_all
      have he_clique : G.IsClique ({3, 4} : Set (Fin 5)) := by
        intro a ha b hb hab
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        refine ⟨hab, Or.inr ⟨?_, ?_⟩⟩
        · rcases ha with rfl | rfl <;> decide
        · rcases hb with rfl | rfl <;> decide
      have hsup := hc3_max.2 he_clique hsub_e
      ext w
      constructor
      · intro hw; simpa using hsub_e (Finset.mem_coe.2 hw)
      · intro hw; exact Finset.mem_coe.1 (hsup (by simpa using hw))
    have hnd0 : ⟪greedyCliqueComponentM adj (compVerts c0) (compEdges c0)⟫.Nodup := by
      unfold greedyCliqueComponentM
      simp only [compEdges, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hperm := TimeM.mergeSort_perm ([⟨0, 1, 10⟩, ⟨0, 2, 8⟩, ⟨1, 2, 5⟩] :
        List (WeightedEdge (Fin 5) ℕ))
      have hv : ∀ e ∈ ⟪TimeM.mergeSort ([⟨0, 1, 10⟩, ⟨0, 2, 8⟩, ⟨1, 2, 5⟩] :
          List (WeightedEdge (Fin 5) ℕ))⟫,
          G.Adj e.u e.v ∧ e.u ∈ c0.supp ∧ e.v ∈ c0.supp :=
        fun e he ↦ hE_valid c0 (by simp [comps]) e
          (by simpa [compEdges] using hperm.mem_iff.1 he)
      exact (greedyCliqueScanM_preserves hadj [] _ (by simp) List.nodup_nil
        (fun _ h ↦ by simp at h) hv).2.1
    have hnd3 : ⟪greedyCliqueComponentM adj (compVerts c3) (compEdges c3)⟫.Nodup := by
      unfold greedyCliqueComponentM
      simp only [compEdges, hc03.symm, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte]
      have hperm := TimeM.mergeSort_perm ([⟨3, 4, 2⟩] : List (WeightedEdge (Fin 5) ℕ))
      have hv : ∀ e ∈ ⟪TimeM.mergeSort ([⟨3, 4, 2⟩] : List (WeightedEdge (Fin 5) ℕ))⟫,
          G.Adj e.u e.v ∧ e.u ∈ c3.supp ∧ e.v ∈ c3.supp :=
        fun e he ↦ hE_valid c3 (by simp [comps]) e
          (by simpa [compEdges, hc03.symm] using hperm.mem_iff.1 he)
      exact (greedyCliqueScanM_preserves hadj [] _ (by simp) List.nodup_nil
        (fun _ h ↦ by simp at h) hv).2.1
    have hlen0 : ⟪greedyCliqueComponentM adj (compVerts c0) (compEdges c0)⟫.length = 3 := by
      rw [← List.toFinset_card_of_nodup hnd0, h0_eq]; decide
    have hlen3 : ⟪greedyCliqueComponentM adj (compVerts c3) (compEdges c3)⟫.length = 2 := by
      rw [← List.toFinset_card_of_nodup hnd3, h3_eq]; decide
    unfold selectionProcessM at hret
    simp only [comps, selectionProcessGo, hlen0, hlen3, show ¬(3 < 2) by omega, ↓reduceIte,
      Option.map_some, Option.some.injEq] at hret
    rw [← hret, h0_eq]
    decide
  exact ⟨adj, compVerts, compEdges, comps, S, hadj, hcomps_nd,
    by simp [comps], hret, hmax, hcard⟩

end Algorithm4AndLemma5

end Papers.arxiv_2407_08930
