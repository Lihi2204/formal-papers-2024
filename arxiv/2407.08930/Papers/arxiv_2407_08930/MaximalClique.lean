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
public import Papers.arxiv_2407_08930.BFS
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
  - `bfsComponentsM` (defined in `Papers.arxiv_2407_08930.BFS`): genuine layer-by-layer BFS
    connected-component decomposition inside `TimeM ℕ` running in `O(|V| + |E|)` time
    (`≤ 2 * |V| + 2 * |E|`).
  - `greedyCliqueStepM`, `greedyCliqueScanWithEdgesM`, `sumEdgeWeightsM`,
    `greedyCliqueComponentM`, and `selectionProcessM` in `TimeM ℕ`, reusing
    `Cslib.Algorithms.Lean.TimeM.mergeSort` for descending-weight edge sorting and executing
    BFS, greedy clique construction, and `selected_edges` weight summation inside `TimeM ℕ`.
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

/-- Single-edge greedy step returning `(nextClique, edgeAccepted)` so `greedyCliqueScanWithEdgesM`
can record `selected_edges` (`main.tex:393, 401, 416, 429, 442`) alongside the clique. -/
def greedyCliqueStepWithFlagM {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (u v : V) : TimeM ℕ (List V × Bool) :=
  if S.isEmpty then
    ⟨([u, v], true), 1⟩
  else
    let uIn := memListM u S
    let vIn := memListM v S
    if uIn.ret && vIn.ret then
      ⟨(S, false), 1 + uIn.time + vIn.time⟩
    else if !uIn.ret && !vIn.ret then
      let au := adjAllM adj u S
      let av := adjAllM adj v S
      ⟨(if au.ret && av.ret then u :: v :: S else S, au.ret && av.ret),
        1 + uIn.time + vIn.time + au.time + av.time⟩
    else if !uIn.ret && vIn.ret then
      let au := adjAllM adj u S
      ⟨(if au.ret then u :: S else S, au.ret), 1 + uIn.time + vIn.time + au.time⟩
    else
      let av := adjAllM adj v S
      ⟨(if av.ret then v :: S else S, av.ret), 1 + uIn.time + vIn.time + av.time⟩

private theorem greedyCliqueStepWithFlagM_fst {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (u v : V) :
    ⟪greedyCliqueStepWithFlagM adj S u v⟫.1 = ⟪greedyCliqueStepM adj S u v⟫ := by
  unfold greedyCliqueStepWithFlagM greedyCliqueStepM
  by_cases h1 : S.isEmpty = true
  · simp [h1]
  · cases hmu : ⟪memListM u S⟫ <;> cases hmv : ⟪memListM v S⟫ <;> simp [h1, hmu, hmv]

private theorem greedyCliqueStepWithFlagM_time {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (u v : V) :
    (greedyCliqueStepWithFlagM adj S u v).time = (greedyCliqueStepM adj S u v).time := by
  unfold greedyCliqueStepWithFlagM greedyCliqueStepM
  by_cases h1 : S.isEmpty = true
  · simp [h1]
  · cases hmu : ⟪memListM u S⟫ <;> cases hmv : ⟪memListM v S⟫ <;> simp [h1, hmu, hmv]

/-- Greedy scan of a sorted edge list `es`, accumulating both the selected clique vertices and
`selected_edges` (`main.tex:396-446`). -/
def greedyCliqueScanWithEdgesM {V W : Type} [DecidableEq V] (adj : V → V → Bool) :
    List V → List (WeightedEdge V W) → List (WeightedEdge V W) →
    TimeM ℕ (List V × List (WeightedEdge V W))
  | S, selEdges, [] => ⟨(S, selEdges), 0⟩
  | S, selEdges, e :: es =>
      let step := greedyCliqueStepWithFlagM adj S e.u e.v
      let selEdges' := if step.ret.2 then e :: selEdges else selEdges
      let rest := greedyCliqueScanWithEdgesM adj step.ret.1 selEdges' es
      ⟨rest.ret, step.time + rest.time⟩

/-- The vertex list returned by `greedyCliqueScanWithEdgesM` matches `greedyCliqueScanM`. -/
theorem greedyCliqueScanWithEdgesM_fst {V W : Type} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (selEdges es : List (WeightedEdge V W)) :
    ⟪greedyCliqueScanWithEdgesM adj S selEdges es⟫.1 = ⟪greedyCliqueScanM adj S es⟫ := by
  induction es generalizing S selEdges with
  | nil => simp [greedyCliqueScanWithEdgesM, greedyCliqueScanM]
  | cons e es ih =>
    simp only [greedyCliqueScanWithEdgesM, greedyCliqueScanM, greedyCliqueStepWithFlagM_fst, ih]

/-- The time cost of `greedyCliqueScanWithEdgesM` matches `greedyCliqueScanM`. -/
theorem greedyCliqueScanWithEdgesM_time {V W : Type} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (selEdges es : List (WeightedEdge V W)) :
    (greedyCliqueScanWithEdgesM adj S selEdges es).time = (greedyCliqueScanM adj S es).time := by
  induction es generalizing S selEdges with
  | nil => simp [greedyCliqueScanWithEdgesM, greedyCliqueScanM]
  | cons e es ih =>
    simp only [greedyCliqueScanWithEdgesM, greedyCliqueScanM, greedyCliqueStepWithFlagM_fst,
      greedyCliqueStepWithFlagM_time, ih]

/-- `greedyCliqueScanWithEdgesM` adds at most `es.length` edges to `selEdges`. -/
theorem greedyCliqueScanWithEdgesM_snd_length_le {V W : Type} [DecidableEq V] (adj : V → V → Bool)
    (S : List V) (selEdges es : List (WeightedEdge V W)) :
    ⟪greedyCliqueScanWithEdgesM adj S selEdges es⟫.2.length ≤ selEdges.length + es.length := by
  induction es generalizing S selEdges with
  | nil => simp [greedyCliqueScanWithEdgesM]
  | cons e es ih =>
    simp only [greedyCliqueScanWithEdgesM, List.length_cons]
    have h := ih (greedyCliqueStepWithFlagM adj S e.u e.v).ret.1
      (if (greedyCliqueStepWithFlagM adj S e.u e.v).ret.2 then e :: selEdges else selEdges)
    by_cases hf : (greedyCliqueStepWithFlagM adj S e.u e.v).ret.2 = true
    · simp only [hf, ↓reduceIte, List.length_cons] at h ⊢
      omega
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega

private theorem greedyCliqueScanWithEdgesM_sel_subset {V W : Type} [DecidableEq V]
    (adj : V → V → Bool) (S : List V) (selEdges es : List (WeightedEdge V W)) :
    ∀ x ∈ selEdges, x ∈ ⟪greedyCliqueScanWithEdgesM adj S selEdges es⟫.2 := by
  induction es generalizing S selEdges with
  | nil => exact fun _ hx ↦ hx
  | cons e es ih =>
    intro x hx
    simp only [greedyCliqueScanWithEdgesM]
    by_cases hf : (greedyCliqueStepWithFlagM adj S e.u e.v).ret.2 = true
    · simp only [hf, ↓reduceIte]
      exact ih _ _ x (List.mem_cons_of_mem e hx)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ x hx

private theorem mem_greedyCliqueScanWithEdgesM_snd_of_cons {V W : Type} [DecidableEq V]
    (adj : V → V → Bool) (e : WeightedEdge V W) (es : List (WeightedEdge V W)) :
    e ∈ ⟪greedyCliqueScanWithEdgesM adj [] [] (e :: es)⟫.2 := by
  simp only [greedyCliqueScanWithEdgesM]
  have hflag : (greedyCliqueStepWithFlagM adj [] e.u e.v).ret.2 = true := by
    simp [greedyCliqueStepWithFlagM]
  simp only [hflag, ↓reduceIte]
  exact greedyCliqueScanWithEdgesM_sel_subset adj _ (e :: []) es e List.mem_cons_self

private theorem greedyCliqueScanWithEdgesM_snd_mem {V W : Type} [DecidableEq V]
    (adj : V → V → Bool) (S : List V) (selEdges es : List (WeightedEdge V W))
    {x : WeightedEdge V W} (hx : x ∈ ⟪greedyCliqueScanWithEdgesM adj S selEdges es⟫.2) :
    x ∈ selEdges ∨ x ∈ es := by
  induction es generalizing S selEdges with
  | nil =>
    simp only [greedyCliqueScanWithEdgesM] at hx
    exact Or.inl hx
  | cons e es ih =>
    simp only [greedyCliqueScanWithEdgesM] at hx
    have hrec := ih _ _ hx
    by_cases hf : (greedyCliqueStepWithFlagM adj S e.u e.v).ret.2 = true
    · simp only [hf, ↓reduceIte, List.mem_cons] at hrec
      rcases hrec with (rfl | hx_sel) | hx_es
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hx_sel
      · exact Or.inr (List.mem_cons_of_mem e hx_es)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrec
      rcases hrec with hx_sel | hx_es
      · exact Or.inl hx_sel
      · exact Or.inr (List.mem_cons_of_mem e hx_es)

/-- Sums the weights of `selected_edges` (`main.tex:448, 670`) inside `TimeM ℕ` in
`es.length` ticks. -/
def sumEdgeWeightsM {V W : Type*} [Add W] [Zero W] : List (WeightedEdge V W) → TimeM ℕ W
  | [] => ⟨0, 0⟩
  | e :: es =>
      let rest := sumEdgeWeightsM es
      ⟨e.weight + rest.ret, 1 + rest.time⟩

/-- Exact time cost of `sumEdgeWeightsM`: `es.length` ticks. -/
theorem sumEdgeWeightsM_time {V W : Type*} [Add W] [Zero W] (es : List (WeightedEdge V W)) :
    (sumEdgeWeightsM es).time = es.length := by
  induction es with
  | nil => simp [sumEdgeWeightsM]
  | cons e es ih =>
    simp only [sumEdgeWeightsM, List.length_cons, ih]
    omega

private theorem sumEdgeWeightsM_ge_mem {V : Type*} (es : List (WeightedEdge V ℕ))
    {e : WeightedEdge V ℕ} (he : e ∈ es) :
    e.weight ≤ ⟪sumEdgeWeightsM es⟫ := by
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    simp only [List.mem_cons] at he
    simp only [sumEdgeWeightsM]
    rcases he with rfl | hxs
    · omega
    · have := ih hxs
      omega

private theorem sumEdgeWeightsM_le_const {V : Type*} (es : List (WeightedEdge V ℕ)) (C : ℕ)
    (hC : ∀ e ∈ es, e.weight ≤ C) :
    ⟪sumEdgeWeightsM es⟫ ≤ es.length * C := by
  induction es with
  | nil => simp [sumEdgeWeightsM]
  | cons x xs ih =>
    have hx := hC x List.mem_cons_self
    have hxs := ih fun e he ↦ hC e (List.mem_cons_of_mem x he)
    simp only [sumEdgeWeightsM, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- **Repaired per-component Algorithm 4 (`main.tex:391-452`)** using
`Cslib.Algorithms.Lean.TimeM.mergeSort` and `sumEdgeWeightsM`:
- If `compEdges = []`, returns `(compVerts.take 1, 0)` (handling isolated vertices in `1` tick).
- Otherwise sorts `compEdges` in descending weight order via `mergeSort`, runs
  `greedyCliqueScanWithEdgesM`, and executes `sumEdgeWeightsM` over `selected_edges` inside
  `TimeM ℕ` (`main.tex:448, 670`). -/
def greedyCliqueComponentM {V W : Type} [LinearOrder V] [LinearOrder W] [Add W] [Zero W]
    (adj : V → V → Bool) (compVerts : List V) (compEdges : List (WeightedEdge V W)) :
    TimeM ℕ (List V × W) :=
  if compEdges.isEmpty then
    ⟨(compVerts.take 1, 0), 1⟩
  else
    let sorted := TimeM.mergeSort compEdges
    let scan := greedyCliqueScanWithEdgesM adj [] [] sorted.ret
    let wRes := sumEdgeWeightsM scan.ret.2
    ⟨(scan.ret.1, wRes.ret), sorted.time + scan.time + wRes.time⟩

/-- **Correctness of repaired per-component Algorithm 4**:
on any connected component `c` of `G`, `greedyCliqueComponentM` returns a genuine **maximal
clique** of `G` (`Maximal G.IsClique`). -/
theorem greedyCliqueComponentM_isMaximalClique {V W : Type} [LinearOrder V] [LinearOrder W]
    [Add W] [Zero W]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (c : G.ConnectedComponent)
    (compVerts : List V) (compEdges : List (WeightedEdge V W))
    (hV_ne : compVerts ≠ []) (hV_mem : ∀ v ∈ compVerts, v ∈ c.supp)
    (hE_valid : ∀ e ∈ compEdges, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp)
    (hE_complete : ∀ u ∈ c.supp, ∀ v ∈ c.supp, G.Adj u v →
      ∃ e ∈ compEdges, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)) :
    Maximal G.IsClique (⟪greedyCliqueComponentM adj compVerts compEdges⟫.1.toFinset : Set V) := by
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
    rw [greedyCliqueScanWithEdgesM_fst]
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
    [Add W] [Zero W]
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
    rw [← greedyCliqueScanWithEdgesM_time adj [] [] ⟪TimeM.mergeSort compEdges⟫] at hscan_t
    rw [hsort_len] at hscan_t
    have hw_t : (sumEdgeWeightsM ⟪greedyCliqueScanWithEdgesM adj [] []
        ⟪TimeM.mergeSort compEdges⟫⟫.2).time ≤ compEdges.length := by
      rw [sumEdgeWeightsM_time]
      have hlen := greedyCliqueScanWithEdgesM_snd_length_le adj [] [] ⟪TimeM.mergeSort compEdges⟫
      rw [List.length_nil, zero_add, hsort_len] at hlen
      exact hlen
    have hlin : (4 * c.supp.ncard + 1) * compEdges.length + compEdges.length =
        (4 * c.supp.ncard + 2) * compEdges.length := by ring
    omega

private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] (f : α → ℕ)
    {l : List α} (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.2 hl.1), ih hl.2]


/-- Auxiliary loop over BFS-extracted connected components for `selectionProcessM`. -/
def selectionProcessGo {V W : Type} [LinearOrder V] [LinearOrder W] [Add W] [Zero W]
    (adj : V → V → Bool) :
    List (BFSComponent V W) → Option (List V × W) → TimeM ℕ (Option (List V × W))
  | [], best => ⟨best, 0⟩
  | cp :: cps, best =>
      let res := greedyCliqueComponentM adj cp.verts cp.edges
      let clique := res.ret.1
      let w := res.ret.2
      let best' := match best with
        | none => some (clique, w)
        | some (bS, bW) => if bW < w then some (clique, w) else some (bS, bW)
      let rest := selectionProcessGo adj cps best'
      ⟨rest.ret, 1 + res.time + rest.time⟩

/-- **Full Repaired Algorithm 4 (`alg:selection_process`, `main.tex:378-455`)** executing every
step inside `TimeM ℕ`:
1. Decomposes `G` into connected components via genuine BFS (`bfsComponentsM`, `main.tex:388, 668`).
2. Runs `greedyCliqueComponentM` on every connected component (sorting with `TimeM.mergeSort`,
   greedy scan, and summing `selected_edges` weights via `sumEdgeWeightsM`,
   `main.tex:391-448, 670`).
3. Selects the highest-weight maximal clique across components (initializing with `Option` so
   weight-`0` cliques are never discarded). -/
def selectionProcessM {V W : Type} [LinearOrder V] [LinearOrder W] [Add W] [Zero W]
    (adj : V → V → Bool) (incEdges : V → List (WeightedEdge V W))
    (idx : V → ℕ) (n : ℕ) (verts : List V) :
    TimeM ℕ (Option (List V)) :=
  let bfsRes := bfsComponentsM incEdges idx n verts
  let ans := selectionProcessGo adj bfsRes.ret none
  ⟨ans.ret.map Prod.fst, bfsRes.time + ans.time⟩

private theorem selectionProcessGo_ret {V W : Type} [LinearOrder V] [LinearOrder W] [Add W] [Zero W]
    (adj : V → V → Bool) (cps : List (BFSComponent V W)) (best : Option (List V × W))
    {P : List V → Prop} (hbest : ∀ p, best = some p → P p.1)
    (hcomps : ∀ cp ∈ cps, P ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫.1) :
    (∀ p, (selectionProcessGo adj cps best).ret = some p → P p.1) ∧
    ((best.isSome ∨ cps ≠ []) → (selectionProcessGo adj cps best).ret.isSome) := by
  induction cps generalizing best with
  | nil => exact ⟨hbest, fun h ↦ h.elim (·) (absurd rfl)⟩
  | cons cp cps ih =>
    have hct := fun c hc ↦ hcomps c (List.mem_cons_of_mem cp hc)
    have hc0 := hcomps cp List.mem_cons_self
    simp only [selectionProcessGo]
    cases best with
    | none =>
      exact ⟨(ih _ (fun p hp ↦ by cases hp; exact hc0) hct).1,
        fun _ ↦ (ih _ (fun p hp ↦ by cases hp; exact hc0) hct).2 (Or.inl rfl)⟩
    | some b =>
      rcases b with ⟨bS, bW⟩; dsimp only; split_ifs
      · exact ⟨(ih _ (fun p hp ↦ by cases hp; exact hc0) hct).1,
          fun _ ↦ (ih _ (fun p hp ↦ by cases hp; exact hc0) hct).2 (Or.inl rfl)⟩
      · exact ⟨(ih _ (fun p hp ↦ by cases hp; exact hbest _ rfl) hct).1,
          fun _ ↦ (ih _ (fun p hp ↦ by cases hp; exact hbest _ rfl) hct).2 (Or.inl rfl)⟩

private theorem selectionProcessGo_time {V W : Type} [LinearOrder V] [LinearOrder W]
    [Add W] [Zero W] (adj : V → V → Bool)
    (cps : List (BFSComponent V W)) (best : Option (List V × W)) :
    (selectionProcessGo adj cps best).time =
      cps.length + (cps.map fun cp ↦ (greedyCliqueComponentM adj cp.verts cp.edges).time).sum := by
  induction cps generalizing best with
  | nil => simp [selectionProcessGo]
  | cons cp cps ih =>
    simp only [selectionProcessGo, List.length_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem bfsComponent_edges_valid_complete {V W : Type*} [LinearOrder V]
    {G : SimpleGraph V} {incEdges : V → List (WeightedEdge V W)}
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v)
    (c : G.ConnectedComponent) (edges : List (WeightedEdge V W))
    (hedges : ∀ e, e ∈ edges ↔ e.u ∈ c.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v) :
    (∀ e ∈ edges, G.Adj e.u e.v ∧ e.u ∈ c.supp ∧ e.v ∈ c.supp) ∧
      (∀ u ∈ c.supp, ∀ v ∈ c.supp, G.Adj u v →
        ∃ e ∈ edges, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)) := by
  refine ⟨fun e he ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · have hm := (hedges e).1 he
    have hadj_e := (hinc_valid e.u e hm.2.1).2
    have hu_c : e.u ∈ c := hm.1
    have hv_c : e.v ∈ c.supp := by
      change G.connectedComponentMk e.v = c
      rw [← hu_c]; exact (SimpleGraph.ConnectedComponent.sound hadj_e.reachable).symm
    exact ⟨hadj_e, hm.1, hv_c⟩
  · rcases lt_or_gt_of_ne huv.ne with hlt | hlt
    · obtain ⟨e, he, hve⟩ := hinc_complete u v huv
      have heu := (hinc_valid u e he).1
      exact ⟨e, (hedges e).2 ⟨heu ▸ hu, heu ▸ he, heu ▸ hve ▸ hlt⟩, Or.inl ⟨heu, hve⟩⟩
    · obtain ⟨e, he, hve⟩ := hinc_complete v u huv.symm
      have heu := (hinc_valid v e he).1
      exact ⟨e, (hedges e).2 ⟨heu ▸ hv, heu ▸ he, heu ▸ hve ▸ hlt⟩, Or.inr ⟨heu, hve⟩⟩

/-- **Lemma 5 Correctness (`thm:selection_process`, `main.tex:459-462`)**:
On any nonempty graph `G`, repaired Algorithm 4 (executing BFS + per-component greedy cliques +
edge-weight summation) returns `some S` where `S` is a genuine **maximal clique** in `G`
(`Maximal G.IsClique`). -/
theorem selectionProcessM_isMaximalClique {V W : Type} [LinearOrder V] [LinearOrder W]
    [Add W] [Zero W]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (incEdges : V → List (WeightedEdge V W))
    (idx : V → ℕ) (n : ℕ) (verts : List V)
    (hverts_ne : verts ≠ [])
    (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n)
    (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v) :
    ∃ S, ⟪selectionProcessM adj incEdges idx n verts⟫ = some S ∧
      Maximal G.IsClique (S.toFinset : Set V) := by
  unfold selectionProcessM
  dsimp only
  have hbfs := bfsComponentsM_spec (W := W) (G := G) (incEdges := incEdges) verts
    hverts_univ hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete
  set bfsList := ⟪bfsComponentsM incEdges idx n verts⟫
  have hbfs_ne : bfsList ≠ [] := by
    cases verts with
    | nil => exact absurd rfl hverts_ne
    | cons v0 vs =>
      obtain ⟨cp, hcp, _⟩ := hbfs.2.1 v0
      intro hnil; rw [hnil] at hcp; simp at hcp
  have hcomp_max : ∀ cp ∈ bfsList,
      Maximal G.IsClique (⟪greedyCliqueComponentM adj cp.verts cp.edges⟫.1.toFinset : Set V) := by
    intro cp hcp
    have hs := hbfs.2.2 cp hcp
    let c := G.connectedComponentMk cp.seed
    have hvc := bfsComponent_edges_valid_complete hinc_valid hinc_complete c cp.edges hs.2.2.2.2
    exact greedyCliqueComponentM_isMaximalClique hadj c cp.verts cp.edges hs.1
      (fun v hv ↦ (hs.2.2.1 v).1 hv) hvc.1 hvc.2
  have hgo := selectionProcessGo_ret adj bfsList none
    (P := fun S ↦ Maximal G.IsClique (S.toFinset : Set V))
    (fun _ h ↦ by simp at h) hcomp_max
  have hsome := hgo.2 (Or.inr hbfs_ne)
  cases hres : (selectionProcessGo adj bfsList none).ret with
  | none => simp [hres] at hsome
  | some p => exact ⟨p.1, by simp, hgo.1 p hres⟩

/-- **Specialization of Lemma 5 to the compatibility graph (`main.tex:359, 457-462`)**:
Running repaired Algorithm 4 on `compatibilityGraph inst` yields a **maximal valid simultaneous
hardware schedule** (pairwise distinct circuits, pairwise `b`-non-overlapping layouts, and no
further compatible `(circuit, layout)` can be added). -/
theorem compatibilityGraph_selectionProcessM_isMaximalSchedule {V C L W : Type}
    {inst : SchedulingInstance V C L} [LinearOrder C] [LinearOrder L] [LinearOrder W]
    [Add W] [Zero W]
    {adj : CompatVertex inst → CompatVertex inst → Bool}
    (hadj : ∀ a b, adj a b = true ↔ (compatibilityGraph inst).Adj a b)
    (incEdges : CompatVertex inst → List (WeightedEdge (CompatVertex inst) W))
    (idx : CompatVertex inst → ℕ) (n : ℕ) (verts : List (CompatVertex inst))
    (hverts_ne : verts ≠ [])
    (hverts_univ : ∀ v : CompatVertex inst, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n)
    (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ (compatibilityGraph inst).Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, (compatibilityGraph inst).Adj u v → ∃ e ∈ incEdges u, e.v = v) :
    ∃ S, ⟪selectionProcessM adj incEdges idx n verts⟫ = some S ∧
      Maximal (IsValidParallelSchedule inst) (S.toFinset : Set (CompatVertex inst)) := by
  have heq : IsValidParallelSchedule inst = (compatibilityGraph inst).IsClique :=
    funext fun S ↦ propext (isValidParallelSchedule_iff_isClique inst S)
  rw [heq]
  exact selectionProcessM_isMaximalClique hadj incEdges idx n verts hverts_ne hverts_univ
    hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete

/-- **Lemma 5 Complexity (`thm:selection_process`, `main.tex:459-462, 665-675`)**:
Using genuine BFS (`≤ 2 * |V| + 2 * |E|`), Mathlib's connected-component vertex and edge
partitions, Appendix E Lemma `app:lemma_a` (`sum_mul_clog_le_sum_mul_clog_sum`), and Repaired
Lemma `app:lemma_b` (`sum_mul_le_mul_sum_nat`), repaired Algorithm 4 runs in time at most
`4 * |V| + 4 * |E| + 4 * |V| * |E| + |E| * Nat.clog 2 |E|`. -/
theorem selectionProcessM_time_le {V W : Type} [Finite V] [LinearOrder V] [LinearOrder W]
    [Add W] [Zero W]
    {G : SimpleGraph V} {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (incEdges : V → List (WeightedEdge V W))
    (idx : V → ℕ) (n : ℕ) (verts : List V)
    (hverts_nodup : verts.Nodup)
    (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n)
    (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v) :
    (selectionProcessM adj incEdges idx n verts).time ≤
      4 * Nat.card V + 4 * G.edgeSet.ncard + 4 * Nat.card V * G.edgeSet.ncard +
        G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hbfs_t := bfsComponentsM_time_le (G := G) verts hverts_nodup hverts_univ hidx_lt hidx_inj
    hinc_valid hinc_nodup hinc_complete
  have hspec := bfsComponentsM_spec (W := W) (G := G) (incEdges := incEdges) verts
    hverts_univ hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete
  set cps := ⟪bfsComponentsM incEdges idx n verts⟫
  have hcps_nodup : (cps.map fun cp ↦ G.connectedComponentMk cp.seed).Nodup := hspec.1
  have hcps_spec : ∀ cp ∈ cps,
      let c := G.connectedComponentMk cp.seed
      cp.verts ≠ [] ∧ cp.verts.Nodup ∧ (∀ v, v ∈ cp.verts ↔ v ∈ c.supp) ∧
        cp.edges.Nodup ∧ (∀ e, e ∈ cp.edges ↔ e.u ∈ c.supp ∧ e ∈ incEdges e.u ∧ e.u < e.v) :=
    hspec.2.2
  have hcomp_bound : ∀ cp ∈ cps, (greedyCliqueComponentM adj cp.verts cp.edges).time ≤
      1 + (G.connectedComponentMk cp.seed).toSimpleGraph.edgeSet.ncard *
        Nat.clog 2 (G.connectedComponentMk cp.seed).toSimpleGraph.edgeSet.ncard +
        (4 * (G.connectedComponentMk cp.seed).supp.ncard + 2) *
          (G.connectedComponentMk cp.seed).toSimpleGraph.edgeSet.ncard := by
    intro cp hcp
    have hs := hcps_spec cp hcp
    let c := G.connectedComponentMk cp.seed
    have hvc := bfsComponent_edges_valid_complete hinc_valid hinc_complete c cp.edges hs.2.2.2.2
    have hgt := greedyCliqueComponentM_time_le hadj c (Set.toFinite c.supp) cp.verts cp.edges
      hvc.1
    have hlen : cp.edges.length = c.toSimpleGraph.edgeSet.ncard :=
      bfsComponent_edges_length hinc_valid hinc_nodup hinc_complete c cp.edges
        hs.2.2.2.1 hs.2.2.2.2
    rwa [hlen] at hgt
  let S : Finset G.ConnectedComponent := (cps.map fun cp ↦ G.connectedComponentMk cp.seed).toFinset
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
  have hcps_len : cps.length ≤ Nat.card V := by
    have hlen : cps.length = (cps.map fun cp ↦ G.connectedComponentMk cp.seed).length := by simp
    rw [hlen, ← List.toFinset_card_of_nodup hcps_nodup]
    exact h1_le_V
  have hbound_sum :
      (cps.map fun cp ↦ (greedyCliqueComponentM adj cp.verts cp.edges).time).sum ≤
      ((cps.map fun cp ↦ G.connectedComponentMk cp.seed).map fun c ↦
        1 + c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard +
          (4 * c.supp.ncard + 2) * c.toSimpleGraph.edgeSet.ncard).sum := by
    rw [List.map_map]
    exact List.sum_le_sum fun cp hcp ↦ hcomp_bound cp hcp
  have hfin_sum :
      ((cps.map fun cp ↦ G.connectedComponentMk cp.seed).map fun c ↦
        1 + c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard +
          (4 * c.supp.ncard + 2) * c.toSimpleGraph.edgeSet.ncard).sum =
      ∑ c ∈ S, (1 + c.toSimpleGraph.edgeSet.ncard * Nat.clog 2 c.toSimpleGraph.edgeSet.ncard +
          (4 * c.supp.ncard + 2) * c.toSimpleGraph.edgeSet.ncard) :=
    list_sum_map_eq_finset_sum _ hcps_nodup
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
      G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hlemmaA
  have hsubB : ∑ c ∈ S, c.supp.ncard * c.toSimpleGraph.edgeSet.ncard ≤
      Nat.card V * G.edgeSet.ncard :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hlemmaB
  have hsubE : ∑ c ∈ S, c.toSimpleGraph.edgeSet.ncard ≤ G.edgeSet.ncard :=
    hsumE ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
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
  unfold selectionProcessM
  dsimp only
  rw [selectionProcessGo_time]
  change (bfsComponentsM incEdges idx n verts).time +
      (cps.length + (cps.map fun cp ↦ (greedyCliqueComponentM adj cp.verts cp.edges).time).sum) ≤
    4 * Nat.card V + 4 * G.edgeSet.ncard + 4 * Nat.card V * G.edgeSet.ncard +
      G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard
  have h4assoc : 4 * Nat.card V * G.edgeSet.ncard = 4 * (Nat.card V * G.edgeSet.ncard) :=
    Nat.mul_assoc 4 (Nat.card V) G.edgeSet.ncard
  omega

/-- **Corollary (`thm:selection_process`, `main.tex:461, 674` when `1 ≤ |E|`)**:
Whenever the compatibility graph has at least one edge (`1 ≤ |E|`, which implies `1 ≤ |V|`),
Algorithm 4's runtime simplifies to `≤ 12 * |V| * |E| + |E| * Nat.clog 2 |E| =
O(|V| · |E| + |E| log |E|)`. -/
theorem selectionProcessM_time_le_of_edges_pos {V W : Type} [Finite V] [LinearOrder V]
    [LinearOrder W] [Add W] [Zero W] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (incEdges : V → List (WeightedEdge V W))
    (idx : V → ℕ) (n : ℕ) (verts : List V)
    (hverts_nodup : verts.Nodup)
    (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n)
    (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v)
    (hE_pos : 1 ≤ G.edgeSet.ncard) :
    (selectionProcessM adj incEdges idx n verts).time ≤
      12 * Nat.card V * G.edgeSet.ncard + G.edgeSet.ncard * Nat.clog 2 G.edgeSet.ncard := by
  have hbase := selectionProcessM_time_le hadj incEdges idx n verts hverts_nodup hverts_univ
    hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete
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
  have h12 : 12 * Nat.card V * G.edgeSet.ncard = 12 * (Nat.card V * G.edgeSet.ncard) :=
    Nat.mul_assoc 12 (Nat.card V) G.edgeSet.ncard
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
`13 * |V| * |E| + |E| * (Real.log |E| / Real.log 2) = O(|V| · |E| + |E| log |E|)`. -/
theorem selectionProcessM_time_le_real_log {V W : Type} [Finite V] [LinearOrder V]
    [LinearOrder W] [Add W] [Zero W] {G : SimpleGraph V}
    {adj : V → V → Bool} (hadj : ∀ a b, adj a b = true ↔ G.Adj a b)
    (incEdges : V → List (WeightedEdge V W))
    (idx : V → ℕ) (n : ℕ) (verts : List V)
    (hverts_nodup : verts.Nodup)
    (hverts_univ : ∀ v : V, v ∈ verts)
    (hidx_lt : ∀ v, idx v < n)
    (hidx_inj : ∀ a b, idx a = idx b → a = b)
    (hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v)
    (hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup)
    (hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v)
    (hE_pos : 1 ≤ G.edgeSet.ncard) :
    ((selectionProcessM adj incEdges idx n verts).time : ℝ) ≤
      13 * (Nat.card V : ℝ) * (G.edgeSet.ncard : ℝ) +
        (G.edgeSet.ncard : ℝ) * (Real.log (G.edgeSet.ncard : ℝ) / Real.log 2) := by
  have hnat := selectionProcessM_time_le_of_edges_pos hadj incEdges idx n verts
    hverts_nodup hverts_univ hidx_lt hidx_inj hinc_valid hinc_nodup hinc_complete hE_pos
  have hnatR : ((selectionProcessM adj incEdges idx n verts).time : ℝ) ≤
      12 * (Nat.card V : ℝ) * (G.edgeSet.ncard : ℝ) +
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

private theorem selectionProcessGo_hi {V : Type} [LinearOrder V] (adj : V → V → Bool)
    (cps : List (BFSComponent V ℕ)) (best : Option (List V × ℕ)) (P : List V → Prop) (lo : ℕ)
    (hbest : ∀ b, best = some b → b.2 < lo ∨ (lo ≤ b.2 ∧ P b.1))
    (hcps : ∀ cp ∈ cps,
      let r := ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫
      r.2 < lo ∨ (lo ≤ r.2 ∧ P r.1))
    (hhi : (∃ b, best = some b ∧ lo ≤ b.2 ∧ P b.1) ∨
      (∃ cp ∈ cps,
        let r := ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫
        lo ≤ r.2 ∧ P r.1)) :
    ∃ p, ⟪selectionProcessGo adj cps best⟫ = some p ∧ lo ≤ p.2 ∧ P p.1 := by
  induction cps generalizing best with
  | nil =>
    rcases hhi with ⟨b, hb, h1, h2⟩ | ⟨_, hm, _⟩
    · exact ⟨b, by simp_all [selectionProcessGo], h1, h2⟩
    · simp at hm
  | cons cp cps ih =>
    simp only [selectionProcessGo]
    have hc0 := hcps cp List.mem_cons_self
    have hct : ∀ c ∈ cps,
        let r := ⟪greedyCliqueComponentM adj c.verts c.edges⟫
        r.2 < lo ∨ (lo ≤ r.2 ∧ P r.1) := fun c hc ↦ hcps c (List.mem_cons_of_mem cp hc)
    cases best with
    | none =>
      refine ih _ (fun b hb ↦ by cases hb; exact hc0) hct ?_
      rcases hhi with ⟨_, hb, _⟩ | ⟨c, hc, h1, h2⟩
      · simp at hb
      · rcases List.mem_cons.1 hc with rfl | ht
        · exact Or.inl ⟨_, rfl, h1, h2⟩
        · exact Or.inr ⟨c, ht, h1, h2⟩
    | some b =>
      rcases b with ⟨bS, bW⟩
      dsimp only
      split_ifs with hlt
      · refine ih _ (fun _ hb ↦ by cases hb; exact hc0) hct ?_
        rcases hhi with ⟨b, hb, h1, _⟩ | ⟨c, hc, h1, h2⟩
        · cases hb
          exact Or.inl ⟨_, rfl, by rcases hc0 with h | h <;> [omega; exact h]⟩
        · rcases List.mem_cons.1 hc with rfl | ht
          · exact Or.inl ⟨_, rfl, h1, h2⟩
          · exact Or.inr ⟨c, ht, h1, h2⟩
      · refine ih _ (fun _ hb ↦ by cases hb; exact hbest (bS, bW) rfl) hct ?_
        rcases hhi with ⟨b, hb, h1, h2⟩ | ⟨c, hc, h1, h2⟩
        · cases hb; exact Or.inl ⟨(bS, bW), rfl, h1, h2⟩
        · rcases List.mem_cons.1 hc with rfl | ht
          · exact Or.inl ⟨(bS, bW), rfl,
              by rcases hbest (bS, bW) rfl with h | h <;> [omega; exact h]⟩
          · exact Or.inr ⟨c, ht, h1, h2⟩

/-- **Unconditional non-degenerate witness for Algorithm 4 (`selectionProcessM`)**:
on the 5-vertex 2-component graph `K₃ ⊔ K₂` (`{0, 1, 2}` triangle plus `{3, 4}` edge), BFS
discovers both connected components, `selectionProcessM` executes `mergeSort`,
`greedyCliqueScanWithEdgesM`, and `sumEdgeWeightsM` inside `TimeM ℕ`, and outputs the 3-vertex
maximal clique `{0, 1, 2}`. -/
theorem selectionProcessM_nonvacuity_witness :
    let G : SimpleGraph (Fin 5) :=
      { Adj := fun a b ↦ a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    ∃ (adj : Fin 5 → Fin 5 → Bool)
      (incEdges : Fin 5 → List (WeightedEdge (Fin 5) ℕ))
      (S : List (Fin 5)),
      (∀ a b, adj a b = true ↔ G.Adj a b) ∧
      ⟪selectionProcessM adj incEdges Fin.val 5 [0, 1, 2, 3, 4]⟫ = some S ∧
      Maximal G.IsClique (S.toFinset : Set (Fin 5)) ∧
      S.toFinset.card = 3 := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun a b ↦ a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let adj : Fin 5 → Fin 5 → Bool :=
    fun a b ↦ decide (a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val)))
  have hadj : ∀ a b, adj a b = true ↔ G.Adj a b := fun a b ↦ by simp [adj, G]
  let incEdges : Fin 5 → List (WeightedEdge (Fin 5) ℕ)
    | 0 => [⟨0, 1, 10⟩, ⟨0, 2, 8⟩]
    | 1 => [⟨1, 0, 10⟩, ⟨1, 2, 5⟩]
    | 2 => [⟨2, 0, 8⟩, ⟨2, 1, 5⟩]
    | 3 => [⟨3, 4, 2⟩]
    | 4 => [⟨4, 3, 2⟩]
  have hinc_valid : ∀ u, ∀ e ∈ incEdges u, e.u = u ∧ G.Adj u e.v := by
    intro u e he
    fin_cases u <;> simp only [incEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl <;> exact ⟨rfl, by decide, Or.inl (by decide)⟩
    · rcases he with rfl | rfl <;> exact ⟨rfl, by decide, Or.inl (by decide)⟩
    · rcases he with rfl | rfl <;> exact ⟨rfl, by decide, Or.inl (by decide)⟩
    · subst he; exact ⟨rfl, by decide, Or.inr (by decide)⟩
    · subst he; exact ⟨rfl, by decide, Or.inr (by decide)⟩
  have hinc_nodup : ∀ u, ((incEdges u).map WeightedEdge.v).Nodup := fun u ↦ by
    fin_cases u <;> decide
  have hinc_complete : ∀ u v, G.Adj u v → ∃ e ∈ incEdges u, e.v = v := by
    intro u v huv
    change u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) at huv
    have hex : (incEdges u).any (fun e ↦ decide (e.v = v)) = true := by
      fin_cases u <;> fin_cases v <;> simp_all [incEdges]
    obtain ⟨e, he, hv⟩ := List.any_eq_true.1 hex
    exact ⟨e, he, of_decide_eq_true hv⟩
  have hreach : ∀ {a b : Fin 5}, G.Reachable a b → (a.val < 3 ↔ b.val < 3) := by
    intro a b hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      rcases hxy.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨fun _ ↦ ih.1 hy, fun _ ↦ hx⟩
      · exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hbfs := bfsComponentsM_spec (W := ℕ) (G := G) (incEdges := incEdges) [0, 1, 2, 3, 4]
    (fun v ↦ by fin_cases v <;> decide) (fun v ↦ v.isLt) (fun _ _ h ↦ Fin.ext h)
    hinc_valid hinc_nodup hinc_complete
  set cps := ⟪bfsComponentsM incEdges Fin.val 5 [0, 1, 2, 3, 4]⟫
  have hcomp_k3 : ∀ cp ∈ cps, cp.seed.val < 3 →
      let r := ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫
      5 ≤ r.2 ∧ r.1.toFinset.card = 3 := by
    intro cp hcp hseed
    have hs := hbfs.2.2 cp hcp
    let c := G.connectedComponentMk cp.seed
    have h0_c : (0 : Fin 5) ∈ c.supp := by
      by_cases h0 : (0 : Fin 5) = cp.seed
      · change G.connectedComponentMk 0 = c; rw [h0]
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable ⟨h0, Or.inl ⟨by decide, hseed⟩⟩)
    have he01 : ⟨0, 1, 10⟩ ∈ cp.edges :=
      (hs.2.2.2.2 ⟨0, 1, 10⟩).2 ⟨h0_c, by simp [incEdges], by decide⟩
    have hemp : cp.edges.isEmpty = false := by
      cases hed : cp.edges <;> simp_all
    have hperm := TimeM.mergeSort_perm cp.edges
    have he01_s : ⟨0, 1, 10⟩ ∈ ⟪TimeM.mergeSort cp.edges⟫ := hperm.mem_iff.2 he01
    have hge5 : 5 ≤ ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫.2 := by
      unfold greedyCliqueComponentM
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hsort : ⟪TimeM.mergeSort cp.edges⟫ with
      | nil =>
        rw [hsort] at he01_s
        cases he01_s
      | cons ehd etl =>
        have hehd_w : 5 ≤ ehd.weight := by
          have hehd_m := (hs.2.2.2.2 ehd).1 (hperm.mem_iff.1 (hsort ▸ List.mem_cons_self))
          have hu_lt : ehd.u.val < 3 :=
            (hreach (SimpleGraph.ConnectedComponent.exact hehd_m.1)).2 hseed
          have hin : ehd ∈ incEdges ehd.u := hehd_m.2.1
          rcases ehd with ⟨eu, ev, ew⟩
          dsimp only at hu_lt hin ⊢
          fin_cases eu <;>
            simp only [incEdges, List.mem_cons, List.not_mem_nil, or_false] at hin
          all_goals try exact absurd hu_lt (by decide)
          all_goals rcases hin with h | h <;> cases h <;> decide
        exact hehd_w.trans
          (sumEdgeWeightsM_ge_mem _ (mem_greedyCliqueScanWithEdgesM_snd_of_cons adj ehd etl))
    have hvc := bfsComponent_edges_valid_complete hinc_valid hinc_complete c cp.edges hs.2.2.2.2
    have hmax := greedyCliqueComponentM_isMaximalClique hadj c cp.verts cp.edges hs.1
      (fun v hv ↦ (hs.2.2.1 v).1 hv) hvc.1 hvc.2
    have hsub_lt3 : ∀ w ∈ ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫.1, w.val < 3 := by
      intro w hw
      unfold greedyCliqueComponentM at hw
      simp only [hemp, Bool.false_eq_true, ↓reduceIte, greedyCliqueScanWithEdgesM_fst] at hw
      have hsv : ∀ e ∈ ⟪TimeM.mergeSort cp.edges⟫, G.Adj e.u e.v ∧ e.u.val < 3 ∧ e.v.val < 3 := by
        intro e he
        have hv := hvc.1 e (hperm.mem_iff.1 he)
        exact ⟨hv.1, (hreach (SimpleGraph.ConnectedComponent.exact hv.2.1)).2 hseed,
          (hreach (SimpleGraph.ConnectedComponent.exact hv.2.2)).2 hseed⟩
      exact (greedyCliqueScanM_preserves hadj (Cset := {v : Fin 5 | v.val < 3}) []
        ⟪TimeM.mergeSort cp.edges⟫ (by simp) List.nodup_nil (fun _ h ↦ by simp at h) hsv).2.2.1
        w hw
    have hset_eq : ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫.1.toFinset =
        Finset.univ.filter (fun v : Fin 5 ↦ v.val < 3) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      refine ⟨hsub_lt3 x, fun hx ↦ ?_⟩
      have hcl : G.IsClique
          (insert x (⟪greedyCliqueComponentM adj cp.verts cp.edges⟫.1.toFinset :
            Set (Fin 5))) := by
        intro a ha b hb hab
        have ha' : a.val < 3 := (Set.mem_insert_iff.1 ha).elim (· ▸ hx)
          fun h ↦ hsub_lt3 a (List.mem_toFinset.1 (Finset.mem_coe.1 h))
        have hb' : b.val < 3 := (Set.mem_insert_iff.1 hb).elim (· ▸ hx)
          fun h ↦ hsub_lt3 b (List.mem_toFinset.1 (Finset.mem_coe.1 h))
        exact ⟨hab, Or.inl ⟨ha', hb'⟩⟩
      exact List.mem_toFinset.1
        (Finset.mem_coe.1 (hmax.2 hcl (Set.subset_insert _ _) (Set.mem_insert _ _)))
    exact ⟨hge5, by rw [hset_eq]; decide⟩
  have hcomp_good : ∀ cp ∈ cps,
      let r := ⟪greedyCliqueComponentM adj cp.verts cp.edges⟫
      r.2 < 5 ∨ (5 ≤ r.2 ∧ r.1.toFinset.card = 3) := by
    intro cp hcp
    by_cases hseed : cp.seed.val < 3
    · exact Or.inr (hcomp_k3 cp hcp hseed)
    · left
      have hs := hbfs.2.2 cp hcp
      have he_eq : ∀ e ∈ cp.edges, e = ⟨3, 4, 2⟩ := by
        intro e he
        have hm := (hs.2.2.2.2 e).1 he
        have hu_ge : 3 ≤ e.u.val := by
          have := (hreach (SimpleGraph.ConnectedComponent.exact hm.1)).not; omega
        have hin := hm.2.1; have hlt := hm.2.2
        rcases e with ⟨eu, ev, ew⟩
        dsimp only at hu_ge hin hlt ⊢
        fin_cases eu <;> simp_all [incEdges]
      have hlen_le : cp.edges.length ≤ 1 := by
        cases hed : cp.edges with
        | nil => simp
        | cons a tl =>
          cases tl with
          | nil => simp
          | cons b _ =>
            exfalso
            have hnd := hs.2.2.2.1
            rw [hed, List.nodup_cons] at hnd
            rw [he_eq a (hed ▸ List.mem_cons_self),
              he_eq b (hed ▸ List.mem_cons_of_mem a List.mem_cons_self)] at hnd
            exact hnd.1 List.mem_cons_self
      unfold greedyCliqueComponentM
      by_cases hemp : cp.edges.isEmpty = true
      · simp [hemp]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hperm := TimeM.mergeSort_perm cp.edges
        have hw2 : ∀ e ∈ ⟪greedyCliqueScanWithEdgesM adj [] []
            ⟪TimeM.mergeSort cp.edges⟫⟫.2, e.weight ≤ 2 := by
          intro e he
          rcases greedyCliqueScanWithEdgesM_snd_mem adj [] [] _ he with hnil | hmem
          · simp at hnil
          · rw [he_eq e (hperm.mem_iff.1 hmem)]
        have hls := greedyCliqueScanWithEdgesM_snd_length_le adj [] []
          ⟪TimeM.mergeSort cp.edges⟫
        rw [List.length_nil, zero_add, TimeM.mergeSort_same_length] at hls
        have := sumEdgeWeightsM_le_const _ 2 hw2
        omega
  obtain ⟨cp0, hcp0_mem, hcp0_eq⟩ := hbfs.2.1 0
  have hcp0_lt : cp0.seed.val < 3 :=
    (hreach (SimpleGraph.ConnectedComponent.exact hcp0_eq)).1 (by decide)
  obtain ⟨p, hp_eq, _, hp_card⟩ :=
    selectionProcessGo_hi adj cps none (fun S ↦ S.toFinset.card = 3) 5
      (fun _ h ↦ by simp at h) hcomp_good
      (Or.inr ⟨cp0, hcp0_mem, hcomp_k3 cp0 hcp0_mem hcp0_lt⟩)
  have hret : ⟪selectionProcessM adj incEdges Fin.val 5 [0, 1, 2, 3, 4]⟫ = some p.1 := by
    simp [selectionProcessM, cps, hp_eq]
  obtain ⟨S', hS', hmax'⟩ := selectionProcessM_isMaximalClique hadj incEdges Fin.val 5
    [0, 1, 2, 3, 4] (by decide) (fun v ↦ by fin_cases v <;> decide)
    (fun v ↦ v.isLt) (fun _ _ h ↦ Fin.ext h) hinc_valid hinc_nodup hinc_complete
  rw [hret] at hS'; cases hS'
  exact ⟨adj, incEdges, p.1, hadj, hret, hmax', hp_card⟩

end Algorithm4AndLemma5

end Papers.arxiv_2407_08930
