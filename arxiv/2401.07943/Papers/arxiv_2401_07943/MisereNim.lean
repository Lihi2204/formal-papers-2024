module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2401_07943.Barriers

/-!
# Misère Nim Star World, Barrier Isometry, and Misère Nim Analysis

This module formalizes Example 3.1 and Theorem 3 (*Misère Nim Analysis*) of Section 3 of Aidan
Hennessey, *Tree and Tripod Nim* (`arXiv:2401.07943v1`), under standard Lean axioms:

1. **Star-tree representation of misère Nim (`starMiserePos`)**:
   - Models any `n`-stack misère Nim position `s : Fin n → ℕ` as a normal-play Forest Nim position
     on `Option (Fin n)` with a central stack `none` of size `1` adjacent to all active stacks
     `some i` (`0 < s i`), proving `(starMiserePos s).IsP ↔ IsMiserePPosition (nimDigraph n) _ s`.
2. **Misère Nim star world and barriers (`misereStarWorld`, `normalMisereBarrier`,
   `misereStarBarrier`)**:
   - Constructs the `n`-dimensional Tree Nim star world `misereStarWorld n hn` (`2 ≤ n`) on
     `SimpleGraph.starGraph none` with `posOf x = starMiserePos x.1`, together with the barriers
     `normalMisereBarrier n` and `misereStarBarrier n hn` whose upper sets consist of the exterior
     union the all-ones position `(1, 1, …, 1)`.
3. **Barrier isometry and Misère Nim Analysis (`misere_barrierIsometry`,
   `isMiserePPosition_nimDigraph_of_exists_gt_one`, `isMiserePPosition_nimDigraph_iff`)**:
   - Establishes the barrier isometry `IsBarrierIsometry (normalMisereBarrier n)
     (misereStarBarrier n hn) 0` and proves that misère Nim agrees with normal-play Nim whenever
     at least one stack has size `> 1`, while reversing outcome classes when all stacks have size
     `≤ 1`.

## Main declarations

- `starMiserePos`, `isP_starMiserePos_iff`
- `misereStarWorld`, `isTreeWorld_misereStarWorld`, `misereStarWorld_posOf`
- `allOnesCoords`, `allOnesBarrier`, `normalMisereBarrier`, `misereStarBarrier`,
  `misere_barrierIsometry`, `isShadowed_normalMisereBarrier_two_iff`,
  `isShadowed_misereStarBarrier_two_iff`
- `isMiserePPosition_nimDigraph_all_one_iff`, `isMiserePPosition_nimDigraph_of_exists_gt_one`,
  `isMiserePPosition_nimDigraph_iff`, `isMiserePPosition_nimDigraph_iff_nimSum`

## Source correspondence

- Section 3, Example 3.1 & Figure 4 (`main.tex`, lines 459–500, `arXiv:2401.07943v1`): star-tree
  world model of `n`-stack misère Nim, barrier isometry with `n`-stack normal Nim, and explicit
  `n = 2` cast-shadow characterization.
- Section 3, Theorem 3 (`main.tex`, lines 528–545, `arXiv:2401.07943v1`): *Misère Nim Analysis*
  proved via the Barrier Isomorphism Theorem (`IsBarrierIsometry.isP_iff`).

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

/-! ### 1. Star-Tree Representation of Misère Nim (`starMiserePos`) -/

private def starMisereGraph {n : ℕ} (s : Fin n → ℕ) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.fromRel fun u w ↦ u = none ∧ ∃ i : Fin n, w = some i ∧ 0 < s i

private lemma starMisereGraph_le_starGraph {n : ℕ} (s : Fin n → ℕ) :
    starMisereGraph s ≤ SimpleGraph.starGraph none := by
  intro u w h
  rw [starMisereGraph, SimpleGraph.fromRel_adj] at h
  exact SimpleGraph.starGraph_adj.mpr ⟨h.1, h.2.imp (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩

/-- Represent an `n`-stack misère Nim position `s : Fin n → ℕ` as a normal-play Forest Nim position
on `Option (Fin n)` with central vertex `none` of size `1` adjacent to every active leaf `some i`
(`0 < s i`). -/
noncomputable def starMiserePos {n : ℕ} (s : Fin n → ℕ) : ForestNimPos (Option (Fin n)) where
  size := Finsupp.onFinset Finset.univ (fun u ↦ Option.elim u 1 s) fun _ _ ↦ Finset.mem_univ _
  graph := starMisereGraph s
  adj_mem u w h := by
    rw [starMisereGraph, SimpleGraph.fromRel_adj] at h
    simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply, ne_eq]
    rcases h.2 with ⟨rfl, i, rfl, hi⟩ | ⟨rfl, i, rfl, hi⟩
    · exact ⟨Nat.one_ne_zero, Nat.ne_of_gt hi⟩
    · exact ⟨Nat.ne_of_gt hi, Nat.one_ne_zero⟩
  acyclic := (SimpleGraph.isAcyclic_starGraph none).anti (starMisereGraph_le_starGraph s)

@[simp] theorem starMiserePos_size_none {n : ℕ} (s : Fin n → ℕ) :
    (starMiserePos s).size none = 1 := by simp [starMiserePos]

@[simp] theorem starMiserePos_size_some {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    (starMiserePos s).size (some i) = s i := by simp [starMiserePos]

@[simp] theorem starMiserePos_graph_adj_none_some {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    (starMiserePos s).graph.Adj none (some i) ↔ 0 < s i := by
  simp [starMiserePos, starMisereGraph, SimpleGraph.fromRel_adj]

@[simp] theorem starMiserePos_graph_adj_some_none {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    (starMiserePos s).graph.Adj (some i) none ↔ 0 < s i := by
  simp [starMiserePos, starMisereGraph, SimpleGraph.fromRel_adj]

@[simp] theorem not_starMiserePos_graph_adj_some_some {n : ℕ} (s : Fin n → ℕ) (i j : Fin n) :
    ¬ (starMiserePos s).graph.Adj (some i) (some j) := by
  simp [starMiserePos, starMisereGraph, SimpleGraph.fromRel_adj]

theorem isPlayable_starMiserePos_some_iff {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    (starMiserePos s).IsPlayable (some i) ↔ 0 < s i := by
  rw [ForestNimPos.isPlayable_iff, ForestNimPos.mem_verts_iff, starMiserePos_size_some]
  refine and_iff_left fun a ha b hb ↦ ?_
  match a, b with
  | none, none => rfl
  | none, some j => exact (not_starMiserePos_graph_adj_some_some s i j hb).elim
  | some j, _ => exact (not_starMiserePos_graph_adj_some_some s i j ha).elim

theorem isPlayable_starMiserePos_none_iff {n : ℕ} (s : Fin n → ℕ) :
    (starMiserePos s).IsPlayable none ↔ ∀ i j : Fin n, 0 < s i → 0 < s j → i = j := by
  rw [ForestNimPos.isPlayable_iff, ForestNimPos.mem_verts_iff, starMiserePos_size_none]
  simp only [Nat.zero_lt_one, true_and]
  refine ⟨fun hsub i j hi hj ↦ Option.some.inj (hsub (by simpa using hi) (by simpa using hj)),
    fun hall a ha b hb ↦ ?_⟩
  match a, b with
  | none, _ => exact ((starMiserePos s).graph.ne_of_adj ha rfl).elim
  | _, none => exact ((starMiserePos s).graph.ne_of_adj hb rfl).elim
  | some i, some j =>
    rw [SimpleGraph.mem_neighborSet, starMiserePos_graph_adj_none_some] at ha hb
    exact congrArg some (hall i j ha hb)

/-- Updating an active stack `some i` (`0 < s i`) of `starMiserePos s` to `m` yields
`starMiserePos (Function.update s i m)`. -/
theorem starMiserePos_move_some {n : ℕ} {s : Fin n → ℕ} {i : Fin n} (hsi : 0 < s i) (m : ℕ) :
    (starMiserePos s).move (some i) m = starMiserePos (Function.update s i m) := by
  classical
  ext u w
  · cases u <;> simp [ForestNimPos.move_size, Finsupp.update_apply, Function.update_apply]
  · rw [ForestNimPos.move_graph]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [↓reduceIte, SimpleGraph.deleteIncidenceSet_adj]
      match u, w with
      | none, none | some _, some _ => simp
      | none, some j | some j, none => by_cases hji : j = i <;> simp [hji]
    · simp only [Nat.ne_of_gt hm_pos, ↓reduceIte]
      match u, w with
      | none, none | some _, some _ => simp
      | none, some j | some j, none => by_cases hji : j = i <;> simp [hji, hsi, hm_pos]

private lemma starMiserePos_move_none_zero_of_forall_eq_zero {n : ℕ} {s : Fin n → ℕ}
    (hs : ∀ i : Fin n, s i = 0) : (starMiserePos s).move none 0 = 0 := by
  classical
  ext u w
  · cases u with
    | none => simp [ForestNimPos.move_size]
    | some i => simp [ForestNimPos.move_size, Finsupp.update_apply, hs i]
  · rw [ForestNimPos.move_graph]
    simp only [↓reduceIte, SimpleGraph.deleteIncidenceSet_adj, ForestNimPos.zero_graph,
      SimpleGraph.bot_adj, iff_false, not_and]
    intro hadj _
    cases u <;> cases w <;> simp [hs] at hadj

private lemma not_isP_starMiserePos_of_forall_eq_zero {n : ℕ} {s : Fin n → ℕ}
    (hs : ∀ i : Fin n, s i = 0) : ¬ (starMiserePos s).IsP := by
  rw [ForestNimPos.isP_iff]
  intro hall
  have hplay : (starMiserePos s).IsPlayable none :=
    (isPlayable_starMiserePos_none_iff s).mpr fun i _ hi ↦ (Nat.lt_irrefl 0 (hs i ▸ hi)).elim
  have hadj : (forestNimDigraph (Option (Fin n))).Adj (starMiserePos s) 0 :=
    forestNimDigraph_adj.mpr ⟨none, hplay, 0, by simp,
      (starMiserePos_move_none_zero_of_forall_eq_zero hs).symm⟩
  exact hall 0 hadj ForestNimPos.isP_zero

private lemma not_isP_move_none_zero_of_unique_one {n : ℕ} {s : Fin n → ℕ} {i₀ : Fin n}
    (hi₀ : s i₀ = 1) (hother : ∀ j : Fin n, j ≠ i₀ → s j = 0) :
    ¬ ((starMiserePos s).move none 0).IsP := by
  classical
  set q := (starMiserePos s).move none 0
  have hq_graph : q.graph = ⊥ := by
    ext u w
    simp only [q, ForestNimPos.move_graph, ↓reduceIte, SimpleGraph.deleteIncidenceSet_adj,
      SimpleGraph.bot_adj, iff_false, not_and]
    intro hadj hu hw
    match u, w with
    | none, _ => exact hu rfl
    | _, none => exact hw rfl
    | some j, some k => exact not_starMiserePos_graph_adj_some_some s j k hadj
  have hplay : q.IsPlayable (some i₀) := by
    rw [ForestNimPos.isPlayable_iff, ForestNimPos.mem_verts_iff, hq_graph]
    have hsz : q.size (some i₀) = 1 := by
      simp [q, ForestNimPos.move_size, Finsupp.update_apply, hi₀]
    exact ⟨by omega, by simp⟩
  have hmove0 : q.move (some i₀) 0 = 0 := by
    ext u w
    · cases u with
      | none => simp [q, ForestNimPos.move_size, Finsupp.update_apply]
      | some j =>
        by_cases hji : j = i₀
        · subst hji; simp [ForestNimPos.move_size]
        · simp [q, ForestNimPos.move_size, Finsupp.update_apply, hji, hother j hji]
    · simp [ForestNimPos.move_graph, hq_graph, SimpleGraph.deleteIncidenceSet_adj]
  have hadj : (forestNimDigraph (Option (Fin n))).Adj q 0 := by
    rw [forestNimDigraph_adj]
    refine ⟨some i₀, hplay, 0, ?_, hmove0.symm⟩
    simp [q, ForestNimPos.move_size, Finsupp.update_apply, hi₀]
  exact fun hP ↦ ForestNimPos.isP_iff.mp hP 0 hadj ForestNimPos.isP_zero

private lemma isP_starMiserePos_of_unique_one {n : ℕ} {s : Fin n → ℕ} {i₀ : Fin n}
    (hi₀ : s i₀ = 1) (hother : ∀ j : Fin n, j ≠ i₀ → s j = 0) :
    (starMiserePos s).IsP := by
  rw [ForestNimPos.isP_iff]
  intro q hadj
  obtain ⟨v, _, m, hm, rfl⟩ := forestNimDigraph_adj.mp hadj
  cases v with
  | none =>
    rw [starMiserePos_size_none] at hm
    obtain rfl : m = 0 := by omega
    exact not_isP_move_none_zero_of_unique_one hi₀ hother
  | some j =>
    rw [starMiserePos_size_some] at hm
    have hji : j = i₀ := by
      by_contra hne; exact Nat.not_lt_zero m (hother j hne ▸ hm)
    subst hji
    obtain rfl : m = 0 := by omega
    rw [starMiserePos_move_some (by omega : 0 < s j) 0]
    refine not_isP_starMiserePos_of_forall_eq_zero fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [Function.update_of_ne hkj, hother k hkj]

private lemma isMiserePPosition_of_unique_one {n : ℕ} {s : Fin n → ℕ} {i₀ : Fin n}
    (hi₀ : s i₀ = 1) (hother : ∀ j : Fin n, j ≠ i₀ → s j = 0) :
    IsMiserePPosition (nimDigraph n) (wellFounded_nimDigraph n) s := by
  have hs_le : ∀ j : Fin n, s j ≤ 1 := fun j ↦ by
    by_cases hji : j = i₀
    · subst hji; omega
    · rw [hother j hji]; omega
  rw [isMiserePPosition_nimDigraph_le_one_iff hs_le, Digraph.isNPosition_iff_not_isPPosition,
    isPPosition_nimDigraph_le_one_iff hs_le]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ s j = 1) = {i₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i₀
    · subst hji; simp [hi₀]
    · simp [hji, hother j hji]
  rw [hfilt, Finset.card_singleton]
  decide

/-- Normal-play P-positions of `starMiserePos s` coincide with misère P-positions of `s` in
`nimDigraph n`. -/
@[simp]
theorem isP_starMiserePos_iff {n : ℕ} (s : Fin n → ℕ) :
    (starMiserePos s).IsP ↔ IsMiserePPosition (nimDigraph n) (wellFounded_nimDigraph n) s := by
  induction s using (wellFounded_nimDigraph n).induction with
  | h s ih =>
    by_cases hsub : ∀ i j : Fin n, 0 < s i → 0 < s j → i = j
    · by_cases hex : ∃ i₀ : Fin n, 0 < s i₀
      · obtain ⟨i₀, hi₀_pos⟩ := hex
        have hother : ∀ j : Fin n, j ≠ i₀ → s j = 0 := fun j hj ↦ by
          by_contra hne
          exact hj (hsub j i₀ (Nat.pos_of_ne_zero hne) hi₀_pos)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi₀_pos) with hi₀_eq | hi₀_gt
        · exact iff_of_true (isP_starMiserePos_of_unique_one hi₀_eq.symm hother)
            (isMiserePPosition_of_unique_one hi₀_eq.symm hother)
        · let t : Fin n → ℕ := Function.update s i₀ 1
          have ht_i₀ : t i₀ = 1 := Function.update_self i₀ 1 s
          have ht_other : ∀ j : Fin n, j ≠ i₀ → t j = 0 := fun j hj ↦ by
            dsimp [t]; rw [Function.update_of_ne hj, hother j hj]
          have hst_nim : (nimDigraph n).Adj s t := nimDigraph_adj_update s i₀ hi₀_gt
          have hst_forest :
              (forestNimDigraph (Option (Fin n))).Adj (starMiserePos s) (starMiserePos t) :=
            forestNimDigraph_adj.mpr ⟨some i₀,
              (isPlayable_starMiserePos_some_iff s i₀).mpr hi₀_pos, 1,
              by simpa using hi₀_gt, (starMiserePos_move_some hi₀_pos 1).symm⟩
          have hnot_lhs : ¬ (starMiserePos s).IsP := fun hP ↦
            ForestNimPos.isP_iff.mp hP _ hst_forest
              (isP_starMiserePos_of_unique_one ht_i₀ ht_other)
          have hnot_rhs : ¬ IsMiserePPosition (nimDigraph n) (wellFounded_nimDigraph n) s :=
            fun hM ↦ (isMiserePPosition_iff.mp hM).2 t hst_nim
              (isMiserePPosition_of_unique_one ht_i₀ ht_other)
          exact iff_of_false hnot_lhs hnot_rhs
      · push Not at hex
        have hs0 : ∀ i : Fin n, s i = 0 := fun i ↦ Nat.eq_zero_of_le_zero (hex i)
        exact iff_of_false (not_isP_starMiserePos_of_forall_eq_zero hs0)
          (not_isMiserePPosition_of_isSink (isSink_nimDigraph_iff.mpr hs0))
    · have hnone_not_play : ¬ (starMiserePos s).IsPlayable none := by
        rwa [isPlayable_starMiserePos_none_iff]
      push Not at hsub
      obtain ⟨i₁, _, hi₁_pos, _, _⟩ := hsub
      have hnot_sink : ¬ (nimDigraph n).IsSink s := by
        rw [isSink_nimDigraph_iff]; push Not; exact ⟨i₁, Nat.ne_of_gt hi₁_pos⟩
      rw [ForestNimPos.isP_iff, isMiserePPosition_iff]
      simp only [hnot_sink, not_false_eq_true, true_and]
      constructor
      · intro hall t hst
        obtain ⟨i, hlt, heq⟩ := nimDigraph_adj.mp hst
        have hsi : 0 < s i := lt_of_le_of_lt (Nat.zero_le _) hlt
        have ht_eq : t = Function.update s i (t i) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · rw [heq j hj, Function.update_of_ne hj]
        have hadj : (forestNimDigraph (Option (Fin n))).Adj
            (starMiserePos s) (starMiserePos t) :=
          forestNimDigraph_adj.mpr ⟨some i, (isPlayable_starMiserePos_some_iff s i).mpr hsi,
            t i, by simpa using hlt, by rw [starMiserePos_move_some hsi, ← ht_eq]⟩
        exact (ih t hst).not.mp (hall _ hadj)
      · intro hall q hadj
        obtain ⟨v, hv_play, m, hm, rfl⟩ := forestNimDigraph_adj.mp hadj
        cases v with
        | none => exact (hnone_not_play hv_play).elim
        | some i =>
          have hsi : 0 < s i := (isPlayable_starMiserePos_some_iff s i).mp hv_play
          rw [starMiserePos_size_some] at hm
          rw [starMiserePos_move_some hsi]
          have hst : (nimDigraph n).Adj s (Function.update s i m) := nimDigraph_adj_update s i hm
          exact (ih _ hst).not.mpr (hall _ hst)

/-! ### 2. Misère Nim Star World and Barriers (`misereStarWorld`, Example 3.1) -/

private lemma subsingleton_neighborSet_starGraph_some {n : ℕ} (i : Fin n) :
    ((SimpleGraph.starGraph (none : Option (Fin n))).neighborSet (some i)).Subsingleton := by
  intro a ha b hb
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.starGraph_adj] at ha hb
  rcases ha.2 with h | h
  · cases h
  · rcases hb.2 with h' | h'
    · cases h'
    · exact h.trans h'.symm

private lemma not_subsingleton_neighborSet_starGraph_none {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((SimpleGraph.starGraph (none : Option (Fin n))).neighborSet none).Subsingleton := by
  intro hsub
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h0 : some i₀ ∈ (SimpleGraph.starGraph (none : Option (Fin n))).neighborSet none := by simp
  have h1 : some i₁ ∈ (SimpleGraph.starGraph (none : Option (Fin n))).neighborSet none := by simp
  have hval : (0 : ℕ) = 1 := congrArg Fin.val (Option.some.inj (hsub h0 h1))
  omega

/-- The `n`-dimensional Tree Nim star world (`2 ≤ n`) representing `n`-stack misère Nim via a
central vertex `none` of size `1` with `n` leaves `some i`. -/
def misereStarWorld (n : ℕ) (hn : 2 ≤ n) : NimWorld (Option (Fin n)) n where
  graph := SimpleGraph.starGraph none
  acyclic := SimpleGraph.isAcyclic_starGraph none
  innerSize _ := 1
  innerSize_pos _ _ := Nat.one_pos
  leafEquiv :=
    { toFun := fun i ↦ ⟨some i, subsingleton_neighborSet_starGraph_some i⟩
      invFun := fun ⟨u, h⟩ ↦ match u, h with
        | some i, _ => i
        | none, h => (not_subsingleton_neighborSet_starGraph_none hn h).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, h⟩ ↦ by
        cases u with
        | none => exact (not_subsingleton_neighborSet_starGraph_none hn h).elim
        | some _ => rfl }

@[simp]
theorem misereStarWorld_graph {n : ℕ} (hn : 2 ≤ n) :
    (misereStarWorld n hn).graph = SimpleGraph.starGraph none := by
  simp [misereStarWorld]

@[simp]
theorem misereStarWorld_innerSize {n : ℕ} (hn : 2 ≤ n) (u : Option (Fin n)) :
    (misereStarWorld n hn).innerSize u = 1 := by
  simp [misereStarWorld]

/-- The misère Nim star world `misereStarWorld n hn` is a connected Tree Nim world. -/
theorem isTreeWorld_misereStarWorld {n : ℕ} (hn : 2 ≤ n) :
    (misereStarWorld n hn).IsTreeWorld := by
  rw [NimWorld.isTreeWorld_iff, misereStarWorld_graph]
  exact SimpleGraph.isTree_starGraph none

@[simp]
theorem misereStarWorld_leaf {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (misereStarWorld n hn).leaf i = some i := by
  simp [NimWorld.leaf_def, misereStarWorld]

/-- In `misereStarWorld n hn`, the world position with lattice coordinates `x` coincides with
`starMiserePos x.1`. -/
@[simp]
theorem misereStarWorld_posOf {n : ℕ} (hn : 2 ≤ n) (x : LatticeCoords n) :
    (misereStarWorld n hn).posOf x = starMiserePos x.1 := by
  ext u w
  · cases u with
    | none =>
      rw [NimWorld.posOf_size_apply, NimWorld.sizeFn_of_not_subsingleton
        (misereStarWorld n hn) x.1 (not_subsingleton_neighborSet_starGraph_none hn),
        misereStarWorld_innerSize, starMiserePos_size_none]
    | some i =>
      rw [starMiserePos_size_some]
      simpa [misereStarWorld_leaf] using (misereStarWorld n hn).posOf_size_leaf x i
  · by_cases hx : ∀ i : Fin n, 0 < x.1 i
    · rw [NimWorld.posOf_graph_of_pos _ hx, misereStarWorld_graph]
      match u, w with
      | none, none | some _, some _ => simp
      | none, some i | some i, none => simp [hx i]
    · push Not at hx
      obtain ⟨i₀, hi₀_le⟩ := hx
      have hi₀ : x.1 i₀ = 0 := Nat.eq_zero_of_le_zero hi₀_le
      have hpos_ne : ∀ j : Fin n, j ≠ i₀ → 0 < x.1 j := fun j hj ↦
        Nat.pos_of_ne_zero fun h0 ↦ hj (mem_atMostOneZero_iff.mp x.2 j i₀ h0 hi₀)
      rw [NimWorld.posOf_graph_of_eq_zero _ hi₀, misereStarWorld_graph, misereStarWorld_leaf,
        SimpleGraph.deleteIncidenceSet_adj]
      match u, w with
      | none, none | some _, some _ => simp
      | none, some j | some j, none =>
        by_cases hji : j = i₀
        · subst hji; simp [hi₀]
        · simp [hji, hpos_ne j hji]

/-- The all-ones lattice coordinate tuple `(1, 1, …, 1)` in `LatticeCoords d`. -/
def allOnesCoords (d : ℕ) : LatticeCoords d :=
  ⟨fun _ ↦ 1, atMostOneZero_of_pos fun _ ↦ Nat.one_pos⟩

theorem allOnesCoords_def (d : ℕ) :
    allOnesCoords d = ⟨fun _ ↦ 1, atMostOneZero_of_pos fun _ ↦ Nat.one_pos⟩ := by
  simp [allOnesCoords]

@[simp]
theorem allOnesCoords_apply {d : ℕ} (i : Fin d) : (allOnesCoords d).1 i = 1 := by
  simp [allOnesCoords]

/-- For any `d`-dimensional Nim world `W`, the exterior union `{W.posOf (allOnesCoords d)}` forms a
valid barrier. -/
noncomputable def allOnesBarrier {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) :
    Barrier W where
  upper := W.exterior ∪ {W.posOf (allOnesCoords d)}
  upper_subset := Set.union_subset W.exterior_subset_world
    (Set.singleton_subset_iff.mpr (W.posOf_mem_world _))
  exterior_subset := Set.subset_union_left
  adj_mem_upper p q hp hq hadj := by
    classical
    rcases hp with hp_ext | hp_ones
    · refine Or.inl (W.mem_exterior_iff.mpr ⟨hq, fun hq_int ↦ ?_⟩)
      obtain ⟨x, rfl⟩ : p ∈ Set.range W.posOf :=
        W.world_eq_range_posOf ▸ W.exterior_subset_world hp_ext
      obtain ⟨i, hi⟩ := W.posOf_mem_exterior_iff.mp hp_ext
      obtain ⟨y, hy, rfl⟩ := W.mem_interior_iff_exists_pos.mp hq_int
      have hcard_p := W.card_verts_posOf_of_eq_zero hi
      have hcard_q := W.card_verts_posOf_of_pos hy
      obtain ⟨v, hv_play, m, _, hmove⟩ := forestNimDigraph_adj.mp hadj
      have hv_mem : v ∈ (W.posOf x).verts := (ForestNimPos.isPlayable_iff.mp hv_play).1
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hverts := ForestNimPos.move_verts_zero (W.posOf x) v
        rw [← hmove] at hverts
        have hlt : (W.posOf y).verts.card < (W.posOf x).verts.card :=
          hverts ▸ Finset.card_erase_lt_of_mem hv_mem
        omega
      · have hverts := ForestNimPos.move_verts_of_pos (W.posOf x) v hm_pos
        rw [← hmove, Finset.insert_eq_of_mem hv_mem] at hverts
        have heq_card := congrArg Finset.card hverts
        omega
    · rw [Set.mem_singleton_iff] at hp_ones
      subst hp_ones
      obtain ⟨i, m, hm, rfl⟩ := (W.adj_posOf_iff_of_pos (fun _ ↦ Nat.one_pos)).mp hadj
      rw [allOnesCoords_apply] at hm
      obtain rfl : m = 0 := by omega
      exact Or.inl (W.posOf_mem_exterior_iff.mpr ⟨i, by simp⟩)

@[simp]
theorem allOnesBarrier_upper {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) :
    (allOnesBarrier W).upper = W.exterior ∪ {W.posOf (allOnesCoords d)} := by
  simp [allOnesBarrier]

theorem posOf_mem_allOnesBarrier_upper_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    {x : LatticeCoords d} :
    W.posOf x ∈ (allOnesBarrier W).upper ↔ (∃ i : Fin d, x.1 i = 0) ∨ ∀ i : Fin d, x.1 i = 1 := by
  rw [allOnesBarrier_upper, Set.mem_union, Set.mem_singleton_iff, W.posOf_mem_exterior_iff,
    W.posOf_injective.eq_iff, Subtype.ext_iff, funext_iff]
  simp

theorem posOf_mem_allOnesBarrier_lower_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    {x : LatticeCoords d} :
    W.posOf x ∈ (allOnesBarrier W).lower ↔
      (∀ i : Fin d, 0 < x.1 i) ∧ ∃ i : Fin d, 1 < x.1 i := by
  rw [Barrier.mem_lower_iff, posOf_mem_allOnesBarrier_upper_iff]
  simp only [W.posOf_mem_world, true_and, not_or, not_exists, not_forall]
  exact ⟨fun ⟨hnez, i, hne1⟩ ↦ ⟨fun j ↦ Nat.pos_of_ne_zero (hnez j), i, by have := hnez i; omega⟩,
    fun ⟨hpos, i, hgt⟩ ↦ ⟨fun j ↦ Nat.ne_of_gt (hpos j), i, by omega⟩⟩

private lemma isShadowed_allOnesBarrier_iff {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)
    (L : LatticeRay d) :
    (allOnesBarrier W).IsShadowed L ↔
      ∃ k : ℕ, W.posOf (L.point k) ∈ (allOnesBarrier W).upper ∧ (W.posOf (L.point k)).IsP := by
  rw [Barrier.isShadowed_iff]
  have hlow2 : (W.rayOf L).seq 2 ∈ (allOnesBarrier W).lower := by
    rw [W.rayOf_seq, posOf_mem_allOnesBarrier_lower_iff]
    exact ⟨L.point_pos_of_pos (by decide), L.axis, by simp⟩
  refine ⟨fun ⟨_, hup⟩ ↦ ⟨(W.rayOf L).pCompletion, by simpa [W.rayOf_seq] using hup,
      by simpa [W.rayOf_seq] using (W.rayOf L).isP_seq_pCompletion⟩, ?_⟩
  rintro ⟨k, hup, hisP⟩
  have hk_eq : k = (W.rayOf L).pCompletion :=
    ((W.rayOf L).isP_seq_iff_eq_pCompletion).mp (by simpa [W.rayOf_seq] using hisP)
  exact ⟨⟨2, hlow2⟩, by simpa [W.rayOf_seq, ← hk_eq] using hup⟩

/-- The barrier in `normalNimWorld n` whose upper set consists of the exterior union the all-ones
position `(1, 1, …, 1)`. -/
noncomputable def normalMisereBarrier (n : ℕ) : Barrier (normalNimWorld n) :=
  allOnesBarrier (normalNimWorld n)

theorem normalMisereBarrier_def (n : ℕ) :
    normalMisereBarrier n = allOnesBarrier (normalNimWorld n) := by
  simp [normalMisereBarrier]

@[simp]
theorem normalMisereBarrier_upper (n : ℕ) :
    (normalMisereBarrier n).upper =
      (normalNimWorld n).exterior ∪ {(normalNimWorld n).posOf (allOnesCoords n)} := by
  simp [normalMisereBarrier]

/-- The barrier in `misereStarWorld n hn` whose upper set consists of the exterior union the
all-ones position `(1, 1, …, 1)`. -/
noncomputable def misereStarBarrier (n : ℕ) (hn : 2 ≤ n) : Barrier (misereStarWorld n hn) :=
  allOnesBarrier (misereStarWorld n hn)

theorem misereStarBarrier_def {n : ℕ} (hn : 2 ≤ n) :
    misereStarBarrier n hn = allOnesBarrier (misereStarWorld n hn) := by
  simp [misereStarBarrier]

@[simp]
theorem misereStarBarrier_upper {n : ℕ} (hn : 2 ≤ n) :
    (misereStarBarrier n hn).upper =
      (misereStarWorld n hn).exterior ∪ {(misereStarWorld n hn).posOf (allOnesCoords n)} := by
  simp [misereStarBarrier]

/-! ### 3. Zero-Stack Deletion, Barrier Isometry, and Misère Nim Analysis (Theorem 3) -/

private def dropIdx {m : ℕ} (i₀ : Fin (m + 1)) (s : Fin (m + 1) → ℕ) : Fin m → ℕ :=
  fun j ↦ s (i₀.succAbove j)

private lemma isSink_dropIdx_iff {m : ℕ} {i₀ : Fin (m + 1)} {s : Fin (m + 1) → ℕ}
    (hs0 : s i₀ = 0) :
    (nimDigraph m).IsSink (dropIdx i₀ s) ↔ (nimDigraph (m + 1)).IsSink s := by
  rw [isSink_nimDigraph_iff, isSink_nimDigraph_iff]
  refine ⟨fun h k ↦ ?_, fun h j ↦ h (i₀.succAbove j)⟩
  by_cases hk : k = i₀
  · exact hk ▸ hs0
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact h j

private lemma adj_dropIdx_of_adj {m : ℕ} {i₀ : Fin (m + 1)} {s t : Fin (m + 1) → ℕ}
    (hs0 : s i₀ = 0) (hst : (nimDigraph (m + 1)).Adj s t) :
    t i₀ = 0 ∧ (nimDigraph m).Adj (dropIdx i₀ s) (dropIdx i₀ t) := by
  obtain ⟨k, hlt, heq⟩ := nimDigraph_adj.mp hst
  have hki : k ≠ i₀ := fun h_eq ↦ Nat.not_lt_zero _ (hs0 ▸ h_eq ▸ hlt)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
  exact ⟨(heq i₀ hki.symm).trans hs0,
    nimDigraph_adj.mpr ⟨j, hlt, fun j' hj' ↦ heq _ ((Fin.succAbove_right_injective).ne hj')⟩⟩

private lemma exists_adj_of_adj_dropIdx {m : ℕ} {i₀ : Fin (m + 1)} {s : Fin (m + 1) → ℕ}
    {u : Fin m → ℕ} (hs0 : s i₀ = 0) (hadj : (nimDigraph m).Adj (dropIdx i₀ s) u) :
    ∃ t : Fin (m + 1) → ℕ, (nimDigraph (m + 1)).Adj s t ∧ t i₀ = 0 ∧ dropIdx i₀ t = u := by
  obtain ⟨j, hlt, heq⟩ := nimDigraph_adj.mp hadj
  refine ⟨Function.update s (i₀.succAbove j) (u j),
    nimDigraph_adj_update s (i₀.succAbove j) hlt, ?_, ?_⟩
  · rw [Function.update_of_ne (Fin.succAbove_ne i₀ j).symm]
    exact hs0
  · ext j'
    by_cases hjj' : j' = j
    · subst hjj'; simp [dropIdx]
    · simp [dropIdx, (Fin.succAbove_right_injective).ne hjj', heq j' hjj']

private lemma isPPosition_dropIdx_iff {m : ℕ} (i₀ : Fin (m + 1)) {s : Fin (m + 1) → ℕ}
    (hs0 : s i₀ = 0) :
    (nimDigraph m).IsPPosition (wellFounded_nimDigraph m) (dropIdx i₀ s) ↔
      (nimDigraph (m + 1)).IsPPosition (wellFounded_nimDigraph (m + 1)) s := by
  induction s using (wellFounded_nimDigraph (m + 1)).induction with
  | h s ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    refine ⟨fun h t hst ↦ ?_, fun h u hadj_m ↦ ?_⟩
    · obtain ⟨ht0, hadj_m⟩ := adj_dropIdx_of_adj hs0 hst
      exact (ih t hst ht0).not.mp (h _ hadj_m)
    · obtain ⟨t, hst, ht0, rfl⟩ := exists_adj_of_adj_dropIdx hs0 hadj_m
      exact (ih t hst ht0).not.mpr (h t hst)

private lemma isMiserePPosition_dropIdx_iff {m : ℕ} (i₀ : Fin (m + 1)) {s : Fin (m + 1) → ℕ}
    (hs0 : s i₀ = 0) :
    IsMiserePPosition (nimDigraph m) (wellFounded_nimDigraph m) (dropIdx i₀ s) ↔
      IsMiserePPosition (nimDigraph (m + 1)) (wellFounded_nimDigraph (m + 1)) s := by
  induction s using (wellFounded_nimDigraph (m + 1)).induction with
  | h s ih =>
    rw [isMiserePPosition_iff, isMiserePPosition_iff, isSink_dropIdx_iff hs0]
    refine and_congr_right fun _ ↦ ⟨fun h t hst ↦ ?_, fun h u hadj_m ↦ ?_⟩
    · obtain ⟨ht0, hadj_m⟩ := adj_dropIdx_of_adj hs0 hst
      exact (ih t hst ht0).not.mp (h _ hadj_m)
    · obtain ⟨t, hst, ht0, rfl⟩ := exists_adj_of_adj_dropIdx hs0 hadj_m
      exact (ih t hst ht0).not.mpr (h t hst)

private lemma isShadowed_allOnesBarrier_iff_of_coords_gt_one {U : Type*} [Fintype U] {d : ℕ}
    (W : NimWorld U d) {L : LatticeRay d} {j₀ : Fin d} (hj₀_ne : j₀ ≠ L.axis)
    (hj₀_gt1 : 1 < L.coords j₀) :
    (allOnesBarrier W).IsShadowed L ↔ (W.posOf (L.point 0)).IsP := by
  rw [isShadowed_allOnesBarrier_iff]
  have hup_iff : ∀ k : ℕ, W.posOf (L.point k) ∈ (allOnesBarrier W).upper ↔ k = 0 := fun k ↦ by
    rw [posOf_mem_allOnesBarrier_upper_iff]
    refine ⟨?_, fun h ↦ h ▸ Or.inl ⟨L.axis, by simp⟩⟩
    rintro (⟨i, hi0⟩ | hall1)
    · by_cases hi : i = L.axis
      · subst hi; simpa using hi0
      · exact absurd hi0 (L.point_apply_of_ne hi k ▸ Nat.ne_of_gt (L.coords_pos i hi))
    · have h1 := hall1 j₀; rw [L.point_apply_of_ne hj₀_ne] at h1; omega
  simp only [hup_iff, exists_eq_left]

private lemma misere_barrierIsometry_of_ih {m : ℕ} (hn : 2 ≤ m + 2)
    (ih : ∀ t : Fin (m + 1) → ℕ, (∃ j : Fin (m + 1), 1 < t j) →
      (IsMiserePPosition (nimDigraph (m + 1)) (wellFounded_nimDigraph (m + 1)) t ↔
        (nimDigraph (m + 1)).IsPPosition (wellFounded_nimDigraph (m + 1)) t)) :
    IsBarrierIsometry (normalMisereBarrier (m + 2)) (misereStarBarrier (m + 2) hn) 0 where
  map_fwd x hx := by
    rw [normalMisereBarrier, posOf_mem_allOnesBarrier_lower_iff] at hx
    exact ⟨x, (posOf_mem_allOnesBarrier_lower_iff _).mpr hx,
      LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  map_bwd y hy := by
    rw [misereStarBarrier, posOf_mem_allOnesBarrier_lower_iff] at hy
    exact ⟨y, (posOf_mem_allOnesBarrier_lower_iff _).mpr hy,
      LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp⟩
  shadow_iff L L₂ hsh := by
    obtain rfl := LatticeRay.isShift_zero_iff.mp hsh
    rw [normalMisereBarrier, misereStarBarrier]
    by_cases hall : ∀ j : Fin (m + 2), j ≠ L.axis → L.coords j = 1
    · -- Case 1: `L` contains `(1, 1, …, 1)` at `k = 1` and `(1, …, 0, …, 1)` at `k = 0`.
      rw [isShadowed_allOnesBarrier_iff, isShadowed_allOnesBarrier_iff]
      have hpt0_le : ∀ i : Fin (m + 2), (L.point 0).1 i ≤ 1 := fun i ↦ by
        by_cases hi : i = L.axis
        · subst hi; simp
        · rw [L.point_apply_of_ne hi, hall i hi]
      have hpt1_eq : ∀ i : Fin (m + 2), (L.point 1).1 i = 1 := fun i ↦ by
        by_cases hi : i = L.axis
        · subst hi; simp
        · rw [L.point_apply_of_ne hi, hall i hi]
      have hpt1_le : ∀ i : Fin (m + 2), (L.point 1).1 i ≤ 1 := fun i ↦ (hpt1_eq i).le
      have hcard0 : (Finset.univ.filter fun i : Fin (m + 2) ↦ (L.point 0).1 i = 1).card =
          m + 1 := by
        have hfilt : (Finset.univ.filter fun i : Fin (m + 2) ↦ (L.point 0).1 i = 1) =
            Finset.univ.erase L.axis := by
          ext i
          by_cases hi : i = L.axis <;> simp [hi, L.coords_axis, hall]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      have hcard1 : (Finset.univ.filter fun i : Fin (m + 2) ↦ (L.point 1).1 i = 1).card =
          m + 2 := by
        have hfilt : (Finset.univ.filter fun i : Fin (m + 2) ↦ (L.point 1).1 i = 1) =
            Finset.univ := by ext i; simp [hpt1_eq i]
        rw [hfilt, Finset.card_fin]
      refine iff_of_true ?_ ?_
      · rcases Nat.even_or_odd (m + 1) with hev | ⟨a, ha⟩
        · refine ⟨0, (posOf_mem_allOnesBarrier_upper_iff _).mpr (Or.inl ⟨L.axis, by simp⟩), ?_⟩
          rwa [normalNimWorld_posOf, isP_ofNimStacks_iff,
            isPPosition_nimDigraph_le_one_iff hpt0_le, hcard0]
        · refine ⟨1, (posOf_mem_allOnesBarrier_upper_iff _).mpr (Or.inr hpt1_eq), ?_⟩
          rw [normalNimWorld_posOf, isP_ofNimStacks_iff,
            isPPosition_nimDigraph_le_one_iff hpt1_le, hcard1]
          exact ⟨a + 1, by omega⟩
      · rcases Nat.even_or_odd (m + 1) with ⟨a, ha⟩ | hodd
        · refine ⟨1, (posOf_mem_allOnesBarrier_upper_iff _).mpr (Or.inr hpt1_eq), ?_⟩
          rw [misereStarWorld_posOf, isP_starMiserePos_iff,
            isMiserePPosition_nimDigraph_le_one_iff hpt1_le,
            Digraph.isNPosition_iff_not_isPPosition,
            isPPosition_nimDigraph_le_one_iff hpt1_le, hcard1, Nat.not_even_iff_odd]
          exact ⟨a, by omega⟩
        · refine ⟨0, (posOf_mem_allOnesBarrier_upper_iff _).mpr (Or.inl ⟨L.axis, by simp⟩), ?_⟩
          rwa [misereStarWorld_posOf, isP_starMiserePos_iff,
            isMiserePPosition_nimDigraph_le_one_iff hpt0_le,
            Digraph.isNPosition_iff_not_isPPosition,
            isPPosition_nimDigraph_le_one_iff hpt0_le, hcard0, Nat.not_even_iff_odd]
    · -- Case 2: `L` has a fixed coordinate `> 1`, so `L` meets `upper` uniquely at `k = 0`.
      push Not at hall
      obtain ⟨j₀, hj₀_ne, hj₀_ne1⟩ := hall
      have hj₀_gt1 : 1 < L.coords j₀ := by have := L.coords_pos j₀ hj₀_ne; omega
      rw [isShadowed_allOnesBarrier_iff_of_coords_gt_one _ hj₀_ne hj₀_gt1,
        isShadowed_allOnesBarrier_iff_of_coords_gt_one _ hj₀_ne hj₀_gt1,
        normalNimWorld_posOf, isP_ofNimStacks_iff, misereStarWorld_posOf, isP_starMiserePos_iff]
      have h0_axis : (L.point 0).1 L.axis = 0 := by simp
      obtain ⟨j', hj'_eq⟩ := Fin.exists_succAbove_eq hj₀_ne
      have hgt_drop : ∃ j : Fin (m + 1), 1 < dropIdx L.axis (L.point 0).1 j :=
        ⟨j', by change 1 < (L.point 0).1 _; rwa [hj'_eq, L.point_apply_of_ne hj₀_ne]⟩
      rw [← isPPosition_dropIdx_iff L.axis h0_axis,
        ← isMiserePPosition_dropIdx_iff L.axis h0_axis]
      exact (ih _ hgt_drop).symm

/-- When every stack in an `n`-stack Nim position `s` has size `1`, `s` is a misère P-position if
and only if `s` is a normal-play N-position. -/
theorem isMiserePPosition_nimDigraph_all_one_iff {n : ℕ} {s : Fin n → ℕ}
    (hs : ∀ i : Fin n, s i = 1) :
    IsMiserePPosition (nimDigraph n) (wellFounded_nimDigraph n) s ↔
      (nimDigraph n).IsNPosition (wellFounded_nimDigraph n) s :=
  isMiserePPosition_nimDigraph_le_one_iff fun i ↦ (hs i).le

/-- When at least one stack in an `n`-stack Nim position `s` has multiple coins (`1 < s i`), `s` is
a misère P-position if and only if `s` is a normal-play P-position. -/
theorem isMiserePPosition_nimDigraph_of_exists_gt_one {n : ℕ} {s : Fin n → ℕ}
    (h : ∃ i : Fin n, 1 < s i) :
    IsMiserePPosition (nimDigraph n) (wellFounded_nimDigraph n) s ↔
      (nimDigraph n).IsPPosition (wellFounded_nimDigraph n) s := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := h
    exact i.elim0
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case `n = 1`: moving to `0` wins normal play, and moving to `1` wins misère play.
      obtain ⟨i, hi_gt⟩ := h
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      have hnot_norm : ¬ (nimDigraph 1).IsPPosition (wellFounded_nimDigraph 1) s := by
        rw [Digraph.isPPosition_iff]
        intro hall
        have hadj0 : (nimDigraph 1).Adj s (Function.update s 0 0) :=
          nimDigraph_adj_update s 0 (by omega)
        have hsink0 : (nimDigraph 1).IsSink (Function.update s 0 0) := by
          rw [isSink_nimDigraph_iff]
          intro j
          rw [show j = 0 from Fin.ext (by omega), Function.update_self]
        exact hall _ hadj0 (Digraph.isPPosition_of_isSink hsink0)
      have hnot_mis : ¬ IsMiserePPosition (nimDigraph 1) (wellFounded_nimDigraph 1) s := by
        rw [isMiserePPosition_iff]
        intro hall
        have hadj1 : (nimDigraph 1).Adj s (Function.update s 0 1) :=
          nimDigraph_adj_update s 0 hi_gt
        have hmis1 : IsMiserePPosition (nimDigraph 1) (wellFounded_nimDigraph 1)
            (Function.update s 0 1) :=
          isMiserePPosition_of_unique_one (i₀ := 0) (Function.update_self 0 1 s) fun j hj ↦
            (hj (Fin.ext (by omega))).elim
        exact hall.2 _ hadj1 hmis1
      exact iff_of_false hnot_mis hnot_norm
    | succ m =>
      -- Inductive step `n = m + 2 ≥ 2` via `misere_barrierIsometry_of_ih` and `IsBarrierIsometry`.
      by_cases hpos : ∀ i : Fin (m + 2), 0 < s i
      · have hn : 2 ≤ m + 2 := by omega
        have hbar := misere_barrierIsometry_of_ih hn fun _ ht ↦ ih ht
        let x : LatticeCoords (m + 2) := ⟨s, atMostOneZero_of_pos hpos⟩
        have hx_norm : (normalNimWorld (m + 2)).posOf x ∈ (normalMisereBarrier (m + 2)).lower :=
          (posOf_mem_allOnesBarrier_lower_iff _).mpr ⟨hpos, h⟩
        have hx_mis : (misereStarWorld (m + 2) hn).posOf x ∈
            (misereStarBarrier (m + 2) hn).lower :=
          (posOf_mem_allOnesBarrier_lower_iff _).mpr ⟨hpos, h⟩
        have hiso :=
          hbar.isP_iff hx_norm hx_mis (LatticeRay.shiftCoords_iff.mpr fun _ ↦ by simp)
        rw [normalNimWorld_posOf, isP_ofNimStacks_iff, misereStarWorld_posOf,
          isP_starMiserePos_iff] at hiso
        exact hiso.symm
      · push Not at hpos
        obtain ⟨i₀, hi₀_le⟩ := hpos
        have hi₀ : s i₀ = 0 := Nat.eq_zero_of_le_zero hi₀_le
        obtain ⟨i, hi_gt⟩ := h
        have hii₀ : i ≠ i₀ := fun heq ↦ by subst heq; omega
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hii₀
        rw [← isMiserePPosition_dropIdx_iff i₀ hi₀, ← isPPosition_dropIdx_iff i₀ hi₀]
        exact ih ⟨j, hi_gt⟩

/-- For every `n ≥ 2`, `(normalNimWorld n, normalMisereBarrier n)` and
`(misereStarWorld n hn, misereStarBarrier n hn)` are barrier-isometric with zero translation. -/
theorem misere_barrierIsometry {n : ℕ} (hn : 2 ≤ n) :
    IsBarrierIsometry (normalMisereBarrier n) (misereStarBarrier n hn) 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  exact misere_barrierIsometry_of_ih hn fun _ ht ↦ isMiserePPosition_nimDigraph_of_exists_gt_one ht

/-- In two-stack normal Nim, a lattice ray `L : LatticeRay 2` is shadowed on
`normalMisereBarrier 2` if and only if its fixed off-axis coordinate equals `1`. -/
theorem isShadowed_normalMisereBarrier_two_iff (L : LatticeRay 2) :
    (normalMisereBarrier 2).IsShadowed L ↔ ∀ j : Fin 2, j ≠ L.axis → L.coords j = 1 := by
  by_cases hall : ∀ j : Fin 2, j ≠ L.axis → L.coords j = 1
  · refine iff_of_true ?_ hall
    rw [normalMisereBarrier_def, isShadowed_allOnesBarrier_iff]
    have hpt1_eq : ∀ i : Fin 2, (L.point 1).1 i = 1 := fun i ↦ by
      by_cases hi : i = L.axis
      · subst hi; simp
      · rw [L.point_apply_of_ne hi, hall i hi]
    refine ⟨1, (posOf_mem_allOnesBarrier_upper_iff _).mpr (Or.inr hpt1_eq), ?_⟩
    rw [normalNimWorld_posOf, isP_ofNimStacks_iff, isPPosition_nimDigraph_iff, nimSum_def]
    simp [List.finRange_succ, List.finRange_zero, hpt1_eq]
  · refine iff_of_false ?_ hall
    push Not at hall
    obtain ⟨j₀, hj₀_ne, hj₀_ne1⟩ := hall
    have hj₀_gt1 : 1 < L.coords j₀ := by have := L.coords_pos j₀ hj₀_ne; omega
    rw [normalMisereBarrier_def, isShadowed_allOnesBarrier_iff_of_coords_gt_one _ hj₀_ne hj₀_gt1,
      normalNimWorld_posOf, isP_ofNimStacks_iff, ← isPPosition_dropIdx_iff L.axis (by simp),
      isPPosition_nimDigraph_iff, nimSum_def]
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons,
      List.foldr_nil, Nat.xor_zero, dropIdx]
    obtain ⟨j', hj'_eq⟩ := Fin.exists_succAbove_eq hj₀_ne
    have hj'0 : j' = 0 := Fin.ext (by omega)
    subst hj'0
    rw [hj'_eq, L.point_apply_of_ne hj₀_ne]
    omega

/-- In two-stack misère Nim, a lattice ray `L : LatticeRay 2` is shadowed on
`misereStarBarrier 2 (by decide)` if and only if its fixed off-axis coordinate equals `1`. -/
theorem isShadowed_misereStarBarrier_two_iff (L : LatticeRay 2) :
    (misereStarBarrier 2 (by decide)).IsShadowed L ↔ ∀ j : Fin 2, j ≠ L.axis → L.coords j = 1 := by
  rw [← (misere_barrierIsometry (n := 2) (by decide)).shadow_iff L L
    (LatticeRay.isShift_zero_iff.mpr rfl), isShadowed_normalMisereBarrier_two_iff]

/-- Complete outcome classification for `n`-stack misère Nim: if some stack has size `> 1`, misère
P-positions coincide with normal-play P-positions; otherwise (all stacks have size `≤ 1`), misère
P-positions coincide with normal-play N-positions. -/
theorem isMiserePPosition_nimDigraph_iff {n : ℕ} {s : Fin n → ℕ} :
    IsMiserePPosition (nimDigraph n) (wellFounded_nimDigraph n) s ↔
      if ∃ i : Fin n, 1 < s i then
        (nimDigraph n).IsPPosition (wellFounded_nimDigraph n) s
      else
        (nimDigraph n).IsNPosition (wellFounded_nimDigraph n) s := by
  split_ifs with h
  · exact isMiserePPosition_nimDigraph_of_exists_gt_one h
  · push Not at h
    exact isMiserePPosition_nimDigraph_le_one_iff h

/-- Explicit nim-sum formula for `n`-stack misère Nim P-positions: `nimSum s = 0` when at least one
stack has multiple coins, and `nimSum s ≠ 0` when every stack has at most one coin. -/
theorem isMiserePPosition_nimDigraph_iff_nimSum {n : ℕ} {s : Fin n → ℕ} :
    IsMiserePPosition (nimDigraph n) (wellFounded_nimDigraph n) s ↔
      if ∃ i : Fin n, 1 < s i then nimSum s = 0 else nimSum s ≠ 0 := by
  rw [isMiserePPosition_nimDigraph_iff]
  split_ifs
  · exact isPPosition_nimDigraph_iff
  · exact isNPosition_nimDigraph_iff

end Papers.arxiv_2401_07943
