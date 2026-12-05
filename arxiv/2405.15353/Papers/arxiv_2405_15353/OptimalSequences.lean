module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2405_15353.Approximation

import Mathlib.Analysis.Convex.Combination
import Papers.arxiv_2405_15353.MultipleTarget

/-!
# Optimal Sequence Counterexample and Quasi-Edge-Sharing Moves

Formalization of Section 6 (Conclusion / Discussions) of J. P. Gollin, K. Hendrey, H. Huang,
T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu, *Sharing tea on a graph*
(`arXiv:2405.15353v2`), covering:
1. The exponential-length open problem for optimal sharing sequences on finite graphs and the
   duplicate-free sufficient condition;
2. The 5-vertex tree counterexample showing that every `(w, v)`-optimal sequence may be forced to
   contain a sharing move that is a subset of a strictly later move; and
3. Quasi-edge-sharing moves, convex-hull representation in terms of edge-sharing moves, and
   equality of achievable weight suprema.

All declarations live in `namespace Papers.arxiv_2405_15353

open SimpleGraph`.

## Main declarations

- **Bounded optimal sequence question**:
  - `OptimalSeqLengthQuestion`: open question asking whether every finite graph `G`,
    weight distribution `w`, and target vertex `v` admit a `(w, v)`-optimal sequence of length at
    most `2 ^ Fintype.card V`.
  - `SharingMove.length_lt_two_pow_card_of_nodup`,
    `SharingMove.length_le_two_pow_card_of_nodup`,
    `optimalSeqLengthQuestion_of_forall_exists_nodup`: any duplicate-free move sequence
    on a finite graph has length strictly less than `2 ^ Fintype.card V`, so existence of
    duplicate-free optimal sequences implies `OptimalSeqLengthQuestion`.
- **Subset-containment counterexample on a finite tree**:
  - `counterexampleAdj`, `counterexampleTree`,
    `counterexampleWeight`: the 5-vertex tree on `Fin 5` (`0 = r`, `1 = s`, `2 = t`,
    `3 = v`, `4 = u`) with initial weights `(300, 0, 144, 72, 72)`.
  - `isTree_counterexampleTree`, `connected_counterexampleTree`: proof that
    `counterexampleTree` is a tree, together with exact distances from root `0`.
  - `exists_applyMoves_counterexampleTree_eq_132`,
    `le_maxWeight_counterexampleTree`,
    `le_maxWeightENNReal_counterexampleTree`: the move sequence
    `({2, 3}, {1, 2, 4}, {0, 1, 2, 3})` achieves weight `132` at vertex `3`.
  - `applyMoves_counterexampleTree_le_of_forall_not_subset`,
    `not_isOptimalSeq_counterexampleTree_of_forall_not_subset`: every move sequence on
    `counterexampleTree` without forward subset containment `T_i ⊆ T_j` (`i < j`) yields weight at
    most `131` at vertex `3` and is therefore non-optimal.
  - `forall_isOptimalSeq_counterexampleTree_exists_subset`,
    `exists_isTree_forall_isOptimalSeq_exists_subset`: concrete and existential forms
    showing that every `(w, v)`-optimal sequence on this tree contains indices `i < j` with
    `(ms.get i).1 ⊆ (ms.get j).1`.
- **Quasi-edge-sharing moves and convex-hull equivalence**:
  - `IsQuasiEdgeSharingStep`, `IsQuasiEdgeReachable`,
    `quasiEdgeReachableSet`: partial tea transfers `0 ≤ s ≤ (w y - w x) / 2` across
    edges `G.Adj x y` with `w x ≤ w y`, generalizing `IsEdgeSharingStep`.
  - `IsEdgeSharingStep.isQuasiEdgeSharingStep`,
    `IsEdgeShareReachable.isQuasiEdgeReachable`,
    `edgeShareReachableSet_subset_quasiEdgeReachableSet`: inclusion of edge-sharing
    into quasi-edge-sharing dynamics.
  - `exists_convex_combination_of_isQuasiEdgeReachable`,
    `coe_mem_convexHull_edgeShareReachableSet_of_isQuasiEdgeReachable`: every
    quasi-edge-reachable distribution on any (finite or infinite) simple graph is a finite convex
    combination of edge-reachable distributions.
  - `sSup_quasiEdgeReachableSet_eq_maxWeight`,
    `sSup_quasiEdgeReachableSet_eq_maxWeight_of_bddAbove`,
    `iSup_quasiEdgeReachableSet_eq_maxWeightENNReal`: equality between the supremum
    weight achievable via quasi-edge-sharing moves and `w^*(x)`.

## Source correspondence

- `arXivVersion2.tex` (`\label{sec:discussions}`, `lines 992–1110`):
  - Question 6.1 (`\label{quest:finite}`, `lines 1002–1009`):
    `OptimalSeqLengthQuestion`,
    `SharingMove.length_le_two_pow_card_of_nodup`,
    `optimalSeqLengthQuestion_of_forall_exists_nodup`.
  - Proposition 6.2 & Figure 6.1 (`\label{prop:counterexample}`,
    `lines 1013–1081`):
    `counterexampleTree`, `counterexampleWeight`,
    `isTree_counterexampleTree`,
    `le_maxWeight_counterexampleTree`,
    `applyMoves_counterexampleTree_le_of_forall_not_subset`,
    `forall_isOptimalSeq_counterexampleTree_exists_subset`,
    `exists_isTree_forall_isOptimalSeq_exists_subset`.
  - Quasi-edge-sharing moves & Proposition 6.3 (`lines 1083–1109`):
    `IsQuasiEdgeSharingStep`, `IsQuasiEdgeReachable`,
    `quasiEdgeReachableSet`,
    `IsEdgeSharingStep.isQuasiEdgeSharingStep`,
    `coe_mem_convexHull_edgeShareReachableSet_of_isQuasiEdgeReachable`,
    `sSup_quasiEdgeReachableSet_eq_maxWeight`,
    `iSup_quasiEdgeReachableSet_eq_maxWeightENNReal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 1. Exponential Length Bound Question and Duplicate-Free Sequences -/

section LengthBoundQuestion

/-- Open question from Gollin et al. (`arXiv:2405.15353v2`) asking whether for every finite simple
graph `G`, every initial weight distribution `w : V → ℝ≥0`, and every target vertex `v : V`, there
exists a `(w, v)`-optimal sequence of sharing moves of length at most `2 ^ Fintype.card V`. -/
def OptimalSeqLengthQuestion : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℝ≥0) (v : V),
    ∃ ms : List (SharingMove G), IsOptimalSeq G w v ms ∧ ms.length ≤ 2 ^ Fintype.card V

lemma optimalSeqLengthQuestion_def :
    OptimalSeqLengthQuestion ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℝ≥0) (v : V),
        ∃ ms : List (SharingMove G), IsOptimalSeq G w v ms ∧ ms.length ≤ 2 ^ Fintype.card V :=
  Iff.rfl

@[grind =]
lemma optimalSeqLengthQuestion_iff :
    OptimalSeqLengthQuestion ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℝ≥0) (v : V),
        ∃ ms : List (SharingMove G), IsOptimalSeq G w v ms ∧ ms.length ≤ 2 ^ Fintype.card V :=
  Iff.rfl

/-- Every duplicate-free sequence of sharing moves on a finite vertex type `V` has length strictly
less than `2 ^ Fintype.card V`, because each move corresponds injectively to a nonempty subset of
`V`. -/
theorem SharingMove.length_lt_two_pow_card_of_nodup {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ms : List (SharingMove G)} (hnd : ms.Nodup) :
    ms.length < 2 ^ Fintype.card V := by
  classical
  let toFin : SharingMove G → Finset V := fun T ↦ T.finite.toFinset
  have hinj : Function.Injective toFin := fun T₁ T₂ h ↦
    SharingMove.ext (T₁.finite.coe_toFinset.symm.trans
      ((congr_arg (fun S : Finset V ↦ (S : Set V)) h).trans T₂.finite.coe_toFinset))
  have hnd_map : (ms.map toFin).Nodup := hnd.map hinj
  have hsub : (ms.map toFin).toFinset ⊆ (Finset.univ : Finset (Finset V)).erase ∅ := by
    intro S hS
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    obtain ⟨x, hx⟩ := T.nonempty
    exact Finset.nonempty_iff_ne_empty.mp ⟨x, T.finite.mem_toFinset.mpr hx⟩
  have hcard_le : (ms.map toFin).toFinset.card ≤
      ((Finset.univ : Finset (Finset V)).erase ∅).card := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd_map, List.length_map,
    Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset] at hcard_le
  have hpos : 0 < 2 ^ Fintype.card V := pow_pos (by norm_num) _
  omega

/-- Every duplicate-free sequence of sharing moves on a finite vertex type `V` has length at most
`2 ^ Fintype.card V`. -/
theorem SharingMove.length_le_two_pow_card_of_nodup {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ms : List (SharingMove G)} (hnd : ms.Nodup) :
    ms.length ≤ 2 ^ Fintype.card V :=
  (SharingMove.length_lt_two_pow_card_of_nodup hnd).le

/-- If every finite graph, initial weight distribution, and target vertex admit a `(w, v)`-optimal
sequence without repeated moves, then `OptimalSeqLengthQuestion` holds. -/
theorem optimalSeqLengthQuestion_of_forall_exists_nodup
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℝ≥0) (v : V),
      ∃ ms : List (SharingMove G), IsOptimalSeq G w v ms ∧ ms.Nodup) :
    OptimalSeqLengthQuestion := by
  intro V _ G w v
  obtain ⟨ms, hopt, hnd⟩ := h V G w v
  exact ⟨ms, hopt, SharingMove.length_le_two_pow_card_of_nodup hnd⟩

end LengthBoundQuestion

/-! ### 2. Counterexample Tree for Subset-Free Optimal Sequences -/

section CounterexampleTree

/-- Boolean adjacency test for the 5-vertex counterexample tree on `Fin 5` (`0 = r`, `1 = s`,
`2 = t`, `3 = v`, `4 = u`), with undirected edges `{0, 1}`, `{1, 2}`, `{2, 3}`, and `{2, 4}`. -/
def counterexampleAdj (i j : Fin 5) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 2 && j == 4) || (i == 4 && j == 2)

lemma counterexampleAdj_def (i j : Fin 5) :
    counterexampleAdj i j =
      ((i == 0 && j == 1) || (i == 1 && j == 0) ||
       (i == 1 && j == 2) || (i == 2 && j == 1) ||
       (i == 2 && j == 3) || (i == 3 && j == 2) ||
       (i == 2 && j == 4) || (i == 4 && j == 2)) := rfl

/-- The 5-vertex counterexample tree on `Fin 5` (`0 = r`, `1 = s`, `2 = t`, `3 = v`, `4 = u`) with
edges `{0, 1}`, `{1, 2}`, `{2, 3}`, and `{2, 4}`. -/
def counterexampleTree : SimpleGraph (Fin 5) where
  Adj i j := counterexampleAdj i j = true
  symm := ⟨(by decide : ∀ i j : Fin 5,
    counterexampleAdj i j = true → counterexampleAdj j i = true)⟩
  loopless := ⟨(by decide : ∀ i : Fin 5, ¬(counterexampleAdj i i = true))⟩

lemma counterexampleTree_def :
    counterexampleTree.Adj = fun i j ↦ counterexampleAdj i j = true := rfl

/-- Decidable adjacency instance for `counterexampleTree`. -/
instance instDecidableRelCounterexampleTreeAdj : DecidableRel counterexampleTree.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (counterexampleAdj i j = true))

@[simp, grind =]
lemma counterexampleTree_adj (i j : Fin 5) :
    counterexampleTree.Adj i j ↔ counterexampleAdj i j = true := Iff.rfl

private lemma adj_01 : counterexampleTree.Adj 0 1 := by decide
private lemma adj_12 : counterexampleTree.Adj 1 2 := by decide
private lemma adj_23 : counterexampleTree.Adj 2 3 := by decide
private lemma adj_24 : counterexampleTree.Adj 2 4 := by decide

private def walkFromZero : (x : Fin 5) → counterexampleTree.Walk 0 x
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons adj_01 .nil
  | ⟨2, _⟩ => .cons adj_01 (.cons adj_12 .nil)
  | ⟨3, _⟩ => .cons adj_01 (.cons adj_12 (.cons adj_23 .nil))
  | ⟨4, _⟩ => .cons adj_01 (.cons adj_12 (.cons adj_24 .nil))

/-- `counterexampleTree` is connected. -/
theorem connected_counterexampleTree : Connected counterexampleTree :=
  (connected_iff_exists_forall_reachable (G := counterexampleTree)).mpr
    ⟨0, fun x ↦ (walkFromZero x).reachable⟩

/-- `counterexampleTree` is a tree (`Connected` and `IsAcyclic`). -/
theorem isTree_counterexampleTree : counterexampleTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_counterexampleTree, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  have hcard : counterexampleTree.edgeFinset.card = 4 := by decide
  omega

private lemma length_ge_three_of_walk_zero {x : Fin 5} (hx0 : x ≠ 0)
    (hx1 : ¬ counterexampleTree.Adj 0 x)
    (hx2 : ∀ y : Fin 5, ¬ (counterexampleTree.Adj 0 y ∧ counterexampleTree.Adj y x))
    (p : counterexampleTree.Walk 0 x) : 3 ≤ p.length := by
  match p with
  | .nil => exact False.elim (hx0 rfl)
  | .cons h1 .nil => exact False.elim (hx1 h1)
  | .cons h1 (.cons h2 .nil) => exact False.elim (hx2 _ ⟨h1, h2⟩)
  | .cons _ (.cons _ (.cons _ _)) => simp

lemma dist_counterexampleTree_zero_zero : counterexampleTree.dist 0 0 = 0 := dist_self

@[simp]
lemma dist_counterexampleTree_zero_one : counterexampleTree.dist 0 1 = 1 :=
  dist_eq_one_iff_adj.mpr adj_01

@[simp]
lemma dist_counterexampleTree_zero_two : counterexampleTree.dist 0 2 = 2 := by
  apply le_antisymm
  · exact dist_le (walkFromZero 2)
  · obtain ⟨p, _, hp⟩ := (connected_counterexampleTree 0 2).exists_path_of_dist
    rw [← hp]
    match p with
    | .cons h1 .nil => exact False.elim ((by decide : ¬ counterexampleTree.Adj 0 2) h1)
    | .cons _ (.cons _ _) => simp

@[simp]
lemma dist_counterexampleTree_zero_three : counterexampleTree.dist 0 3 = 3 := by
  apply le_antisymm
  · exact dist_le (walkFromZero 3)
  · obtain ⟨p, _, hp⟩ := (connected_counterexampleTree 0 3).exists_path_of_dist
    rw [← hp]
    exact length_ge_three_of_walk_zero (by decide) (by decide) (by decide) p

@[simp]
lemma dist_counterexampleTree_zero_four : counterexampleTree.dist 0 4 = 3 := by
  apply le_antisymm
  · exact dist_le (walkFromZero 4)
  · obtain ⟨p, _, hp⟩ := (connected_counterexampleTree 0 4).exists_path_of_dist
    rw [← hp]
    exact length_ge_three_of_walk_zero (by decide) (by decide) (by decide) p

private def vec5 (a₀ a₁ a₂ a₃ a₄ : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨3, _⟩ => a₃
  | ⟨4, _⟩ => a₄

private def counterexampleDist : Fin 5 → ℕ := vec5 0 1 2 3 3

private lemma dist_counterexampleTree_zero (x : Fin 5) :
    counterexampleTree.dist 0 x = counterexampleDist x := by
  match x with
  | ⟨0, _⟩ => exact dist_counterexampleTree_zero_zero
  | ⟨1, _⟩ => exact dist_counterexampleTree_zero_one
  | ⟨2, _⟩ => exact dist_counterexampleTree_zero_two
  | ⟨3, _⟩ => exact dist_counterexampleTree_zero_three
  | ⟨4, _⟩ => exact dist_counterexampleTree_zero_four

private def counterexampleWeightNat : Fin 5 → ℕ := vec5 300 0 144 72 72

/-- Initial weight distribution `w = (300, 0, 144, 72, 72)` on `counterexampleTree`. -/
def counterexampleWeight : Fin 5 → ℝ≥0
  | ⟨0, _⟩ => 300
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 144
  | ⟨3, _⟩ => 72
  | ⟨4, _⟩ => 72

lemma counterexampleWeight_def (x : Fin 5) :
    counterexampleWeight x =
      match x with
      | ⟨0, _⟩ => 300
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 144
      | ⟨3, _⟩ => 72
      | ⟨4, _⟩ => 72 := rfl

private lemma counterexampleWeight_eq_nat :
    counterexampleWeight = fun x ↦ (counterexampleWeightNat x : ℝ≥0) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    norm_num [counterexampleWeight, counterexampleWeightNat, vec5]

@[simp, grind =] lemma counterexampleWeight_zero : counterexampleWeight 0 = 300 := rfl
@[simp, grind =] lemma counterexampleWeight_one : counterexampleWeight 1 = 0 := rfl
@[simp, grind =] lemma counterexampleWeight_two : counterexampleWeight 2 = 144 := rfl
@[simp, grind =] lemma counterexampleWeight_three : counterexampleWeight 3 = 72 := rfl
@[simp, grind =] lemma counterexampleWeight_four : counterexampleWeight 4 = 72 := rfl

private lemma shareOn_coe_finset_nat_eq {F : Finset (Fin 5)} (hne : F.Nonempty)
    (g h : Fin 5 → ℕ) (q : ℕ) (hsum : ∑ x ∈ F, g x = q * F.card)
    (hh : ∀ x : Fin 5, h x = if x ∈ F then q else g x) :
    shareOn (F : Set (Fin 5)) (fun x ↦ (g x : ℝ≥0)) = fun x ↦ (h x : ℝ≥0) := by
  ext x
  rw [hh x]
  by_cases hx : x ∈ F
  · rw [shareOn_coe_finset_apply_of_mem _ hx, finsetWeight_def]
    simp only [hx, ↓reduceIte]
    have hcard_ne : (F.card : ℝ≥0) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
    have hsum_nn : ∑ y ∈ F, (g y : ℝ≥0) = (q : ℝ≥0) * (F.card : ℝ≥0) := by exact_mod_cast hsum
    rw [hsum_nn, mul_div_cancel_right₀ _ hcard_ne]
  · rw [shareOn_coe_finset_apply_of_notMem _ hx]
    simp only [hx, ↓reduceIte]

private lemma isSharingSet_of_walk {u v : Fin 5} (p : counterexampleTree.Walk u v)
    (F : Finset (Fin 5)) (hF : ∀ x : Fin 5, x ∈ F ↔ x ∈ p.support) :
    IsSharingSet counterexampleTree (F : Set (Fin 5)) := by
  have heq : (F : Set (Fin 5)) = {x | x ∈ p.support} := by
    ext x
    exact hF x
  rw [heq]
  exact isSharingSet_support p

/-- Applying the three sharing moves `S₁ = {2, 3}`, `S₂ = {1, 2, 4}`, and `S₃ = {0, 1, 2, 3}` to
`counterexampleWeight` produces weight `132` at vertex `3`. -/
theorem exists_applyMoves_counterexampleTree_eq_132 :
    ∃ ms : List (SharingMove counterexampleTree),
      applyMoves counterexampleTree ms counterexampleWeight 3 = 132 := by
  let p₁ : counterexampleTree.Walk 2 3 := .cons adj_23 .nil
  let p₂ : counterexampleTree.Walk 1 4 := .cons adj_12 (.cons adj_24 .nil)
  let p₃ : counterexampleTree.Walk 0 3 := walkFromZero 3
  let F₁ : Finset (Fin 5) := {2, 3}
  let F₂ : Finset (Fin 5) := {1, 2, 4}
  let F₃ : Finset (Fin 5) := {0, 1, 2, 3}
  let m₁ : SharingMove counterexampleTree :=
    ⟨(F₁ : Set (Fin 5)), isSharingSet_of_walk p₁ F₁ (by decide)⟩
  let m₂ : SharingMove counterexampleTree :=
    ⟨(F₂ : Set (Fin 5)), isSharingSet_of_walk p₂ F₂ (by decide)⟩
  let m₃ : SharingMove counterexampleTree :=
    ⟨(F₃ : Set (Fin 5)), isSharingSet_of_walk p₃ F₃ (by decide)⟩
  refine ⟨[m₁, m₂, m₃], ?_⟩
  let g₁ := vec5 300 0 108 108 72
  let g₂ := vec5 300 60 60 108 60
  let g₃ := vec5 132 132 132 132 60
  have hs1 : shareOn (F₁ : Set (Fin 5)) (fun x ↦ (counterexampleWeightNat x : ℝ≥0)) =
      fun x ↦ (g₁ x : ℝ≥0) :=
    shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat g₁ 108 (by decide) (by decide)
  have hs2 : shareOn (F₂ : Set (Fin 5)) (fun x ↦ (g₁ x : ℝ≥0)) = fun x ↦ (g₂ x : ℝ≥0) :=
    shareOn_coe_finset_nat_eq (by decide) g₁ g₂ 60 (by decide) (by decide)
  have hs3 : shareOn (F₃ : Set (Fin 5)) (fun x ↦ (g₂ x : ℝ≥0)) = fun x ↦ (g₃ x : ℝ≥0) :=
    shareOn_coe_finset_nat_eq (by decide) g₂ g₃ 132 (by decide) (by decide)
  rw [applyMoves_cons, applyMoves_cons, applyMoves_cons, applyMoves_nil]
  change shareOn (F₃ : Set (Fin 5))
    (shareOn (F₂ : Set (Fin 5)) (shareOn (F₁ : Set (Fin 5)) counterexampleWeight)) 3 = 132
  rw [counterexampleWeight_eq_nat, hs1, hs2, hs3]
  rfl

/-- On `counterexampleTree`, the maximum achievable weight at vertex `3` from
`counterexampleWeight` is at least `132`. -/
theorem le_maxWeight_counterexampleTree :
    (132 : ℝ) ≤ maxWeight counterexampleTree counterexampleWeight 3 := by
  obtain ⟨ms, hms⟩ := exists_applyMoves_counterexampleTree_eq_132
  have hreach : IsShareReachable counterexampleTree counterexampleWeight
      (applyMoves counterexampleTree ms counterexampleWeight) :=
    isShareReachable_def _ _ _ |>.mpr ⟨ms, rfl⟩
  have hle := le_maxWeight_of_isShareReachable_of_finite hreach 3
  rwa [hms, NNReal.coe_ofNat] at hle

/-- Extended nonnegative form of `le_maxWeight_counterexampleTree`:
`(132 : ℝ≥0∞) ≤ maxWeightENNReal counterexampleTree counterexampleWeight 3`. -/
theorem le_maxWeightENNReal_counterexampleTree :
    (132 : ℝ≥0∞) ≤ maxWeightENNReal counterexampleTree counterexampleWeight 3 := by
  obtain ⟨ms, hms⟩ := exists_applyMoves_counterexampleTree_eq_132
  have hreach : IsShareReachable counterexampleTree counterexampleWeight
      (applyMoves counterexampleTree ms counterexampleWeight) :=
    isShareReachable_def _ _ _ |>.mpr ⟨ms, rfl⟩
  have hle := le_maxWeightENNReal_of_isShareReachable hreach 3
  rwa [hms, ENNReal.coe_ofNat] at hle

/-! #### Sequence reduction and structural analysis of subset-free move sequences -/

private lemma exists_reduced_moves {V : Type*} (G : SimpleGraph V) (w : V → ℝ≥0)
    (ms : List (SharingMove G)) (hpw : ms.Pairwise (fun a b ↦ ¬(a.1 ⊆ b.1))) :
    ∃ ms' : List (SharingMove G),
      applyMoves G ms' w = applyMoves G ms w ∧
      ms'.Pairwise (fun a b ↦ ¬(a.1 ⊆ b.1)) ∧
      (∀ T ∈ ms', 2 ≤ T.1.ncard) ∧
      ms'.IsChain (fun a b ↦ ¬(b.1 ⊆ a.1)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ l : List (SharingMove G), l.length ≤ n →
      l.Pairwise (fun a b ↦ ¬(a.1 ⊆ b.1)) →
      ∃ ms' : List (SharingMove G),
        applyMoves G ms' w = applyMoves G l w ∧
        ms'.Pairwise (fun a b ↦ ¬(a.1 ⊆ b.1)) ∧
        (∀ T ∈ ms', 2 ≤ T.1.ncard) ∧
        ms'.IsChain (fun a b ↦ ¬(b.1 ⊆ a.1)) from
    h ms.length ms le_rfl hpw
  intro n
  induction n with
  | zero =>
    intro l hl _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst hnil
    exact ⟨[], rfl, List.Pairwise.nil, fun _ h ↦ False.elim (List.not_mem_nil h),
      List.IsChain.nil⟩
  | succ n ih =>
    intro l hl hpw_l
    by_cases hcard : ∃ T ∈ l, T.1.ncard < 2
    · obtain ⟨T, hTl, hT2⟩ := hcard
      have hpos := T.ncard_pos
      have hncard1 : T.1.ncard = 1 := by omega
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hncard1
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hTl
      have hlen : (l₁ ++ l₂).length ≤ n := by
        simp only [List.length_append, List.length_cons] at hl ⊢
        omega
      have hsub : (l₁ ++ l₂).Sublist (l₁ ++ T :: l₂) :=
        (List.sublist_cons_self T l₂).append_left l₁
      obtain ⟨ms', hms'_eq, hms'_pw, hms'_card, hms'_ch⟩ := ih (l₁ ++ l₂) hlen (hpw_l.sublist hsub)
      refine ⟨ms', ?_, hms'_pw, hms'_card, hms'_ch⟩
      rw [hms'_eq, applyMoves_append, applyMoves_append, applyMoves_cons, hx, shareOn_singleton]
    · push Not at hcard
      by_cases hch : l.IsChain (fun a b ↦ ¬(b.1 ⊆ a.1))
      · exact ⟨l, rfl, hpw_l, hcard, hch⟩
      · have hex : ∃ (l₁ : List (SharingMove G)) (a b : SharingMove G) (l₂ : List (SharingMove G)),
            l = l₁ ++ a :: b :: l₂ ∧ b.1 ⊆ a.1 := by
          clear ih hl hpw_l hcard
          induction l with
          | nil => exact False.elim (hch List.IsChain.nil)
          | cons a rest ih_l =>
            rcases rest with _ | ⟨b, l₂⟩
            · exact False.elim (hch (List.IsChain.singleton a))
            · by_cases hba : b.1 ⊆ a.1
              · exact ⟨[], a, b, l₂, rfl, hba⟩
              · have hnot : ¬ (b :: l₂).IsChain (fun x y ↦ ¬(y.1 ⊆ x.1)) :=
                  fun hc ↦ hch (List.IsChain.cons_cons hba hc)
                obtain ⟨l₁, c, d, l₃, heq, hcd⟩ := ih_l hnot
                exact ⟨a :: l₁, c, d, l₃, by simp [heq], hcd⟩
        obtain ⟨l₁, a, b, l₂, rfl, hba⟩ := hex
        let l' := l₁ ++ a :: l₂
        have hlen : l'.length ≤ n := by
          simp only [l', List.length_append, List.length_cons] at hl ⊢
          omega
        have hsub : l'.Sublist (l₁ ++ a :: b :: l₂) :=
          ((List.sublist_cons_self b l₂).cons_cons a).append_left l₁
        obtain ⟨ms', hms'_eq, hms'_pw, hms'_card, hms'_ch⟩ := ih l' hlen (hpw_l.sublist hsub)
        refine ⟨ms', ?_, hms'_pw, hms'_card, hms'_ch⟩
        rw [hms'_eq]
        simp only [l', applyMoves_append, applyMoves_cons, shareOn_subset_self a.finite hba]

private lemma exists_adj_mem_of_sharingMove (T : SharingMove counterexampleTree)
    (hcard : 2 ≤ T.1.ncard) {x : Fin 5} (hx : x ∈ T.1) :
    ∃ y ∈ T.1, counterexampleTree.Adj x y := by
  have hF_card : 2 ≤ T.finite.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card T.1 T.finite]
  obtain ⟨z, hzF, hzx⟩ := Finset.exists_mem_ne (s := T.finite.toFinset) (by omega) x
  have hz : z ∈ T.1 := T.finite.mem_toFinset.mp hzF
  obtain ⟨p⟩ := T.connected ⟨x, hx⟩ ⟨z, hz⟩
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Subtype.coe_ne_coe.mp hzx.symm)
  exact ⟨(p.snd).1, (p.snd).2, induce_adj.mp (p.adj_snd hnil)⟩

private def isValidMoveFinset (F : Finset (Fin 5)) : Bool :=
  decide (2 ≤ F.card) &&
  (!(0 ∈ F) || (1 ∈ F)) &&
  (!(3 ∈ F) || (2 ∈ F)) &&
  (!(4 ∈ F) || (2 ∈ F))

private lemma isValidMoveFinset_of_sharingMove (T : SharingMove counterexampleTree)
    (hcard : 2 ≤ T.1.ncard) :
    isValidMoveFinset T.finite.toFinset = true := by
  let F := T.finite.toFinset
  have hmem : ∀ x : Fin 5, x ∈ F ↔ x ∈ T.1 := fun x ↦ T.finite.mem_toFinset
  have hF_card : 2 ≤ F.card := by rwa [← Set.ncard_eq_toFinset_card T.1 T.finite]
  have h01 : (0 : Fin 5) ∈ F → (1 : Fin 5) ∈ F := fun h0 ↦ by
    obtain ⟨y, hyT, hadj⟩ := exists_adj_mem_of_sharingMove T hcard ((hmem 0).mp h0)
    have hy1 : y = 1 := (by decide : ∀ z : Fin 5, counterexampleTree.Adj 0 z → z = 1) y hadj
    subst hy1; exact (hmem 1).mpr hyT
  have h32 : (3 : Fin 5) ∈ F → (2 : Fin 5) ∈ F := fun h3 ↦ by
    obtain ⟨y, hyT, hadj⟩ := exists_adj_mem_of_sharingMove T hcard ((hmem 3).mp h3)
    have hy2 : y = 2 := (by decide : ∀ z : Fin 5, counterexampleTree.Adj 3 z → z = 2) y hadj
    subst hy2; exact (hmem 2).mpr hyT
  have h42 : (4 : Fin 5) ∈ F → (2 : Fin 5) ∈ F := fun h4 ↦ by
    obtain ⟨y, hyT, hadj⟩ := exists_adj_mem_of_sharingMove T hcard ((hmem 4).mp h4)
    have hy2 : y = 2 := (by decide : ∀ z : Fin 5, counterexampleTree.Adj 4 z → z = 2) y hadj
    subst hy2; exact (hmem 2).mpr hyT
  change isValidMoveFinset F = true
  unfold isValidMoveFinset
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine ⟨⟨⟨hF_card, ?_⟩, ?_⟩, ?_⟩ <;> tauto

private lemma mem_twelve_of_isValidMoveFinset {F : Finset (Fin 5)}
    (h : isValidMoveFinset F = true) :
    F = {0, 1} ∨ F = {1, 2} ∨ F = {2, 3} ∨ F = {2, 4} ∨
    F = {0, 1, 2} ∨ F = {1, 2, 3} ∨ F = {1, 2, 4} ∨ F = {2, 3, 4} ∨
    F = {0, 1, 2, 3} ∨ F = {0, 1, 2, 4} ∨ F = {1, 2, 3, 4} ∨ F = {0, 1, 2, 3, 4} := by
  revert F h
  decide

/-! #### $0$-feasibility verification on `counterexampleTree` -/

private def FeasibleNatCond (f : Fin 5 → ℕ) : Prop :=
  ∀ S : Finset (Fin 5), (0 : Fin 5) ∉ S →
    (∑ x ∈ S, f x) * (∏ x ∈ S, (counterexampleDist x + 1)) ≤
      (∑ x : Fin 5, f x) *
        ((∏ x ∈ S, (counterexampleDist x + 1)) - (∏ x ∈ S, counterexampleDist x))

private instance instDecidableFeasibleNatCond (f : Fin 5 → ℕ) : Decidable (FeasibleNatCond f) :=
  inferInstanceAs (Decidable (∀ _S : Finset (Fin 5), _))

private lemma isFeasible_of_feasibleNatCond (f : Fin 5 → ℕ) (hchk : FeasibleNatCond f) :
    IsFeasible counterexampleTree 0 (fun x ↦ (f x : ℝ≥0)) := by
  rw [isFeasible_iff_fintype]
  intro S
  by_cases h0 : (0 : Fin 5) ∈ S
  · rw [distProd_eq_zero_of_mem h0, sub_zero, mul_one]
    exact_mod_cast finsetWeight_subset (Finset.subset_univ S)
  · have hball := hchk S h0
    have hprod_le : (∏ x ∈ S, counterexampleDist x) ≤ ∏ x ∈ S, (counterexampleDist x + 1) :=
      Finset.prod_le_prod fun _ _ ↦ Nat.le_succ _
    have hreal : (∑ x ∈ S, (f x : ℝ)) * (∏ x ∈ S, ((counterexampleDist x : ℝ) + 1)) ≤
        (∑ x : Fin 5, (f x : ℝ)) *
          ((∏ x ∈ S, ((counterexampleDist x : ℝ) + 1)) - ∏ x ∈ S, (counterexampleDist x : ℝ)) := by
      have hcast : (((∏ x ∈ S, (counterexampleDist x + 1)) -
          (∏ x ∈ S, counterexampleDist x) : ℕ) : ℝ) =
          (∏ x ∈ S, ((counterexampleDist x : ℝ) + 1)) - ∏ x ∈ S, (counterexampleDist x : ℝ) := by
        rw [Nat.cast_sub hprod_le]
        push_cast
        rfl
      have h1 : (((∑ x ∈ S, f x) * (∏ x ∈ S, (counterexampleDist x + 1)) : ℕ) : ℝ) ≤
          (((∑ x : Fin 5, f x) *
            ((∏ x ∈ S, (counterexampleDist x + 1)) - (∏ x ∈ S, counterexampleDist x)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hball
      rw [Nat.cast_mul, Nat.cast_mul, hcast] at h1
      simpa using h1
    have hden_pos : (0 : ℝ) < ∏ x ∈ S, ((counterexampleDist x : ℝ) + 1) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    rw [Connected.distProd_eq connected_counterexampleTree 0 S]
    have hprod_eq : (∏ x ∈ S, (counterexampleTree.dist 0 x : ℝ) /
        ((counterexampleTree.dist 0 x : ℝ) + 1)) =
        (∏ x ∈ S, (counterexampleDist x : ℝ)) /
          (∏ x ∈ S, ((counterexampleDist x : ℝ) + 1)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [dist_counterexampleTree_zero x]
    rw [hprod_eq, coe_finsetWeight, coe_finsetWeight]
    push_cast
    have hsub_div : 1 - (∏ x ∈ S, (counterexampleDist x : ℝ)) /
        (∏ x ∈ S, ((counterexampleDist x : ℝ) + 1)) =
        ((∏ x ∈ S, ((counterexampleDist x : ℝ) + 1)) - ∏ x ∈ S, (counterexampleDist x : ℝ)) /
          (∏ x ∈ S, ((counterexampleDist x : ℝ) + 1)) :=
      one_sub_div hden_pos.ne'
    rw [hsub_div, ← mul_div_assoc, le_div_iff₀ hden_pos]
    exact hreal

private lemma applyMoves_nat_le_of_feasibleNatCond (f : Fin 5 → ℕ)
    (hchk : FeasibleNatCond f) (rest : List (SharingMove counterexampleTree)) :
    (applyMoves counterexampleTree rest (fun x ↦ (f x : ℝ≥0)) 3 : ℝ) ≤
      (∑ x : Fin 5, (f x : ℝ)) / 4 := by
  let u : Fin 5 → ℝ≥0 := fun x ↦ (f x : ℝ≥0)
  have hfeas₀ : IsFeasible counterexampleTree 0 u := isFeasible_of_feasibleNatCond f hchk
  have hreach : IsShareReachable counterexampleTree u (applyMoves counterexampleTree rest u) :=
    isShareReachable_def _ _ _ |>.mpr ⟨rest, rfl⟩
  have hfeas : IsFeasible counterexampleTree 0 (applyMoves counterexampleTree rest u) :=
    hfeas₀.of_isShareReachable connected_counterexampleTree hreach
  have htot : totalWeightENNReal (applyMoves counterexampleTree rest u) =
      (finsetWeight u Finset.univ : ℝ≥0∞) := by
    rw [totalWeightENNReal_applyMoves, totalWeightENNReal_fintype]
  have htot_ne : totalWeightENNReal (applyMoves counterexampleTree rest u) ≠ ⊤ := by
    rw [htot]
    exact ENNReal.coe_ne_top
  have hb := hfeas.apply_le_div_dist_add_one connected_counterexampleTree htot_ne 3
  rw [htot, ENNReal.coe_toReal, coe_finsetWeight, dist_counterexampleTree_zero_three] at hb
  norm_num at hb
  simpa [u] using hb

private lemma applyMoves_shift64_le_131 (g f : Fin 5 → ℕ)
    (hgf : ∀ x : Fin 5, g x = f x + 64) (hsum : ∑ x : Fin 5, f x = 268)
    (hchk : FeasibleNatCond f) (rest : List (SharingMove counterexampleTree)) :
    applyMoves counterexampleTree rest (fun x ↦ (g x : ℝ≥0)) 3 ≤ 131 := by
  have hfun : (fun x : Fin 5 ↦ (g x : ℝ≥0)) = (fun x ↦ (f x : ℝ≥0)) + fun _ ↦ 64 := by
    ext x
    simp only [Pi.add_apply]
    exact_mod_cast hgf x
  rw [hfun, applyMoves_add, Pi.add_apply, applyMoves_const]
  have hb := applyMoves_nat_le_of_feasibleNatCond f hchk rest
  have hsum_r : ∑ x : Fin 5, (f x : ℝ) = 268 := by exact_mod_cast hsum
  rw [hsum_r] at hb
  have hb67 : (applyMoves counterexampleTree rest (fun x ↦ (f x : ℝ≥0)) 3 : ℝ) ≤ 67 := by
    linarith
  have hle67 : applyMoves counterexampleTree rest (fun x ↦ (f x : ℝ≥0)) 3 ≤ 67 := by
    exact_mod_cast hb67
  calc applyMoves counterexampleTree rest (fun x ↦ (f x : ℝ≥0)) 3 + 64
      ≤ 67 + 64 := by gcongr
    _ = 131 := by norm_num

private lemma applyMoves_eq_on_compl_four (rest : List (SharingMove counterexampleTree))
    (hnot4 : ∀ T ∈ rest, (4 : Fin 5) ∉ T.1) {u₁ u₂ : Fin 5 → ℝ≥0}
    (heq : ∀ x : Fin 5, x ≠ 4 → u₁ x = u₂ x) :
    ∀ x : Fin 5, x ≠ 4 →
      applyMoves counterexampleTree rest u₁ x = applyMoves counterexampleTree rest u₂ x := by
  induction rest generalizing u₁ u₂ with
  | nil => exact heq
  | cons T rest ih =>
    have hT4 : (4 : Fin 5) ∉ T.1 := hnot4 T List.mem_cons_self
    have hstep : ∀ x : Fin 5, x ≠ 4 → shareOn T.1 u₁ x = shareOn T.1 u₂ x := by
      intro x hx4
      by_cases hxT : x ∈ T.1
      · rw [shareOn_apply_of_mem T.finite u₁ hxT, shareOn_apply_of_mem T.finite u₂ hxT]
        congr 1
        refine Finset.sum_congr rfl fun y hy ↦ heq y ?_
        rintro rfl
        exact hT4 (T.finite.mem_toFinset.mp hy)
      · rw [shareOn_apply_of_notMem u₁ hxT, shareOn_apply_of_notMem u₂ hxT]
        exact heq x hx4
    simpa only [applyMoves_cons] using
      ih (fun T' hT' ↦ hnot4 T' (List.mem_cons_of_mem T hT')) hstep

private lemma applyMoves_le_96_on_branch (rest : List (SharingMove counterexampleTree))
    (hsub : ∀ T ∈ rest,
      T.finite.toFinset = {0, 1} ∨ T.finite.toFinset ⊆ ({2, 3, 4} : Finset (Fin 5)))
    {u : Fin 5 → ℝ≥0} (hu : ∀ x ∈ ({2, 3, 4} : Finset (Fin 5)), u x ≤ 96) :
    ∀ x ∈ ({2, 3, 4} : Finset (Fin 5)), applyMoves counterexampleTree rest u x ≤ 96 := by
  induction rest generalizing u with
  | nil => exact hu
  | cons T rest ih =>
    have hFT : (T.finite.toFinset : Set (Fin 5)) = T.1 := T.finite.coe_toFinset
    have hstep : ∀ x ∈ ({2, 3, 4} : Finset (Fin 5)), shareOn T.1 u x ≤ 96 := by
      rw [← hFT]
      rcases hsub T List.mem_cons_self with hF01 | hF234
      · intro x hx
        have hxnot : x ∉ T.finite.toFinset := by
          rw [hF01]
          revert x hx
          decide
        rw [shareOn_coe_finset_apply_of_notMem u hxnot]
        exact hu x hx
      · intro x hx
        by_cases hxF : x ∈ T.finite.toFinset
        · rw [shareOn_coe_finset_apply_of_mem u hxF, finsetWeight_def]
          have hpos : (0 : ℝ≥0) < (T.finite.toFinset.card : ℝ≥0) := by
            exact_mod_cast Finset.card_pos.mpr ⟨x, hxF⟩
          rw [div_le_iff₀ hpos]
          calc ∑ y ∈ T.finite.toFinset, u y
              ≤ ∑ _y ∈ T.finite.toFinset, (96 : ℝ≥0) :=
                Finset.sum_le_sum fun y hy ↦ hu y (hF234 hy)
            _ = 96 * (T.finite.toFinset.card : ℝ≥0) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        · rw [shareOn_coe_finset_apply_of_notMem u hxF]
          exact hu x hx
    simpa only [applyMoves_cons] using
      ih (fun T' hT' ↦ hsub T' (List.mem_cons_of_mem T hT')) hstep

private lemma case_first_shift64 {F₁ : Finset (Fin 5)}
    (hF₁ : F₁ = {0, 1} ∨ F₁ = {1, 2} ∨ F₁ = {0, 1, 2} ∨ F₁ = {1, 2, 3} ∨
      F₁ = {1, 2, 4} ∨ F₁ = {0, 1, 2, 3} ∨ F₁ = {0, 1, 2, 4} ∨ F₁ = {1, 2, 3, 4})
    (rest : List (SharingMove counterexampleTree)) :
    applyMoves counterexampleTree rest
      (shareOn (F₁ : Set (Fin 5)) counterexampleWeight) 3 ≤ 131 := by
  rw [counterexampleWeight_eq_nat]
  rcases hF₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 150 150 144 72 72) 150 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 150 150 144 72 72) (vec5 86 86 80 8 8)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 300 72 72 72 72) 72 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 300 72 72 72 72) (vec5 236 8 8 8 8)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 148 148 148 72 72) 148 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 148 148 148 72 72) (vec5 84 84 84 8 8)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 300 72 72 72 72) 72 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 300 72 72 72 72) (vec5 236 8 8 8 8)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 300 72 72 72 72) 72 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 300 72 72 72 72) (vec5 236 8 8 8 8)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 129 129 129 129 72) 129 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 129 129 129 129 72) (vec5 65 65 65 65 8)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 129 129 129 72 129) 129 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 129 129 129 72 129) (vec5 65 65 65 8 65)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
      (vec5 300 72 72 72 72) 72 (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 300 72 72 72 72) (vec5 236 8 8 8 8)
      (by decide) (by decide) (by decide) rest

private lemma case_second_after_234 {F₂ : Finset (Fin 5)}
    (hF₂ : F₂ = {0, 1} ∨ F₂ = {0, 1, 2} ∨ F₂ = {1, 2, 3} ∨
      F₂ = {1, 2, 4} ∨ F₂ = {0, 1, 2, 3} ∨ F₂ = {0, 1, 2, 4})
    (rest : List (SharingMove counterexampleTree)) :
    applyMoves counterexampleTree rest
      (shareOn (F₂ : Set (Fin 5)) (fun x ↦ ((vec5 300 0 96 96 96) x : ℝ≥0))) 3 ≤ 131 := by
  let g₁ := vec5 300 0 96 96 96
  rcases hF₂ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [shareOn_coe_finset_nat_eq (by decide) g₁ (vec5 150 150 96 96 96) 150
      (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 150 150 96 96 96) (vec5 86 86 32 32 32)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) g₁ (vec5 132 132 132 96 96) 132
      (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 132 132 132 96 96) (vec5 68 68 68 32 32)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) g₁ (vec5 300 64 64 64 96) 64
      (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 300 64 64 64 96) (vec5 236 0 0 0 32)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) g₁ (vec5 300 64 64 96 64) 64
      (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 300 64 64 96 64) (vec5 236 0 0 32 0)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) g₁ (vec5 123 123 123 123 96) 123
      (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 123 123 123 123 96) (vec5 59 59 59 59 32)
      (by decide) (by decide) (by decide) rest
  · rw [shareOn_coe_finset_nat_eq (by decide) g₁ (vec5 123 123 123 96 123) 123
      (by decide) (by decide)]
    exact applyMoves_shift64_le_131 (vec5 123 123 123 96 123) (vec5 59 59 59 32 59)
      (by decide) (by decide) (by decide) rest

private lemma case_first_234 (T₁ : SharingMove counterexampleTree)
    (rest : List (SharingMove counterexampleTree))
    (hF₁_coe : (T₁.finite.toFinset : Set (Fin 5)) = T₁.1)
    (h234 : T₁.finite.toFinset = {2, 3, 4})
    (hpw_cons : (∀ a' ∈ rest, ¬(T₁.1 ⊆ a'.1)) ∧
      rest.Pairwise (fun a b ↦ ¬(a.1 ⊆ b.1)))
    (hcard : ∀ T ∈ T₁ :: rest, 2 ≤ T.1.ncard)
    (hch : (T₁ :: rest).IsChain (fun a b ↦ ¬(b.1 ⊆ a.1))) :
    applyMoves counterexampleTree rest
      (shareOn (T₁.finite.toFinset : Set (Fin 5)) counterexampleWeight) 3 ≤ 131 := by
  rw [h234, counterexampleWeight_eq_nat, shareOn_coe_finset_nat_eq (by decide)
    counterexampleWeightNat (vec5 300 0 96 96 96) 96 (by decide) (by decide)]
  match rest with
  | [] =>
    rw [applyMoves_nil]
    change (96 : ℝ≥0) ≤ 131
    norm_num
  | T₂ :: rest₂ =>
    rw [applyMoves_cons]
    have hF₂_coe : (T₂.finite.toFinset : Set (Fin 5)) = T₂.1 := T₂.finite.coe_toFinset
    rw [← hF₂_coe]
    have hv₂ := isValidMoveFinset_of_sharingMove T₂
      (hcard T₂ (List.mem_cons_of_mem T₁ List.mem_cons_self))
    have hnot_sub₁₂ : ¬ (({2, 3, 4} : Finset (Fin 5)) ⊆ T₂.finite.toFinset) := by
      intro hsub
      exact hpw_cons.1 T₂ List.mem_cons_self (by
        rw [← hF₁_coe, h234, ← hF₂_coe]
        exact Finset.coe_subset.mpr hsub)
    have hnot_sub₂₁ : ¬ (T₂.finite.toFinset ⊆ ({2, 3, 4} : Finset (Fin 5))) := by
      intro hsub
      have hch12 : ¬ (T₂.1 ⊆ T₁.1) := (List.isChain_cons_cons.mp hch).1
      exact hch12 (by
        rw [← hF₁_coe, h234, ← hF₂_coe]
        exact Finset.coe_subset.mpr hsub)
    have hseven : T₂.finite.toFinset = {0, 1} ∨ T₂.finite.toFinset = {1, 2} ∨
        T₂.finite.toFinset = {0, 1, 2} ∨ T₂.finite.toFinset = {1, 2, 3} ∨
        T₂.finite.toFinset = {1, 2, 4} ∨ T₂.finite.toFinset = {0, 1, 2, 3} ∨
        T₂.finite.toFinset = {0, 1, 2, 4} := by
      revert hv₂ hnot_sub₁₂ hnot_sub₂₁
      generalize T₂.finite.toFinset = F₂
      revert F₂
      decide
    rcases hseven with h01 | h12 | h012 | h123 | h124 | h0123 | h0124
    · exact case_second_after_234 (Or.inl h01) rest₂
    · -- Case C: `F₁ = {2, 3, 4}` and `F₂ = {1, 2}`
      let g₂ := vec5 300 48 48 96 96
      rw [h12, shareOn_coe_finset_nat_eq (by decide) (vec5 300 0 96 96 96) g₂ 48
        (by decide) (by decide)]
      have hpw₂ := (List.pairwise_cons.mp hpw_cons.2).1
      have hrest₂_sub : ∀ T ∈ rest₂,
          T.finite.toFinset = {0, 1} ∨
            T.finite.toFinset ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
        intro T hT
        have hns : ¬ (({1, 2} : Finset (Fin 5)) ⊆ T.finite.toFinset) := by
          intro hsub
          exact hpw₂ T hT (by
            rw [← hF₂_coe, h12, ← T.finite.coe_toFinset]
            exact Finset.coe_subset.mpr hsub)
        have hvT := isValidMoveFinset_of_sharingMove T
          (hcard T (List.mem_cons_of_mem T₁ (List.mem_cons_of_mem T₂ hT)))
        revert hns hvT
        generalize T.finite.toFinset = F
        revert F
        decide
      have hg₂_le : ∀ x ∈ ({2, 3, 4} : Finset (Fin 5)), (g₂ x : ℝ≥0) ≤ 96 := by
        intro x hx
        have hnat : g₂ x ≤ 96 := by revert x hx; decide
        exact_mod_cast hnat
      have h96 := applyMoves_le_96_on_branch rest₂ hrest₂_sub hg₂_le 3 (by decide)
      exact h96.trans (by norm_num)
    · exact case_second_after_234 (Or.inr (Or.inl h012)) rest₂
    · exact case_second_after_234 (Or.inr (Or.inr (Or.inl h123))) rest₂
    · exact case_second_after_234 (Or.inr (Or.inr (Or.inr (Or.inl h124)))) rest₂
    · exact case_second_after_234 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0123))))) rest₂
    · exact case_second_after_234 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0124))))) rest₂

private lemma reduced_moves_le_131 (ms' : List (SharingMove counterexampleTree))
    (hpw : ms'.Pairwise (fun a b ↦ ¬(a.1 ⊆ b.1)))
    (hcard : ∀ T ∈ ms', 2 ≤ T.1.ncard)
    (hch : ms'.IsChain (fun a b ↦ ¬(b.1 ⊆ a.1))) :
    applyMoves counterexampleTree ms' counterexampleWeight 3 ≤ 131 := by
  match ms' with
  | [] =>
    rw [applyMoves_nil, counterexampleWeight_three]
    norm_num
  | T₁ :: rest =>
    rw [applyMoves_cons]
    have hF₁_coe : (T₁.finite.toFinset : Set (Fin 5)) = T₁.1 := T₁.finite.coe_toFinset
    rw [← hF₁_coe]
    have hpw_cons := List.pairwise_cons.mp hpw
    have hvalid₁ := isValidMoveFinset_of_sharingMove T₁ (hcard T₁ List.mem_cons_self)
    rcases mem_twelve_of_isValidMoveFinset hvalid₁ with
        h1 | h2 | h23 | h24 | h3 | h4 | h5 | h234 | h6 | h7 | h8 | h9
    · exact case_first_shift64 (Or.inl h1) rest
    · exact case_first_shift64 (Or.inr (Or.inl h2)) rest
    · -- Case A: `F₁ = {2, 3}`, so `3 ∉ T.1` for all `T ∈ rest`
      rw [h23]
      have hnot3 : ∀ T ∈ rest, (3 : Fin 5) ∉ T.1 := by
        intro T hT h3T
        have hns : ¬ (({2, 3} : Finset (Fin 5)) ⊆ T.finite.toFinset) := by
          intro hsub
          exact hpw_cons.1 T hT (by
            rw [← hF₁_coe, h23, ← T.finite.coe_toFinset]
            exact Finset.coe_subset.mpr hsub)
        have hvT := isValidMoveFinset_of_sharingMove T (hcard T (List.mem_cons_of_mem T₁ hT))
        have h3F : (3 : Fin 5) ∈ T.finite.toFinset := T.finite.mem_toFinset.mpr h3T
        revert hns hvT h3F
        generalize T.finite.toFinset = F
        revert F
        decide
      rw [applyMoves_apply_of_forall_notMem _ hnot3, counterexampleWeight_eq_nat,
        shareOn_coe_finset_nat_eq (by decide) counterexampleWeightNat
          (vec5 300 0 108 108 72) 108 (by decide) (by decide)]
      change (108 : ℝ≥0) ≤ 131
      norm_num
    · -- Case B: `F₁ = {2, 4}`, so `4 ∉ T.1` for all `T ∈ rest`; compare with `(300, 0, 108, 72, 0)`
      rw [h24]
      have hnot4 : ∀ T ∈ rest, (4 : Fin 5) ∉ T.1 := by
        intro T hT h4T
        have hns : ¬ (({2, 4} : Finset (Fin 5)) ⊆ T.finite.toFinset) := by
          intro hsub
          exact hpw_cons.1 T hT (by
            rw [← hF₁_coe, h24, ← T.finite.coe_toFinset]
            exact Finset.coe_subset.mpr hsub)
        have hvT := isValidMoveFinset_of_sharingMove T (hcard T (List.mem_cons_of_mem T₁ hT))
        have h4F : (4 : Fin 5) ∈ T.finite.toFinset := T.finite.mem_toFinset.mpr h4T
        revert hns hvT h4F
        generalize T.finite.toFinset = F
        revert F
        decide
      let g₁ := vec5 300 0 108 72 108
      let f₀ := vec5 300 0 108 72 0
      rw [counterexampleWeight_eq_nat, shareOn_coe_finset_nat_eq (by decide)
        counterexampleWeightNat g₁ 108 (by decide) (by decide)]
      have heq3 := applyMoves_eq_on_compl_four rest hnot4
        (u₁ := fun x ↦ (g₁ x : ℝ≥0)) (u₂ := fun x ↦ (f₀ x : ℝ≥0))
        (fun x hx ↦ congr_arg Nat.cast ((by decide : ∀ y : Fin 5, y ≠ 4 → g₁ y = f₀ y) x hx))
        3 (by decide)
      rw [heq3]
      have hb := applyMoves_nat_le_of_feasibleNatCond f₀ (by decide) rest
      have hsum_f₀ : ∑ x : Fin 5, (f₀ x : ℝ) = 480 := by
        have hnat : ∑ x : Fin 5, f₀ x = 480 := by decide
        exact_mod_cast hnat
      rw [hsum_f₀] at hb
      have hb120 : (applyMoves counterexampleTree rest (fun x ↦ (f₀ x : ℝ≥0)) 3 : ℝ) ≤ 131 := by
        linarith
      exact_mod_cast hb120
    · exact case_first_shift64 (Or.inr (Or.inr (Or.inl h3))) rest
    · exact case_first_shift64 (Or.inr (Or.inr (Or.inr (Or.inl h4)))) rest
    · exact case_first_shift64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) rest
    · exact case_first_234 T₁ rest hF₁_coe h234 hpw_cons hcard hch
    · exact case_first_shift64
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))) rest
    · exact case_first_shift64
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))) rest
    · exact case_first_shift64
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))))) rest
    · -- `F₁ = {0, 1, 2, 3, 4}`, making the distribution constant `588 / 5 ≤ 131`
      have huniv : T₁.finite.toFinset = Finset.univ := by
        rw [h9]
        decide
      rw [huniv]
      have hconst : shareOn ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) counterexampleWeight =
          fun _ ↦ (588 / 5 : ℝ≥0) := by
        ext x
        rw [shareOn_coe_finset_apply_of_mem _ (Finset.mem_univ x), Finset.card_univ,
          Fintype.card_fin]
        have hfw : finsetWeight counterexampleWeight Finset.univ = 588 := by
          rw [finsetWeight_def, counterexampleWeight_eq_nat]
          dsimp only
          have hsum : ∑ y : Fin 5, counterexampleWeightNat y = 588 := by decide
          exact_mod_cast hsum
        rw [hfw]
        norm_num
      rw [hconst, applyMoves_const, ← NNReal.coe_le_coe]
      norm_num

/-- Every sharing-move sequence `ms` on `counterexampleTree` in which no earlier move is a subset
of a later move (`∀ i < j, ¬((ms.get i).1 ⊆ (ms.get j).1)`) produces weight at most `131` at
vertex `3` starting from `counterexampleWeight`. -/
theorem applyMoves_counterexampleTree_le_of_forall_not_subset
    {ms : List (SharingMove counterexampleTree)}
    (h : ∀ i j : Fin ms.length, i < j → ¬((ms.get i).1 ⊆ (ms.get j).1)) :
    (applyMoves counterexampleTree ms counterexampleWeight 3 : ℝ) ≤ 131 := by
  have hpw : ms.Pairwise (fun a b ↦ ¬(a.1 ⊆ b.1)) := List.pairwise_iff_get.mpr h
  obtain ⟨ms', hms'_eq, hms'_pw, hms'_card, hms'_ch⟩ :=
    exists_reduced_moves counterexampleTree counterexampleWeight ms hpw
  rw [← hms'_eq]
  exact_mod_cast reduced_moves_le_131 ms' hms'_pw hms'_card hms'_ch

/-- No sharing-move sequence `ms` on `counterexampleTree` without forward subset containment can be
`(counterexampleWeight, 3)`-optimal. -/
theorem not_isOptimalSeq_counterexampleTree_of_forall_not_subset
    {ms : List (SharingMove counterexampleTree)}
    (h : ∀ i j : Fin ms.length, i < j → ¬((ms.get i).1 ⊆ (ms.get j).1)) :
    ¬ IsOptimalSeq counterexampleTree counterexampleWeight 3 ms := by
  rw [isOptimalSeq_iff_apply_eq_maxWeight_of_finite]
  have h131 := applyMoves_counterexampleTree_le_of_forall_not_subset h
  have h132 := le_maxWeight_counterexampleTree
  linarith

/-- On `counterexampleTree` with initial distribution `counterexampleWeight` and target vertex `3`,
every `(counterexampleWeight, 3)`-optimal sequence contains two indices `i < j` such that
`(ms.get i).1 ⊆ (ms.get j).1`. -/
theorem forall_isOptimalSeq_counterexampleTree_exists_subset
    {ms : List (SharingMove counterexampleTree)}
    (hopt : IsOptimalSeq counterexampleTree counterexampleWeight 3 ms) :
    ∃ i j : Fin ms.length, i < j ∧ (ms.get i).1 ⊆ (ms.get j).1 := by
  by_contra! hno
  exact not_isOptimalSeq_counterexampleTree_of_forall_not_subset hno hopt

/-- Existential counterexample theorem: there exist a finite tree `G`, an initial weight
distribution `w : V → ℝ≥0`, and a target vertex `v : V` such that every `(w, v)`-optimal sequence
of sharing moves contains indices `i < j` with `(ms.get i).1 ⊆ (ms.get j).1`. -/
theorem exists_isTree_forall_isOptimalSeq_exists_subset :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : V → ℝ≥0) (v : V),
      G.IsTree ∧
        ∀ ms : List (SharingMove G), IsOptimalSeq G w v ms →
          ∃ i j : Fin ms.length, i < j ∧ (ms.get i).1 ⊆ (ms.get j).1 :=
  ⟨Fin 5, inferInstance, counterexampleTree, counterexampleWeight, 3, isTree_counterexampleTree,
    fun _ hopt ↦ forall_isOptimalSeq_counterexampleTree_exists_subset hopt⟩

end CounterexampleTree

/-! ### 3. Quasi-Edge-Sharing Moves and Convex-Hull Equivalence -/

section QuasiEdgeSharing

variable {V : Type*}

/-- Single quasi-edge-sharing step on `G`: across an edge `G.Adj x y` with `w x ≤ w y`, an amount
`s : ℝ` with `0 ≤ s ≤ (w y - w x) / 2` is transferred from `y` to `x`, leaving weights at all
other vertices unchanged. -/
def IsQuasiEdgeSharingStep (G : SimpleGraph V) (w w' : V → ℝ≥0) : Prop :=
  ∃ (x y : V) (s : ℝ), G.Adj x y ∧ w x ≤ w y ∧ 0 ≤ s ∧ s ≤ ((w y : ℝ) - (w x : ℝ)) / 2 ∧
    (w' x : ℝ) = (w x : ℝ) + s ∧ (w' y : ℝ) = (w y : ℝ) - s ∧
    ∀ z : V, z ≠ x → z ≠ y → w' z = w z

lemma isQuasiEdgeSharingStep_def (G : SimpleGraph V) (w w' : V → ℝ≥0) :
    IsQuasiEdgeSharingStep G w w' ↔
      ∃ (x y : V) (s : ℝ), G.Adj x y ∧ w x ≤ w y ∧ 0 ≤ s ∧ s ≤ ((w y : ℝ) - (w x : ℝ)) / 2 ∧
        (w' x : ℝ) = (w x : ℝ) + s ∧ (w' y : ℝ) = (w y : ℝ) - s ∧
        ∀ z : V, z ≠ x → z ≠ y → w' z = w z := Iff.rfl

@[grind =]
lemma isQuasiEdgeSharingStep_iff {G : SimpleGraph V} {w w' : V → ℝ≥0} :
    IsQuasiEdgeSharingStep G w w' ↔
      ∃ (x y : V) (s : ℝ), G.Adj x y ∧ w x ≤ w y ∧ 0 ≤ s ∧ s ≤ ((w y : ℝ) - (w x : ℝ)) / 2 ∧
        (w' x : ℝ) = (w x : ℝ) + s ∧ (w' y : ℝ) = (w y : ℝ) - s ∧
        ∀ z : V, z ≠ x → z ≠ y → w' z = w z := Iff.rfl

/-- Every edge-sharing step is a quasi-edge-sharing step (attained at `s = (w y - w x) / 2` after
ordering the endpoints by `w x ≤ w y`). -/
theorem IsEdgeSharingStep.isQuasiEdgeSharingStep {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsEdgeSharingStep G w w') : IsQuasiEdgeSharingStep G w w' := by
  rw [isEdgeSharingStep_def] at h
  rcases h with ⟨a, b, hadj, rfl⟩
  have aux : ∀ x y : V, G.Adj x y → w x ≤ w y → IsQuasiEdgeSharingStep G w (shareOn {x, y} w) := by
    intro x y hxy hle
    have hle_r : (w x : ℝ) ≤ (w y : ℝ) := by exact_mod_cast hle
    refine ⟨x, y, ((w y : ℝ) - (w x : ℝ)) / 2, hxy, hle, by linarith, le_rfl, ?_, ?_, ?_⟩
    · rw [shareOn_pair_left hxy.ne]
      push_cast
      ring
    · rw [shareOn_pair_right hxy.ne]
      push_cast
      ring
    · exact fun z hzx hzy ↦ shareOn_pair_of_ne hzx hzy w
  rcases le_total (w a) (w b) with hab | hba
  · exact aux a b hadj hab
  · rw [shareOn_pair_comm]
    exact aux b a hadj.symm hba

/-- Quasi-edge-reachability: `w'` is reachable from `w` via a finite sequence of quasi-edge-sharing
moves on `G`. -/
def IsQuasiEdgeReachable (G : SimpleGraph V) (w w' : V → ℝ≥0) : Prop :=
  Relation.ReflTransGen (IsQuasiEdgeSharingStep G) w w'

lemma isQuasiEdgeReachable_def (G : SimpleGraph V) (w w' : V → ℝ≥0) :
    IsQuasiEdgeReachable G w w' ↔ Relation.ReflTransGen (IsQuasiEdgeSharingStep G) w w' := Iff.rfl

@[refl]
lemma IsQuasiEdgeReachable.refl {G : SimpleGraph V} (w : V → ℝ≥0) :
    IsQuasiEdgeReachable G w w := Relation.ReflTransGen.refl

@[simp]
lemma IsQuasiEdgeReachable.rfl {G : SimpleGraph V} {w : V → ℝ≥0} :
    IsQuasiEdgeReachable G w w := Relation.ReflTransGen.refl

lemma IsQuasiEdgeReachable.trans {G : SimpleGraph V} {w₁ w₂ w₃ : V → ℝ≥0}
    (h₁ : IsQuasiEdgeReachable G w₁ w₂) (h₂ : IsQuasiEdgeReachable G w₂ w₃) :
    IsQuasiEdgeReachable G w₁ w₃ := Relation.ReflTransGen.trans h₁ h₂

lemma IsQuasiEdgeSharingStep.isQuasiEdgeReachable {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsQuasiEdgeSharingStep G w w') : IsQuasiEdgeReachable G w w' :=
  Relation.ReflTransGen.single h

/-- Every edge-share-reachable weight distribution is quasi-edge-reachable. -/
theorem IsEdgeShareReachable.isQuasiEdgeReachable {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsEdgeShareReachable G w w') : IsQuasiEdgeReachable G w w' := by
  rw [isEdgeShareReachable_def] at h
  induction h with
  | refl => exact IsQuasiEdgeReachable.refl w
  | tail _ hstep ih => exact ih.trans hstep.isQuasiEdgeSharingStep.isQuasiEdgeReachable

/-- The set of all weight distributions on `G` that are quasi-edge-reachable from `w`. -/
def quasiEdgeReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) : Set (V → ℝ≥0) :=
  { w' | IsQuasiEdgeReachable G w w' }

lemma quasiEdgeReachableSet_def (G : SimpleGraph V) (w : V → ℝ≥0) :
    quasiEdgeReachableSet G w = { w' | IsQuasiEdgeReachable G w w' } := rfl

@[simp, grind =]
lemma mem_quasiEdgeReachableSet_iff {G : SimpleGraph V} {w w' : V → ℝ≥0} :
    w' ∈ quasiEdgeReachableSet G w ↔ IsQuasiEdgeReachable G w w' := Iff.rfl

lemma self_mem_quasiEdgeReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) :
    w ∈ quasiEdgeReachableSet G w := IsQuasiEdgeReachable.refl w

lemma quasiEdgeReachableSet_nonempty (G : SimpleGraph V) (w : V → ℝ≥0) :
    (quasiEdgeReachableSet G w).Nonempty := ⟨w, self_mem_quasiEdgeReachableSet G w⟩

/-- `edgeShareReachableSet G w` is a subset of `quasiEdgeReachableSet G w`. -/
theorem edgeShareReachableSet_subset_quasiEdgeReachableSet (G : SimpleGraph V) (w : V → ℝ≥0) :
    edgeShareReachableSet G w ⊆ quasiEdgeReachableSet G w :=
  fun _ h ↦ (mem_edgeShareReachableSet_iff.mp h).isQuasiEdgeReachable

lemma IsQuasiEdgeReachable.quasiEdgeReachableSet_subset {G : SimpleGraph V} {w₁ w₂ : V → ℝ≥0}
    (h : IsQuasiEdgeReachable G w₁ w₂) :
    quasiEdgeReachableSet G w₂ ⊆ quasiEdgeReachableSet G w₁ :=
  fun _ hw ↦ h.trans hw

private lemma exists_edge_convex_step {G : SimpleGraph V} {u w' : V → ℝ≥0}
    (hstep : IsQuasiEdgeSharingStep G u w') :
    ∃ (x y : V) (a b : ℝ≥0), G.Adj x y ∧ a + b = 1 ∧
      w' = a • u + b • shareOn {x, y} u := by
  rcases hstep with ⟨x, y, s, hadj, hle, hs0, hs_upper, hwx, hwy, hwz⟩
  by_cases heq : (u y : ℝ) = (u x : ℝ)
  · have hs_eq0 : s = 0 := by linarith
    refine ⟨x, y, 1, 0, hadj, by norm_num, ?_⟩
    ext z
    simp only [one_smul, zero_smul, add_zero]
    by_cases hzx : z = x
    · subst hzx
      linarith
    · by_cases hzy : z = y
      · subst hzy
        linarith
      · rw [hwz z hzx hzy]
  · have hle_r : (u x : ℝ) ≤ (u y : ℝ) := by exact_mod_cast hle
    have hdiff_pos : 0 < (u y : ℝ) - (u x : ℝ) := lt_of_le_of_ne (sub_nonneg.mpr hle_r)
      (fun h ↦ heq (sub_eq_zero.mp h.symm))
    let t : ℝ := 2 * s / ((u y : ℝ) - (u x : ℝ))
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
    let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩
    let b : ℝ≥0 := ⟨t, ht0⟩
    have hab : a + b = 1 := NNReal.eq (by change (1 - t) + t = 1; ring)
    have hts : t * (((u y : ℝ) - (u x : ℝ)) / 2) = s := by
      dsimp [t]
      field_simp [hdiff_pos.ne']
    refine ⟨x, y, a, b, hadj, hab, ?_⟩
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
    have ha_coe : (a : ℝ) = 1 - t := rfl
    have hb_coe : (b : ℝ) = t := rfl
    rw [ha_coe, hb_coe]
    by_cases hzx : z = x
    · subst hzx
      rw [hwx, shareOn_pair_left hadj.ne]
      push_cast
      linarith
    · by_cases hzy : z = y
      · subst hzy
        rw [hwy, shareOn_pair_right hadj.ne]
        push_cast
        linarith
      · rw [hwz z hzx hzy, shareOn_pair_of_ne hzx hzy]
        ring

private lemma finset_sum_shareOn {ι : Type*} (s : Finset ι) (T : Set V)
    (f : ι → V → ℝ≥0) :
    shareOn T (∑ i ∈ s, f i) = ∑ i ∈ s, shareOn T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext v
    simp only [Finset.sum_empty]
    have h0 : (0 : V → ℝ≥0) = fun _ ↦ 0 := rfl
    rw [h0, shareOn_const]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, shareOn_add, ih, Finset.sum_insert hi]

/-- Every weight distribution `w'` on any (finite or infinite) simple graph `G` that is
quasi-edge-reachable from `w` can be expressed as a finite convex combination of weight
distributions that are edge-reachable from `w`. -/
theorem exists_convex_combination_of_isQuasiEdgeReachable {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsQuasiEdgeReachable G w w') :
    ∃ (n : ℕ) (c : Fin n → ℝ≥0) (u : Fin n → V → ℝ≥0),
      ∑ i, c i = 1 ∧ (∀ i, IsEdgeShareReachable G w (u i)) ∧ w' = ∑ i, c i • u i := by
  rw [isQuasiEdgeReachable_def] at h
  induction h with
  | refl =>
    exact ⟨1, fun _ ↦ 1, fun _ ↦ w, by simp, fun _ ↦ IsEdgeShareReachable.refl w,
      by ext v; simp⟩
  | @tail w₁ w₂ _ hstep ih =>
    obtain ⟨n, c, u, hc_sum, hu_reach, rfl⟩ := ih
    obtain ⟨x, y, a, b, hadj, hab, hw₂⟩ := exists_edge_convex_step hstep
    let c' : Fin (n + n) → ℝ≥0 := Fin.append (fun i ↦ a * c i) (fun i ↦ b * c i)
    let u' : Fin (n + n) → V → ℝ≥0 :=
      Fin.append u (fun i ↦ shareOn {x, y} (u i))
    refine ⟨n + n, c', u', ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_add]
      simp only [c', Fin.append_left, Fin.append_right, ← Finset.mul_sum, hc_sum, mul_one, hab]
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simpa [u'] using hu_reach i
      · simp only [u', Fin.append_right]
        exact (hu_reach i).trans
          (IsEdgeSharingStep.isEdgeShareReachable (isEdgeSharingStep_def G _ _ |>.mpr
            ⟨x, y, hadj, rfl⟩))
    · rw [hw₂, finset_sum_shareOn, Fin.sum_univ_add]
      simp only [c', u', Fin.append_left, Fin.append_right, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · rw [mul_smul]
      · rw [shareOn_smul, mul_smul]

/-- Conservation of extended nonnegative total weight under quasi-edge-reachability on any simple
graph `G`. -/
theorem IsQuasiEdgeReachable.totalWeightENNReal_eq {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsQuasiEdgeReachable G w w') : totalWeightENNReal w' = totalWeightENNReal w := by
  obtain ⟨n, c, u, hc_sum, hu_reach, rfl⟩ := exists_convex_combination_of_isQuasiEdgeReachable h
  have hsum_tot : ∀ s : Finset (Fin n),
      totalWeightENNReal (∑ i ∈ s, c i • u i) =
        (∑ i ∈ s, (c i : ℝ≥0∞)) * totalWeightENNReal w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, totalWeightENNReal_add, totalWeightENNReal_smul,
        (hu_reach i).totalWeightENNReal_eq, ih, Finset.sum_insert hi, add_mul]
  have hc_sum_enn : ∑ i : Fin n, (c i : ℝ≥0∞) = 1 := by exact_mod_cast hc_sum
  rw [hsum_tot Finset.univ, hc_sum_enn, one_mul]

lemma IsQuasiEdgeSharingStep.totalWeightENNReal_eq {G : SimpleGraph V} {w w' : V → ℝ≥0}
    (h : IsQuasiEdgeSharingStep G w w') : totalWeightENNReal w' = totalWeightENNReal w :=
  h.isQuasiEdgeReachable.totalWeightENNReal_eq

/-- Every real-coerced weight distribution `(w' · : V → ℝ)` with `IsQuasiEdgeReachable G w w'` lies
in the real convex hull of the real-coerced `edgeShareReachableSet G w`, on any (finite or
infinite) simple graph `G`. -/
theorem coe_mem_convexHull_edgeShareReachableSet_of_isQuasiEdgeReachable
    {G : SimpleGraph V} {w w' : V → ℝ≥0} (h : IsQuasiEdgeReachable G w w') :
    (fun v : V ↦ (w' v : ℝ)) ∈
      convexHull ℝ ((fun (u : V → ℝ≥0) (v : V) ↦ (u v : ℝ)) '' edgeShareReachableSet G w) := by
  obtain ⟨n, c, u, hc_sum, hu_reach, rfl⟩ := exists_convex_combination_of_isQuasiEdgeReachable h
  let S : Set (V → ℝ) := (fun (z : V → ℝ≥0) (v : V) ↦ (z v : ℝ)) '' edgeShareReachableSet G w
  have heq : (fun v : V ↦ ((∑ i : Fin n, c i • u i) v : ℝ)) =
      ∑ i : Fin n, (c i : ℝ) • (fun v : V ↦ (u i v : ℝ)) := by
    ext v
    simp [Finset.sum_apply]
  rw [heq]
  refine (convex_convexHull ℝ S).sum_mem (fun i _ ↦ NNReal.coe_nonneg (c i)) ?_ fun i _ ↦ ?_
  · exact_mod_cast hc_sum
  · exact subset_convexHull ℝ S ⟨u i, mem_edgeShareReachableSet_iff.mpr (hu_reach i), rfl⟩

/-- Pointwise evaluation at `x` is bounded above on `quasiEdgeReachableSet G w` if and only if it
is bounded above on `shareReachableSet G w`. -/
theorem bddAbove_eval_quasiEdgeReachableSet_iff_bddAbove_eval_shareReachableSet
    (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    BddAbove ((fun w' : V → ℝ≥0 ↦ (w' x : ℝ)) '' quasiEdgeReachableSet G w) ↔
      BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w) := by
  rw [bddAbove_eval_shareReachableSet_iff_bddAbove_eval_edgeShareReachableSet G w x]
  constructor
  · exact BddAbove.mono (Set.image_mono (edgeShareReachableSet_subset_quasiEdgeReachableSet G w))
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    obtain ⟨n, c, u, hc_sum, hu_reach, rfl⟩ :=
      exists_convex_combination_of_isQuasiEdgeReachable (mem_quasiEdgeReachableSet_iff.mp hw')
    dsimp only
    have hpt : (((∑ i : Fin n, c i • u i) x : ℝ≥0) : ℝ) =
        ∑ i : Fin n, (c i : ℝ) * (u i x : ℝ) := by
      simp [Finset.sum_apply]
    rw [hpt]
    calc ∑ i : Fin n, (c i : ℝ) * (u i x : ℝ)
        ≤ ∑ i : Fin n, (c i : ℝ) * B := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (hB ⟨u i, mem_edgeShareReachableSet_iff.mpr (hu_reach i), rfl⟩)
            (NNReal.coe_nonneg (c i))
      _ = (∑ i : Fin n, (c i : ℝ)) * B := (Finset.sum_mul _ _ B).symm
      _ = 1 * B := by rw [← NNReal.coe_sum, hc_sum, NNReal.coe_one]
      _ = B := one_mul B

/-- On a finite graph, pointwise evaluation at `x` is bounded above on
`quasiEdgeReachableSet G w`. -/
theorem bddAbove_eval_quasiEdgeReachableSet_of_finite [Finite V] (G : SimpleGraph V)
    (w : V → ℝ≥0) (x : V) :
    BddAbove ((fun w' : V → ℝ≥0 ↦ (w' x : ℝ)) '' quasiEdgeReachableSet G w) :=
  (bddAbove_eval_quasiEdgeReachableSet_iff_bddAbove_eval_shareReachableSet G w x).mpr
    (bddAbove_eval_shareReachableSet_of_finite G w x)

/-- Whenever pointwise evaluation at `x` is bounded above on `shareReachableSet G w`, the real
supremum over `quasiEdgeReachableSet G w` equals `maxWeight G w x`. -/
theorem sSup_quasiEdgeReachableSet_eq_maxWeight_of_bddAbove {G : SimpleGraph V} {w : V → ℝ≥0}
    {x : V} (hbdd : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' shareReachableSet G w)) :
    sSup ((fun w' : V → ℝ≥0 ↦ (w' x : ℝ)) '' quasiEdgeReachableSet G w) = maxWeight G w x := by
  have hbdd_e : BddAbove ((fun u : V → ℝ≥0 ↦ (u x : ℝ)) '' edgeShareReachableSet G w) :=
    (bddAbove_eval_shareReachableSet_iff_bddAbove_eval_edgeShareReachableSet G w x).mp hbdd
  have hbdd_q : BddAbove ((fun w' : V → ℝ≥0 ↦ (w' x : ℝ)) '' quasiEdgeReachableSet G w) :=
    (bddAbove_eval_quasiEdgeReachableSet_iff_bddAbove_eval_shareReachableSet G w x).mpr hbdd
  rw [← maxEdgeWeight_eq_maxWeight G w x, maxEdgeWeight_def]
  apply le_antisymm
  · refine csSup_le ⟨(w x : ℝ), w, self_mem_quasiEdgeReachableSet G w, rfl⟩ ?_
    rintro _ ⟨w', hw', rfl⟩
    obtain ⟨n, c, u, hc_sum, hu_reach, rfl⟩ :=
      exists_convex_combination_of_isQuasiEdgeReachable (mem_quasiEdgeReachableSet_iff.mp hw')
    dsimp only
    have hpt : (((∑ i : Fin n, c i • u i) x : ℝ≥0) : ℝ) =
        ∑ i : Fin n, (c i : ℝ) * (u i x : ℝ) := by
      simp [Finset.sum_apply]
    rw [hpt]
    let M := sSup ((fun z : V → ℝ≥0 ↦ (z x : ℝ)) '' edgeShareReachableSet G w)
    calc ∑ i : Fin n, (c i : ℝ) * (u i x : ℝ)
        ≤ ∑ i : Fin n, (c i : ℝ) * M := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (le_csSup hbdd_e ⟨u i, mem_edgeShareReachableSet_iff.mpr (hu_reach i), rfl⟩)
            (NNReal.coe_nonneg (c i))
      _ = (∑ i : Fin n, (c i : ℝ)) * M := (Finset.sum_mul _ _ M).symm
      _ = 1 * M := by rw [← NNReal.coe_sum, hc_sum, NNReal.coe_one]
      _ = M := one_mul M
  · exact csSup_le_csSup hbdd_q ⟨(w x : ℝ), w, self_mem_edgeShareReachableSet G w, rfl⟩
      (Set.image_mono (edgeShareReachableSet_subset_quasiEdgeReachableSet G w))

/-- On any finite simple graph `G`, the supremum weight achievable at `x` via quasi-edge-sharing
moves from `w` equals `maxWeight G w x`. -/
theorem sSup_quasiEdgeReachableSet_eq_maxWeight [Finite V] (G : SimpleGraph V) (w : V → ℝ≥0)
    (x : V) :
    sSup ((fun w' : V → ℝ≥0 ↦ (w' x : ℝ)) '' quasiEdgeReachableSet G w) = maxWeight G w x :=
  sSup_quasiEdgeReachableSet_eq_maxWeight_of_bddAbove
    (bddAbove_eval_shareReachableSet_of_finite G w x)

/-- On any (finite or infinite) simple graph `G`, the extended nonnegative supremum achievable at
`x` via quasi-edge-sharing moves from `w` equals `maxWeightENNReal G w x`. -/
theorem iSup_quasiEdgeReachableSet_eq_maxWeightENNReal (G : SimpleGraph V) (w : V → ℝ≥0) (x : V) :
    (⨆ w' ∈ quasiEdgeReachableSet G w, (w' x : ℝ≥0∞)) = maxWeightENNReal G w x := by
  rw [← maxEdgeWeightENNReal_eq_maxWeightENNReal G w x]
  apply le_antisymm
  · refine iSup₂_le fun w' hw' ↦ ?_
    obtain ⟨n, c, u, hc_sum, hu_reach, rfl⟩ :=
      exists_convex_combination_of_isQuasiEdgeReachable (mem_quasiEdgeReachableSet_iff.mp hw')
    have hpt : (((∑ i : Fin n, c i • u i) x : ℝ≥0) : ℝ≥0∞) =
        ∑ i : Fin n, (c i : ℝ≥0∞) * (u i x : ℝ≥0∞) := by
      have happ : (∑ i : Fin n, c i • u i) x = ∑ i : Fin n, c i * u i x := by
        simp [Finset.sum_apply]
      rw [happ]
      push_cast
      rfl
    have hc_sum_enn : ∑ i : Fin n, (c i : ℝ≥0∞) = 1 := by exact_mod_cast hc_sum
    rw [hpt]
    calc ∑ i : Fin n, (c i : ℝ≥0∞) * (u i x : ℝ≥0∞)
        ≤ ∑ i : Fin n, (c i : ℝ≥0∞) * maxEdgeWeightENNReal G w x := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := le_maxEdgeWeightENNReal_of_isEdgeShareReachable (hu_reach i) x
          gcongr
      _ = (∑ i : Fin n, (c i : ℝ≥0∞)) * maxEdgeWeightENNReal G w x :=
          (Finset.sum_mul _ _ _).symm
      _ = 1 * maxEdgeWeightENNReal G w x := by rw [hc_sum_enn]
      _ = maxEdgeWeightENNReal G w x := one_mul _
  · rw [maxEdgeWeightENNReal_def]
    exact iSup₂_le fun u hu ↦ le_iSup₂_of_le u
      (edgeShareReachableSet_subset_quasiEdgeReachableSet G w hu) le_rfl

end QuasiEdgeSharing

end Papers.arxiv_2405_15353
