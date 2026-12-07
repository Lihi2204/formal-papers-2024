module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu
   Xiao, "A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem",
   arXiv:2407.16588, https://arxiv.org/abs/2407.16588. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16588.DPBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algorithm 3 (`PackColorConf`) and Upper-Bound Dominance Hierarchy

This module formalizes Sections 4.2.2 ("The Algorithm for Packing, Coloring and Conflict Bounds",
Algorithm 3 `PackColorConf`) and 4.3 ("Comparison of Existing Bounding Rules") of Chunyu Luo,
Yi Zhou, Zhengren Wang, and Mingyu Xiao, *A Faster Branching Algorithm for the Maximum
$k$-Defective Clique Problem* (`arXiv:2407.16588`).

## Main definitions

- `greedyConflictScan`, `greedyConflictPartition`, `greedyConflictReps`: the greedy
  mutual-conflict clique partitioning loop of Algorithm 3 (`alg:algub2`, `main.tex:696-707`).
- `sortedVertexList`: canonical non-decreasing weight ordering of a vertex set.
- `packColorConfTableList`, `packColorConfT`, `packColorConfBound`: Algorithm 3
  (`PackColorConf`, `main.tex:681-718`).
- `sortingWeight`, `sortingCount`, `sortingBound`: the prior-work Sorting bound of Chang et al.
  (`chang2023efficient`, `main.tex:579, 746`).

## Main results

- `greedyConflictPartition_nonempty`, `greedyConflictPartition_perm`,
  `greedyConflictPartition_clique`, `greedyConflictPartition_rep_min`: structural invariants of
  the greedy conflict-clique partition.
- `optBound_le_packColorConfBound`, `packColorConfBound_valid_of_lt`,
  `omegaK_le_max_packColorConfBound`, `packColorConfBound_pruning_sound`: soundness of
  Algorithm 3 (`PackColorConf`) as an upper bound on `OPT` and as a branch-and-bound pruning
  rule (`main.tex:633, 686`).
- `packColorConfBound_le_dpBound`, `dpBound_le_coloringBound`,
  `dpBound_le_packingBoundResidual`, `dpBound_le_packingBound`, `dpBound_eq_sortingBound`,
  `dominance_chain`, `dominance_chain_sorting`: complete dominance hierarchy
  (`subsec_discuss_bound`, `main.tex:739-755`):
  $$\mathrm{OPT} \le \mathrm{PackColorConf} \le \mathrm{DPBound} = \mathrm{Sorting}
    \le \min(\mathrm{Coloring}, \mathrm{Packing}_{\mathrm{res}})
    \le \min(\mathrm{Coloring}, \mathrm{Packing}).$$
- `packColorConfBound_strictly_tighter_witness`, `sortingBound_nonvacuity_witness`, and
  `packing_coloring_incomparable`: strict separation and evaluation witnesses showing
  `PackColorConf` strictly improves `DPBound = Sorting` and that `Packing` and `Coloring` are
  incomparable.
-/

public section

open scoped Finset

namespace Papers.arxiv_2407_16588

section GreedyConflictPartition

/-- One greedy pass of Algorithm 3 (`alg:algub2`, `main.tex:699-704`): scans a remaining vertex
list `L`, adding a vertex `v` to the current mutual-conflict clique `acc` whenever `v` conflicts
with every vertex already in `acc`, and returns `(clique, remaining)` with `remaining` in the
same relative order as `L`. -/
def greedyConflictScan {V : Type*} (conflict : V → V → Prop) [DecidableRel conflict] :
    List V → List V → List V × List V
  | [], acc => (acc.reverse, [])
  | v :: vs, acc =>
    if ∀ u ∈ acc, conflict u v then
      greedyConflictScan conflict vs (v :: acc)
    else
      let res := greedyConflictScan conflict vs acc
      (res.1, v :: res.2)

/-- The remaining list returned by `greedyConflictScan` is a sublist of the input list `L`. -/
theorem greedyConflictScan_rem_sublist {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (L acc : List V) :
    List.Sublist (greedyConflictScan conflict L acc).2 L := by
  induction L generalizing acc with
  | nil => simp [greedyConflictScan]
  | cons v vs ih =>
    simp only [greedyConflictScan]
    split_ifs
    · exact (ih (v :: acc)).trans (List.sublist_cons_self v vs)
    · exact (ih acc).cons_cons v

/-- `greedyConflictScan` partitions `acc.reverse ++ L` into `(clique, remaining)`. -/
theorem greedyConflictScan_perm {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (L acc : List V) :
    ((greedyConflictScan conflict L acc).1 ++ (greedyConflictScan conflict L acc).2).Perm
      (acc.reverse ++ L) := by
  induction L generalizing acc with
  | nil => simp [greedyConflictScan]
  | cons v vs ih =>
    simp only [greedyConflictScan]
    split_ifs
    · have h := ih (v :: acc)
      simpa [List.reverse_cons, List.append_assoc] using h
    · have h := ih acc
      have h1 : ((greedyConflictScan conflict vs acc).1 ++
          v :: (greedyConflictScan conflict vs acc).2).Perm
          (v :: ((greedyConflictScan conflict vs acc).1 ++
            (greedyConflictScan conflict vs acc).2)) := List.perm_middle
      have h2 : (v :: (acc.reverse ++ vs)).Perm (acc.reverse ++ v :: vs) := List.perm_middle.symm
      exact h1.trans ((h.cons v).trans h2)

/-- `acc.reverse` is a prefix of the clique returned by `greedyConflictScan`. -/
theorem greedyConflictScan_prefix {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (L acc : List V) :
    ∃ tail : List V, (greedyConflictScan conflict L acc).1 = acc.reverse ++ tail := by
  induction L generalizing acc with
  | nil => exact ⟨[], by simp [greedyConflictScan]⟩
  | cons v vs ih =>
    simp only [greedyConflictScan]
    split_ifs
    · obtain ⟨tail, htail⟩ := ih (v :: acc)
      exact ⟨v :: tail, by simpa [List.reverse_cons, List.append_assoc] using htail⟩
    · exact ih acc

/-- For a symmetric conflict relation, `greedyConflictScan` preserves the mutual-conflict clique
invariant on its first component. -/
theorem greedyConflictScan_clique {V : Type*} {conflict : V → V → Prop}
    [DecidableRel conflict] (hsym : ∀ u v, conflict u v → conflict v u) (L acc : List V)
    (hacc : ∀ x ∈ acc, ∀ y ∈ acc, x ≠ y → conflict x y) :
    ∀ x ∈ (greedyConflictScan conflict L acc).1,
      ∀ y ∈ (greedyConflictScan conflict L acc).1, x ≠ y → conflict x y := by
  induction L generalizing acc with
  | nil =>
    intro x hx y hy hxy
    simp only [greedyConflictScan, List.mem_reverse] at hx hy
    exact hacc x hx y hy hxy
  | cons v vs ih =>
    simp only [greedyConflictScan]
    split_ifs with hv
    · refine ih (v :: acc) ?_
      intro x hx y hy hxy
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hsym y x (hv y hy')
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hv x hx'
        · exact hacc x hx' y hy' hxy
    · exact ih acc hacc

/-- Greedy conflict clique partition of a vertex list `L` (`alg:algub2`, `main.tex:696-707`):
repeatedly peels off a mutual-conflict clique starting from the first remaining vertex. -/
def greedyConflictPartition {V : Type*} (conflict : V → V → Prop) [DecidableRel conflict] :
    List V → List (List V)
  | [] => []
  | v :: vs =>
    let res := greedyConflictScan conflict vs [v]
    res.1 :: greedyConflictPartition conflict res.2
termination_by L => L.length
decreasing_by
  exact Nat.lt_succ_of_le (greedyConflictScan_rem_sublist conflict vs [v]).length_le

/-- First (minimum-weight) vertex representative of each conflict clique in
`greedyConflictPartition`. -/
def greedyConflictReps {V : Type*} (conflict : V → V → Prop) [DecidableRel conflict]
    (L : List V) : List V :=
  (greedyConflictPartition conflict L).filterMap List.head?

private lemma greedyConflictPartition_nil {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] :
    greedyConflictPartition conflict [] = [] := by
  rw [greedyConflictPartition]

private lemma greedyConflictPartition_cons {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (v : V) (vs : List V) :
    greedyConflictPartition conflict (v :: vs) =
      (greedyConflictScan conflict vs [v]).1 ::
        greedyConflictPartition conflict (greedyConflictScan conflict vs [v]).2 := by
  rw [greedyConflictPartition]

/-- Every conflict clique produced by `greedyConflictPartition` is nonempty. -/
theorem greedyConflictPartition_nonempty {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (L : List V) :
    ∀ Y ∈ greedyConflictPartition conflict L, Y ≠ [] := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => simp [greedyConflictPartition_nil]
    | cons v vs =>
      rw [greedyConflictPartition_cons]
      intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · obtain ⟨tail, htail⟩ := greedyConflictScan_prefix conflict vs [v]
        rw [htail]
        simp
      · have hlen : (greedyConflictScan conflict vs [v]).2.length < n := by
          have := (greedyConflictScan_rem_sublist conflict vs [v]).length_le
          simp only [List.length_cons] at hn
          omega
        exact ih _ hlen _ rfl Y hY'

/-- Flattening `greedyConflictPartition conflict L` is a permutation of `L`. -/
theorem greedyConflictPartition_perm {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (L : List V) :
    (greedyConflictPartition conflict L).flatten.Perm L := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => simp [greedyConflictPartition_nil]
    | cons v vs =>
      rw [greedyConflictPartition_cons, List.flatten_cons]
      have hlen : (greedyConflictScan conflict vs [v]).2.length < n := by
        have := (greedyConflictScan_rem_sublist conflict vs [v]).length_le
        simp only [List.length_cons] at hn
        omega
      have hih := ih _ hlen _ rfl
      have hscan := greedyConflictScan_perm conflict vs [v]
      have h1 : ((greedyConflictScan conflict vs [v]).1 ++
          (greedyConflictPartition conflict (greedyConflictScan conflict vs [v]).2).flatten).Perm
          ((greedyConflictScan conflict vs [v]).1 ++ (greedyConflictScan conflict vs [v]).2) :=
        List.Perm.append_left _ hih
      exact h1.trans (by simpa using hscan)

/-- Every block of `greedyConflictPartition` is a mutual-conflict clique when `conflict` is
symmetric. -/
theorem greedyConflictPartition_clique {V : Type*} {conflict : V → V → Prop}
    [DecidableRel conflict] (hsym : ∀ u v, conflict u v → conflict v u) (L : List V) :
    ∀ Y ∈ greedyConflictPartition conflict L, ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → conflict x y := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => simp [greedyConflictPartition_nil]
    | cons v vs =>
      rw [greedyConflictPartition_cons]
      intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · refine greedyConflictScan_clique hsym vs [v] ?_
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · have hlen : (greedyConflictScan conflict vs [v]).2.length < n := by
          have := (greedyConflictScan_rem_sublist conflict vs [v]).length_le
          simp only [List.length_cons] at hn
          omega
        exact ih _ hlen _ rfl Y hY'

private lemma greedyConflictReps_nil {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] :
    greedyConflictReps conflict [] = [] := by
  simp [greedyConflictReps, greedyConflictPartition_nil]

private lemma greedyConflictReps_cons {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (v : V) (vs : List V) :
    greedyConflictReps conflict (v :: vs) =
      v :: greedyConflictReps conflict (greedyConflictScan conflict vs [v]).2 := by
  unfold greedyConflictReps
  rw [greedyConflictPartition_cons, List.filterMap_cons]
  obtain ⟨tail, htail⟩ := greedyConflictScan_prefix conflict vs [v]
  rw [htail]
  simp

/-- The number of representatives equals the number of conflict cliques in the partition. -/
theorem greedyConflictReps_length {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (L : List V) :
    (greedyConflictReps conflict L).length = (greedyConflictPartition conflict L).length := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => simp [greedyConflictReps_nil, greedyConflictPartition_nil]
    | cons v vs =>
      rw [greedyConflictReps_cons, greedyConflictPartition_cons, List.length_cons, List.length_cons]
      have hlen : (greedyConflictScan conflict vs [v]).2.length < n := by
        have := (greedyConflictScan_rem_sublist conflict vs [v]).length_le
        simp only [List.length_cons] at hn
        omega
      rw [ih _ hlen _ rfl]

/-- The sequence of conflict-clique representatives is a sublist of `L`. -/
theorem greedyConflictReps_sublist {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (L : List V) :
    List.Sublist (greedyConflictReps conflict L) L := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil => simp [greedyConflictReps_nil]
    | cons v vs =>
      rw [greedyConflictReps_cons]
      have hsub := greedyConflictScan_rem_sublist conflict vs [v]
      have hlen : (greedyConflictScan conflict vs [v]).2.length < n := by
        have := hsub.length_le
        simp only [List.length_cons] at hn
        omega
      exact ((ih _ hlen _ rfl).trans hsub).cons_cons v

/-- When `L` is sorted in non-decreasing order of `w`, the `l`-th representative
`(greedyConflictReps conflict L)[l]` attains the minimum weight in the `l`-th conflict clique
`(greedyConflictPartition conflict L)[l]` (`main.tex:712`). -/
theorem greedyConflictPartition_rep_min {V : Type*} (conflict : V → V → Prop)
    [DecidableRel conflict] (w : V → ℕ) (L : List V)
    (hpw : L.Pairwise (fun u v ↦ w u ≤ w v)) :
    ∀ (l : ℕ) (hl : l < (greedyConflictPartition conflict L).length)
      (u : V), u ∈ (greedyConflictPartition conflict L)[l] →
      w ((greedyConflictReps conflict L)[l]'(by rw [greedyConflictReps_length]; exact hl)) ≤
        w u := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil =>
      intro l hl
      simp [greedyConflictPartition_nil] at hl
    | cons v vs =>
      intro l hl u hu
      have hpw_cons := List.pairwise_cons.mp hpw
      cases l with
      | zero =>
        simp only [greedyConflictReps_cons, List.getElem_cons_zero]
        simp only [greedyConflictPartition_cons, List.getElem_cons_zero] at hu
        have hperm := greedyConflictScan_perm conflict vs [v]
        have hu_in : u ∈ v :: vs := by
          have : u ∈ (greedyConflictScan conflict vs [v]).1 ++
              (greedyConflictScan conflict vs [v]).2 := List.mem_append_left _ hu
          simpa using hperm.subset this
        rcases List.mem_cons.mp hu_in with rfl | hu_vs
        · exact le_rfl
        · exact hpw_cons.1 u hu_vs
      | succ l =>
        have hsub := greedyConflictScan_rem_sublist conflict vs [v]
        have hlen : (greedyConflictScan conflict vs [v]).2.length < n := by
          have := hsub.length_le
          simp only [List.length_cons] at hn
          omega
        have hpw_rem : (greedyConflictScan conflict vs [v]).2.Pairwise (fun a b ↦ w a ≤ w b) :=
          hpw_cons.2.sublist hsub
        simp only [greedyConflictReps_cons, List.getElem_cons_succ]
        simp only [greedyConflictPartition_cons, List.getElem_cons_succ] at hu
        have hl' : l < (greedyConflictPartition conflict
            (greedyConflictScan conflict vs [v]).2).length := by
          simp only [greedyConflictPartition_cons, List.length_cons] at hl
          omega
        exact ih _ hlen _ hpw_rem rfl l hl' u hu

private lemma exists_sorted_vertex_list {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℕ) :
    ∃ L : List V, L.Nodup ∧ L.toFinset = S ∧ L.Pairwise (fun u v ↦ w u ≤ w v) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
    · obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S w hne
      have hcard' : (S.erase v).card < n := by
        rw [Finset.card_erase_of_mem hvS]
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        omega
      obtain ⟨L', hnd', hfin', hpw'⟩ := ih _ hcard' (S.erase v) rfl
      refine ⟨v :: L', ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun hvL' ↦ ?_, hnd'⟩
        have hvE : v ∈ S.erase v := by rwa [← hfin', List.mem_toFinset]
        exact (Finset.mem_erase.mp hvE).1 rfl
      · rw [List.toFinset_cons, hfin', Finset.insert_erase hvS]
      · rw [List.pairwise_cons]
        refine ⟨fun u hu ↦ hvmin u (Finset.mem_of_mem_erase (by rwa [← hfin', List.mem_toFinset])),
          hpw'⟩

/-- Canonical sorted vertex list of a finset `S` in non-decreasing order of `w`. -/
noncomputable def sortedVertexList {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℕ) :
    List V :=
  Classical.choose (exists_sorted_vertex_list S w)

/-- `sortedVertexList S w` has no duplicate vertices. -/
theorem sortedVertexList_nodup {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℕ) :
    (sortedVertexList S w).Nodup :=
  (Classical.choose_spec (exists_sorted_vertex_list S w)).1

/-- `(sortedVertexList S w).toFinset = S`. -/
theorem sortedVertexList_toFinset {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℕ) :
    (sortedVertexList S w).toFinset = S :=
  (Classical.choose_spec (exists_sorted_vertex_list S w)).2.1

/-- `sortedVertexList S w` is sorted in non-decreasing order of `w`. -/
theorem sortedVertexList_pairwise {V : Type*} [DecidableEq V] (S : Finset V) (w : V → ℕ) :
    (sortedVertexList S w).Pairwise (fun u v ↦ w u ≤ w v) :=
  (Classical.choose_spec (exists_sorted_vertex_list S w)).2.2

/-- Table entry $t(i, r)$ of Algorithm 3 (`alg:algub2`, `main.tex:712`) for a given sorted vertex
list `L` of class $\Pi_i$: largest $j \in \{0, \dots, \sigma\}$ such that
$\binom{j}{2} + \sum_{l=1}^j \min_{u \in Y_l} w(u) \le r$. -/
def packColorConfTableList {V : Type*} (conflict : V → V → Prop) [DecidableRel conflict]
    (w : V → ℕ) (L : List V) (r : ℕ) : ℕ :=
  let reps := greedyConflictReps conflict L
  ((Finset.range (reps.length + 1)).filter fun j ↦
    j.choose 2 + ((reps.map w).take j).sum ≤ r).sup id

/-- Lower bound characterization of `packColorConfTableList`. -/
theorem le_packColorConfTableList {V : Type*} {conflict : V → V → Prop} [DecidableRel conflict]
    {w : V → ℕ} {L : List V} {r j : ℕ}
    (hj : j ≤ (greedyConflictReps conflict L).length)
    (hcost : j.choose 2 + (((greedyConflictReps conflict L).map w).take j).sum ≤ r) :
    j ≤ packColorConfTableList conflict w L r := by
  unfold packColorConfTableList
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hcost⟩)

/-- `packColorConfTableList` is monotone in `r`. -/
theorem packColorConfTableList_mono {V : Type*} (conflict : V → V → Prop) [DecidableRel conflict]
    (w : V → ℕ) (L : List V) :
    Monotone (packColorConfTableList conflict w L) := by
  intro r₁ r₂ hr
  unfold packColorConfTableList
  refine Finset.sup_le fun j hj ↦ ?_
  rcases Finset.mem_filter.mp hj with ⟨hrng, hcost⟩
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hrng, le_trans hcost hr⟩)

/-- Every conflict-free subset `S ⊆ L.toFinset` has cardinality at most
`packColorConfTableList conflict w L r` whenever its packing-and-coloring cost is at most `r`. -/
theorem card_le_packColorConfTableList {V : Type*} [DecidableEq V] {conflict : V → V → Prop}
    [DecidableRel conflict] (hsym : ∀ u v, conflict u v → conflict v u) {w : V → ℕ} {L : List V}
    (hnd : L.Nodup) (hpw : L.Pairwise (fun u v ↦ w u ≤ w v))
    {S : Finset V} (hsub : S ⊆ L.toFinset)
    (hcf : ∀ u ∈ S, ∀ v ∈ S, ¬ conflict u v)
    {r : ℕ} (hcost : S.card.choose 2 + ∑ u ∈ S, w u ≤ r) :
    S.card ≤ packColorConfTableList conflict w L r := by
  classical
  let blocks := greedyConflictPartition conflict L
  let reps := greedyConflictReps conflict L
  have hreps_sub : List.Sublist reps L := greedyConflictReps_sublist conflict L
  have hreps_nd : reps.Nodup := hnd.sublist hreps_sub
  have hreps_pw : reps.Pairwise (fun u v ↦ w u ≤ w v) := hpw.sublist hreps_sub
  have hlen : reps.length = blocks.length := greedyConflictReps_length conflict L
  have hmem_block : ∀ u ∈ S, ∃ l : Fin blocks.length, u ∈ blocks[l] := by
    intro u hu
    have huL : u ∈ L := List.mem_toFinset.mp (hsub hu)
    have huF : u ∈ blocks.flatten := (greedyConflictPartition_perm conflict L).symm.subset huL
    rcases List.mem_flatten.mp huF with ⟨Y, hY, huY⟩
    rcases List.getElem_of_mem hY with ⟨l, hl, rfl⟩
    exact ⟨⟨l, hl⟩, huY⟩
  let f : V → V := fun u ↦
    if hu : u ∈ S then
      let l := Classical.choose (hmem_block u hu)
      reps[l.val]'(by omega)
    else u
  have hf_mem : ∀ u ∈ S, f u ∈ reps.toFinset := by
    intro u hu
    simp only [f, hu, ↓reduceDIte, List.mem_toFinset]
    exact List.getElem_mem _
  have hf_w : ∀ u ∈ S, w (f u) ≤ w u := by
    intro u hu
    simp only [f, hu, ↓reduceDIte]
    let l := Classical.choose (hmem_block u hu)
    have hul : u ∈ blocks[l.val] := Classical.choose_spec (hmem_block u hu)
    exact greedyConflictPartition_rep_min conflict w L hpw l.val l.isLt u hul
  have hf_inj : Set.InjOn f (S : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁S : u₁ ∈ S := hu₁
    have hu₂S : u₂ ∈ S := hu₂
    simp only [f, hu₁S, hu₂S, ↓reduceDIte] at heq
    let l₁ := Classical.choose (hmem_block u₁ hu₁S)
    let l₂ := Classical.choose (hmem_block u₂ hu₂S)
    have hl₁ : u₁ ∈ blocks[l₁.val] := Classical.choose_spec (hmem_block u₁ hu₁S)
    have hl₂ : u₂ ∈ blocks[l₂.val] := Classical.choose_spec (hmem_block u₂ hu₂S)
    have hidx : l₁.val = l₂.val :=
      (List.Nodup.getElem_inj_iff hreps_nd).mp heq
    have hu₂_in : u₂ ∈ blocks[l₁.val] := by
      have heqb : blocks[l₁.val] = blocks[l₂.val] := by congr 1
      rwa [heqb]
    by_contra hne
    have hcl := greedyConflictPartition_clique hsym L blocks[l₁.val] (List.getElem_mem _)
      u₁ hl₁ u₂ hu₂_in hne
    exact hcf u₁ hu₁S u₂ hu₂S hcl
  let T : Finset V := S.image f
  have hTsub : T ⊆ reps.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact hf_mem u hu
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hf_inj
  have hTsum : ∑ y ∈ T, w y ≤ ∑ u ∈ S, w u := by
    rw [Finset.sum_image (fun a ha b hb hab ↦ hf_inj ha hb hab)]
    exact Finset.sum_le_sum fun u hu ↦ hf_w u hu
  have hScard_le : S.card ≤ reps.length := by
    rw [← hTcard]
    exact le_trans (Finset.card_le_card hTsub) (by rw [List.toFinset_card_of_nodup hreps_nd])
  have hpref : ((reps.map w).take S.card).sum ≤ ∑ u ∈ S, w u := by
    rw [← sortedPrefixSum_toFinset_eq_take_sum hreps_nd hreps_pw S.card, ← hTcard]
    exact le_trans (sortedPrefixSum_le_sum hTsub w) hTsum
  exact le_packColorConfTableList hScard_le (le_trans (Nat.add_le_add_left hpref _) hcost)

end GreedyConflictPartition

section PackColorConfAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `packColorConfTableList` is pointwise at most `dpTableT` for any nodup `w`-sorted list `L`
of `part.parts i`. -/
theorem packColorConfTableList_le_dpTableT {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ}
    {P : Finset V} {part : IndepPartition G P χ} {conflict : V → V → Prop}
    [DecidableRel conflict] {i : Fin χ} {L : List V}
    (hnd : L.Nodup) (hfin : L.toFinset = part.parts i)
    (hpw : L.Pairwise (fun u v ↦ vertexWeight G P u ≤ vertexWeight G P v)) (r : ℕ) :
    packColorConfTableList conflict (vertexWeight G P) L r ≤ dpTableT G P part i r := by
  let reps := greedyConflictReps conflict L
  have hreps_sub : List.Sublist reps L := greedyConflictReps_sublist conflict L
  have hreps_nd : reps.Nodup := hnd.sublist hreps_sub
  have hreps_pw : reps.Pairwise (fun u v ↦ vertexWeight G P u ≤ vertexWeight G P v) :=
    hpw.sublist hreps_sub
  have hreps_fin_sub : reps.toFinset ⊆ part.parts i := by
    rw [← hfin]
    intro x hx
    exact List.mem_toFinset.mpr (hreps_sub.subset (List.mem_toFinset.mp hx))
  unfold packColorConfTableList
  refine Finset.sup_le fun j hj ↦ ?_
  rcases Finset.mem_filter.mp hj with ⟨hrng, hcost⟩
  have hj_le : j ≤ reps.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng)
  have hj_fin : j ≤ reps.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hreps_nd]
  have hj_part : j ≤ (part.parts i).card := le_trans hj_fin (Finset.card_le_card hreps_fin_sub)
  have hpref : sortedPrefixSum (part.parts i) (vertexWeight G P) j ≤
      ((reps.map (vertexWeight G P)).take j).sum := by
    rw [← sortedPrefixSum_toFinset_eq_take_sum hreps_nd hreps_pw j]
    exact sortedPrefixSum_le_of_subset hreps_fin_sub (vertexWeight G P) hj_fin
  exact le_dpTableT hj_part (le_trans (Nat.add_le_add_left hpref _) hcost)

/-- Table entry $t(i, r)$ of Algorithm 3 (`alg:algub2`, `main.tex:712`) for color class `i`. -/
noncomputable def packColorConfT (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ)
    (conflict : V → V → Prop) [DecidableRel conflict] (i : Fin χ) (r : ℕ) : ℕ :=
  packColorConfTableList conflict (vertexWeight G P)
    (sortedVertexList (part.parts i) (vertexWeight G P)) r

private noncomputable def packColorConfTableExt (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ)
    (conflict : V → V → Prop) [DecidableRel conflict] (i r : ℕ) : ℕ :=
  if h : i < χ then packColorConfT G P part conflict ⟨i, h⟩ r else 0

private lemma packColorConfTableExt_mono (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ)
    (conflict : V → V → Prop) [DecidableRel conflict] (i : ℕ) :
    Monotone (packColorConfTableExt G P part conflict i) := by
  intro r₁ r₂ hr
  unfold packColorConfTableExt
  split_ifs with h
  · exact packColorConfTableList_mono conflict (vertexWeight G P) _ hr
  · exact le_rfl

/-- Algorithm 3 (`PackColorConf`, `alg:algub2`, `main.tex:681-718`): returns `0` when $r(P) < 0$
and $|P| + f(\chi, r(P))$ computed over the greedy conflict-clique table `packColorConfT`
otherwise. -/
noncomputable def packColorConfBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ)
    (conflict : V → V → Prop) [DecidableRel conflict] : ℕ :=
  if 0 ≤ residualGap G k P then
    P.card + dpRecurrence (packColorConfTableExt G P part conflict) χ (residualGap G k P).toNat
  else 0

/-- Algorithm 3 upper-bounds `OPT` (`main.tex:633, 744`): for any symmetric conflict relation,
`optBound G k P part conflict ≤ packColorConfBound G k P part conflict`. -/
theorem optBound_le_packColorConfBound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : Finset V} {χ : ℕ} (part : IndepPartition G P χ)
    {conflict : V → V → Prop} [DecidableRel conflict]
    (hsym : ∀ u v, conflict u v → conflict v u) :
    optBound G k P part conflict ≤ packColorConfBound G k P part conflict := by
  by_cases hgap : 0 ≤ residualGap G k P
  · refine optBound_le_of_forall fun S hS ↦ ?_
    unfold packColorConfBound
    simp only [hgap, ↓reduceIte]
    rcases isOptFeasible_iff.mp hS with ⟨hsub, hcost, hcf⟩
    let b : Fin χ → ℕ := fun i ↦ (S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u
    have hcost' : ((∑ i : Fin χ, b i : ℕ) : ℤ) ≤ residualGap G k P := hcost
    have hbsum : ∑ i : Fin χ, b i ≤ (residualGap G k P).toNat := by omega
    have hcard : ∑ i : Fin χ, (S i).card ≤
        ∑ i : Fin χ, packColorConfTableExt G P part conflict i.val (b i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      unfold packColorConfTableExt packColorConfT
      simp only [i.isLt, ↓reduceDIte]
      refine card_le_packColorConfTableList hsym
        (sortedVertexList_nodup (part.parts i) (vertexWeight G P))
        (sortedVertexList_pairwise (part.parts i) (vertexWeight G P))
        ?_ (hcf i) le_rfl
      rw [sortedVertexList_toFinset]
      exact hsub i
    exact Nat.add_le_add_left
      (le_trans hcard
        (sum_table_le_dpRecurrence (packColorConfTableExt_mono G P part conflict) χ _ b hbsum)) _
  · have hneg : residualGap G k P < 0 := lt_of_not_ge hgap
    rw [optBound_eq_zero_of_neg hneg]
    exact Nat.zero_le _

/-- Soundness of Algorithm 3 (`PackColorConf`) whenever `lb < omegaK G k P R`
(`alg:algub2`, `main.tex:686`). -/
theorem packColorConfBound_valid_of_lt {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {χ : ℕ} (part : IndepPartition G P χ)
    {conflict : V → V → Prop} [DecidableRel conflict]
    (hsym : ∀ u v, conflict u v → conflict v u)
    (hconf : ∀ u v, conflict u v → IsConflict G k P R lb u v)
    (hlt : lb < omegaK G k P R) :
    omegaK G k P R ≤ packColorConfBound G k P part conflict :=
  le_trans (optBound_valid_of_lt part hconf hlt) (optBound_le_packColorConfBound part hsym)

/-- Equivalent unconditional form for Algorithm 3:
$\omega_k(I) \le \max(\mathrm{PackColorConf}, lb)$. -/
theorem omegaK_le_max_packColorConfBound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {χ : ℕ} (part : IndepPartition G P χ)
    {conflict : V → V → Prop} [DecidableRel conflict]
    (hsym : ∀ u v, conflict u v → conflict v u)
    (hconf : ∀ u v, conflict u v → IsConflict G k P R lb u v) :
    omegaK G k P R ≤ max (packColorConfBound G k P part conflict) lb :=
  le_trans (omegaK_le_max_optBound part hconf)
    (max_le_max_right lb (optBound_le_packColorConfBound part hsym))

/-- Branch-and-bound pruning soundness of Algorithm 3 (`PackColorConf`, `main.tex:550, 764`):
if `packColorConfBound ≤ lb`, then `omegaK G k P R ≤ lb`. -/
theorem packColorConfBound_pruning_sound {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P R : Finset V} {lb : ℕ} {χ : ℕ} (part : IndepPartition G P χ)
    {conflict : V → V → Prop} [DecidableRel conflict]
    (hsym : ∀ u v, conflict u v → conflict v u)
    (hconf : ∀ u v, conflict u v → IsConflict G k P R lb u v)
    (hle : packColorConfBound G k P part conflict ≤ lb) :
    omegaK G k P R ≤ lb := by
  have hmax := omegaK_le_max_packColorConfBound part hsym hconf
  omega

end PackColorConfAlgorithm

section DominanceHierarchy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `PackColorConf` dominates `DPBound` (`main.tex:726, 746`). -/
theorem packColorConfBound_le_dpBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ)
    (conflict : V → V → Prop) [DecidableRel conflict] :
    packColorConfBound G k P part conflict ≤ dpBound G k P part := by
  by_cases hgap : 0 ≤ residualGap G k P
  · unfold packColorConfBound
    simp only [hgap, ↓reduceIte]
    rw [dpBound_eq_of_nonneg hgap]
    refine Nat.add_le_add_left (dpRecurrence_mono_table χ _ fun i hi r' _ ↦ ?_) _
    unfold packColorConfTableExt packColorConfT
    simp only [hi, ↓reduceDIte]
    rw [dpTableExt_of_lt G P part hi]
    exact packColorConfTableList_le_dpTableT
      (sortedVertexList_nodup (part.parts ⟨i, hi⟩) (vertexWeight G P))
      (sortedVertexList_toFinset (part.parts ⟨i, hi⟩) (vertexWeight G P))
      (sortedVertexList_pairwise (part.parts ⟨i, hi⟩) (vertexWeight G P)) r'
  · unfold packColorConfBound
    simp only [hgap, ↓reduceIte, Nat.zero_le]

/-- `DPBound` dominates the Coloring Bound (`subsec_discuss_bound`, `main.tex:746`). -/
theorem dpBound_le_coloringBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    dpBound G k P part ≤ coloringBound G k P part := by
  by_cases hgap : 0 ≤ residualGap G k P
  · rw [dpBound_eq_of_nonneg hgap, coloringBound_eq]
    refine Nat.add_le_add_left ?_ _
    refine le_trans (dpRecurrence_le_sum_top (dpTableExt_mono G P part) χ _) ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [dpTableExt_of_lt G P part i.isLt]
    simp only [Fin.eta]
    refine le_min ?_ (dpTableT_le_card G P part i _)
    rw [le_coloringCap_iff_choose_two_le]
    have hcost := dpTableT_cost_le G P part i (residualGap G k P).toNat
    have hres := residualGap_toNat_le G k P
    omega
  · rw [dpBound_eq_zero_of_neg (lt_of_not_ge hgap)]
    exact Nat.zero_le _

/-- `DPBound` dominates the residual-budget Packing Bound (`subsec_discuss_bound`,
`main.tex:746`). -/
theorem dpBound_le_packingBoundResidual (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    dpBound G k P part ≤ packingBoundResidual G k P := by
  rw [dpBound_eq_relaxedOpt]
  by_cases hgap : 0 ≤ residualGap G k P
  · obtain ⟨S, hSfeas, hSeq⟩ := exists_optFeasible_eq_optBound
      (G := G) (k := k) (P := P) (part := part) (conflict := fun _ _ ↦ False) hgap
    rw [← hSeq, packingBoundResidual_eq_of_nonneg hgap]
    rcases isOptFeasible_iff.mp hSfeas with ⟨hsub, hcost, _⟩
    have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
      Disjoint.mono (hsub i) (hsub j) (part.pairwiseDisjoint hij)
    let T : Finset V := Finset.univ.biUnion S
    have hTcard : T.card = ∑ i : Fin χ, (S i).card :=
      Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)
    have hTsub : T ⊆ Finset.univ \ P := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
      exact part.part_subset i (hsub i hui)
    have hTsum : ∑ u ∈ T, vertexWeight G P u = ∑ i : Fin χ, ∑ u ∈ S i, vertexWeight G P u :=
      Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)
    have hTsum_le : ∑ u ∈ T, vertexWeight G P u ≤ (residualGap G k P).toNat := by
      rw [hTsum]
      have hle : ∑ i : Fin χ, ∑ u ∈ S i, vertexWeight G P u ≤
          ∑ i : Fin χ, ((S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u) :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_add_left _ _
      omega
    have hpref : sortedPrefixSum (Finset.univ \ P) (vertexWeight G P) T.card ≤
        (residualGap G k P).toNat :=
      le_trans (sortedPrefixSum_le_sum hTsub (vertexWeight G P)) hTsum_le
    rw [← hTcard]
    exact Nat.add_le_add_left (le_packingCount (Finset.card_le_card hTsub) hpref) _
  · have hneg : residualGap G k P < 0 := lt_of_not_ge hgap
    rw [optBound_eq_zero_of_neg hneg, packingBoundResidual_eq_zero_of_neg hneg]

/-- `DPBound` dominates the literal Packing Bound (`subsec_discuss_bound`, `main.tex:746`). -/
theorem dpBound_le_packingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    dpBound G k P part ≤ packingBound G k P :=
  le_trans (dpBound_le_packingBoundResidual G k P part)
    (packingBoundResidual_le_packingBound G k P)

/-- Complete theoretical dominance hierarchy of Section 4.3 (`subsec_discuss_bound`,
`main.tex:739-755`): for any symmetric conflict relation,
$$\mathrm{OPT} \le \mathrm{PackColorConf} \le \mathrm{DPBound}
  \le \min(\mathrm{Coloring}, \mathrm{Packing}_{\mathrm{res}})
  \le \min(\mathrm{Coloring}, \mathrm{Packing}).$$ -/
theorem dominance_chain (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ)
    {conflict : V → V → Prop} [DecidableRel conflict]
    (hsym : ∀ u v, conflict u v → conflict v u) :
    optBound G k P part conflict ≤ packColorConfBound G k P part conflict ∧
      packColorConfBound G k P part conflict ≤ dpBound G k P part ∧
      dpBound G k P part ≤ min (coloringBound G k P part) (packingBoundResidual G k P) ∧
      min (coloringBound G k P part) (packingBoundResidual G k P) ≤
        min (coloringBound G k P part) (packingBound G k P) :=
  ⟨optBound_le_packColorConfBound part hsym,
    packColorConfBound_le_dpBound G k P part conflict,
    le_min (dpBound_le_coloringBound G k P part) (dpBound_le_packingBoundResidual G k P part),
    min_le_min_left _ (packingBoundResidual_le_packingBound G k P)⟩

private lemma card_choose_two_le_sum_finset_nat (A : Finset ℕ) :
    A.card.choose 2 ≤ ∑ a ∈ A, a := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · subst hn; simp
    · let m := A.max' hne
      have hmA := A.max'_mem hne
      have hle : A.card ≤ m + 1 := le_trans (Finset.card_le_card fun a ha ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (A.le_max' a ha))) (Finset.card_range _).le
      have hih := ih (n - 1) (by rw [← hn]; have := Finset.card_pos.mpr hne; omega)
        (A.erase m) (by rw [Finset.card_erase_of_mem hmA, hn])
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := n)
        (by rw [← hn]; exact Finset.card_ne_zero.mpr hne)
      rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hih
      have hsucc2 : (k + 1).choose 2 = k + k.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [← Finset.add_sum_erase A (fun a ↦ a) hmA, hk, Nat.succ_eq_add_one, hsucc2]
      exact Nat.add_le_add (by omega) hih

private lemma list_nodup_sum_map {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.Nodup → ∀ f : α → ℕ, (l.map f).sum = ∑ u ∈ l.toFinset, f u
  | [], _, _ => by simp
  | a :: as, hnd, f => by
    rw [List.nodup_cons] at hnd
    have ha : a ∉ as.toFinset := by simpa [List.mem_toFinset] using hnd.1
    simp [Finset.sum_insert ha, list_nodup_sum_map as hnd.2 f]

private lemma sum_range_eq_choose_two : ∀ j : ℕ, ∑ l ∈ Finset.range j, l = j.choose 2
  | 0 => by simp
  | k + 1 => by simp [Finset.sum_range_succ, sum_range_eq_choose_two k, Nat.choose_succ_succ,
      Nat.add_comm]

private lemma list_idxOf_injOn {α : Type*} [DecidableEq α] (L : List α) (S : Finset α)
    (hS : S ⊆ L.toFinset) : Set.InjOn (fun u ↦ L.idxOf u) (S : Set α) := fun _ hu₁ _ hu₂ heq ↦ by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hS hu₁)))
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hS hu₂)))
  rw [← h1, ← h2]; congr 1

/-- Sorting weight of a vertex `u ∈ V \ P` in the Sorting bound of Chang et al.
(`chang2023efficient`, `main.tex:579, 746`): for the unique independent set `part.parts i`
containing `u`, `w(u) + l`, where `l` is the 0-based position of `u` in `part.parts i` sorted by
non-decreasing `w`. Returns `0` for `u ∈ P`. -/
noncomputable def sortingWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) (u : V) : ℕ :=
  ∑ i : Fin χ, if u ∈ part.parts i then
    vertexWeight G P u + (sortedVertexList (part.parts i) (vertexWeight G P)).idxOf u
  else 0

/-- Evaluation of `sortingWeight` on a member of `part.parts i`. -/
theorem sortingWeight_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} {χ : ℕ} {part : IndepPartition G P χ} {i : Fin χ} {u : V}
    (hu : u ∈ part.parts i) :
    sortingWeight G P part u =
      vertexWeight G P u + (sortedVertexList (part.parts i) (vertexWeight G P)).idxOf u := by
  unfold sortingWeight; rw [Finset.sum_eq_single i]
  · simp [hu]
  · intro j _ hji; simp [Finset.disjoint_right.mp (part.pairwiseDisjoint hji) hu]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_prefix_sum_sortingWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} {χ : ℕ} (part : IndepPartition G P χ) (i : Fin χ)
    {j : ℕ} (hj : j ≤ (part.parts i).card) :
    ∃ T ⊆ part.parts i, T.card = j ∧ ∑ u ∈ T, sortingWeight G P part u =
        j.choose 2 + sortedPrefixSum (part.parts i) (vertexWeight G P) j := by
  let L := sortedVertexList (part.parts i) (vertexWeight G P)
  have hnd := sortedVertexList_nodup (part.parts i) (vertexWeight G P)
  have hfin := sortedVertexList_toFinset (part.parts i) (vertexWeight G P)
  have hlen : L.length = (part.parts i).card := by rw [← List.toFinset_card_of_nodup hnd, hfin]
  have hPfx_nd : (L.take j).Nodup := hnd.sublist (List.take_sublist j L)
  have hPfx_len : (L.take j).length = j := by
    simp [List.length_take, Nat.min_eq_left (le_trans hj hlen.symm.le)]
  let T : Finset V := (L.take j).toFinset
  have hTsub : T ⊆ part.parts i := fun u hu ↦
    hfin ▸ List.mem_toFinset.mpr ((List.take_sublist j L).subset (List.mem_toFinset.mp hu))
  have hTcard : T.card = j := by rw [List.toFinset_card_of_nodup hPfx_nd, hPfx_len]
  have hidx_inj := list_idxOf_injOn L T (by rw [hfin]; exact hTsub)
  have hidx_img : T.image (fun u ↦ L.idxOf u) = Finset.range j := by
    refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_)
      (by rw [Finset.card_image_of_injOn hidx_inj, hTcard, Finset.card_range])
    rcases Finset.mem_image.mp ha with ⟨u, huT, rfl⟩
    rcases List.getElem_of_mem (List.mem_toFinset.mp huT) with ⟨k, hk, rfl⟩
    rw [show (L.take j)[k] = L[k] from List.getElem_take,
      List.Nodup.idxOf_getElem hnd k (lt_of_lt_of_le hk (by rw [hPfx_len, hlen]; exact hj))]
    exact Finset.mem_range.mpr (by omega)
  have hsw : ((L.take j).map (vertexWeight G P)).sum =
      sortedPrefixSum (part.parts i) (vertexWeight G P) j := by
    rw [← hfin, sortedPrefixSum_toFinset_eq_take_sum hnd (sortedVertexList_pairwise _ _) j,
      List.map_take]
  have hsum_idx : ∑ u ∈ T, L.idxOf u = j.choose 2 := by
    rw [← Finset.sum_image (f := fun x : ℕ ↦ x) (fun _ ha _ hb hab ↦ hidx_inj ha hb hab),
      hidx_img, sum_range_eq_choose_two]
  refine ⟨T, hTsub, hTcard, ?_⟩
  rw [Finset.sum_congr rfl (fun u hu ↦ sortingWeight_of_mem (hTsub hu)), Finset.sum_add_distrib,
    ← list_nodup_sum_map (L.take j) hPfx_nd, hsw, hsum_idx, Nat.add_comm]

private lemma choose_add_sum_weight_le_sum_sortingWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} {χ : ℕ} (part : IndepPartition G P χ) {i : Fin χ} {S : Finset V}
    (hS : S ⊆ part.parts i) :
    S.card.choose 2 + ∑ u ∈ S, vertexWeight G P u ≤ ∑ u ∈ S, sortingWeight G P part u := by
  let L := sortedVertexList (part.parts i) (vertexWeight G P)
  have hidx_inj := list_idxOf_injOn L S (by rw [sortedVertexList_toFinset]; exact hS)
  have hch : S.card.choose 2 ≤ ∑ u ∈ S, L.idxOf u := by
    rw [← Finset.sum_image (f := fun x : ℕ ↦ x) (fun _ ha _ hb hab ↦ hidx_inj ha hb hab),
      ← Finset.card_image_of_injOn hidx_inj]
    exact card_choose_two_le_sum_finset_nat _
  dsimp only [L] at hch
  rw [Finset.sum_congr rfl (fun u hu ↦ sortingWeight_of_mem (hS hu)), Finset.sum_add_distrib]; omega

/-- Largest `j ≤ |V \ P|` whose `j` smallest sorting weights sum to at most `budget`
(`chang2023efficient`, `main.tex:579, 746`). -/
noncomputable def sortingCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) (budget : ℕ) : ℕ :=
  ((Finset.range ((Finset.univ \ P).card + 1)).filter fun j ↦
    sortedPrefixSum (Finset.univ \ P) (sortingWeight G P part) j ≤ budget).sup id

/-- Sorting bound of Chang et al. (`chang2023efficient`, `main.tex:579, 746`):
returns `0` when $r(P) < 0$ and `|P| + sortingCount G P part (residualGap G k P).toNat`
otherwise. -/
noncomputable def sortingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) : ℕ :=
  if 0 ≤ residualGap G k P then P.card + sortingCount G P part (residualGap G k P).toNat else 0

/-- Equivalence of `DPBound` and the Sorting bound (`main.tex:746`):
`dpBound G k P part = sortingBound G k P part`. -/
theorem dpBound_eq_sortingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    dpBound G k P part = sortingBound G k P part := by
  by_cases hgap : 0 ≤ residualGap G k P
  · unfold sortingBound; simp only [hgap, ↓reduceIte]
    apply le_antisymm
    · rw [dpBound_eq_relaxedOpt]
      obtain ⟨S, hSfeas, hSeq⟩ := exists_optFeasible_eq_optBound
        (G := G) (k := k) (P := P) (part := part) (conflict := fun _ _ ↦ False) hgap
      rw [← hSeq]; rcases isOptFeasible_iff.mp hSfeas with ⟨hsub, hcost, _⟩
      choose T hTsub hTcard hTsum using fun i : Fin χ ↦
        exists_prefix_sum_sortingWeight G part i (Finset.card_le_card (hsub i))
      have hdisj : Pairwise fun i j ↦ Disjoint (T i) (T j) := fun i j hij ↦
        Disjoint.mono (hTsub i) (hTsub j) (part.pairwiseDisjoint hij)
      let U : Finset V := Finset.univ.biUnion T
      have hUsub : U ⊆ Finset.univ \ P := Finset.biUnion_subset.mpr fun i _ ↦
        Finset.Subset.trans (hTsub i) (part.part_subset i)
      have hUsum : ∑ u ∈ U, sortingWeight G P part u ≤ (residualGap G k P).toNat := by
        rw [Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
        have hle : ∑ i : Fin χ, ∑ u ∈ T i, sortingWeight G P part u ≤
            ∑ i : Fin χ, ((S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [hTsum i]; exact Nat.add_le_add_left (sortedPrefixSum_le_sum (hsub i) _) _
        omega
      have hpref : sortedPrefixSum (Finset.univ \ P) (sortingWeight G P part) U.card ≤
          (residualGap G k P).toNat :=
        le_trans (sortedPrefixSum_le_sum hUsub (sortingWeight G P part)) hUsum
      rw [← Finset.sum_congr rfl (fun i _ ↦ hTcard i),
        ← Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      exact Nat.add_le_add_left (Finset.le_sup (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hUsub)), hpref⟩)) _
    · let flt := (Finset.range ((Finset.univ \ P).card + 1)).filter fun j ↦
        sortedPrefixSum (Finset.univ \ P) (sortingWeight G P part) j ≤ (residualGap G k P).toNat
      obtain ⟨m, hmflt, hmeq⟩ := Finset.exists_mem_eq_sup flt ⟨0, by simp [flt]⟩ id
      have hm_eq : sortingCount G P part (residualGap G k P).toNat = m := hmeq
      rw [hm_eq]
      obtain ⟨T, hTsub, hTcard, hTsum⟩ := exists_subset_sum_eq_sortedPrefixSum (Finset.univ \ P)
        (sortingWeight G P part) (Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp hmflt).1))
      let S : Fin χ → Finset V := fun i ↦ T ∩ part.parts i
      have hSsub : ∀ i : Fin χ, S i ⊆ part.parts i := fun _ ↦ Finset.inter_subset_right
      have hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
        Disjoint.mono (hSsub i) (hSsub j) (part.pairwiseDisjoint hij)
      have hT_eq : Finset.univ.biUnion S = T := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_inter]
        refine ⟨fun ⟨_, h, _⟩ ↦ h, fun huT ↦ ?_⟩
        obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp (part.cover ▸ hTsub huT)
        exact ⟨i, huT, hui⟩
      have hScost : ∑ i : Fin χ, ((S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u) ≤
          (residualGap G k P).toNat := by
        have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          choose_add_sum_weight_le_sum_sortingWeight G part (hSsub i)
        have h2 : ∑ i : Fin χ, ∑ u ∈ S i, sortingWeight G P part u =
            ∑ u ∈ T, sortingWeight G P part u := by
          conv_rhs => rw [← hT_eq]
          exact (Finset.sum_biUnion (fun _ _ _ _ hij ↦ hdisj hij)).symm
        have hmsum := (Finset.mem_filter.mp hmflt).2
        omega
      rw [dpBound_eq_relaxedOpt, ← hTcard, ← hT_eq,
        Finset.card_biUnion (fun _ _ _ _ hij ↦ hdisj hij)]
      exact (isOptFeasible_iff.mpr ⟨hSsub, by omega, fun _ _ _ _ _ ↦ not_false⟩).obj_le_optBound
  · unfold sortingBound; simp only [hgap, ↓reduceIte, dpBound_eq_zero_of_neg (lt_of_not_ge hgap)]

/-- Soundness of the Sorting bound: $\omega_k(I) \le \mathrm{Sorting}$. -/
theorem omegaK_le_sortingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P R : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    omegaK G k P R ≤ sortingBound G k P part :=
  dpBound_eq_sortingBound G k P part ▸ omegaK_le_dpBound G k P R part

/-- `PackColorConf` dominates the Sorting bound (`main.tex:746`). -/
theorem packColorConfBound_le_sortingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ)
    (conflict : V → V → Prop) [DecidableRel conflict] :
    packColorConfBound G k P part conflict ≤ sortingBound G k P part :=
  dpBound_eq_sortingBound G k P part ▸ packColorConfBound_le_dpBound G k P part conflict

/-- Sorting dominates the Coloring Bound (`main.tex:746`). -/
theorem sortingBound_le_coloringBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    sortingBound G k P part ≤ coloringBound G k P part :=
  dpBound_eq_sortingBound G k P part ▸ dpBound_le_coloringBound G k P part

/-- Sorting dominates the residual-budget Packing Bound (`main.tex:746`). -/
theorem sortingBound_le_packingBoundResidual (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    sortingBound G k P part ≤ packingBoundResidual G k P :=
  dpBound_eq_sortingBound G k P part ▸ dpBound_le_packingBoundResidual G k P part

/-- Sorting dominates the literal Packing Bound (`main.tex:746`). -/
theorem sortingBound_le_packingBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ) :
    sortingBound G k P part ≤ packingBound G k P :=
  dpBound_eq_sortingBound G k P part ▸ dpBound_le_packingBound G k P part

/-- Complete dominance hierarchy including the prior-work Sorting bound (`subsec_discuss_bound`,
`main.tex:739-755`):
$$\mathrm{OPT} \le \mathrm{PackColorConf} \le \mathrm{DPBound} = \mathrm{Sorting}
  \le \min(\mathrm{Coloring}, \mathrm{Packing}_{\mathrm{res}})
  \le \min(\mathrm{Coloring}, \mathrm{Packing}).$$ -/
theorem dominance_chain_sorting (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : Finset V) {χ : ℕ} (part : IndepPartition G P χ)
    {conflict : V → V → Prop} [DecidableRel conflict]
    (hsym : ∀ u v, conflict u v → conflict v u) :
    optBound G k P part conflict ≤ packColorConfBound G k P part conflict ∧
      packColorConfBound G k P part conflict ≤ dpBound G k P part ∧
      dpBound G k P part = sortingBound G k P part ∧
      sortingBound G k P part ≤ min (coloringBound G k P part) (packingBoundResidual G k P) ∧
      min (coloringBound G k P part) (packingBoundResidual G k P) ≤
        min (coloringBound G k P part) (packingBound G k P) :=
  ⟨optBound_le_packColorConfBound part hsym,
    packColorConfBound_le_dpBound G k P part conflict,
    dpBound_eq_sortingBound G k P part,
    le_min (sortingBound_le_coloringBound G k P part)
      (sortingBound_le_packingBoundResidual G k P part),
    min_le_min_left _ (packingBoundResidual_le_packingBound G k P)⟩

end DominanceHierarchy

section SeparationWitnesses

/-- Strict separation witness showing `PackColorConf` (with `combinedConflictRule`) can be a
valid upper bound strictly tighter than `DPBound` (`main.tex:726-735`): on a connected 7-vertex
graph with $k = 2$, $P = \{2, 3\}$, $R = \{0, 1, 4, 5, 6\}$, and $lb = 4 < \omega_2(I) = 5$,
Conflict Rule 5 identifies $\{0, 1\}$ as conflicting, yielding
`omegaK = 5 ≤ packColorConfBound = 6 < dpBound = 7`. -/
theorem packColorConfBound_strictly_tighter_witness :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj)
      (P R : Finset (Fin 7)) (part : IndepPartition G P 4),
      G.Connected ∧ P.Nonempty ∧ Disjoint P R ∧
        4 < omegaK G 2 P R ∧
        omegaK G 2 P R = 5 ∧
        packColorConfBound G 2 P part (combinedConflictRule G 2 P R 4) = 6 ∧
        dpBound G 2 P part = 7 := by
  let adjB : Fin 7 → Fin 7 → Bool := fun i j ↦
    i != j &&
      ((i == 2 || i == 3) && (j == 0 || j == 1 || j == 4 || j == 5 || j == 6) ||
       (j == 2 || j == 3) && (i == 0 || i == 1 || i == 4 || i == 5 || i == 6) ||
       (i == 4 || i == 5 || i == 6) && (j == 4 || j == 5 || j == 6))
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun i j ↦ adjB i j = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable (adjB i j = true))
  let P : Finset (Fin 7) := {2, 3}
  let R : Finset (Fin 7) := {0, 1, 4, 5, 6}
  let part : IndepPartition G P 4 :=
    { parts := ![({0, 1} : Finset (Fin 7)), ({4} : Finset (Fin 7)),
        ({5} : Finset (Fin 7)), ({6} : Finset (Fin 7))]
      isIndep := by
        intro i
        fin_cases i <;>
        · intro u hu v hv huv hadj
          revert u v hu hv huv hadj
          decide
      pairwiseDisjoint := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      cover := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
        revert v
        decide }
  have hnot2 : ∀ u : Fin 7, ¬ G.Adj u 2 → u = 2 ∨ u = 3 := by decide
  have hadj0_of_23 : ∀ u : Fin 7, u = 2 ∨ u = 3 → G.Adj u 0 := by decide
  have hadj2_or_3 : ∀ u : Fin 7, G.Adj u 2 → G.Adj u 3 := by decide
  have hnon0 : ∀ v : Fin 7, v ∈ ({4, 5, 6} : Finset (Fin 7)) → v ≠ 0 ∧ ¬ G.Adj 0 v := by decide
  have hnon1 : ∀ v : Fin 7, v ∈ ({4, 5, 6} : Finset (Fin 7)) → v ≠ 1 ∧ ¬ G.Adj 1 v := by decide
  have hnot456 : ∀ x : Fin 7,
      x ∉ ({4, 5, 6} : Finset (Fin 7)) → x ∈ ({0, 1, 2, 3} : Finset (Fin 7)) :=
    by decide
  have hnot01 : ∀ x : Fin 7, x ≠ 0 → x ≠ 1 → x ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · by_cases hadj : G.Adj u v
      · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
      · by_cases hu2 : G.Adj u 2
        · by_cases hv2 : G.Adj v 2
          · exact ⟨SimpleGraph.Walk.cons hu2 (SimpleGraph.Walk.cons hv2.symm SimpleGraph.Walk.nil)⟩
          · rcases hnot2 v hv2 with rfl | rfl
            · exact ⟨SimpleGraph.Walk.cons hu2 SimpleGraph.Walk.nil⟩
            · exact ⟨SimpleGraph.Walk.cons (hadj2_or_3 u hu2) SimpleGraph.Walk.nil⟩
        · have hu23 := hnot2 u hu2
          by_cases hv2 : G.Adj v 2
          · rcases hu23 with rfl | rfl
            · exact ⟨SimpleGraph.Walk.cons hv2.symm SimpleGraph.Walk.nil⟩
            · exact ⟨SimpleGraph.Walk.cons (hadj2_or_3 v hv2).symm SimpleGraph.Walk.nil⟩
          · have hv23 := hnot2 v hv2
            exact ⟨SimpleGraph.Walk.cons (hadj0_of_23 u hu23)
              (SimpleGraph.Walk.cons (hadj0_of_23 v hv23).symm SimpleGraph.Walk.nil)⟩
  have hme_P : missingEdges G P = 1 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G P
    have hs : ∑ u ∈ P, #(P.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 2 := by decide
    omega
  have hgap_P : residualGap G 2 P = 1 := by
    rw [residualGap_eq, hme_P]
    norm_num
  have hme_Q5 : missingEdges G ({2, 3, 4, 5, 6} : Finset (Fin 7)) = 1 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G ({2, 3, 4, 5, 6} : Finset (Fin 7))
    have hs : ∑ u ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
        #(({2, 3, 4, 5, 6} : Finset (Fin 7)).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 2 := by
      decide
    omega
  have homega : omegaK G 2 P R = 5 := by
    apply le_antisymm
    · refine omegaK_le_of_forall fun Q hQ ↦ ?_
      have hQcl : missingEdges G Q ≤ 2 := isKDefectiveClique_iff.mp (isFeasibleSolution_iff.mp hQ).1
      have hPQ : P ⊆ Q := hQ.subset_left
      have h2Q : (2 : Fin 7) ∈ Q := hPQ (by decide)
      have h3Q : (3 : Fin 7) ∈ Q := hPQ (by decide)
      by_cases h01 : (0 : Fin 7) ∈ Q ∨ (1 : Fin 7) ∈ Q
      · have h2sum := twice_missingEdges_eq_sum_nonNeighbors G Q
        have h456_le : (Q ∩ ({4, 5, 6} : Finset (Fin 7))).card ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have hbound : ∀ a : Fin 7, a ∈ Q → (a = 0 ∨ a = 1) →
              (∀ v ∈ ({4, 5, 6} : Finset (Fin 7)), v ≠ a ∧ ¬ G.Adj a v) → False := by
            intro a haQ ha01 hnonA
            have hdegA : 2 ≤ (Q.filter fun v ↦ v ≠ a ∧ ¬ G.Adj a v).card := by
              refine le_trans hgt (Finset.card_le_card fun v hv ↦ ?_)
              rcases Finset.mem_inter.mp hv with ⟨hvQ, hv456⟩
              exact Finset.mem_filter.mpr ⟨hvQ, hnonA v hv456⟩
            have hdeg2 : 1 ≤ (Q.filter fun v ↦ v ≠ 2 ∧ ¬ G.Adj 2 v).card :=
              Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨h3Q, by decide⟩⟩
            have hdeg3 : 1 ≤ (Q.filter fun v ↦ v ≠ 3 ∧ ¬ G.Adj 3 v).card :=
              Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨h2Q, by decide⟩⟩
            have hdeg456 : 2 ≤ ∑ u ∈ Q ∩ ({4, 5, 6} : Finset (Fin 7)),
                (Q.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card := by
              have h1 : ∀ u ∈ Q ∩ ({4, 5, 6} : Finset (Fin 7)),
                  1 ≤ (Q.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card := by
                intro u hu
                have hna := hnonA u (Finset.mem_inter.mp hu).2
                exact Finset.card_pos.mpr
                  ⟨a, Finset.mem_filter.mpr ⟨haQ, hna.1.symm, fun h ↦ hna.2 h.symm⟩⟩
              have hsum := Finset.sum_le_sum h1
              simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
              omega
            have hsub : insert a (insert (2 : Fin 7) (insert 3 (Q ∩ {4, 5, 6}))) ⊆ Q := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_inter] at hx
              rcases hx with rfl | rfl | rfl | ⟨hxQ, _⟩ <;> assumption
            have htot := Finset.sum_le_sum_of_subset (f := fun u ↦
              (Q.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v).card) hsub
            have ha_not : a ∉ insert (2 : Fin 7) (insert 3 (Q ∩ {4, 5, 6})) := by
              simp only [Finset.mem_insert, Finset.mem_inter]
              rintro (rfl | rfl | ⟨_, ha456⟩)
              · rcases ha01 with h | h <;> exact absurd h (by decide)
              · rcases ha01 with h | h <;> exact absurd h (by decide)
              · rcases ha01 with rfl | rfl <;> exact absurd ha456 (by decide)
            have h2n : (2 : Fin 7) ∉ insert (3 : Fin 7) (Q ∩ {4, 5, 6}) := by
              simp only [Finset.mem_insert, Finset.mem_inter]
              rintro (h | ⟨_, h⟩) <;> exact absurd h (by decide)
            have h3n : (3 : Fin 7) ∉ Q ∩ ({4, 5, 6} : Finset (Fin 7)) := by
              simp only [Finset.mem_inter]
              rintro ⟨_, h⟩; exact absurd h (by decide)
            rw [Finset.sum_insert ha_not, Finset.sum_insert h2n, Finset.sum_insert h3n] at htot
            omega
          rcases h01 with h0Q | h1Q
          · exact hbound 0 h0Q (Or.inl rfl) hnon0
          · exact hbound 1 h1Q (Or.inr rfl) hnon1
        have hQsplit : Q ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) ∪ (Q ∩ {4, 5, 6}) := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_inter]
          by_cases hx456 : x ∈ ({4, 5, 6} : Finset (Fin 7))
          · exact Or.inr ⟨hx, hx456⟩
          · exact Or.inl (hnot456 x hx456)
        have hcard_le := le_trans (Finset.card_le_card hQsplit) (Finset.card_union_le _ _)
        have h4 : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
        omega
      · push Not at h01
        have hQsub : Q ⊆ ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by
          intro x hx
          exact hnot01 x (fun h ↦ h01.1 (h ▸ hx)) (fun h ↦ h01.2 (h ▸ hx))
        exact le_trans (Finset.card_le_card hQsub) (by decide)
    · have hfeas : IsFeasibleSolution G 2 P R ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by
        rw [isFeasibleSolution_iff]
        refine ⟨?_, ?_, ?_⟩
        · rw [isKDefectiveClique_iff]
          omega
        · intro u hu
          rw [mem_maximalKDefectiveSet]
          revert u hu
          decide
        · intro u hu
          clear hu
          revert u
          decide
      exact le_trans (by decide) hfeas.card_le_omegaK
  have hw0 : vertexWeight G P 0 = 0 := by rw [vertexWeight_eq]; decide
  have hw1 : vertexWeight G P 1 = 0 := by rw [vertexWeight_eq]; decide
  have hw4 : vertexWeight G P 4 = 0 := by rw [vertexWeight_eq]; decide
  have hw5 : vertexWeight G P 5 = 0 := by rw [vertexWeight_eq]; decide
  have hw6 : vertexWeight G P 6 = 0 := by rw [vertexWeight_eq]; decide
  have hconf01 : combinedConflictRule G 2 P R 4 0 1 := by
    refine combinedConflictRule_of_rule5 (by decide) (by decide) (by decide) (by decide) ?_
    have hcn : ((G.neighborFinset 0 ∩ G.neighborFinset 1) \ P).card = 0 := by
      have heq : (G.neighborFinset 0 ∩ G.neighborFinset 1) \ P = ∅ := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.notMem_empty, iff_false]
        revert v; decide
      rw [heq]; rfl
    rw [hcn, hgap_P, hw0, hw1]
    have hPcard : P.card = 2 := by decide
    rw [hPcard]
    norm_num
  have hconf10 : combinedConflictRule G 2 P R 4 1 0 := combinedConflictRule_symm hconf01
  have hdp_t0_1 : dpTableT G P part 0 1 = 2 := by
    apply le_antisymm
    · exact le_trans (dpTableT_le_card G P part 0 1) (by decide)
    · have hle : ({0, 1} : Finset (Fin 7)).card ≤ dpTableT G P part 0 1 :=
        card_le_dpTableT (by decide : ({0, 1} : Finset (Fin 7)) ⊆ part.parts 0) (by
          have hsum : ∑ u ∈ ({0, 1} : Finset (Fin 7)), vertexWeight G P u = 0 := by
            simp [hw0, hw1]
          rw [hsum]; decide)
      simpa using hle
  have hdp_ts : ∀ (i : Fin 4), i ≠ 0 → ∀ r : ℕ, dpTableT G P part i r = 1 := by
    intro i hi r
    fin_cases i
    · exact absurd rfl hi
    · apply le_antisymm (le_trans (dpTableT_le_card G P part 1 r) (by decide))
      have hle : ({4} : Finset (Fin 7)).card ≤ dpTableT G P part 1 r :=
        card_le_dpTableT (by decide : ({4} : Finset (Fin 7)) ⊆ part.parts 1) (by simp [hw4])
      simpa using hle
    · apply le_antisymm (le_trans (dpTableT_le_card G P part 2 r) (by decide))
      have hle : ({5} : Finset (Fin 7)).card ≤ dpTableT G P part 2 r :=
        card_le_dpTableT (by decide : ({5} : Finset (Fin 7)) ⊆ part.parts 2) (by simp [hw5])
      simpa using hle
    · apply le_antisymm (le_trans (dpTableT_le_card G P part 3 r) (by decide))
      have hle : ({6} : Finset (Fin 7)).card ≤ dpTableT G P part 3 r :=
        card_le_dpTableT (by decide : ({6} : Finset (Fin 7)) ⊆ part.parts 3) (by simp [hw6])
      simpa using hle
  have hdp7 : dpBound G 2 P part = 7 := by
    rw [dpBound_eq_of_nonneg (by omega)]
    simp only [hgap_P, Int.toNat_one]
    have hext : ∀ (i : Fin 4) (r : ℕ), dpTableExt G P part i.val r = dpTableT G P part i r :=
      fun i r ↦ dpTableExt_of_lt G P part i.isLt r
    have hf4 : dpRecurrence (dpTableExt G P part) 4 1 = 5 := by
      apply le_antisymm
      · obtain ⟨b, _, hbeq⟩ := exists_split_eq_dpRecurrence (dpTableExt G P part) 4 1
        rw [← hbeq, Fin.sum_univ_four, hext 0, hext 1, hext 2, hext 3,
          hdp_ts 1 (by decide), hdp_ts 2 (by decide), hdp_ts 3 (by decide)]
        have h0 : dpTableT G P part 0 (b 0) ≤ 2 :=
          le_trans (dpTableT_le_card G P part 0 (b 0)) (by decide)
        omega
      · let b : Fin 4 → ℕ := ![1, 0, 0, 0]
        have hle := sum_table_le_dpRecurrence (dpTableExt_mono G P part) 4 1 b
          (by rw [Fin.sum_univ_four]; decide)
        rw [Fin.sum_univ_four] at hle
        dsimp [b] at hle
        rw [dpTableExt_of_lt G P part (show 0 < 4 by decide),
          dpTableExt_of_lt G P part (show 1 < 4 by decide),
          dpTableExt_of_lt G P part (show 2 < 4 by decide),
          dpTableExt_of_lt G P part (show 3 < 4 by decide)] at hle
        change dpTableT G P part 0 1 + dpTableT G P part 1 0 + dpTableT G P part 2 0 +
          dpTableT G P part 3 0 ≤ _ at hle
        rw [hdp_t0_1, hdp_ts 1 (by decide), hdp_ts 2 (by decide), hdp_ts 3 (by decide)] at hle
        omega
    rw [hf4]
    decide
  have hpcc_t0 : ∀ r : ℕ,
      packColorConfT G P part (combinedConflictRule G 2 P R 4) 0 r = 1 := by
    intro r
    unfold packColorConfT
    let L := sortedVertexList (part.parts 0) (vertexWeight G P)
    have hnd : L.Nodup := sortedVertexList_nodup _ _
    have hfin : L.toFinset = ({0, 1} : Finset (Fin 7)) := sortedVertexList_toFinset _ _
    have hL_cases : L = [0, 1] ∨ L = [1, 0] := by
      have hlen : L.length = 2 := by
        rw [← List.toFinset_card_of_nodup hnd, hfin]; decide
      cases hL : L with
      | nil => rw [hL] at hlen; simp at hlen
      | cons a tl =>
        cases tl with
        | nil => rw [hL] at hlen; simp at hlen
        | cons b tl' =>
          cases tl' with
          | cons _ _ => rw [hL] at hlen; simp at hlen
          | nil =>
            rw [hL] at hnd hfin
            have ha : a ∈ ({0, 1} : Finset (Fin 7)) := hfin ▸ List.mem_toFinset.mpr (by simp)
            have hb : b ∈ ({0, 1} : Finset (Fin 7)) := hfin ▸ List.mem_toFinset.mpr (by simp)
            have hab : a ≠ b := by
              rw [List.nodup_cons] at hnd
              exact fun h ↦ hnd.1 (by simp [h])
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hab
    have hreps_eq : greedyConflictReps (combinedConflictRule G 2 P R 4) L = [0] ∨
        greedyConflictReps (combinedConflictRule G 2 P R 4) L = [1] := by
      rcases hL_cases with hL | hL
      · left
        rw [hL, greedyConflictReps_cons]
        simp only [greedyConflictScan, List.mem_singleton, forall_eq, hconf01, ↓reduceIte,
          greedyConflictReps_nil]
      · right
        rw [hL, greedyConflictReps_cons]
        simp only [greedyConflictScan, List.mem_singleton, forall_eq, hconf10, ↓reduceIte,
          greedyConflictReps_nil]
    have hreps_len : (greedyConflictReps (combinedConflictRule G 2 P R 4) L).length = 1 := by
      rcases hreps_eq with h | h <;> simp [h]
    have hreps_w0 : (((greedyConflictReps (combinedConflictRule G 2 P R 4) L).map
        (vertexWeight G P)).take 1).sum = 0 := by
      rcases hreps_eq with h | h <;> simp [h, hw0, hw1]
    apply le_antisymm
    · unfold packColorConfTableList
      refine Finset.sup_le fun j hj ↦ ?_
      have hjr : j ≤ (greedyConflictReps (combinedConflictRule G 2 P R 4) L).length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      change j ≤ 1
      omega
    · have h1le : 1 ≤ (greedyConflictReps (combinedConflictRule G 2 P R 4) L).length := by omega
      have hcost1 : (1 : ℕ).choose 2 +
          (((greedyConflictReps (combinedConflictRule G 2 P R 4) L).map
            (vertexWeight G P)).take 1).sum ≤ r := by
        rw [hreps_w0]
        simp
      exact le_packColorConfTableList h1le hcost1
  have hpcc_ts : ∀ (i : Fin 4), i ≠ 0 → ∀ r : ℕ,
      packColorConfT G P part (combinedConflictRule G 2 P R 4) i r = 1 := by
    intro i hi r
    apply le_antisymm
    · exact le_trans (packColorConfTableList_le_dpTableT
        (sortedVertexList_nodup _ _) (sortedVertexList_toFinset _ _)
        (sortedVertexList_pairwise _ _) r) (le_of_eq (hdp_ts i hi r))
    · unfold packColorConfT
      have hsub : part.parts i ⊆ (sortedVertexList (part.parts i) (vertexWeight G P)).toFinset := by
        rw [sortedVertexList_toFinset]
      have hcard1 : (part.parts i).card = 1 := by
        fin_cases i
        · exact absurd rfl hi
        · decide
        · decide
        · decide
      have hsum0 : ∑ u ∈ part.parts i, vertexWeight G P u = 0 := by
        fin_cases i
        · exact absurd rfl hi
        · simp [part, hw4]
        · simp [part, hw5]
        · simp [part, hw6]
      have hcf : ∀ u ∈ part.parts i, ∀ v ∈ part.parts i,
          ¬ combinedConflictRule G 2 P R 4 u v := by
        intro u hu v hv
        have huv : u = v := Finset.card_le_one.mp (le_of_eq hcard1) u hu v hv
        subst huv
        exact combinedConflictRule_irrefl u
      have hle := card_le_packColorConfTableList (conflict := combinedConflictRule G 2 P R 4)
        (fun _ _ h ↦ combinedConflictRule_symm h)
        (sortedVertexList_nodup (part.parts i) (vertexWeight G P))
        (sortedVertexList_pairwise (part.parts i) (vertexWeight G P))
        hsub hcf (r := r) (by rw [hcard1, hsum0]; simp)
      rwa [hcard1] at hle
  have hpcc6 : packColorConfBound G 2 P part (combinedConflictRule G 2 P R 4) = 6 := by
    unfold packColorConfBound
    simp only [hgap_P, zero_le_one, ↓reduceIte, Int.toNat_one]
    have hf4 : dpRecurrence (packColorConfTableExt G P part (combinedConflictRule G 2 P R 4)) 4 1 =
        4 := by
      have heval : ∀ (i : Fin 4) (r : ℕ),
          packColorConfTableExt G P part (combinedConflictRule G 2 P R 4) i.val r = 1 := by
        intro i r
        unfold packColorConfTableExt
        simp only [i.isLt, ↓reduceDIte]
        by_cases hi : i = 0
        · subst hi; exact hpcc_t0 r
        · exact hpcc_ts i hi r
      apply le_antisymm
      · obtain ⟨b, _, hbeq⟩ := exists_split_eq_dpRecurrence
          (packColorConfTableExt G P part (combinedConflictRule G 2 P R 4)) 4 1
        rw [← hbeq, Fin.sum_univ_four, heval 0, heval 1, heval 2, heval 3]
      · let b : Fin 4 → ℕ := ![0, 0, 0, 0]
        have hle := sum_table_le_dpRecurrence
          (packColorConfTableExt_mono G P part (combinedConflictRule G 2 P R 4)) 4 1 b
          (by rw [Fin.sum_univ_four]; decide)
        rw [Fin.sum_univ_four, heval 0, heval 1, heval 2, heval 3] at hle
        exact hle
    rw [hf4]
    decide
  exact ⟨G, instDec, P, R, part, hconn, by decide, by decide, by omega, homega, hpcc6, hdp7⟩

/-- Incomparability of Bounding Rule 1 (Packing) and Bounding Rule 2 (Coloring)
(`subsec_discuss_bound`, `main.tex:743-746`): there exist connected 4-vertex instances where
`packingBound < coloringBound` and where `coloringBound < packingBound`, respectively. -/
theorem packing_coloring_incomparable :
    (∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (P : Finset (Fin 4)) (part : IndepPartition G P 3),
      G.Connected ∧ packingBound G 1 P < coloringBound G 1 P part) ∧
    (∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (P : Finset (Fin 4)) (part : IndepPartition G P 1),
      G.Connected ∧ coloringBound G 1 P part < packingBound G 1 P) := by
  have hcap1 : coloringCap 1 = 2 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have h3 : (3 : ℕ).choose 2 ≤ 1 := (le_coloringCap_iff_choose_two_le 1 3).mp hgt
      have : (3 : ℕ).choose 2 = 3 := by decide
      omega
    · exact (le_coloringCap_iff_choose_two_le 1 2).mpr (by decide)
  constructor
  · -- Star centered at `3` with `P = {0}` and singleton partition `{1}, {2}, {3}`.
    let adjB : Fin 4 → Fin 4 → Bool := fun i j ↦ i != j && (i == 3 || j == 3)
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ adjB i j = true
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ }
    let instDec : DecidableRel G.Adj := fun i j ↦
      inferInstanceAs (Decidable (adjB i j = true))
    let P : Finset (Fin 4) := {0}
    let part : IndepPartition G P 3 :=
      { parts := ![({1} : Finset (Fin 4)), ({2} : Finset (Fin 4)), ({3} : Finset (Fin 4))]
        isIndep := by
          intro i
          fin_cases i <;>
          · intro u hu v hv huv hadj
            revert u v hu hv huv hadj
            decide
        pairwiseDisjoint := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        cover := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
          revert v
          decide }
    have hconn : G.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
      · by_cases hadj : G.Adj u v
        · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
        · have hu3 : G.Adj u 3 := by revert u v huv hadj; decide
          have h3v : G.Adj 3 v := by revert u v huv hadj; decide
          exact ⟨SimpleGraph.Walk.cons hu3 (SimpleGraph.Walk.cons h3v SimpleGraph.Walk.nil)⟩
    have hw1 : vertexWeight G P 1 = 1 := by rw [vertexWeight_eq]; decide
    have hw2 : vertexWeight G P 2 = 1 := by rw [vertexWeight_eq]; decide
    have hw3 : vertexWeight G P 3 = 0 := by rw [vertexWeight_eq]; decide
    have hpack : packingBound G 1 P ≤ 3 := by
      rw [packingBound_eq]
      have hle : packingCount G P 1 ≤ 2 := by
        refine packingCount_le_of_forall fun j hj hsum ↦ ?_
        by_contra hgt
        push Not at hgt
        have hj3 : j = 3 := by
          have : (Finset.univ \ P).card = 3 := by decide
          omega
        subst hj3
        have heq : Finset.univ \ P = ({1, 2, 3} : Finset (Fin 4)) := by decide
        have htot : sortedPrefixSum (Finset.univ \ P) (vertexWeight G P) 3 = 2 := by
          have hc : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
          have hcard_eq := sortedPrefixSum_card ({1, 2, 3} : Finset (Fin 4)) (vertexWeight G P)
          rw [hc] at hcard_eq
          rw [heq, hcard_eq]
          simp [hw1, hw2, hw3]
        omega
      have hP1 : P.card = 1 := by decide
      omega
    have hcol : coloringBound G 1 P part = 4 := by
      rw [coloringBound_eq, Fin.sum_univ_three, hcap1]
      decide
    exact ⟨G, instDec, P, part, hconn, by omega⟩
  · -- Star centered at `0` with `P = {0}` and single independent set `{1, 2, 3}`.
    let adjB : Fin 4 → Fin 4 → Bool := fun i j ↦ i != j && (i == 0 || j == 0)
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ adjB i j = true
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ }
    let instDec : DecidableRel G.Adj := fun i j ↦
      inferInstanceAs (Decidable (adjB i j = true))
    let P : Finset (Fin 4) := {0}
    let part : IndepPartition G P 1 :=
      { parts := ![({1, 2, 3} : Finset (Fin 4))]
        isIndep := by
          intro i
          fin_cases i
          intro u hu v hv huv hadj
          revert u v hu hv huv hadj
          decide
        pairwiseDisjoint := by
          intro i j hij
          fin_cases i; fin_cases j
          exact absurd rfl hij
        cover := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Fin.exists_fin_one, Matrix.cons_val_zero]
          revert v
          decide }
    have hconn : G.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
      · by_cases hadj : G.Adj u v
        · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
        · have hu0 : G.Adj u 0 := by revert u v huv hadj; decide
          have h0v : G.Adj 0 v := by revert u v huv hadj; decide
          exact ⟨SimpleGraph.Walk.cons hu0 (SimpleGraph.Walk.cons h0v SimpleGraph.Walk.nil)⟩
    have hw1 : vertexWeight G P 1 = 0 := by rw [vertexWeight_eq]; decide
    have hw2 : vertexWeight G P 2 = 0 := by rw [vertexWeight_eq]; decide
    have hw3 : vertexWeight G P 3 = 0 := by rw [vertexWeight_eq]; decide
    have hpack : 4 ≤ packingBound G 1 P := by
      rw [packingBound_eq]
      have heq : Finset.univ \ P = ({1, 2, 3} : Finset (Fin 4)) := by decide
      have hsum : sortedPrefixSum (Finset.univ \ P) (vertexWeight G P) 3 = 0 := by
        have hc : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
        have hcard_eq := sortedPrefixSum_card ({1, 2, 3} : Finset (Fin 4)) (vertexWeight G P)
        rw [hc] at hcard_eq
        rw [heq, hcard_eq]
        simp [hw1, hw2, hw3]
      have h3 : 3 ≤ packingCount G P 1 :=
        le_packingCount (by decide) (by omega)
      have hP1 : P.card = 1 := by decide
      omega
    have hcol : coloringBound G 1 P part = 3 := by
      rw [coloringBound_eq, Fin.sum_univ_one, hcap1]
      decide
    exact ⟨G, instDec, P, part, hconn, by omega⟩

/-- Nonzero evaluation witness for `sortingBound` showing `PackColorConf < Sorting = DPBound`
on a connected 7-vertex instance (`main.tex:746`). -/
theorem sortingBound_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj)
      (P R : Finset (Fin 7)) (part : IndepPartition G P 4),
      G.Connected ∧ P.Nonempty ∧ Disjoint P R ∧
        omegaK G 2 P R = 5 ∧
        packColorConfBound G 2 P part (combinedConflictRule G 2 P R 4) = 6 ∧
        sortingBound G 2 P part = 7 := by
  obtain ⟨G, hdec, P, R, part, hconn, hP, hdisj, _, homega, hpcc, hdp⟩ :=
    packColorConfBound_strictly_tighter_witness
  exact ⟨G, hdec, P, R, part, hconn, hP, hdisj, homega, hpcc,
    (dpBound_eq_sortingBound G 2 P part).symm.trans hdp⟩

end SeparationWitnesses

end Papers.arxiv_2407_16588
