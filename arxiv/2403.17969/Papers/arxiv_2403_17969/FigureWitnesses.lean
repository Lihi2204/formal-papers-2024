module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arafat Islam, Md. Imtiaz Habib, "Antimagic
   Labeling of Graphs Using Prime Numbers", arXiv:2403.17969 (v1),
   https://arxiv.org/abs/2403.17969. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17969.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Concrete Graph Witnesses (Figures 8–11 and 13) for `arxiv-2403.17969`

Formalizes the collision counterexamples and valid consecutive-prime antimagic labelings for the
five remaining graphs in §7 under standard Lean axioms from Arafat Islam and Md. Imtiaz Habib,
*Antimagic Labeling of Graphs Using Prime Numbers* (`arXiv:2403.17969v1`).

## Main declarations

- **Figure 8**: `fig8CompleteBinaryTree`, `isTree_fig8CompleteBinaryTree`,
  `fig8LeftCollision`, `fig8LeftCollision_spec`, `fig8RightValid`,
  `isConsecutivePrimeAntimagic_fig8CompleteBinaryTree`.
- **Figure 9**: `fig9PyramidGraph`, `fig9LeftCollision`, `fig9LeftCollision_spec`,
  `fig9RightValid`, `isConsecutivePrimeAntimagic_fig9PyramidGraph`.
- **Figure 10 (`K_4`)**: `fig10K4LeftCollision`, `fig10K4LeftCollision_spec`,
  `fig10K4RightValid`, `isConsecutivePrimeAntimagic_k4`.
- **Figure 11 (`Q_3 = hypercubeGraph 3`)**: `fig11Q3LeftCollision`, `fig11Q3LeftCollision_spec`,
  `fig11Q3RightValid`, `isConsecutivePrimeAntimagic_q3`.
- **Figure 13 (`K_{3,3}`)**: `fig13K33LeftCollision`, `fig13K33LeftCollision_spec`,
  `fig13K33RightValid`, `isConsecutivePrimeAntimagic_k33`.

## Source correspondence & errata

- `template.tex` (`arXiv:2403.17969v1`, §7, `template.tex:498–542`):
  - **Fig. 8** (`fig_8_complete_binary.png`): 10-vertex level-3 binary tree, collision `13 = 13`,
    valid weights `{2, 3, 5, 12, 16, 13, 17, 37, 53, 42}`.
  - **Fig. 9** (`fig_9_pyramid.png`): 7-vertex 11-edge pyramid, collision `37 = 37`, valid
    weights `{68, 65, 67, 39, 51, 14, 16}`.
  - **Fig. 10** (`fig_10_cubic.png`): `K_4`, collision `23 = 23`, valid `{27, 10, 22, 23}`.
  - **Fig. 11** (`fig_10_cubic2.png`): `Q_3`, collision `21 = 21`, valid `{20, 18, 25, 31, 71, 65,
    77, 87}`. Both halves draw `70` on `![false, false, true]` instead of `11 + 23 + 37 = 71`.
  - **Fig. 13** (`fig_11.2_rbipartite.png`): `K_{3,3}`, collision `39 = 39`, valid `{10, 37, 53,
    20, 35, 45}`. Left draws `47` on `.inl 2` instead of `51`; right draws `55` instead of `53`.
-/

public section

namespace Papers.arxiv_2403_17969

/-! ### 0. Primes `p_0..p_{11}` and Finite Concrete-Graph Verification Helpers -/

section Helpers

private lemma nthPrime_eq_of_count {i p : ℕ} (hc : Nat.count Nat.Prime p = i) (hp : p.Prime) :
    nthPrime i = p := by
  rw [nthPrime_def, ← hc]; exact Nat.nth_count hp

private def first12Primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private lemma nthPrime_eq_first12 {i : ℕ} (hi : i < 12) :
    nthPrime i = first12Primes[i]'(by simp [first12Primes]; omega) := by
  interval_cases i <;>
    simp only [first12Primes, List.getElem_cons_zero, List.getElem_cons_succ] <;>
    exact nthPrime_eq_of_count (by decide) (by decide)

@[instance_reducible]
private def decAdjCompleteBipartite (m n : ℕ) :
    DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj :=
  fun u v ↦ decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) (by simp)

private def edgeLabelOrZero {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (a b : V) : ℕ :=
  if h : G.Adj a b then f ⟨s(a, b), G.mem_edgeSet.mpr h⟩ else 0

private lemma edgeLabelOrZero_eq {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) {a b : V} (hab : G.Adj a b) :
    edgeLabelOrZero f a b = f ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ := by
  simp [edgeLabelOrZero, hab]

private lemma mem_edgeSet_iff_mem_symEdges {V : Type*} {G : SimpleGraph V}
    {edges : List (V × V)} (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2)) (e : Sym2 V) :
    e ∈ G.edgeSet ↔ e ∈ edges.map fun p ↦ s(p.1, p.2) := by
  induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet]
    refine ⟨hCover a b, fun hm ↦ ?_⟩
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    rcases Sym2.eq_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact hAdj p hp; exact (hAdj p hp).symm]

private lemma ncard_edgeSet_eq_length {V : Type*} {G : SimpleGraph V}
    {edges : List (V × V)} (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2)
    (hNodup : (edges.map fun p ↦ s(p.1, p.2)).Nodup)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2)) :
    G.edgeSet.ncard = edges.length := by
  classical
  have hset : G.edgeSet = ((edges.map fun p ↦ s(p.1, p.2)).toFinset : Set (Sym2 V)) := by
    ext e; rw [Finset.mem_coe, List.mem_toFinset]; exact mem_edgeSet_iff_mem_symEdges hAdj hCover e
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hNodup, List.length_map]

private lemma injective_of_edges {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {edges : List (V × V)} {f : G.EdgeLabeling ℕ} (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2))
    (hInjL : (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2).Nodup) :
    Function.Injective f := by
  intro e₁ e₂ heq
  have hm : ∀ e : G.edgeSet, e.1 ∈ edges.map fun p ↦ s(p.1, p.2) := fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ a b => exact hCover a b (G.mem_edgeSet.mp hs)
  obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp (hm e₁)
  obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp (hm e₂)
  simp only [List.length_map] at hi₁ hi₂; simp only [List.getElem_map] at h1 h2
  have hl : ∀ (i : ℕ) (hi : i < edges.length) (e : G.edgeSet),
      s(edges[i].1, edges[i].2) = e.1 → edgeLabelOrZero f edges[i].1 edges[i].2 = f e := by
    intro i hi e hse
    rw [edgeLabelOrZero_eq f (hAdj _ (List.getElem_mem hi))]; exact congrArg f (Subtype.ext hse)
  have heq' : (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2)[i₁]'(by simpa) =
      (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2)[i₂]'(by simpa) := by
    simp only [List.getElem_map, hl i₁ hi₁ e₁ h1, hl i₂ hi₂ e₂ h2, heq]
  have hi_eq : i₁ = i₂ := hInjL.getElem_inj_iff.mp heq'
  apply Subtype.ext; rw [← h1, ← h2]; subst hi_eq; rfl

private lemma isConsecutivePrimeEdgeLabeling_of_edges {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {edges : List (V × V)} {f : G.EdgeLabeling ℕ}
    (hSpec : edges.length ≤ 12 ∧ (∀ p ∈ edges, G.Adj p.1 p.2) ∧
      (edges.map fun p ↦ s(p.1, p.2)).Nodup ∧
      (∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2)) ∧
      (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2).Nodup ∧
      (∀ p ∈ edges, edgeLabelOrZero f p.1 p.2 ∈ first12Primes.take edges.length) ∧
      (∀ q ∈ first12Primes.take edges.length, q ∈ edges.map fun p ↦ edgeLabelOrZero f p.1 p.2)) :
    IsConsecutivePrimeEdgeLabeling G f := by
  rcases hSpec with ⟨hlen, hAdj, hNodup, hCover, hInjL, hMaps, hSurj⟩
  have htake_len : (first12Primes.take edges.length).length = edges.length := by
    rw [List.length_take, show first12Primes.length = 12 from rfl]; exact Nat.min_eq_left hlen
  rw [isConsecutivePrimeEdgeLabeling_iff, ncard_edgeSet_eq_length hAdj hNodup hCover]
  refine ⟨fun e _ ↦ ?_, (injective_of_edges hAdj hCover hInjL).injOn, fun q hq ↦ ?_⟩
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((mem_edgeSet_iff_mem_symEdges hAdj hCover e.1).mp e.2)
    have he : e = ⟨s(p.1, p.2), G.mem_edgeSet.mpr (hAdj p hp)⟩ := Subtype.ext hpe.symm
    have hmem : f e ∈ first12Primes.take edges.length := by
      rw [he, ← edgeLabelOrZero_eq f (hAdj p hp)]; exact hMaps p hp
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, htake_len ▸ hi, ?_⟩
    rw [nthPrime_eq_first12 (by omega), ← List.getElem_take (j := edges.length) (i := i)
      (h := hi), hget]
  · obtain ⟨i, hi, rfl⟩ := hq
    have hi_lt : i < edges.length := hi
    have hilt : i < (first12Primes.take edges.length).length := htake_len.symm ▸ hi_lt
    have hmem_take : nthPrime i ∈ first12Primes.take edges.length := by
      rw [nthPrime_eq_first12 (by omega)]
      have hget := List.getElem_mem hilt; rwa [List.getElem_take] at hget
    obtain ⟨p, hp, hwp⟩ := List.mem_map.mp (hSurj _ hmem_take)
    refine ⟨⟨s(p.1, p.2), G.mem_edgeSet.mpr (hAdj p hp)⟩, Set.mem_univ _, ?_⟩
    rw [← edgeLabelOrZero_eq f (hAdj p hp), hwp]

private def vertWeightSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (v : V) : ℕ :=
  ∑ u : V, edgeLabelOrZero f v u

private lemma inducedWeight_eq_vertWeightSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) (v : V) :
    G.inducedWeight f v = vertWeightSum G f v := by
  classical
  have _ : Fintype (G.neighborSet v) := Fintype.ofFinite _
  rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
  have hsum1 : ∑ u ∈ (G.neighborFinset v).attach,
      f ⟨s(v, u.1), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G v u.1).mp u.2)⟩ =
      ∑ u ∈ (G.neighborFinset v).attach, edgeLabelOrZero f v u.1 :=
    Finset.sum_congr rfl fun u _ ↦
      (edgeLabelOrZero_eq f ((SimpleGraph.mem_neighborFinset G v u.1).mp u.2)).symm
  rw [hsum1, Finset.sum_attach (G.neighborFinset v) (fun u ↦ edgeLabelOrZero f v u),
    show G.neighborFinset v = Finset.univ.filter (fun u ↦ G.Adj v u) from by
      ext u; simp [SimpleGraph.mem_neighborFinset],
    Finset.sum_filter, vertWeightSum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : G.Adj v u <;> simp [h, edgeLabelOrZero]

private lemma isConsecutivePrimeAntimagicLabeling_of_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Finite G.edgeSet]
    {edges : List (V × V)} {f : G.EdgeLabeling ℕ}
    (hSpec : edges.length ≤ 12 ∧ (∀ p ∈ edges, G.Adj p.1 p.2) ∧
      (edges.map fun p ↦ s(p.1, p.2)).Nodup ∧
      (∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2)) ∧
      (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2).Nodup ∧
      (∀ p ∈ edges, edgeLabelOrZero f p.1 p.2 ∈ first12Primes.take edges.length) ∧
      (∀ q ∈ first12Primes.take edges.length, q ∈ edges.map fun p ↦ edgeLabelOrZero f p.1 p.2) ∧
      (∀ u v : V, vertWeightSum G f u = vertWeightSum G f v → u = v)) :
    IsConsecutivePrimeAntimagicLabeling G f := by
  refine isConsecutivePrimeAntimagicLabeling_iff.mpr
    ⟨isConsecutivePrimeEdgeLabeling_of_edges
      ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.1,
        hSpec.2.2.2.2.2.2.1⟩, fun u v huv ↦ ?_⟩
  rw [inducedWeight_eq_vertWeightSum, inducedWeight_eq_vertWeightSum] at huv
  exact hSpec.2.2.2.2.2.2.2 u v huv

end Helpers

/-! ### 1. Complete Binary Tree of Level 3 (`Fin 10`) -/

section Fig8CompleteBinaryTree

/-- The 10-vertex complete binary tree of level 3 (`0` = root, `1, 2` = depth 1, `3..6` = depth 2,
`7..9` = depth 3 leaves). -/
def fig8CompleteBinaryTree : SimpleGraph (Fin 10) where
  Adj u v := s(u, v) ∈ ([s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6), s(3, 7),
    s(3, 8), s(4, 9)] : List (Sym2 (Fin 10)))
  symm := ⟨fun u v h ↦ (Sym2.eq_swap : s(v, u) = s(u, v)) ▸ h⟩
  loopless := ⟨fun v ↦ by revert v; decide⟩

lemma fig8CompleteBinaryTree_def :
    fig8CompleteBinaryTree =
      { Adj := fun u v ↦ s(u, v) ∈ ([s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6),
          s(3, 7), s(3, 8), s(4, 9)] : List (Sym2 (Fin 10)))
        symm := ⟨fun u v h ↦ (Sym2.eq_swap : s(v, u) = s(u, v)) ▸ h⟩
        loopless := ⟨fun v ↦ by revert v; decide⟩ } := by
  unfold fig8CompleteBinaryTree; rfl

@[simp]
lemma fig8CompleteBinaryTree_adj {u v : Fin 10} :
    fig8CompleteBinaryTree.Adj u v ↔
      s(u, v) ∈ ([s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6), s(3, 7), s(3, 8),
        s(4, 9)] : List (Sym2 (Fin 10))) := by
  unfold fig8CompleteBinaryTree; rfl

/-- Decidable adjacency instance for `fig8CompleteBinaryTree`. -/
instance instDecidableRelFig8CompleteBinaryTreeAdj :
    DecidableRel fig8CompleteBinaryTree.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ([s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6), s(3, 7), s(3, 8),
      s(4, 9)] : List (Sym2 (Fin 10))))
    fig8CompleteBinaryTree_adj.symm

private def fig8Edges : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 9)]

/-- `fig8CompleteBinaryTree` is a tree (connected with `9 + 1 = 10` edges and vertices). -/
theorem isTree_fig8CompleteBinaryTree : fig8CompleteBinaryTree.IsTree := by
  have hreach0 : ∀ v : Fin 10, fig8CompleteBinaryTree.Reachable 0 v := fun v ↦ by
    have ha : ∀ {a b : Fin 10}, fig8CompleteBinaryTree.Adj a b →
        fig8CompleteBinaryTree.Reachable a b := fun h ↦ h.reachable
    have r1 : fig8CompleteBinaryTree.Reachable 0 1 := ha (by decide)
    have r2 : fig8CompleteBinaryTree.Reachable 0 2 := ha (by decide)
    have r3 : fig8CompleteBinaryTree.Reachable 0 3 := r1.trans (ha (by decide))
    have r4 : fig8CompleteBinaryTree.Reachable 0 4 := r1.trans (ha (by decide))
    fin_cases v <;> first | exact .refl 0 | exact r1 | exact r2 | exact r3 | exact r4 |
      exact r2.trans (ha (by decide)) | exact r3.trans (ha (by decide)) |
      exact r4.trans (ha (by decide))
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩, ?_⟩
  rw [Nat.card_coe_set_eq,
    ncard_edgeSet_eq_length (edges := fig8Edges) (by decide) (by decide) (by decide),
    Nat.card_fin]; rfl

/-- Colliding consecutive-prime edge labeling on `fig8CompleteBinaryTree` where vertices `4` and `5`
both receive induced weight `13`. -/
def fig8LeftCollision : fig8CompleteBinaryTree.EdgeLabeling ℕ := fun e ↦
  if e.1 = s(3, 7) then 5 else if e.1 = s(3, 8) then 3 else if e.1 = s(4, 9) then 2
  else if e.1 = s(1, 3) then 7 else if e.1 = s(1, 4) then 11 else if e.1 = s(2, 5) then 13
  else if e.1 = s(2, 6) then 17 else if e.1 = s(0, 1) then 19 else if e.1 = s(0, 2) then 23 else 0

lemma fig8LeftCollision_def : fig8LeftCollision = fun e ↦
    if e.1 = s(3, 7) then 5 else if e.1 = s(3, 8) then 3 else if e.1 = s(4, 9) then 2
    else if e.1 = s(1, 3) then 7 else if e.1 = s(1, 4) then 11 else if e.1 = s(2, 5) then 13
    else if e.1 = s(2, 6) then 17 else if e.1 = s(0, 1) then 19
    else if e.1 = s(0, 2) then 23 else 0 := by
  unfold fig8LeftCollision; rfl

@[simp]
lemma fig8LeftCollision_apply (e : fig8CompleteBinaryTree.edgeSet) : fig8LeftCollision e =
    if e.1 = s(3, 7) then 5 else if e.1 = s(3, 8) then 3 else if e.1 = s(4, 9) then 2
    else if e.1 = s(1, 3) then 7 else if e.1 = s(1, 4) then 11 else if e.1 = s(2, 5) then 13
    else if e.1 = s(2, 6) then 17 else if e.1 = s(0, 1) then 19
    else if e.1 = s(0, 2) then 23 else 0 := by
  unfold fig8LeftCollision; rfl

/-- `fig8LeftCollision` is a consecutive-prime edge labeling with weight collision `13 = 13` at
vertices `4` and `5`. -/
theorem fig8LeftCollision_spec :
    IsConsecutivePrimeEdgeLabeling fig8CompleteBinaryTree fig8LeftCollision ∧
      fig8CompleteBinaryTree.inducedWeight fig8LeftCollision 4 = 13 ∧
      fig8CompleteBinaryTree.inducedWeight fig8LeftCollision 5 = 13 ∧
      ¬ IsPrimeAntimagicLabeling fig8CompleteBinaryTree fig8LeftCollision := by
  have hcon := isConsecutivePrimeEdgeLabeling_of_edges (edges := fig8Edges)
    (f := fig8LeftCollision) (by (repeat' apply And.intro) <;> decide)
  have h4 : fig8CompleteBinaryTree.inducedWeight fig8LeftCollision 4 = 13 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  have h5 : fig8CompleteBinaryTree.inducedWeight fig8LeftCollision 5 = 13 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  exact ⟨hcon, h4, h5, fun h ↦ absurd (h.injective_inducedWeight (h4.trans h5.symm)) (by decide)⟩

/-- Valid consecutive-prime antimagic labeling of `fig8CompleteBinaryTree` with vertex weights
`42, 37, 53, 12, 16, 13, 17, 2, 3, 5`. -/
def fig8RightValid : fig8CompleteBinaryTree.EdgeLabeling ℕ := fun e ↦
  if e.1 = s(3, 7) then 2 else if e.1 = s(3, 8) then 3 else if e.1 = s(4, 9) then 5
  else if e.1 = s(1, 3) then 7 else if e.1 = s(1, 4) then 11 else if e.1 = s(2, 5) then 13
  else if e.1 = s(2, 6) then 17 else if e.1 = s(0, 1) then 19 else if e.1 = s(0, 2) then 23 else 0

lemma fig8RightValid_def : fig8RightValid = fun e ↦
    if e.1 = s(3, 7) then 2 else if e.1 = s(3, 8) then 3 else if e.1 = s(4, 9) then 5
    else if e.1 = s(1, 3) then 7 else if e.1 = s(1, 4) then 11 else if e.1 = s(2, 5) then 13
    else if e.1 = s(2, 6) then 17 else if e.1 = s(0, 1) then 19
    else if e.1 = s(0, 2) then 23 else 0 := by
  unfold fig8RightValid; rfl

@[simp]
lemma fig8RightValid_apply (e : fig8CompleteBinaryTree.edgeSet) : fig8RightValid e =
    if e.1 = s(3, 7) then 2 else if e.1 = s(3, 8) then 3 else if e.1 = s(4, 9) then 5
    else if e.1 = s(1, 3) then 7 else if e.1 = s(1, 4) then 11 else if e.1 = s(2, 5) then 13
    else if e.1 = s(2, 6) then 17 else if e.1 = s(0, 1) then 19
    else if e.1 = s(0, 2) then 23 else 0 := by
  unfold fig8RightValid; rfl

/-- `fig8RightValid` is a consecutive-prime antimagic labeling with vertex weights
`42, 37, 53, 12, 16, 13, 17, 2, 3, 5`, proving `IsConsecutivePrimeAntimagic`. -/
theorem isConsecutivePrimeAntimagic_fig8CompleteBinaryTree :
    IsConsecutivePrimeAntimagicLabeling fig8CompleteBinaryTree fig8RightValid ∧
      (∀ v : Fin 10, fig8CompleteBinaryTree.inducedWeight fig8RightValid v =
        ![42, 37, 53, 12, 16, 13, 17, 2, 3, 5] v) ∧
      IsConsecutivePrimeAntimagic fig8CompleteBinaryTree := by
  have hlab := isConsecutivePrimeAntimagicLabeling_of_edges (edges := fig8Edges)
    (f := fig8RightValid) (by (repeat' apply And.intro) <;> decide)
  exact ⟨hlab, by simp_rw [inducedWeight_eq_vertWeightSum]; decide,
    isConsecutivePrimeAntimagic_iff.mpr ⟨fig8RightValid, hlab⟩⟩

end Fig8CompleteBinaryTree

/-! ### 2. 7-Vertex, 11-Edge Pyramid Graph (`Fin 7`) -/

section Fig9PyramidGraph

/-- The 7-vertex, 11-edge pyramid graph (`0` = apex, `1, 2` = upper inner, `3, 4` = lower inner,
`5, 6` = outer bottom corners). -/
def fig9PyramidGraph : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) ∈ ([s(0, 5), s(0, 6), s(5, 6), s(0, 1), s(0, 2), s(1, 3), s(1, 4),
    s(2, 3), s(2, 4), s(3, 5), s(4, 6)] : List (Sym2 (Fin 7)))
  symm := ⟨fun u v h ↦ (Sym2.eq_swap : s(v, u) = s(u, v)) ▸ h⟩
  loopless := ⟨fun v ↦ by revert v; decide⟩

lemma fig9PyramidGraph_def :
    fig9PyramidGraph =
      { Adj := fun u v ↦ s(u, v) ∈ ([s(0, 5), s(0, 6), s(5, 6), s(0, 1), s(0, 2), s(1, 3),
          s(1, 4), s(2, 3), s(2, 4), s(3, 5), s(4, 6)] : List (Sym2 (Fin 7)))
        symm := ⟨fun u v h ↦ (Sym2.eq_swap : s(v, u) = s(u, v)) ▸ h⟩
        loopless := ⟨fun v ↦ by revert v; decide⟩ } := by
  unfold fig9PyramidGraph; rfl

@[simp]
lemma fig9PyramidGraph_adj {u v : Fin 7} :
    fig9PyramidGraph.Adj u v ↔
      s(u, v) ∈ ([s(0, 5), s(0, 6), s(5, 6), s(0, 1), s(0, 2), s(1, 3), s(1, 4),
        s(2, 3), s(2, 4), s(3, 5), s(4, 6)] : List (Sym2 (Fin 7))) := by
  unfold fig9PyramidGraph; rfl

/-- Decidable adjacency instance for `fig9PyramidGraph`. -/
instance instDecidableRelFig9PyramidGraphAdj : DecidableRel fig9PyramidGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (s(u, v) ∈ ([s(0, 5), s(0, 6), s(5, 6), s(0, 1), s(0, 2), s(1, 3), s(1, 4),
      s(2, 3), s(2, 4), s(3, 5), s(4, 6)] : List (Sym2 (Fin 7))))
    fig9PyramidGraph_adj.symm

private def fig9Edges : List (Fin 7 × Fin 7) :=
  [(0, 5), (0, 6), (5, 6), (0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 6)]

/-- Colliding consecutive-prime edge labeling on `fig9PyramidGraph` where outer bottom vertices
`5` and `6` both receive induced weight `37`. -/
def fig9LeftCollision : fig9PyramidGraph.EdgeLabeling ℕ := fun e ↦
  if e.1 = s(0, 5) then 11 else if e.1 = s(0, 6) then 13 else if e.1 = s(5, 6) then 19
  else if e.1 = s(0, 1) then 29 else if e.1 = s(0, 2) then 31 else if e.1 = s(1, 3) then 3
  else if e.1 = s(1, 4) then 23 else if e.1 = s(2, 3) then 2 else if e.1 = s(2, 4) then 17
  else if e.1 = s(3, 5) then 7 else if e.1 = s(4, 6) then 5 else 0

lemma fig9LeftCollision_def : fig9LeftCollision = fun e ↦
    if e.1 = s(0, 5) then 11 else if e.1 = s(0, 6) then 13 else if e.1 = s(5, 6) then 19
    else if e.1 = s(0, 1) then 29 else if e.1 = s(0, 2) then 31 else if e.1 = s(1, 3) then 3
    else if e.1 = s(1, 4) then 23 else if e.1 = s(2, 3) then 2 else if e.1 = s(2, 4) then 17
    else if e.1 = s(3, 5) then 7 else if e.1 = s(4, 6) then 5 else 0 := by
  unfold fig9LeftCollision; rfl

@[simp]
lemma fig9LeftCollision_apply (e : fig9PyramidGraph.edgeSet) : fig9LeftCollision e =
    if e.1 = s(0, 5) then 11 else if e.1 = s(0, 6) then 13 else if e.1 = s(5, 6) then 19
    else if e.1 = s(0, 1) then 29 else if e.1 = s(0, 2) then 31 else if e.1 = s(1, 3) then 3
    else if e.1 = s(1, 4) then 23 else if e.1 = s(2, 3) then 2 else if e.1 = s(2, 4) then 17
    else if e.1 = s(3, 5) then 7 else if e.1 = s(4, 6) then 5 else 0 := by
  unfold fig9LeftCollision; rfl

/-- `fig9LeftCollision` is a consecutive-prime edge labeling with weight collision `37 = 37` at
vertices `5` and `6`. -/
theorem fig9LeftCollision_spec :
    IsConsecutivePrimeEdgeLabeling fig9PyramidGraph fig9LeftCollision ∧
      fig9PyramidGraph.inducedWeight fig9LeftCollision 5 = 37 ∧
      fig9PyramidGraph.inducedWeight fig9LeftCollision 6 = 37 ∧
      ¬ IsPrimeAntimagicLabeling fig9PyramidGraph fig9LeftCollision := by
  have hcon := isConsecutivePrimeEdgeLabeling_of_edges (edges := fig9Edges)
    (f := fig9LeftCollision) (by (repeat' apply And.intro) <;> decide)
  have h5 : fig9PyramidGraph.inducedWeight fig9LeftCollision 5 = 37 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  have h6 : fig9PyramidGraph.inducedWeight fig9LeftCollision 6 = 37 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  exact ⟨hcon, h5, h6, fun h ↦ absurd (h.injective_inducedWeight (h5.trans h6.symm)) (by decide)⟩

/-- Valid consecutive-prime antimagic labeling of `fig9PyramidGraph` with vertex weights
`68, 65, 67, 39, 51, 14, 16`. -/
def fig9RightValid : fig9PyramidGraph.EdgeLabeling ℕ := fun e ↦
  if e.1 = s(0, 5) then 5 else if e.1 = s(0, 6) then 3 else if e.1 = s(5, 6) then 2
  else if e.1 = s(0, 1) then 29 else if e.1 = s(0, 2) then 31 else if e.1 = s(1, 3) then 13
  else if e.1 = s(1, 4) then 23 else if e.1 = s(2, 3) then 19 else if e.1 = s(2, 4) then 17
  else if e.1 = s(3, 5) then 7 else if e.1 = s(4, 6) then 11 else 0

lemma fig9RightValid_def : fig9RightValid = fun e ↦
    if e.1 = s(0, 5) then 5 else if e.1 = s(0, 6) then 3 else if e.1 = s(5, 6) then 2
    else if e.1 = s(0, 1) then 29 else if e.1 = s(0, 2) then 31 else if e.1 = s(1, 3) then 13
    else if e.1 = s(1, 4) then 23 else if e.1 = s(2, 3) then 19 else if e.1 = s(2, 4) then 17
    else if e.1 = s(3, 5) then 7 else if e.1 = s(4, 6) then 11 else 0 := by
  unfold fig9RightValid; rfl

@[simp]
lemma fig9RightValid_apply (e : fig9PyramidGraph.edgeSet) : fig9RightValid e =
    if e.1 = s(0, 5) then 5 else if e.1 = s(0, 6) then 3 else if e.1 = s(5, 6) then 2
    else if e.1 = s(0, 1) then 29 else if e.1 = s(0, 2) then 31 else if e.1 = s(1, 3) then 13
    else if e.1 = s(1, 4) then 23 else if e.1 = s(2, 3) then 19 else if e.1 = s(2, 4) then 17
    else if e.1 = s(3, 5) then 7 else if e.1 = s(4, 6) then 11 else 0 := by
  unfold fig9RightValid; rfl

/-- `fig9RightValid` is a consecutive-prime antimagic labeling with vertex weights
`68, 65, 67, 39, 51, 14, 16`, proving `IsConsecutivePrimeAntimagic`. -/
theorem isConsecutivePrimeAntimagic_fig9PyramidGraph :
    IsConsecutivePrimeAntimagicLabeling fig9PyramidGraph fig9RightValid ∧
      (∀ v : Fin 7, fig9PyramidGraph.inducedWeight fig9RightValid v =
        ![68, 65, 67, 39, 51, 14, 16] v) ∧
      IsConsecutivePrimeAntimagic fig9PyramidGraph := by
  have hlab := isConsecutivePrimeAntimagicLabeling_of_edges (edges := fig9Edges)
    (f := fig9RightValid) (by (repeat' apply And.intro) <;> decide)
  exact ⟨hlab, by simp_rw [inducedWeight_eq_vertWeightSum]; decide,
    isConsecutivePrimeAntimagic_iff.mpr ⟨fig9RightValid, hlab⟩⟩

end Fig9PyramidGraph

/-! ### 3. Complete Graph `K_4` -/

section Fig10K4

private def k4Edges : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Colliding consecutive-prime edge labeling on `K_4` where vertices `0` and `3` both receive
induced weight `23`. -/
def fig10K4LeftCollision : (SimpleGraph.completeGraph (Fin 4)).EdgeLabeling ℕ := fun e ↦
  if e.1 = s(0, 1) then 3 else if e.1 = s(0, 2) then 13 else if e.1 = s(0, 3) then 7
  else if e.1 = s(1, 2) then 2 else if e.1 = s(1, 3) then 5 else if e.1 = s(2, 3) then 11 else 0

lemma fig10K4LeftCollision_def : fig10K4LeftCollision = fun e ↦
    if e.1 = s(0, 1) then 3 else if e.1 = s(0, 2) then 13 else if e.1 = s(0, 3) then 7
    else if e.1 = s(1, 2) then 2 else if e.1 = s(1, 3) then 5
    else if e.1 = s(2, 3) then 11 else 0 := by
  unfold fig10K4LeftCollision; rfl

@[simp]
lemma fig10K4LeftCollision_apply (e : (SimpleGraph.completeGraph (Fin 4)).edgeSet) :
    fig10K4LeftCollision e =
      if e.1 = s(0, 1) then 3 else if e.1 = s(0, 2) then 13 else if e.1 = s(0, 3) then 7
      else if e.1 = s(1, 2) then 2 else if e.1 = s(1, 3) then 5
      else if e.1 = s(2, 3) then 11 else 0 := by
  unfold fig10K4LeftCollision; rfl

/-- `fig10K4LeftCollision` is a consecutive-prime edge labeling of `K_4` with weight collision
`23 = 23` at vertices `0` and `3`. -/
theorem fig10K4LeftCollision_spec :
    IsConsecutivePrimeEdgeLabeling (SimpleGraph.completeGraph (Fin 4)) fig10K4LeftCollision ∧
      (SimpleGraph.completeGraph (Fin 4)).inducedWeight fig10K4LeftCollision 0 = 23 ∧
      (SimpleGraph.completeGraph (Fin 4)).inducedWeight fig10K4LeftCollision 3 = 23 ∧
      ¬ IsPrimeAntimagicLabeling (SimpleGraph.completeGraph (Fin 4)) fig10K4LeftCollision := by
  have hcon := isConsecutivePrimeEdgeLabeling_of_edges (edges := k4Edges)
    (f := fig10K4LeftCollision) (by (repeat' apply And.intro) <;> decide)
  have h0 : (SimpleGraph.completeGraph (Fin 4)).inducedWeight fig10K4LeftCollision 0 = 23 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  have h3 : (SimpleGraph.completeGraph (Fin 4)).inducedWeight fig10K4LeftCollision 3 = 23 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  exact ⟨hcon, h0, h3, fun h ↦ absurd (h.injective_inducedWeight (h0.trans h3.symm)) (by decide)⟩

/-- Valid consecutive-prime antimagic labeling of `K_4` with vertex weights `27, 10, 22, 23`. -/
def fig10K4RightValid : (SimpleGraph.completeGraph (Fin 4)).EdgeLabeling ℕ := fun e ↦
  if e.1 = s(0, 1) then 3 else if e.1 = s(0, 2) then 13 else if e.1 = s(0, 3) then 11
  else if e.1 = s(1, 2) then 2 else if e.1 = s(1, 3) then 5 else if e.1 = s(2, 3) then 7 else 0

lemma fig10K4RightValid_def : fig10K4RightValid = fun e ↦
    if e.1 = s(0, 1) then 3 else if e.1 = s(0, 2) then 13 else if e.1 = s(0, 3) then 11
    else if e.1 = s(1, 2) then 2 else if e.1 = s(1, 3) then 5
    else if e.1 = s(2, 3) then 7 else 0 := by
  unfold fig10K4RightValid; rfl

@[simp]
lemma fig10K4RightValid_apply (e : (SimpleGraph.completeGraph (Fin 4)).edgeSet) :
    fig10K4RightValid e =
      if e.1 = s(0, 1) then 3 else if e.1 = s(0, 2) then 13 else if e.1 = s(0, 3) then 11
      else if e.1 = s(1, 2) then 2 else if e.1 = s(1, 3) then 5
      else if e.1 = s(2, 3) then 7 else 0 := by
  unfold fig10K4RightValid; rfl

/-- `fig10K4RightValid` is a consecutive-prime antimagic labeling of `K_4` with vertex weights
`27, 10, 22, 23`. -/
theorem isConsecutivePrimeAntimagic_k4 :
    IsConsecutivePrimeAntimagicLabeling (SimpleGraph.completeGraph (Fin 4)) fig10K4RightValid ∧
      (∀ v : Fin 4, (SimpleGraph.completeGraph (Fin 4)).inducedWeight fig10K4RightValid v =
        ![27, 10, 22, 23] v) ∧
      IsConsecutivePrimeAntimagic (SimpleGraph.completeGraph (Fin 4)) := by
  have hlab := isConsecutivePrimeAntimagicLabeling_of_edges (edges := k4Edges)
    (f := fig10K4RightValid) (by (repeat' apply And.intro) <;> decide)
  exact ⟨hlab, by simp_rw [inducedWeight_eq_vertWeightSum]; decide,
    isConsecutivePrimeAntimagic_iff.mpr ⟨fig10K4RightValid, hlab⟩⟩

end Fig10K4

/-! ### 4. Three-Dimensional Hypercube `Q_3` (`SimpleGraph.hypercubeGraph 3`) -/

section Fig11Q3

private def q3Edges : List ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
  [ (![false,false,false], ![true,false,false]), (![true,false,false], ![true,true,false]),
    (![true,true,false], ![false,true,false]), (![false,true,false], ![false,false,false]),
    (![false,false,true], ![true,false,true]), (![true,false,true], ![true,true,true]),
    (![true,true,true], ![false,true,true]), (![false,true,true], ![false,false,true]),
    (![false,false,false], ![false,false,true]), (![true,false,false], ![true,false,true]),
    (![true,true,false], ![true,true,true]), (![false,true,false], ![false,true,true]) ]

/-- Colliding consecutive-prime edge labeling on `Q_3` where outer bottom-left `![false, false,
false]` and outer bottom-right `![true, false, false]` both receive induced weight `21`. -/
def fig11Q3LeftCollision : (SimpleGraph.hypercubeGraph 3).EdgeLabeling ℕ := fun e ↦
  if e.1 = s(![false, false, false], ![true, false, false]) then 3
  else if e.1 = s(![true, false, false], ![true, true, false]) then 5
  else if e.1 = s(![true, true, false], ![false, true, false]) then 2
  else if e.1 = s(![false, true, false], ![false, false, false]) then 7
  else if e.1 = s(![false, false, true], ![true, false, true]) then 23
  else if e.1 = s(![true, false, true], ![true, true, true]) then 29
  else if e.1 = s(![true, true, true], ![false, true, true]) then 31
  else if e.1 = s(![false, true, true], ![false, false, true]) then 37
  else if e.1 = s(![false, false, false], ![false, false, true]) then 11
  else if e.1 = s(![true, false, false], ![true, false, true]) then 13
  else if e.1 = s(![true, true, false], ![true, true, true]) then 17
  else if e.1 = s(![false, true, false], ![false, true, true]) then 19 else 0

lemma fig11Q3LeftCollision_def : fig11Q3LeftCollision = fun e ↦
    if e.1 = s(![false, false, false], ![true, false, false]) then 3
    else if e.1 = s(![true, false, false], ![true, true, false]) then 5
    else if e.1 = s(![true, true, false], ![false, true, false]) then 2
    else if e.1 = s(![false, true, false], ![false, false, false]) then 7
    else if e.1 = s(![false, false, true], ![true, false, true]) then 23
    else if e.1 = s(![true, false, true], ![true, true, true]) then 29
    else if e.1 = s(![true, true, true], ![false, true, true]) then 31
    else if e.1 = s(![false, true, true], ![false, false, true]) then 37
    else if e.1 = s(![false, false, false], ![false, false, true]) then 11
    else if e.1 = s(![true, false, false], ![true, false, true]) then 13
    else if e.1 = s(![true, true, false], ![true, true, true]) then 17
    else if e.1 = s(![false, true, false], ![false, true, true]) then 19 else 0 := by
  unfold fig11Q3LeftCollision; rfl

@[simp]
lemma fig11Q3LeftCollision_apply (e : (SimpleGraph.hypercubeGraph 3).edgeSet) :
    fig11Q3LeftCollision e =
      if e.1 = s(![false, false, false], ![true, false, false]) then 3
      else if e.1 = s(![true, false, false], ![true, true, false]) then 5
      else if e.1 = s(![true, true, false], ![false, true, false]) then 2
      else if e.1 = s(![false, true, false], ![false, false, false]) then 7
      else if e.1 = s(![false, false, true], ![true, false, true]) then 23
      else if e.1 = s(![true, false, true], ![true, true, true]) then 29
      else if e.1 = s(![true, true, true], ![false, true, true]) then 31
      else if e.1 = s(![false, true, true], ![false, false, true]) then 37
      else if e.1 = s(![false, false, false], ![false, false, true]) then 11
      else if e.1 = s(![true, false, false], ![true, false, true]) then 13
      else if e.1 = s(![true, true, false], ![true, true, true]) then 17
      else if e.1 = s(![false, true, false], ![false, true, true]) then 19 else 0 := by
  unfold fig11Q3LeftCollision; rfl

/-- `fig11Q3LeftCollision` is a consecutive-prime edge labeling of `Q_3` with weight collision
`21 = 21` at `![false, false, false]` and `![true, false, false]`. -/
theorem fig11Q3LeftCollision_spec :
    IsConsecutivePrimeEdgeLabeling (SimpleGraph.hypercubeGraph 3) fig11Q3LeftCollision ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3LeftCollision ![false,false,false] = 21 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3LeftCollision ![true,false,false] = 21 ∧
      ¬ IsPrimeAntimagicLabeling (SimpleGraph.hypercubeGraph 3) fig11Q3LeftCollision := by
  have hcon := isConsecutivePrimeEdgeLabeling_of_edges (edges := q3Edges)
    (f := fig11Q3LeftCollision) (by (repeat' apply And.intro) <;> decide)
  have hbl : (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3LeftCollision
      ![false, false, false] = 21 := by rw [inducedWeight_eq_vertWeightSum]; decide
  have hbr : (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3LeftCollision
      ![true, false, false] = 21 := by rw [inducedWeight_eq_vertWeightSum]; decide
  exact ⟨hcon, hbl, hbr, fun h ↦ absurd (h.injective_inducedWeight (hbl.trans hbr.symm))
    (by decide)⟩

/-- Valid consecutive-prime antimagic labeling of `Q_3` with vertex weights
`20, 18, 25, 31, 71, 65, 77, 87`. -/
def fig11Q3RightValid : (SimpleGraph.hypercubeGraph 3).EdgeLabeling ℕ := fun e ↦
  if e.1 = s(![false, false, false], ![true, false, false]) then 2
  else if e.1 = s(![true, false, false], ![true, true, false]) then 3
  else if e.1 = s(![true, true, false], ![false, true, false]) then 5
  else if e.1 = s(![false, true, false], ![false, false, false]) then 7
  else if e.1 = s(![false, false, true], ![true, false, true]) then 23
  else if e.1 = s(![true, false, true], ![true, true, true]) then 29
  else if e.1 = s(![true, true, true], ![false, true, true]) then 31
  else if e.1 = s(![false, true, true], ![false, false, true]) then 37
  else if e.1 = s(![false, false, false], ![false, false, true]) then 11
  else if e.1 = s(![true, false, false], ![true, false, true]) then 13
  else if e.1 = s(![true, true, false], ![true, true, true]) then 17
  else if e.1 = s(![false, true, false], ![false, true, true]) then 19 else 0

lemma fig11Q3RightValid_def : fig11Q3RightValid = fun e ↦
    if e.1 = s(![false, false, false], ![true, false, false]) then 2
    else if e.1 = s(![true, false, false], ![true, true, false]) then 3
    else if e.1 = s(![true, true, false], ![false, true, false]) then 5
    else if e.1 = s(![false, true, false], ![false, false, false]) then 7
    else if e.1 = s(![false, false, true], ![true, false, true]) then 23
    else if e.1 = s(![true, false, true], ![true, true, true]) then 29
    else if e.1 = s(![true, true, true], ![false, true, true]) then 31
    else if e.1 = s(![false, true, true], ![false, false, true]) then 37
    else if e.1 = s(![false, false, false], ![false, false, true]) then 11
    else if e.1 = s(![true, false, false], ![true, false, true]) then 13
    else if e.1 = s(![true, true, false], ![true, true, true]) then 17
    else if e.1 = s(![false, true, false], ![false, true, true]) then 19 else 0 := by
  unfold fig11Q3RightValid; rfl

@[simp]
lemma fig11Q3RightValid_apply (e : (SimpleGraph.hypercubeGraph 3).edgeSet) :
    fig11Q3RightValid e =
      if e.1 = s(![false, false, false], ![true, false, false]) then 2
      else if e.1 = s(![true, false, false], ![true, true, false]) then 3
      else if e.1 = s(![true, true, false], ![false, true, false]) then 5
      else if e.1 = s(![false, true, false], ![false, false, false]) then 7
      else if e.1 = s(![false, false, true], ![true, false, true]) then 23
      else if e.1 = s(![true, false, true], ![true, true, true]) then 29
      else if e.1 = s(![true, true, true], ![false, true, true]) then 31
      else if e.1 = s(![false, true, true], ![false, false, true]) then 37
      else if e.1 = s(![false, false, false], ![false, false, true]) then 11
      else if e.1 = s(![true, false, false], ![true, false, true]) then 13
      else if e.1 = s(![true, true, false], ![true, true, true]) then 17
      else if e.1 = s(![false, true, false], ![false, true, true]) then 19 else 0 := by
  unfold fig11Q3RightValid; rfl

/-- `fig11Q3RightValid` is a consecutive-prime antimagic labeling of `Q_3` with vertex weights
`20, 18, 25, 31, 71, 65, 77, 87`. -/
theorem isConsecutivePrimeAntimagic_q3 :
    IsConsecutivePrimeAntimagicLabeling (SimpleGraph.hypercubeGraph 3) fig11Q3RightValid ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![false, false, false] = 20 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![true, false, false] = 18 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![true, true, false] = 25 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![false, true, false] = 31 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![false, false, true] = 71 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![true, false, true] = 65 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![true, true, true] = 77 ∧
      (SimpleGraph.hypercubeGraph 3).inducedWeight fig11Q3RightValid ![false, true, true] = 87 ∧
      IsConsecutivePrimeAntimagic (SimpleGraph.hypercubeGraph 3) := by
  have hlab := isConsecutivePrimeAntimagicLabeling_of_edges (edges := q3Edges)
    (f := fig11Q3RightValid) (by (repeat' apply And.intro) <;> decide)
  refine ⟨hlab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    isConsecutivePrimeAntimagic_iff.mpr ⟨fig11Q3RightValid, hlab⟩⟩ <;>
    · simp_rw [inducedWeight_eq_vertWeightSum]; decide

end Fig11Q3

/-! ### 5. Complete Bipartite Graph `K_{3,3}` -/

section Fig13K33

private def k33Edges : List ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
  [ (.inl 0, .inr 0), (.inl 0, .inr 1), (.inl 0, .inr 2), (.inl 1, .inr 0), (.inl 1, .inr 1),
    (.inl 1, .inr 2), (.inl 2, .inr 0), (.inl 2, .inr 1), (.inl 2, .inr 2) ]

/-- Colliding consecutive-prime edge labeling on `K_{3,3}` where vertices `.inl 1` and `.inr 1`
both receive induced weight `39`. -/
def fig13K33LeftCollision : (completeBipartiteGraph (Fin 3) (Fin 3)).EdgeLabeling ℕ := fun e ↦
  if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
  else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
  else if e.1 = s(.inl 1, .inr 1) then 13 else if e.1 = s(.inl 1, .inr 2) then 19
  else if e.1 = s(.inl 2, .inr 0) then 11 else if e.1 = s(.inl 2, .inr 1) then 23
  else if e.1 = s(.inl 2, .inr 2) then 17 else 0

lemma fig13K33LeftCollision_def : fig13K33LeftCollision = fun e ↦
    if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
    else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
    else if e.1 = s(.inl 1, .inr 1) then 13 else if e.1 = s(.inl 1, .inr 2) then 19
    else if e.1 = s(.inl 2, .inr 0) then 11 else if e.1 = s(.inl 2, .inr 1) then 23
    else if e.1 = s(.inl 2, .inr 2) then 17 else 0 := by
  unfold fig13K33LeftCollision; rfl

@[simp]
lemma fig13K33LeftCollision_apply (e : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet) :
    fig13K33LeftCollision e =
      if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
      else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
      else if e.1 = s(.inl 1, .inr 1) then 13 else if e.1 = s(.inl 1, .inr 2) then 19
      else if e.1 = s(.inl 2, .inr 0) then 11 else if e.1 = s(.inl 2, .inr 1) then 23
      else if e.1 = s(.inl 2, .inr 2) then 17 else 0 := by
  unfold fig13K33LeftCollision; rfl

/-- `fig13K33LeftCollision` is a consecutive-prime edge labeling of `K_{3,3}` with weight
collision `39 = 39` at `.inl 1` and `.inr 1`. -/
theorem fig13K33LeftCollision_spec :
    IsConsecutivePrimeEdgeLabeling (completeBipartiteGraph (Fin 3) (Fin 3))
        fig13K33LeftCollision ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33LeftCollision (.inl 1) = 39 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33LeftCollision (.inr 1) = 39 ∧
      ¬ IsPrimeAntimagicLabeling (completeBipartiteGraph (Fin 3) (Fin 3))
        fig13K33LeftCollision := by
  let _ := decAdjCompleteBipartite 3 3
  have hcon := isConsecutivePrimeEdgeLabeling_of_edges (edges := k33Edges)
    (f := fig13K33LeftCollision) (by (repeat' apply And.intro) <;> decide)
  have hl : (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33LeftCollision
      (.inl 1) = 39 := by rw [inducedWeight_eq_vertWeightSum]; decide
  have hr : (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33LeftCollision
      (.inr 1) = 39 := by rw [inducedWeight_eq_vertWeightSum]; decide
  exact ⟨hcon, hl, hr, fun h ↦ absurd (h.injective_inducedWeight (hl.trans hr.symm)) (by decide)⟩

/-- Valid consecutive-prime antimagic labeling of `K_{3,3}` with vertex weights
`10, 37, 53, 20, 35, 45`. -/
def fig13K33RightValid : (completeBipartiteGraph (Fin 3) (Fin 3)).EdgeLabeling ℕ := fun e ↦
  if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
  else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
  else if e.1 = s(.inl 1, .inr 1) then 13 else if e.1 = s(.inl 1, .inr 2) then 17
  else if e.1 = s(.inl 2, .inr 0) then 11 else if e.1 = s(.inl 2, .inr 1) then 19
  else if e.1 = s(.inl 2, .inr 2) then 23 else 0

lemma fig13K33RightValid_def : fig13K33RightValid = fun e ↦
    if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
    else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
    else if e.1 = s(.inl 1, .inr 1) then 13 else if e.1 = s(.inl 1, .inr 2) then 17
    else if e.1 = s(.inl 2, .inr 0) then 11 else if e.1 = s(.inl 2, .inr 1) then 19
    else if e.1 = s(.inl 2, .inr 2) then 23 else 0 := by
  unfold fig13K33RightValid; rfl

@[simp]
lemma fig13K33RightValid_apply (e : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet) :
    fig13K33RightValid e =
      if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
      else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
      else if e.1 = s(.inl 1, .inr 1) then 13 else if e.1 = s(.inl 1, .inr 2) then 17
      else if e.1 = s(.inl 2, .inr 0) then 11 else if e.1 = s(.inl 2, .inr 1) then 19
      else if e.1 = s(.inl 2, .inr 2) then 23 else 0 := by
  unfold fig13K33RightValid; rfl

/-- `fig13K33RightValid` is a consecutive-prime antimagic labeling of `K_{3,3}` with vertex weights
`10, 37, 53, 20, 35, 45`. -/
theorem isConsecutivePrimeAntimagic_k33 :
    IsConsecutivePrimeAntimagicLabeling (completeBipartiteGraph (Fin 3) (Fin 3))
        fig13K33RightValid ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33RightValid (.inl 0) = 10 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33RightValid (.inl 1) = 37 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33RightValid (.inl 2) = 53 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33RightValid (.inr 0) = 20 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33RightValid (.inr 1) = 35 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).inducedWeight fig13K33RightValid (.inr 2) = 45 ∧
      IsConsecutivePrimeAntimagic (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let _ := decAdjCompleteBipartite 3 3
  have hlab := isConsecutivePrimeAntimagicLabeling_of_edges (edges := k33Edges)
    (f := fig13K33RightValid) (by (repeat' apply And.intro) <;> decide)
  refine ⟨hlab, ?_, ?_, ?_, ?_, ?_, ?_,
    isConsecutivePrimeAntimagic_iff.mpr ⟨fig13K33RightValid, hlab⟩⟩ <;>
    · simp_rw [inducedWeight_eq_vertWeightSum]; decide

end Fig13K33

end Papers.arxiv_2403_17969
