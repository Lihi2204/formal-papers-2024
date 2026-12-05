module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06132.UnicyclicFivePatterns

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Characterization of Disconnected $3$-Distance Graphs on $C_5$-Unicyclic Graphs

Necessary and sufficient structural characterization of finite unicyclic graphs with induced cycle
$C_5$ whose $3$-distance graph is disconnected, together with concrete finite unicyclic
counterexamples for the boundary omissions in the compiled source statement, under standard Lean
axioms for S. R. Musawi and S. H. Jafari, *Connectivity of $3$-distance graphs*
(`arXiv:2403.06132v1`).

## Main declarations

- Boundary & errata counterexample graphs and theorems:
  - `c5TwoNonadjDoubleLeavesGraph`, `c5TwoNonadjDoubleLeavesCycleEmb`,
    `not_connected_distGraph_three_c5TwoNonadjDoubleLeavesGraph`: edgeless off-cycle case
    ($\mathrm{height}(T) \le 1$) with $\deg_G(x_1) = 4 > 3$ and disconnected $D_3(G)$.
  - `c5TwoNonadjLeavesReflEmb`, `c5TwoNonadjLeavesGraph_root_innerNode_dist_zero`: Case 2(i)
    root vertex $u = x_1$ that is an inner node of $G$ at distance $0 \ne 3k + 1$ with
    disconnected $D_3(G)$.
  - `c5AmbientInnerCounterexampleGraph`, `c5AmbientInnerCycleEmb`,
    `c5AmbientInnerCounterexampleGraph_props`: Case 2(ii) unicyclic graph with connected $D_3(G)$
    whose root tree $T \cong \mathrm{GDS}(1, 2, 1)$ has no intrinsic inner nodes
    (`¬IsInnerNode T u`), whereas
    vertex `5` is an ambient inner node (`IsInnerNode G 5`) at distance $1 \not\equiv 0 \pmod 3$.
- Sharp structural predicate & main equivalences: `IsDisconnectedC5Unicyclic`,
  `isDisconnectedC5Unicyclic_def`, `not_connected_distGraph_three_c5_iff`,
  `not_connected_distGraph_three_c5_iff_of_isCycle`.

## Source correspondence

Section 2 (`main.tex`, lines 405–445):
- `\label{the213}`: `IsDisconnectedC5Unicyclic`, `not_connected_distGraph_three_c5_iff`,
  `not_connected_distGraph_three_c5_iff_of_isCycle`.

## Formalization Notes

In `\label{the213}` (`main.tex`, lines 405–421,
`arXiv:2403.06132v1`):
1. In items 1(i) and 2(i) (lines 412, 416), $\deg_G(x_1) = 3$ is forced only when the root
   component $T$ has height at least $2$; when every vertex of $T$ has distance at most $1$ from
   $x_1$ ($G - H$ edgeless), arbitrary $\deg_G(x_1) \ge 3$ leaves $D_3(G)$ disconnected
   (`not_connected_distGraph_three_c5TwoNonadjDoubleLeavesGraph`).
2. In items 1(i) and 2(i) (lines 412, 416), $d(u, x_1) = 3k + 1$ applies to inner nodes
   $u \ne x_1$; at $u = x_1$, $d(x_1, x_1) = 0 \ne 3k + 1$ while $D_3(G)$ is disconnected
   (`c5TwoNonadjLeavesGraph_root_innerNode_dist_zero`).
3. In items 1(i), 1(ii), 2(i), and 2(ii) (lines 412–418), "inner node of $T$" must be read as an
   ambient inner node of $G$ lying in $V(T)$ (`InC5RootComp G f u` and `IsInnerNode G u`), matching
   the proof's application of `\label{lem211}` and `\label{lem212}` (`main.tex`, lines 435–437);
   reading it intrinsically as `IsInnerNode T u` fails on
   `c5AmbientInnerCounterexampleGraph_props`.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 1. Boundary Counterexamples and Disconnection Characterization for $C_5$ -/

section DisconnectedC5Characterization

/-- Unicyclic graph on $9$ vertices ($C_5$ `0..4` with pendant leaves `0 - 5`, `0 - 6`, `3 - 7`,
`3 - 8`) witnessing that when every root-component vertex has distance at most $1$ to `f 0`,
`G.degree (f 0)` need not equal $3$ for $D_3(G)$ to be disconnected. -/
def c5TwoNonadjDoubleLeavesGraph : SimpleGraph (Fin 9) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (0, 6), (3, 7), (3, 8)]
    (by decide)
instance instDecidableRelC5TwoNonadjDoubleLeavesGraphAdj :
    DecidableRel c5TwoNonadjDoubleLeavesGraph.Adj := instDecidableRelC5GraphOfEdges _ _

/-- Canonical induced $5$-cycle embedding `cycleGraph 5 ↪g c5TwoNonadjDoubleLeavesGraph`. -/
def c5TwoNonadjDoubleLeavesCycleEmb : cycleGraph 5 ↪g c5TwoNonadjDoubleLeavesGraph where
  toEmbedding := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- `c5TwoNonadjDoubleLeavesGraph` is unicyclic with `deg(0) = deg(3) = 4`, no cycle vertex of
degree $3$, `IsC5TreeUnionIsolated`, root-component height $1$, and disconnected $3$-distance
graph. -/
theorem not_connected_distGraph_three_c5TwoNonadjDoubleLeavesGraph :
    c5TwoNonadjDoubleLeavesGraph.IsUnicyclic ∧
      c5TwoNonadjDoubleLeavesGraph.degree (c5TwoNonadjDoubleLeavesCycleEmb 0) = 4 ∧
      c5TwoNonadjDoubleLeavesGraph.degree (c5TwoNonadjDoubleLeavesCycleEmb 3) = 4 ∧
      (∀ i : Fin 5,
        c5TwoNonadjDoubleLeavesGraph.degree (c5TwoNonadjDoubleLeavesCycleEmb i) ≠ 3) ∧
      IsC5TreeUnionIsolated c5TwoNonadjDoubleLeavesGraph c5TwoNonadjDoubleLeavesCycleEmb ∧
      ¬(c5TwoNonadjDoubleLeavesGraph.distGraph 3).Connected := by
  refine ⟨isUnicyclic_of_bfs_and_degSum (by decide) (by decide), by decide, by decide,
    fun i ↦ by fin_cases i <;> decide, fun ⟨u, hu⟩ ⟨w, hw⟩ hnr hadj ↦ ?_,
    not_connected_distGraph_three_of_bfsBool (by decide) (by decide)⟩
  change c5TwoNonadjDoubleLeavesGraph.Adj u w at hadj
  have hu056 : u = 0 ∨ u = 5 ∨ u = 6 := by
    fin_cases u <;> fin_cases w
    all_goals try exact absurd hadj (by decide)
    all_goals try exact False.elim (hu (by decide))
    all_goals try exact False.elim (hw (by decide))
    all_goals simp
  rcases hu056 with rfl | rfl | rfl
  · exact hnr (Reachable.refl _)
  · exact hnr (Adj.reachable (by decide : c5TwoNonadjDoubleLeavesGraph.Adj 0 5))
  · exact hnr (Adj.reachable (by decide : c5TwoNonadjDoubleLeavesGraph.Adj 0 6))

/-- Reflected $5$-cycle embedding `0 ↦ 0, 1 ↦ 4, 2 ↦ 3, 3 ↦ 2, 4 ↦ 1` into
`c5TwoNonadjLeavesGraph`, placing the two degree-$3$ cycle vertices at indices `0` and `3`. -/
def c5TwoNonadjLeavesReflEmb : cycleGraph 5 ↪g c5TwoNonadjLeavesGraph where
  toEmbedding :=
    ⟨![0, 4, 3, 2, 1], fun i j h ↦ by revert h; fin_cases i <;> fin_cases j <;> decide⟩
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Under `c5TwoNonadjLeavesReflEmb`, `c5TwoNonadjLeavesGraph` satisfies `deg(f 0) = deg(f 3) = 3`,
`deg(f 1) = deg(f 2) = deg(f 4) = 2`, `IsC5TreeUnionIsolated`, and `¬(distGraph 3).Connected`,
while `u = f 0` lies in `InC5RootComp` and satisfies `IsInnerNode c5TwoNonadjLeavesGraph (f 0)` at
distance `0 ≠ 3 * k + 1`. -/
theorem c5TwoNonadjLeavesGraph_root_innerNode_dist_zero :
    let G := c5TwoNonadjLeavesGraph
    let f := c5TwoNonadjLeavesReflEmb
    G.IsUnicyclic ∧ G.degree (f 0) = 3 ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧
      G.degree (f 3) = 3 ∧ G.degree (f 4) = 2 ∧ IsC5TreeUnionIsolated G f ∧
      ¬(G.distGraph 3).Connected ∧ InC5RootComp G f (f 0) ∧ IsInnerNode G (f 0) ∧
      ∀ k : ℕ, G.dist (f 0) (f 0) ≠ 3 * k + 1 := by
  refine ⟨not_connected_distGraph_three_c5TwoNonadjLeavesGraph.1, by decide, by decide, by decide,
    by decide, by decide, fun u w hnr hadj ↦ ?_,
    not_connected_distGraph_three_c5TwoNonadjLeavesGraph.2.2.2.2.2.2,
    ⟨mem_compl_c5Four _, Reachable.refl _⟩, isInnerNode_iff_degree.mpr (by decide), by simp⟩
  rcases u with ⟨u, hu⟩; rcases w with ⟨w, hw⟩
  change c5TwoNonadjLeavesGraph.Adj u w at hadj
  have hu05 : u = 0 ∨ u = 5 := by
    fin_cases u <;> fin_cases w
    all_goals try exact absurd hadj (by decide)
    all_goals try exact False.elim (hu (by decide))
    all_goals try exact False.elim (hw (by decide))
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hu05 with rfl | rfl
  · exact hnr (Reachable.refl _)
  · exact hnr (Adj.reachable (by decide : c5TwoNonadjLeavesGraph.Adj 0 5))

/-- Unicyclic graph on $10$ vertices ($C_5$ `0..4` with root tree `0 - 5 - 6 - 9`, `5 - 7` and
adjacent leaf `4 - 8`) witnessing that the adjacent-degree inner-node condition requires ambient
`IsInnerNode G u` rather than
intrinsic `IsInnerNode T u` on the root component `T`. -/
def c5AmbientInnerCounterexampleGraph : SimpleGraph (Fin 10) :=
  c5GraphOfEdges
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 9), (5, 7), (4, 8)] (by decide)

instance instDecidableRelC5AmbientInnerCounterexampleGraphAdj :
    DecidableRel c5AmbientInnerCounterexampleGraph.Adj := instDecidableRelC5GraphOfEdges _ _

/-- Canonical induced $5$-cycle embedding `cycleGraph 5 ↪g c5AmbientInnerCounterexampleGraph`. -/
def c5AmbientInnerCycleEmb : cycleGraph 5 ↪g c5AmbientInnerCounterexampleGraph where
  toEmbedding := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- `c5AmbientInnerCounterexampleGraph` is unicyclic with `(distGraph 3).Connected`, cycle degrees
`(3, 2, 2, 2, 3)`, and `IsC5TreeUnionIsolated`; its root component `T` has no intrinsic inner nodes
(`¬IsInnerNode T u`), whereas vertex `5` in `T` is an ambient inner node of `G` at distance `1`
(`¬(3 ∣ dist 5 0)`). -/
theorem c5AmbientInnerCounterexampleGraph_props :
    let G := c5AmbientInnerCounterexampleGraph
    let f := c5AmbientInnerCycleEmb
    G.IsUnicyclic ∧ (G.distGraph 3).Connected ∧
      G.degree (f 0) = 3 ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧ G.degree (f 3) = 2 ∧
      G.degree (f 4) = 3 ∧ IsC5TreeUnionIsolated G f ∧
      (∀ u : ↥{w : Fin 10 | InC5RootComp G f w},
        ¬IsInnerNode (G.induce {w : Fin 10 | InC5RootComp G f w}) u) ∧
      InC5RootComp G f 5 ∧ IsInnerNode G 5 ∧ ¬(3 ∣ G.dist 5 (f 0)) := by
  let G := c5AmbientInnerCounterexampleGraph; let f := c5AmbientInnerCycleEmb
  let S : Set (Fin 10) := ({f 1, f 2, f 3, f 4} : Set (Fin 10))ᶜ
  have hUni : G.IsUnicyclic := isUnicyclic_of_bfs_and_degSum (by decide) (by decide)
  have h0S : (0 : Fin 10) ∈ S := mem_compl_c5Four f
  have h5S : (5 : Fin 10) ∈ S := by decide
  have h6S : (6 : Fin 10) ∈ S := by decide
  have h7S : (7 : Fin 10) ∈ S := by decide
  have h9S : (9 : Fin 10) ∈ S := by decide
  have hr5 : (G.induce S).Reachable ⟨0, h0S⟩ ⟨5, h5S⟩ := Adj.reachable (by decide : G.Adj 0 5)
  have hr6 : (G.induce S).Reachable ⟨0, h0S⟩ ⟨6, h6S⟩ :=
    hr5.trans (Adj.reachable (by decide : G.Adj 5 6))
  have hr7 : (G.induce S).Reachable ⟨0, h0S⟩ ⟨7, h7S⟩ :=
    hr5.trans (Adj.reachable (by decide : G.Adj 5 7))
  have hr9 : (G.induce S).Reachable ⟨0, h0S⟩ ⟨9, h9S⟩ :=
    hr6.trans (Adj.reachable (by decide : G.Adj 6 9))
  have hIso : IsC5TreeUnionIsolated G f := fun ⟨u, hu⟩ ⟨w, hw⟩ hnr hadj ↦ by
    change G.Adj u w at hadj
    have hu_mem : u = 0 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 := by
      fin_cases u <;> fin_cases w
      all_goals try exact absurd hadj (by decide)
      all_goals try exact False.elim (hu (by decide))
      all_goals try exact False.elim (hw (by decide))
      all_goals simp
    rcases hu_mem with rfl | rfl | rfl | rfl | rfl
    · exact hnr (Reachable.refl _)
    · exact hnr hr5
    · exact hnr hr6
    · exact hnr hr7
    · exact hnr hr9
  have hRoot_mem : ∀ x : Fin 10, InC5RootComp G f x → x = 0 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 := by
    intro x ⟨hxS, hrx⟩
    fin_cases x
    · exact Or.inl rfl
    · exact False.elim (hxS (by decide))
    · exact False.elim (hxS (by decide))
    · exact False.elim (hxS (by decide))
    · exact False.elim (hxS (by decide))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exfalso
      obtain ⟨p⟩ := hrx
      match p.reverse with
      | .cons (v := z) hadj _ =>
        have hzS := z.2; change G.Adj 8 z.1 at hadj
        revert hadj hzS; fin_cases z <;> decide
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨hUni, connected_distGraph_three_of_bfsBool (by decide), by decide, by decide, by decide,
    by decide, by decide, hIso, fun u huIn ↦ ?_, ⟨h5S, hr5⟩,
    isInnerNode_iff_degree.mpr (by decide), ?_⟩
  · obtain ⟨⟨v₁, v₂, v₃, h12, h13, h23, hv1, hv2, hv3⟩,
        ⟨w₁, w₂, hw12, hw1, hw2, ⟨z₁, hz1_ne, hz1⟩, ⟨z₂, hz2_ne, hz2⟩⟩⟩ :=
      (isInnerNode_def _ u).mp huIn
    have h12' : v₁.1 ≠ v₂.1 := Subtype.coe_ne_coe.mpr h12
    have h13' : v₁.1 ≠ v₃.1 := Subtype.coe_ne_coe.mpr h13
    have h23' : v₂.1 ≠ v₃.1 := Subtype.coe_ne_coe.mpr h23
    have hv1M := hRoot_mem v₁.1 v₁.2; have hv2M := hRoot_mem v₂.1 v₂.2
    have hv3M := hRoot_mem v₃.1 v₃.2
    change G.Adj u.1 v₁.1 at hv1; change G.Adj u.1 v₂.1 at hv2; change G.Adj u.1 v₃.1 at hv3
    rcases hRoot_mem u.1 u.2 with hu0 | hu5 | hu6 | hu7 | hu9
    · rw [hu0] at hv1 hv2; rcases hv1M with h | h | h | h | h <;> rw [h] at hv1 h12' <;>
        try exact absurd hv1 (by decide)
      rcases hv2M with h | h | h | h | h <;> rw [h] at hv2 h12' <;>
        first | exact absurd hv2 (by decide) | exact h12' rfl
    · have hw6 : ∀ w z : ↥{x : Fin 10 | InC5RootComp G f x},
          G.Adj 5 w.1 → z.1 ≠ 5 → G.Adj w.1 z.1 → w.1 = 6 := fun w z h5w hz5 hwz ↦ by
        rcases hRoot_mem w.1 w.2 with hw | hw | hw | hw | hw <;> rw [hw] at h5w hwz
        · rcases hRoot_mem z.1 z.2 with hz | hz | hz | hz | hz <;> rw [hz] at hz5 hwz <;>
            first | exact absurd hwz (by decide) | exact False.elim (hz5 rfl)
        · exact absurd h5w (by decide)
        · exact hw
        · rcases hRoot_mem z.1 z.2 with hz | hz | hz | hz | hz <;> rw [hz] at hz5 hwz <;>
            first | exact absurd hwz (by decide) | exact False.elim (hz5 rfl)
        · exact absurd h5w (by decide)
      change G.Adj u.1 w₁.1 at hw1; change G.Adj u.1 w₂.1 at hw2
      change G.Adj w₁.1 z₁.1 at hz1; change G.Adj w₂.1 z₂.1 at hz2
      rw [hu5] at hw1 hw2
      have h1 := hw6 w₁ z₁ hw1 (fun h ↦ hz1_ne (Subtype.ext (h.trans hu5.symm))) hz1
      have h2 := hw6 w₂ z₂ hw2 (fun h ↦ hz2_ne (Subtype.ext (h.trans hu5.symm))) hz2
      exact hw12 (Subtype.ext (h1.trans h2.symm))
    · rw [hu6] at hv1 hv2 hv3
      rcases hv1M with h | h | h | h | h <;> rw [h] at hv1 h12' h13' <;>
        try exact absurd hv1 (by decide)
      all_goals
        rcases hv2M with h' | h' | h' | h' | h' <;> rw [h'] at hv2 h12' h23' <;>
          try exact absurd hv2 (by decide)
        all_goals
          rcases hv3M with h'' | h'' | h'' | h'' | h'' <;> rw [h''] at hv3 h13' h23' <;>
            first | exact absurd hv3 (by decide) | exact h12' rfl | exact h13' rfl | exact h23' rfl
    · rw [hu7] at hv1 hv2; rcases hv1M with h | h | h | h | h <;> rw [h] at hv1 h12' <;>
        try exact absurd hv1 (by decide)
      rcases hv2M with h | h | h | h | h <;> rw [h] at hv2 h12' <;>
        first | exact absurd hv2 (by decide) | exact h12' rfl
    · rw [hu9] at hv1 hv2; rcases hv1M with h | h | h | h | h <;> rw [h] at hv1 h12' <;>
        try exact absurd hv1 (by decide)
      rcases hv2M with h | h | h | h | h <;> rw [h] at hv2 h12' <;>
        first | exact absurd hv2 (by decide) | exact h12' rfl
  · change ¬(3 ∣ G.dist 5 0)
    rw [dist_eq_one_iff_adj.mpr (by decide : G.Adj 5 0)]; omega

/-- Structural disjunction characterizing finite $C_5$-unicyclic graphs whose $3$-distance graph is
disconnected, excluding `u = f 0` in the non-adjacent inner-node conditions and allowing
`3 ≤ G.degree (f 0)` when every root-component vertex has distance at most $1$ to `f 0`. -/
def IsDisconnectedC5Unicyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ f : cycleGraph 5 ↪g G,
    ((3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ 3 ≤ G.degree (f 2) ∧
        3 ≤ G.degree (f 3) ∧ G.degree (f 4) = 2 ∧ IsC5TreeUnionIsolated G f ∧
        (G.degree (f 0) = 3 ∨ ∀ w : V, InC5RootComp G f w → G.dist w (f 0) ≤ 1) ∧
        ∀ u : V, InC5RootComp G f u → u ≠ f 0 → IsInnerNode G u →
          ∃ k : ℕ, G.dist u (f 0) = 3 * k + 1) ∨
      (3 ≤ G.degree (f 0) ∧ 3 ≤ G.degree (f 1) ∧ G.degree (f 2) = 2 ∧
        G.degree (f 3) = 2 ∧ 3 ≤ G.degree (f 4) ∧ IsC5TreeUnionIsolated G f ∧
        ∀ u : V, InC5RootComp G f u → IsInnerNode G u → 3 ∣ G.dist u (f 0))) ∨
    ((3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧
        3 ≤ G.degree (f 3) ∧ G.degree (f 4) = 2 ∧ IsC5TreeUnionIsolated G f ∧
        (G.degree (f 0) = 3 ∨ ∀ w : V, InC5RootComp G f w → G.dist w (f 0) ≤ 1) ∧
        ∀ u : V, InC5RootComp G f u → u ≠ f 0 → IsInnerNode G u →
          ∃ k : ℕ, G.dist u (f 0) = 3 * k + 1) ∨
      (3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧
        G.degree (f 3) = 2 ∧ 3 ≤ G.degree (f 4) ∧ IsC5TreeUnionIsolated G f ∧
        ∀ u : V, InC5RootComp G f u → IsInnerNode G u → 3 ∣ G.dist u (f 0))) ∨
    (3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧
      G.degree (f 3) = 2 ∧ G.degree (f 4) = 2 ∧
      ∀ u v : ↥({f 3, f 4} : Set V)ᶜ,
        IsInnerNode (G.induce ({f 3, f 4} : Set V)ᶜ) u →
        IsInnerNode (G.induce ({f 3, f 4} : Set V)ᶜ) v →
        3 ∣ (G.induce ({f 3, f 4} : Set V)ᶜ).dist u v) ∨
    (∀ i : Fin 5, G.degree (f i) = 2)

@[simp, grind =]
theorem isDisconnectedC5Unicyclic_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsDisconnectedC5Unicyclic G ↔
      ∃ f : cycleGraph 5 ↪g G,
        ((3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ 3 ≤ G.degree (f 2) ∧
            3 ≤ G.degree (f 3) ∧ G.degree (f 4) = 2 ∧ IsC5TreeUnionIsolated G f ∧
            (G.degree (f 0) = 3 ∨ ∀ w : V, InC5RootComp G f w → G.dist w (f 0) ≤ 1) ∧
            ∀ u : V, InC5RootComp G f u → u ≠ f 0 → IsInnerNode G u →
              ∃ k : ℕ, G.dist u (f 0) = 3 * k + 1) ∨
          (3 ≤ G.degree (f 0) ∧ 3 ≤ G.degree (f 1) ∧ G.degree (f 2) = 2 ∧
            G.degree (f 3) = 2 ∧ 3 ≤ G.degree (f 4) ∧ IsC5TreeUnionIsolated G f ∧
            ∀ u : V, InC5RootComp G f u → IsInnerNode G u → 3 ∣ G.dist u (f 0))) ∨
        ((3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧
            3 ≤ G.degree (f 3) ∧ G.degree (f 4) = 2 ∧ IsC5TreeUnionIsolated G f ∧
            (G.degree (f 0) = 3 ∨ ∀ w : V, InC5RootComp G f w → G.dist w (f 0) ≤ 1) ∧
            ∀ u : V, InC5RootComp G f u → u ≠ f 0 → IsInnerNode G u →
              ∃ k : ℕ, G.dist u (f 0) = 3 * k + 1) ∨
          (3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧
            G.degree (f 3) = 2 ∧ 3 ≤ G.degree (f 4) ∧ IsC5TreeUnionIsolated G f ∧
            ∀ u : V, InC5RootComp G f u → IsInnerNode G u → 3 ∣ G.dist u (f 0))) ∨
        (3 ≤ G.degree (f 0) ∧ G.degree (f 1) = 2 ∧ G.degree (f 2) = 2 ∧
          G.degree (f 3) = 2 ∧ G.degree (f 4) = 2 ∧
          ∀ u v : ↥({f 3, f 4} : Set V)ᶜ,
            IsInnerNode (G.induce ({f 3, f 4} : Set V)ᶜ) u →
            IsInnerNode (G.induce ({f 3, f 4} : Set V)ᶜ) v →
            3 ∣ (G.induce ({f 3, f 4} : Set V)ᶜ).dist u v) ∨
        (∀ i : Fin 5, G.degree (f i) = 2) := Iff.rfl

private def c5Rot (k : Fin 5) : cycleGraph 5 ↪g cycleGraph 5 where
  toEmbedding := ⟨fun i ↦ i + k, add_left_injective k⟩
  map_rel_iff' {i j} := by revert k i j; decide
private def c5Refl : cycleGraph 5 ↪g cycleGraph 5 where
  toEmbedding := ⟨fun i ↦ -i, neg_injective⟩
  map_rel_iff' {i j} := by revert i j; decide
private lemma c5_dihedral_cases (b : Fin 5 → Bool) :
    (∀ i : Fin 5, b i = false) ∨
    (∃ k : Fin 5, b k = true ∧ b (1 + k) = false ∧ b (2 + k) = false ∧
      b (3 + k) = false ∧ b (4 + k) = false) ∨
    (∃ k : Fin 5, b k = true ∧ b (1 + k) = false ∧ b (2 + k) = false ∧
      b (3 + k) = true ∧ b (4 + k) = false) ∨
    (∃ k : Fin 5, b k = true ∧ b (1 + k) = false ∧ b (2 + k) = false ∧
      b (3 + k) = false ∧ b (4 + k) = true) ∨
    (∃ k : Fin 5, b k = true ∧ b (1 + k) = false ∧ b (2 + k) = true ∧
      b (3 + k) = true ∧ b (4 + k) = false) ∨
    (∃ k : Fin 5, b k = true ∧ b (1 + k) = true ∧ b (2 + k) = false ∧
      b (3 + k) = false ∧ b (4 + k) = true) ∨
    (∃ k : Fin 5, b k = true ∧ b (1 + k) = true ∧ b (2 + k) = true ∧ b (4 + k) = true) := by
  revert b; decide

private lemma c5_two_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : cycleGraph 5 ↪g G) (i : Fin 5) : 2 ≤ G.degree (f i) := by
  classical
  have h1 : (cycleGraph 5).Adj i (i - 1) := by fin_cases i <;> decide
  have h2 : (cycleGraph 5).Adj i (i + 1) := by fin_cases i <;> decide
  have hne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  rw [← card_neighborFinset_eq_degree]
  have hsub : ({f (i - 1), f (i + 1)} : Finset V) ⊆ G.neighborFinset (f i) := fun x hx ↦ by
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact f.map_rel_iff.mpr h1
    · rw [Finset.mem_singleton.mp hx']; exact f.map_rel_iff.mpr h2
  have hcard : ({f (i - 1), f (i + 1)} : Finset V).card = 2 :=
    Finset.card_pair (f.injective.ne hne)
  exact hcard ▸ Finset.card_le_card hsub

private lemma eq_of_proj_of_deg_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) {i : Fin 5} (hdeg : G.degree (f i) = 2) {v : V}
    (hv : unicyclicProj hG v = f i) : v = f i := by
  classical
  have hc1 : (cycleGraph 5).Adj i (i - 1) := by fin_cases i <;> decide
  have hc2 : (cycleGraph 5).Adj i (i + 1) := by fin_cases i <;> decide
  have hne12 : i - 1 ≠ i + 1 := by fin_cases i <;> decide
  by_contra hne
  obtain ⟨q, _, _⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
    ((c5_proj_self hG f i).trans hv.symm)).exists_path_of_dist
  match q with
  | .nil => exact hne rfl
  | .cons (v := y) h1 _ =>
    obtain ⟨hadj, hne_cyc⟩ := deleteEdges_adj.mp h1
    have hy_ne1 : y ≠ f (i - 1) := fun h ↦ hne_cyc <| (mem_cycleEdges_iff_c5 hG f).mpr
      ⟨i, i - 1, hc1, by rw [h]⟩
    have hy_ne2 : y ≠ f (i + 1) := fun h ↦ hne_cyc <| (mem_cycleEdges_iff_c5 hG f).mpr
      ⟨i, i + 1, hc2, by rw [h]⟩
    have hsub : ({y, f (i - 1), f (i + 1)} : Finset V) ⊆ G.neighborFinset (f i) := fun x hx ↦ by
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hadj
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact f.map_rel_iff.mpr hc1
        · rw [Finset.mem_singleton.mp hx]; exact f.map_rel_iff.mpr hc2
    have h3 : ({y, f (i - 1), f (i + 1)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy_ne1, hy_ne2]),
        Finset.card_pair (f.injective.ne hne12)]
    have hle := Finset.card_le_card hsub; rw [card_neighborFinset_eq_degree, h3] at hle; omega


private lemma unique_off_cycle_of_deg_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) (hdeg : G.degree (f 0) = 3) :
    ∃ a : V, a ∉ Set.range f ∧ (G.deleteEdges (cycleEdges G)).Adj (f 0) a ∧
      unicyclicProj hG a = f 0 ∧ ∀ y : V, (G.deleteEdges (cycleEdges G)).Adj (f 0) y → y = a := by
  classical
  obtain ⟨a, ha_not, ha_adj, ha_proj, _⟩ :=
    exists_off_cycle_adj_of_three_le_degree hG f (by omega : 3 ≤ G.degree (f 0))
  have ha_nc : a ∉ cycleVerts G := fun hc ↦ ha_not ((mem_cycleVerts_iff_range_c5 hG f).mp hc)
  have haF : (G.deleteEdges (cycleEdges G)).Adj (f 0) a :=
    (adj_deleteCycleEdges_of_not_mem_cycleVerts ha_nc ha_adj.symm).symm
  refine ⟨a, ha_not, haF, ha_proj, fun y hyF ↦ ?_⟩
  by_contra hya; obtain ⟨hy_adj, hy_nc⟩ := deleteEdges_adj.mp hyF
  have hy4 : y ≠ f 4 := fun h ↦
    hy_nc <| (mem_cycleEdges_iff_c5 hG f).mpr ⟨0, 4, by decide, by rw [h]⟩
  have hy1 : y ≠ f 1 := fun h ↦
    hy_nc <| (mem_cycleEdges_iff_c5 hG f).mpr ⟨0, 1, by decide, by rw [h]⟩
  have hsub : ({y, a, f 4, f 1} : Finset V) ⊆ G.neighborFinset (f 0) := fun x hx ↦ by
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hy_adj
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha_adj
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact f.map_rel_iff.mpr (by decide)
        · rw [Finset.mem_singleton.mp hx]; exact f.map_rel_iff.mpr (by decide)
  have ha4 : a ≠ f 4 := fun h ↦ ha_not ⟨4, h.symm⟩
  have ha1 : a ≠ f 1 := fun h ↦ ha_not ⟨1, h.symm⟩
  have h4 : ({y, a, f 4, f 1} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hya, hy4, hy1]),
      Finset.card_insert_of_notMem (by simp [ha4, ha1]),
      Finset.card_pair (f.injective.ne (by decide))]
  have hle := Finset.card_le_card hsub; rw [card_neighborFinset_eq_degree, h4] at hle; omega

private lemma exists_off_cycle_two_step {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) {i : Fin 5} {v : V}
    (hv : unicyclicProj hG v = f i) (hnot : ¬(v = f i ∨ G.Adj (f i) v)) :
    ∃ u₁ u₂ : V, G.Adj (f i) u₁ ∧ G.Adj u₁ u₂ ∧ unicyclicProj hG u₁ = f i ∧
      G.dist u₁ (f i) = 1 ∧ unicyclicProj hG u₂ = f i ∧ G.dist u₂ (f i) = 2 := by
  obtain ⟨q, hq, _⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
    ((c5_proj_self hG f i).trans hv.symm)).exists_path_of_dist
  match q with
  | .nil => exact False.elim (hnot (Or.inl rfl))
  | .cons h1 .nil => exact False.elim (hnot (Or.inr (deleteEdges_adj.mp h1).1))
  | .cons (v := u₁) h1 (.cons (v := u₂) h2 r) =>
    have hu₁_p : unicyclicProj hG u₁ = f i :=
      ((reachable_deleteEdges_cycleEdges_iff hG).mp h1.reachable).symm.trans (c5_proj_self hG f i)
    have hu₂_p : unicyclicProj hG u₂ = f i :=
      ((reachable_deleteEdges_cycleEdges_iff hG).mp h2.reachable).symm.trans hu₁_p
    have hu₂_ne : u₂ ≠ f i := fun h ↦ ((Walk.cons_isPath_iff h1 (.cons h2 r)).mp hq).2
      (h ▸ List.mem_cons_of_mem u₁ r.start_mem_support)
    have hp2 : (Walk.cons h1 (Walk.cons h2 Walk.nil)).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨h2.isPath_toWalk, by simp [h1.ne, hu₂_ne.symm]⟩
    have hd2 : G.dist u₂ (f i) = 2 := by
      rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
        ((c5_proj_self hG f i).trans hu₂_p.symm),
        dist_eq_length_of_isAcyclic_of_isPath (deleteEdges_cycleEdges_isAcyclic G) hp2]; rfl
    exact ⟨u₁, u₂, (deleteEdges_adj.mp h1).1, (deleteEdges_adj.mp h2).1, hu₁_p,
      dist_eq_one_iff_adj.mpr (deleteEdges_adj.mp h1).1.symm, hu₂_p, hd2⟩

private lemma exists_second_off_cycle_of_four_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) {i : Fin 5}
    (hdeg : 4 ≤ G.degree (f i)) (u₁ : V) :
    ∃ c : V, c ≠ u₁ ∧ G.Adj (f i) c ∧ unicyclicProj hG c = f i ∧ G.dist c (f i) = 1 := by
  classical
  rw [← card_neighborFinset_eq_degree] at hdeg
  have hle3 : ({u₁, f (i - 1), f (i + 1)} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  obtain ⟨c, hc_nb, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
    ({u₁, f (i - 1), f (i + 1)} : Finset V).card < (G.neighborFinset (f i)).card)
  have hadj : G.Adj (f i) c := (mem_neighborFinset G (f i) c).mp hc_nb
  have hnr : c ∉ Set.range f := by
    rintro ⟨j, rfl⟩; have hij := f.map_rel_iff.mp hadj
    have hj : j = i - 1 ∨ j = i + 1 := by revert hij; fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl <;> simp at hc_not
  have hnc : c ∉ cycleVerts G := fun hc ↦ hnr ((mem_cycleVerts_iff_range_c5 hG f).mp hc)
  have hproj : unicyclicProj hG c = f i := ((eq_unicyclicProj_iff hG).mpr
    ⟨(mem_cycleVerts_iff_range_c5 hG f).mpr ⟨i, rfl⟩,
      (adj_deleteCycleEdges_of_not_mem_cycleVerts hnc hadj.symm).reachable⟩).symm
  exact ⟨c, fun h ↦ hc_not (by simp [h]), hadj, hproj, dist_eq_one_iff_adj.mpr hadj.symm⟩

private def c5Pat9Fun {V : Type*} {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (v : Fin 4 → V)
    (k : Fin 9) : V :=
  if hk : k.1 < 5 then f ⟨k.1, hk⟩ else v ⟨k.1 - 5, by omega⟩

private def mkC5Pat9Copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) (e₁ e₂ e₃ e₄ : Fin 9 × Fin 9)
    (hirr : ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), e₁, e₂, e₃, e₄] :
      List (Fin 9 × Fin 9)).all (fun p ↦ p.1 != p.2) = true)
    (v : Fin 4 → V) (tag : Fin 4 → Fin 5 × ℕ)
    (hproj : ∀ r : Fin 4, unicyclicProj hG (v r) = f (tag r).1)
    (hdist : ∀ r : Fin 4, 1 ≤ (tag r).2 ∧ G.dist (v r) (f (tag r).1) = (tag r).2)
    (hsep : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → tag r₁ = tag r₂ → v r₁ ≠ v r₂)
    (ha₁ : G.Adj (c5Pat9Fun f v e₁.1) (c5Pat9Fun f v e₁.2))
    (ha₂ : G.Adj (c5Pat9Fun f v e₂.1) (c5Pat9Fun f v e₂.2))
    (ha₃ : G.Adj (c5Pat9Fun f v e₃.1) (c5Pat9Fun f v e₃.2))
    (ha₄ : G.Adj (c5Pat9Fun f v e₄.1) (c5Pat9Fun f v e₄.2)) :
    Copy (c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), e₁, e₂, e₃, e₄] hirr) G where
  toHom := ⟨c5Pat9Fun f v, fun {a b} h ↦ by
    have hmem : ∀ p ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), e₁, e₂, e₃, e₄] :
        List (Fin 9 × Fin 9)), G.Adj (c5Pat9Fun f v p.1) (c5Pat9Fun f v p.2) := by
      rintro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact f.map_rel_iff.mpr (by decide)
      · exact f.map_rel_iff.mpr (by decide)
      · exact f.map_rel_iff.mpr (by decide)
      · exact f.map_rel_iff.mpr (by decide)
      · exact f.map_rel_iff.mpr (by decide)
      · exact ha₁
      · exact ha₂
      · exact ha₃
      · exact ha₄
    rw [c5GraphOfEdges_adj] at h
    rcases h with h | h
    · exact hmem _ h
    · exact (hmem _ h).symm⟩
  injective' a b hab := by
    change c5Pat9Fun f v a = c5Pat9Fun f v b at hab
    unfold c5Pat9Fun at hab
    by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5 <;> simp only [ha, hb, ↓reduceDIte] at hab
    · exact Fin.ext (Fin.mk.inj (f.injective hab))
    · let r : Fin 4 := ⟨b.1 - 5, by omega⟩
      have hd0 : G.dist (f ⟨a.1, ha⟩) (unicyclicProj hG (f ⟨a.1, ha⟩)) = 0 := by
        rw [c5_proj_self]; exact SimpleGraph.dist_self
      rw [hab, hproj r, (hdist r).2] at hd0; have := (hdist r).1; omega
    · let r : Fin 4 := ⟨a.1 - 5, by omega⟩
      have hd0 : G.dist (f ⟨b.1, hb⟩) (unicyclicProj hG (f ⟨b.1, hb⟩)) = 0 := by
        rw [c5_proj_self]; exact SimpleGraph.dist_self
      rw [← hab, hproj r, (hdist r).2] at hd0; have := (hdist r).1; omega
    · let r₁ : Fin 4 := ⟨a.1 - 5, by omega⟩; let r₂ : Fin 4 := ⟨b.1 - 5, by omega⟩
      by_cases hr : r₁ = r₂
      · have := Fin.mk.inj hr; exact Fin.ext (by omega)
      · have hp1 : (tag r₁).1 = (tag r₂).1 := f.injective <|
          (hproj r₁).symm.trans ((congrArg (unicyclicProj hG) hab).trans (hproj r₂))
        have hp2 : (tag r₁).2 = (tag r₂).2 := by
          rw [← (hdist r₁).2, ← (hdist r₂).2, hab, hp1]
        exact False.elim (hsep r₁ r₂ hr (Prod.ext hp1 hp2) hab)

private lemma dist_three_dvd_preserved {W : Type*} {F G' : SimpleGraph W}
    (hF : F.IsAcyclic) (hFG : F ≤ G') (r : W)
    (hr2 : ∃ x₁ x₂ : W, x₁ ≠ x₂ ∧ G'.Adj r x₁ ∧ G'.Adj r x₂)
    {u z : W} (hru : F.Reachable r u) (huz : F.dist u z = 3) (hu3 : 3 ∣ F.dist r u)
    (hInner : ∀ m : W, m ≠ r → F.Reachable r m →
      (∃ a b c : W, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ F.Adj m a ∧ F.Adj m b ∧ F.Adj m c) →
      IsInnerNode G' m → 3 ∣ F.dist r m) : 3 ∣ F.dist r z := by
  classical
  obtain ⟨p, hp, hplen⟩ := hru.exists_path_of_dist
  obtain ⟨q, hq, hqlen⟩ :=
    (Reachable.of_dist_ne_zero (by omega : F.dist u z ≠ 0)).exists_path_of_dist
  have hq3 : q.length = 3 := hqlen.trans huz
  match q with
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp at hq3
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp [Walk.length_cons] at hq3
  | .cons (v := v₁) h01 (.cons (v := v₂) h12 (.cons h23 .nil)) =>
    obtain ⟨hq_tail, hu_not⟩ := (Walk.cons_isPath_iff _ _).mp hq
    obtain ⟨_, hv₁_not⟩ := (Walk.cons_isPath_iff _ _).mp hq_tail
    by_cases hv₁ : v₁ ∈ p.support
    · have hpen_rev : ∀ {a b : W} (w : F.Walk a b), w.penultimate = w.reverse.snd := fun w ↦
        (Walk.snd_reverse w).symm
      have hd_pos : 1 ≤ F.dist r u := by
        by_contra h0; have hu_eq : r = u := hru.dist_eq_zero_iff.mp (by omega)
        subst hu_eq; cases p with
        | nil => exact h01.ne (List.mem_singleton.mp hv₁).symm
        | cons _ _ => simp at hplen
      have hd3 : 3 ≤ p.reverse.length := by rw [Walk.length_reverse, hplen]; omega
      have hrev_isPath : p.reverse.IsPath := hp.reverse
      have hrev_len : p.reverse.length = F.dist r u := (Walk.length_reverse p).trans hplen
      have hv₁_eq_snd : v₁ = p.reverse.snd :=
        (hF.eq_penultimate_of_adj_end hp h01 hv₁).trans (hpen_rev p)
      generalize p.reverse = rev at hd3 hrev_isPath hrev_len hv₁_eq_snd
      match rev with
      | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp at hd3
      | .cons (v := x₁) ha1 (.cons (v := x₂) ha2 (.cons (v := x₃) ha3 rev3)) =>
        have hx₁_eq : v₁ = x₁ := hv₁_eq_snd
        subst hx₁_eq
        obtain ⟨hrev1, hu_not_rev⟩ := (Walk.cons_isPath_iff _ _).mp hrev_isPath
        obtain ⟨hrev2, hv₁_not_rev⟩ := (Walk.cons_isPath_iff _ _).mp hrev1
        obtain ⟨hrev3, hx₂_not_rev⟩ := (Walk.cons_isPath_iff _ _).mp hrev2
        let q₁ := (Walk.cons ha2 (Walk.cons ha3 rev3)).reverse
        have hq₁ : q₁.IsPath := hrev1.reverse
        have hq₁_len : F.dist r v₁ = F.dist r u - 1 := by
          rw [dist_eq_length_of_isAcyclic_of_isPath hF hq₁, Walk.length_reverse]
          simp [Walk.length_cons] at hrev_len ⊢; omega
        by_cases hv₂ : v₂ ∈ q₁.support
        · have hx₂_eq : v₂ = x₂ := (hF.eq_penultimate_of_adj_end hq₁ h12 hv₂).trans
            (by rw [← Walk.snd_reverse, Walk.reverse_reverse]; rfl)
          subst hx₂_eq
          let q₂ := (Walk.cons ha3 rev3).reverse; have hq₂ : q₂.IsPath := hrev2.reverse
          have hq₂_len : F.dist r v₂ = F.dist r u - 2 := by
            rw [dist_eq_length_of_isAcyclic_of_isPath hF hq₂, Walk.length_reverse]
            simp [Walk.length_cons] at hrev_len ⊢; omega
          by_cases hz : z ∈ q₂.support
          · have hx₃_eq : z = x₃ := (hF.eq_penultimate_of_adj_end hq₂ h23 hz).trans
              (by rw [← Walk.snd_reverse, Walk.reverse_reverse, Walk.snd_cons])
            subst hx₃_eq
            have hq₃ : rev3.reverse.IsPath := hrev3.reverse
            have hq₃_len : F.dist r z = F.dist r u - 3 := by
              rw [dist_eq_length_of_isAcyclic_of_isPath hF hq₃, Walk.length_reverse]
              simp [Walk.length_cons] at hrev_len ⊢; omega
            omega
          · have hv₂_ne_r : v₂ ≠ r := fun h ↦ by subst h; simp at hq₂_len; omega
            have hv₁z : v₁ ≠ z := fun h ↦ hv₁_not (by simp [h])
            have hzx₃ : z ≠ x₃ := fun h ↦ hz <| by
              subst h; rw [Walk.support_reverse, List.mem_reverse]
              exact List.mem_cons_of_mem _ rev3.start_mem_support
            have hv₁x₃ : v₁ ≠ x₃ := fun h ↦ hv₁_not_rev <| by
              subst h; exact List.mem_cons_of_mem _ rev3.start_mem_support
            have hx₃_nb : ∃ y : W, y ≠ v₂ ∧ G'.Adj x₃ y := by
              by_cases hxr : x₃ = r
              · subst hxr; obtain ⟨y₁, y₂, hy_ne, hy₁, hy₂⟩ := hr2
                by_cases h1 : y₁ = v₂
                · exact ⟨y₂, fun h2 ↦ hy_ne (h1.trans h2.symm), hy₂⟩
                · exact ⟨y₁, h1, hy₁⟩
              · cases rev3 with
                | nil => exact False.elim (hxr rfl)
                | cons ha4 rest =>
                  exact ⟨_, fun h ↦ hx₂_not_rev (h ▸ List.mem_cons_of_mem _ rest.start_mem_support),
                    hFG ha4⟩
            have hIn : IsInnerNode G' v₂ := ⟨⟨v₁, z, x₃, hv₁z, hv₁x₃, hzx₃, hFG h12.symm,
              hFG h23, hFG ha3⟩, ⟨v₁, x₃, hv₁x₃, hFG h12.symm, hFG ha3,
                ⟨u, fun h ↦ hu_not (by simp [h]), hFG h01.symm⟩, hx₃_nb⟩⟩
            have hdvd := hInner v₂ hv₂_ne_r ⟨q₂⟩ ⟨v₁, z, x₃, hv₁z, hzx₃, hv₁x₃,
              h12.symm, h23, ha3⟩ hIn
            omega
        · have hv₁_ne_r : v₁ ≠ r := fun h ↦ by subst h; simp at hq₁_len; omega
          have huv₂ : u ≠ v₂ := fun h ↦ hu_not (by simp [h])
          have hv₂x₂ : v₂ ≠ x₂ := fun h ↦ hv₂ <| by
            subst h; rw [Walk.support_reverse, List.mem_reverse]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
          have hux₂ : u ≠ x₂ := fun h ↦ hu_not_rev (by simp [h])
          have hx₃_ne_v₁ : x₃ ≠ v₁ := fun h ↦ hv₁_not_rev <| by
            subst h; exact List.mem_cons_of_mem _ rev3.start_mem_support
          have hIn : IsInnerNode G' v₁ := ⟨⟨u, v₂, x₂, huv₂, hux₂, hv₂x₂, hFG h01.symm,
            hFG h12, hFG ha2⟩, ⟨v₂, x₂, hv₂x₂, hFG h12, hFG ha2,
              ⟨z, fun h ↦ hv₁_not (by simp [h]), hFG h23⟩,
              ⟨x₃, hx₃_ne_v₁, hFG ha3⟩⟩⟩
          have hdvd := hInner v₁ hv₁_ne_r ⟨q₁⟩ ⟨u, v₂, x₂, huv₂, hv₂x₂, hux₂,
            h01.symm, h12, ha2⟩ hIn
          omega
    · let p₁ := p.concat h01; have hp₁ : p₁.IsPath := hp.concat hv₁ h01
      have hp₁_pen : p₁.penultimate = u := by
        rw [← Walk.snd_reverse, Walk.reverse_concat, Walk.snd_cons]
      have hv₂ : v₂ ∉ p₁.support := fun hm ↦
        hu_not (by simp [(hF.eq_penultimate_of_adj_end hp₁ h12 hm).trans hp₁_pen])
      let p₂ := p₁.concat h12; have hp₂ : p₂.IsPath := hp₁.concat hv₂ h12
      have hp₂_pen : p₂.penultimate = v₁ := by
        rw [← Walk.snd_reverse, Walk.reverse_concat, Walk.snd_cons]
      have hz : z ∉ p₂.support := fun hm ↦
        hv₁_not (by simp [(hF.eq_penultimate_of_adj_end hp₂ h23 hm).trans hp₂_pen])
      have hp₃ : (p₂.concat h23).IsPath := hp₂.concat hz h23
      rw [dist_eq_length_of_isAcyclic_of_isPath hF hp₃]
      simp [p₂, p₁, hplen]; omega

private lemma not_connected_of_c5_case_ii {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G)
    (hdeg2 : G.degree (f 2) = 2) (hdeg3 : G.degree (f 3) = 2) (hIso : IsC5TreeUnionIsolated G f)
    (hInner : ∀ u : V, InC5RootComp G f u → IsInnerNode G u → 3 ∣ G.dist u (f 0)) :
    ¬(G.distGraph 3).Connected := by
  let F := G.deleteEdges (cycleEdges G); have hF : F.IsAcyclic := deleteEdges_cycleEdges_isAcyclic G
  have hStar := (isC5TreeUnionIsolated_iff_proj_adj hG f).mp hIso
  let M : Set V := {v : V | unicyclicProj hG v = f 0 ∧ 3 ∣ F.dist (f 0) v}
  refine not_connected_of_closed_set M (a := f 0) (b := f 1) ⟨c5_proj_self hG f 0, by simp⟩
    (fun h ↦ f.injective.ne (by decide) (h.1.symm.trans (c5_proj_self hG f 1)).symm)
    fun u ⟨hu_p, hu3⟩ z huz_adj ↦ ?_
  have huz : G.dist u z = 3 :=
    Nat.cast_inj (R := ℕ∞).mp ((hG.1 u z).coe_dist_eq_edist.trans (distGraph_adj.mp huz_adj).2)
  have hu_d : G.dist u (f 0) = F.dist (f 0) u := by
    rw [SimpleGraph.dist_comm,
      unicyclic_dist_eq_of_proj_eq hG ((c5_proj_self hG f 0).trans hu_p.symm)]
  by_cases hz_p : unicyclicProj hG z = f 0
  · refine ⟨hz_p, dist_three_dvd_preserved hF (deleteEdges_le _) (f 0)
      ⟨f 1, f 4, f.injective.ne (by decide), f.map_rel_iff.mpr (by decide),
        f.map_rel_iff.mpr (by decide)⟩
      ((reachable_deleteEdges_cycleEdges_iff hG).mpr ((c5_proj_self hG f 0).trans hu_p.symm))
      (by rwa [← unicyclic_dist_eq_of_proj_eq hG (hu_p.trans hz_p.symm)]) hu3
      fun m _ hrm _ hm_in ↦ ?_⟩
    have hm_p : unicyclicProj hG m = f 0 :=
      ((reachable_deleteEdges_cycleEdges_iff hG).mp hrm).symm.trans (c5_proj_self hG f 0)
    have hdvd := hInner m ((inC5RootComp_iff_unicyclicProj_eq hG f m).mpr hm_p) hm_in
    rwa [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
      ((c5_proj_self hG f 0).trans hm_p.symm)] at hdvd
  · exfalso
    obtain ⟨i, hfi⟩ := (mem_cycleVerts_iff_range_c5 hG f).mp (unicyclicProj_mem_cycleVerts hG z)
    have hne : unicyclicProj hG u ≠ unicyclicProj hG z := fun h ↦ hz_p (h.symm.trans hu_p)
    rw [unicyclic_dist_eq_of_proj_ne hG hne, hu_p, ← hfi, hu_d] at huz
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfi huz
    · exact hz_p hfi.symm
    · have hz1 : G.dist z (f 1) ≤ 1 := by
        rcases hStar 1 z (by decide) hfi.symm with rfl | ha
        · simp
        · exact le_of_eq (dist_eq_one_iff_adj.mpr ha.symm)
      have hc : G.dist (f 0) (f 1) = 1 := by rw [c5_dist_eq]; decide
      omega
    · rw [eq_of_proj_of_deg_two hG f hdeg2 hfi.symm, SimpleGraph.dist_self] at huz
      have hc : G.dist (f 0) (f 2) = 2 := by rw [c5_dist_eq]; decide
      omega
    · rw [eq_of_proj_of_deg_two hG f hdeg3 hfi.symm, SimpleGraph.dist_self] at huz
      have hc : G.dist (f 0) (f 3) = 2 := by rw [c5_dist_eq]; decide
      omega
    · have hz4 : G.dist z (f 4) ≤ 1 := by
        rcases hStar 4 z (by decide) hfi.symm with rfl | ha
        · simp
        · exact le_of_eq (dist_eq_one_iff_adj.mpr ha.symm)
      have hc : G.dist (f 0) (f 4) = 1 := by rw [c5_dist_eq]; decide
      omega

private lemma not_connected_of_c5_case_i {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G)
    (hdeg1 : G.degree (f 1) = 2) (hdeg4 : G.degree (f 4) = 2) (hIso : IsC5TreeUnionIsolated G f)
    (h0 : G.degree (f 0) = 3 ∨ ∀ w : V, InC5RootComp G f w → G.dist w (f 0) ≤ 1)
    (hInner : ∀ u : V, InC5RootComp G f u → u ≠ f 0 → IsInnerNode G u →
      ∃ k : ℕ, G.dist u (f 0) = 3 * k + 1) : ¬(G.distGraph 3).Connected := by
  let F := G.deleteEdges (cycleEdges G); have hF : F.IsAcyclic := deleteEdges_cycleEdges_isAcyclic G
  have hStar := (isC5TreeUnionIsolated_iff_proj_adj hG f).mp hIso
  have hle1_23 : ∀ (i : Fin 5) (z : V), (i = 2 ∨ i = 3) → unicyclicProj hG z = f i →
      G.dist z (f i) ≤ 1 := fun i z hi hz ↦ by
    rcases hStar i z (by rcases hi with rfl | rfl <;> decide) hz with rfl | ha
    · simp
    · exact le_of_eq (dist_eq_one_iff_adj.mpr ha.symm)
  have hne_p0 : ∀ {x : V} {k : Fin 5}, unicyclicProj hG x = f 0 → k ≠ 0 →
      unicyclicProj hG x ≠ f k := fun hx hk ↦ by rw [hx]; exact f.injective.ne hk.symm
  by_cases hH1 : ∀ w : V, InC5RootComp G f w → G.dist w (f 0) ≤ 1
  · let S : Set V := {v : V | (unicyclicProj hG v = f 0 ∧ v ≠ f 0) ∨ v = f 2 ∨ v = f 3}
    refine not_connected_of_closed_set S (a := f 2) (b := f 0) (Or.inr (Or.inl rfl))
      (by simp [S, f.injective.eq_iff]) fun u hu z huz_adj ↦ ?_
    have huz : G.dist u z = 3 :=
      Nat.cast_inj (R := ℕ∞).mp ((hG.1 u z).coe_dist_eq_edist.trans (distGraph_adj.mp huz_adj).2)
    obtain ⟨i, hfi⟩ := (mem_cycleVerts_iff_range_c5 hG f).mp (unicyclicProj_mem_cycleVerts hG z)
    rcases hu with ⟨hu_p, hu_ne⟩ | hu23
    · have hud1 : G.dist u (f 0) = 1 := by
        have hle := hH1 u ((inC5RootComp_iff_unicyclicProj_eq hG f u).mpr hu_p)
        have hne0 : G.dist u (f 0) ≠ 0 := fun h0 ↦ hu_ne ((hG.1 u (f 0)).dist_eq_zero_iff.mp h0)
        omega
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfi
      · exfalso; have hzd := hH1 z ((inC5RootComp_iff_unicyclicProj_eq hG f z).mpr hfi.symm)
        have htri := hG.1.dist_triangle (u := u) (v := f 0) (w := z)
        rw [SimpleGraph.dist_comm (u := f 0) (v := z)] at htri; omega
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg1 hfi.symm,
          unicyclic_dist_eq_of_proj_ne hG
            ((c5_proj_self hG f 1).symm ▸ hne_p0 (k := 1) hu_p (by decide)),
          hu_p, c5_proj_self, hud1] at huz
        have hc : G.dist (f 0) (f 1) = 1 := by rw [c5_dist_eq]; decide
        simp [hc] at huz
      · rw [unicyclic_dist_eq_of_proj_ne hG (hfi ▸ hne_p0 (k := 2) hu_p (by decide)),
          hu_p, ← hfi, hud1] at huz
        have hc : G.dist (f 0) (f 2) = 2 := by rw [c5_dist_eq]; decide
        exact Or.inr (Or.inl ((hG.1 z (f 2)).dist_eq_zero_iff.mp (by omega)))
      · rw [unicyclic_dist_eq_of_proj_ne hG (hfi ▸ hne_p0 (k := 3) hu_p (by decide)),
          hu_p, ← hfi, hud1] at huz
        have hc : G.dist (f 0) (f 3) = 2 := by rw [c5_dist_eq]; decide
        exact Or.inr (Or.inr ((hG.1 z (f 3)).dist_eq_zero_iff.mp (by omega)))
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg4 hfi.symm,
          unicyclic_dist_eq_of_proj_ne hG
            ((c5_proj_self hG f 4).symm ▸ hne_p0 (k := 4) hu_p (by decide)),
          hu_p, c5_proj_self, hud1] at huz
        have hc : G.dist (f 0) (f 4) = 1 := by rw [c5_dist_eq]; decide
        simp [hc] at huz
    · obtain ⟨j, hj23, rfl⟩ : ∃ j : Fin 5, (j = 2 ∨ j = 3) ∧ u = f j := by
        rcases hu23 with rfl | rfl
        · exact ⟨2, Or.inl rfl, rfl⟩
        · exact ⟨3, Or.inr rfl, rfl⟩
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfi
      · have hj0 : j ≠ 0 := by rcases hj23 with rfl | rfl <;> decide
        rw [unicyclic_dist_eq_of_proj_ne hG
            (by rw [c5_proj_self, ← hfi]; exact f.injective.ne hj0),
          c5_proj_self, ← hfi, SimpleGraph.dist_self] at huz
        have hc : G.dist (f j) (f 0) = 2 := by
          rw [c5_dist_eq]; rcases hj23 with rfl | rfl <;> decide
        exact Or.inl ⟨hfi.symm, fun h ↦ by subst h; simp [hc] at huz⟩
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg1 hfi.symm, c5_dist_eq] at huz
        rcases hj23 with rfl | rfl <;> exact absurd huz (by decide)
      · exfalso; have hz2 := hle1_23 2 z (Or.inl rfl) hfi.symm
        have hc : G.dist (f j) (f 2) ≤ 1 := by
          rw [c5_dist_eq]; rcases hj23 with rfl | rfl <;> decide
        have htri := hG.1.dist_triangle (u := f j) (v := f 2) (w := z)
        rw [SimpleGraph.dist_comm (u := f 2) (v := z)] at htri; omega
      · exfalso; have hz3 := hle1_23 3 z (Or.inr rfl) hfi.symm
        have hc : G.dist (f j) (f 3) ≤ 1 := by
          rw [c5_dist_eq]; rcases hj23 with rfl | rfl <;> decide
        have htri := hG.1.dist_triangle (u := f j) (v := f 3) (w := z)
        rw [SimpleGraph.dist_comm (u := f 3) (v := z)] at htri; omega
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg4 hfi.symm, c5_dist_eq] at huz
        rcases hj23 with rfl | rfl <;> exact absurd huz (by decide)
  · have hdeg0 : G.degree (f 0) = 3 := h0.resolve_right hH1
    obtain ⟨a, _, haF, ha_p, ha_uniq⟩ := unique_off_cycle_of_deg_three hG f hdeg0
    have hvia_a : ∀ x : V, unicyclicProj hG x = f 0 → x ≠ f 0 →
        G.dist x (f 0) = F.dist a x + 1 ∧ F.Reachable a x := fun x hx hne ↦ by
      obtain ⟨q, hq, _⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
        ((c5_proj_self hG f 0).trans hx.symm)).exists_path_of_dist
      match q with
      | .nil => exact False.elim (hne rfl)
      | .cons (v := y) h1 rest =>
        have hya := ha_uniq y h1; subst hya
        obtain ⟨hrest, _⟩ := (Walk.cons_isPath_iff h1 rest).mp hq
        rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
          ((c5_proj_self hG f 0).trans hx.symm),
          dist_eq_length_of_isAcyclic_of_isPath hF hq,
          dist_eq_length_of_isAcyclic_of_isPath hF hrest]
        exact ⟨rfl, ⟨rest⟩⟩
    push Not at hH1; obtain ⟨w₀, hw₀_c, hw₀_gt⟩ := hH1
    have hw₀_p := (inC5RootComp_iff_unicyclicProj_eq hG f w₀).mp hw₀_c
    have hw₀_ne : w₀ ≠ f 0 := fun h ↦ by subst h; simp at hw₀_gt
    obtain ⟨hw₀_d, hraw₀⟩ := hvia_a w₀ hw₀_p hw₀_ne
    obtain ⟨q₀, hq₀, hq₀_l⟩ := hraw₀.exists_path_of_dist
    have ha_deg2 : ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ G.Adj a x₁ ∧ G.Adj a x₂ := by
      match q₀ with
      | .nil => rw [SimpleGraph.dist_self] at hw₀_d; omega
      | .cons (v := w₁) h_aw1 rest₀ =>
        have hw₁_ne : f 0 ≠ w₁ := fun h ↦ by
          subst h; obtain ⟨_, ha_not⟩ := (Walk.cons_isPath_iff h_aw1 rest₀).mp hq₀
          match rest₀ with
          | .nil => exact hw₀_ne rfl
          | .cons (v := y) h2 r2 =>
            exact ha_not (ha_uniq y h2 ▸ List.mem_cons_of_mem _ r2.start_mem_support)
        exact ⟨f 0, w₁, hw₁_ne, (deleteEdges_adj.mp haF).1.symm, (deleteEdges_adj.mp h_aw1).1⟩
    let S : Set V := {v : V | (unicyclicProj hG v = f 0 ∧ 3 ∣ F.dist a v) ∨ v = f 2 ∨ v = f 3}
    have hf0_notS : f 0 ∉ S := by
      rintro (⟨_, hdvd⟩ | h2 | h3)
      · have hd1 : F.dist a (f 0) = 1 :=
          dist_eq_length_of_isAcyclic_of_isPath hF haF.symm.isPath_toWalk
        rw [hd1] at hdvd; omega
      · exact f.injective.ne (by decide) h2
      · exact f.injective.ne (by decide) h3
    refine not_connected_of_closed_set S (a := a) (b := f 0) (Or.inl ⟨ha_p, by simp⟩) hf0_notS
      fun u hu z huz_adj ↦ ?_
    have huz : G.dist u z = 3 :=
      Nat.cast_inj (R := ℕ∞).mp ((hG.1 u z).coe_dist_eq_edist.trans (distGraph_adj.mp huz_adj).2)
    obtain ⟨i, hfi⟩ := (mem_cycleVerts_iff_range_c5 hG f).mp (unicyclicProj_mem_cycleVerts hG z)
    rcases hu with ⟨hu_p, hu3⟩ | hu23
    · have hu_ne : u ≠ f 0 := fun h ↦ hf0_notS (h ▸ Or.inl ⟨hu_p, hu3⟩)
      obtain ⟨hu_d, hru⟩ := hvia_a u hu_p hu_ne
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfi
      · refine Or.inl ⟨hfi.symm, dist_three_dvd_preserved hF (deleteEdges_le _) a ha_deg2 hru
          (by rwa [← unicyclic_dist_eq_of_proj_eq hG (hu_p.trans hfi)]) hu3
          fun m _ hram ⟨x₁, x₂, _, hx12, _, _, hx1, hx2, _⟩ hm_in ↦ ?_⟩
        have hm_ne0 : m ≠ f 0 := fun h ↦ by
          subst h; exact hx12 ((ha_uniq x₁ hx1).trans (ha_uniq x₂ hx2).symm)
        have hm_p : unicyclicProj hG m = f 0 :=
          ((reachable_deleteEdges_cycleEdges_iff hG).mp
            (haF.reachable.trans hram)).symm.trans (c5_proj_self hG f 0)
        have hm_c := (inC5RootComp_iff_unicyclicProj_eq hG f m).mpr hm_p
        obtain ⟨k, hmk⟩ := hInner m hm_c hm_ne0 hm_in
        have hmd := (hvia_a m hm_p hm_ne0).1; omega
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg1 hfi.symm,
          unicyclic_dist_eq_of_proj_ne hG
            ((c5_proj_self hG f 1).symm ▸ hne_p0 (k := 1) hu_p (by decide)),
          hu_p, c5_proj_self, hu_d] at huz
        have hc : G.dist (f 0) (f 1) = 1 := by rw [c5_dist_eq]; decide
        simp only [SimpleGraph.dist_self] at huz; omega
      · rw [unicyclic_dist_eq_of_proj_ne hG (hfi ▸ hne_p0 (k := 2) hu_p (by decide)),
          hu_p, ← hfi, hu_d] at huz
        have hc : G.dist (f 0) (f 2) = 2 := by rw [c5_dist_eq]; decide
        have hz2 := hle1_23 2 z (Or.inl rfl) hfi.symm
        exact Or.inr (Or.inl ((hG.1 z (f 2)).dist_eq_zero_iff.mp (by omega)))
      · rw [unicyclic_dist_eq_of_proj_ne hG (hfi ▸ hne_p0 (k := 3) hu_p (by decide)),
          hu_p, ← hfi, hu_d] at huz
        have hc : G.dist (f 0) (f 3) = 2 := by rw [c5_dist_eq]; decide
        have hz3 := hle1_23 3 z (Or.inr rfl) hfi.symm
        exact Or.inr (Or.inr ((hG.1 z (f 3)).dist_eq_zero_iff.mp (by omega)))
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg4 hfi.symm,
          unicyclic_dist_eq_of_proj_ne hG
            ((c5_proj_self hG f 4).symm ▸ hne_p0 (k := 4) hu_p (by decide)),
          hu_p, c5_proj_self, hu_d] at huz
        have hc : G.dist (f 0) (f 4) = 1 := by rw [c5_dist_eq]; decide
        simp only [SimpleGraph.dist_self] at huz; omega
    · obtain ⟨j, hj23, rfl⟩ : ∃ j : Fin 5, (j = 2 ∨ j = 3) ∧ u = f j := by
        rcases hu23 with rfl | rfl
        · exact ⟨2, Or.inl rfl, rfl⟩
        · exact ⟨3, Or.inr rfl, rfl⟩
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfi
      · have hj0 : j ≠ 0 := by rcases hj23 with rfl | rfl <;> decide
        rw [unicyclic_dist_eq_of_proj_ne hG
            (by rw [c5_proj_self, ← hfi]; exact f.injective.ne hj0),
          c5_proj_self, ← hfi, SimpleGraph.dist_self] at huz
        have hc : G.dist (f j) (f 0) = 2 := by
          rw [c5_dist_eq]; rcases hj23 with rfl | rfl <;> decide
        have hz_ne : z ≠ f 0 := fun h ↦ by subst h; simp [hc] at huz
        have hzd := (hvia_a z hfi.symm hz_ne).1
        exact Or.inl ⟨hfi.symm, by omega⟩
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg1 hfi.symm, c5_dist_eq] at huz
        rcases hj23 with rfl | rfl <;> exact absurd huz (by decide)
      · exfalso; have hz2 := hle1_23 2 z (Or.inl rfl) hfi.symm
        have hc : G.dist (f j) (f 2) ≤ 1 := by
          rw [c5_dist_eq]; rcases hj23 with rfl | rfl <;> decide
        have htri := hG.1.dist_triangle (u := f j) (v := f 2) (w := z)
        rw [SimpleGraph.dist_comm (u := f 2) (v := z)] at htri; omega
      · exfalso; have hz3 := hle1_23 3 z (Or.inr rfl) hfi.symm
        have hc : G.dist (f j) (f 3) ≤ 1 := by
          rw [c5_dist_eq]; rcases hj23 with rfl | rfl <;> decide
        have htri := hG.1.dist_triangle (u := f j) (v := f 3) (w := z)
        rw [SimpleGraph.dist_comm (u := f 3) (v := z)] at htri; omega
      · exfalso; rw [eq_of_proj_of_deg_two hG f hdeg4 hfi.symm, c5_dist_eq] at huz
        rcases hj23 with rfl | rfl <;> exact absurd huz (by decide)

private lemma c5_induce_compl34_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G)
    (hdeg0 : 3 ≤ G.degree (f 0)) (hdeg1 : G.degree (f 1) = 2) (hdeg2 : G.degree (f 2) = 2)
    (hdeg3 : G.degree (f 3) = 2) (hdeg4 : G.degree (f 4) = 2) :
    ¬(G.distGraph 3).Connected ↔
      ∀ u v : ↥({f 3, f 4} : Set V)ᶜ,
        IsInnerNode (G.induce ({f 3, f 4} : Set V)ᶜ) u →
        IsInnerNode (G.induce ({f 3, f 4} : Set V)ᶜ) v →
        3 ∣ (G.induce ({f 3, f 4} : Set V)ᶜ).dist u v := by
  classical
  let S₃₄ : Set V := ({f 3, f 4} : Set V)ᶜ; let T' := G.induce S₃₄
  have hf0S : f 0 ∈ S₃₄ := by simp [S₃₄, f.injective.eq_iff]
  have hf1S : f 1 ∈ S₃₄ := by simp [S₃₄, f.injective.eq_iff]
  have hf2S : f 2 ∈ S₃₄ := by simp [S₃₄, f.injective.eq_iff]
  let _ : Nonempty ↥S₃₄ := ⟨⟨f 0, hf0S⟩⟩
  have hfib : ∀ v : V, unicyclicProj hG v = f 0 ∨ v = f 1 ∨ v = f 2 ∨ v = f 3 ∨ v = f 4 := by
    intro v
    obtain ⟨i, hfi⟩ := (mem_cycleVerts_iff_range_c5 hG f).mp (unicyclicProj_mem_cycleVerts hG v)
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfi
    · exact Or.inl hfi.symm
    · exact Or.inr (Or.inl (eq_of_proj_of_deg_two hG f hdeg1 hfi.symm))
    · exact Or.inr (Or.inr (Or.inl (eq_of_proj_of_deg_two hG f hdeg2 hfi.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_proj_of_deg_two hG f hdeg3 hfi.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_of_proj_of_deg_two hG f hdeg4 hfi.symm))))
  have hmemS_of_p0 : ∀ w : V, unicyclicProj hG w = f 0 → w ∈ S₃₄ := fun w hw hm ↦ by
    rcases hm with rfl | rfl <;>
      exact f.injective.ne (by decide) ((c5_proj_self hG f _).symm.trans hw)
  have hliftF : ∀ {a b : V} (w : (G.deleteEdges (cycleEdges G)).Walk a b)
      (ha : unicyclicProj hG a = f 0),
      ∃ w' : T'.Walk ⟨a, hmemS_of_p0 a ha⟩
        ⟨b, hmemS_of_p0 b (((reachable_deleteEdges_cycleEdges_iff hG).mp ⟨w⟩).symm.trans ha)⟩,
        w'.length = w.length := by
    intro a b w; induction w with
    | nil => exact fun _ ↦ ⟨.nil, rfl⟩
    | @cons a z _ hadj _ ih =>
      intro ha
      have hz := ((reachable_deleteEdges_cycleEdges_iff hG).mp hadj.reachable).symm.trans ha
      obtain ⟨w', hw'⟩ := ih hz
      have hadjT : T'.Adj ⟨a, hmemS_of_p0 a ha⟩ ⟨z, hmemS_of_p0 z hz⟩ := (deleteEdges_adj.mp hadj).1
      exact ⟨.cons hadjT w', congrArg (· + 1) hw'⟩
  have hT'01 : T'.Adj ⟨f 0, hf0S⟩ ⟨f 1, hf1S⟩ := f.map_rel_iff.mpr (by decide)
  have hT'12 : T'.Adj ⟨f 1, hf1S⟩ ⟨f 2, hf2S⟩ := f.map_rel_iff.mpr (by decide)
  have hT'Conn : T'.Connected := ⟨by
    have hr0 : ∀ x : ↥S₃₄, T'.Reachable ⟨f 0, hf0S⟩ x := fun ⟨x, hxS⟩ ↦ by
      rcases hfib x with hp0 | rfl | rfl | rfl | rfl
      · obtain ⟨w, _⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
          ((c5_proj_self hG f 0).trans hp0.symm)).exists_walk_length_eq_dist
        obtain ⟨w', _⟩ := hliftF w (c5_proj_self hG f 0); exact ⟨w'⟩
      · exact hT'01.reachable
      · exact hT'01.reachable.trans hT'12.reachable
      · exact False.elim (hxS (by simp))
      · exact False.elim (hxS (by simp))
    exact fun a b ↦ (hr0 a).symm.trans (hr0 b)⟩
  have hT'Acyc : T'.IsAcyclic := fun x c hc ↦ by
    let emb : T' ↪g G := Embedding.induce S₃₄
    have hcG : (c.map emb.toHom).IsCycle := hc.map emb.injective
    have hf3_mem := (mem_cycleVerts_iff_of_isCycle hG hcG).mp
      ((mem_cycleVerts_iff_range_c5 hG f).mpr ⟨3, rfl⟩)
    rw [Walk.support_map, List.mem_map] at hf3_mem
    obtain ⟨z, _, hz3⟩ := hf3_mem; exact z.2 (by simp [show z.1 = f 3 from hz3])
  have hT'Tree : T'.IsTree := ⟨hT'Conn, hT'Acyc⟩
  have hT'dist : ∀ a b : ↥S₃₄, T'.dist a b = G.dist a.1 b.1 := fun a b ↦ by
    have hF_le : ∀ x y : V, (hx : unicyclicProj hG x = f 0) → (hy : unicyclicProj hG y = f 0) →
        T'.dist ⟨x, hmemS_of_p0 x hx⟩ ⟨y, hmemS_of_p0 y hy⟩ ≤ G.dist x y := fun x y hx hy ↦ by
      rw [unicyclic_dist_eq_of_proj_eq hG (hx.trans hy.symm)]
      have hrxy := (reachable_deleteEdges_cycleEdges_iff hG).mpr (hx.trans hy.symm)
      obtain ⟨w, hw⟩ := hrxy.exists_walk_length_eq_dist
      obtain ⟨w', hw'⟩ := hliftF w hx; exact hw ▸ hw' ▸ T'.dist_le w'
    have hcyc012 : ∀ (x y : ↥S₃₄), (x.1 = f 0 ∨ x.1 = f 1 ∨ x.1 = f 2) →
        (y.1 = f 0 ∨ y.1 = f 1 ∨ y.1 = f 2) → T'.dist x y ≤ G.dist x.1 y.1 := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ (rfl | rfl | rfl) (rfl | rfl | rfl)
      · simp
      · refine (T'.dist_le hT'01.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · refine (T'.dist_le (.cons hT'01 (.cons hT'12 .nil))).trans ?_
        change 2 ≤ _; rw [c5_dist_eq]; decide
      · refine (T'.dist_le hT'01.symm.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · simp
      · refine (T'.dist_le hT'12.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · refine (T'.dist_le (.cons hT'12.symm (.cons hT'01.symm .nil))).trans ?_
        change 2 ≤ _; rw [c5_dist_eq]; decide
      · refine (T'.dist_le hT'12.symm.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · simp
    refine le_antisymm ?_ ?_
    · by_cases hab : unicyclicProj hG a.1 = unicyclicProj hG b.1
      · rcases hfib a.1 with hp0 | ha1 | ha2 | ha3 | ha4
        · exact hF_le a.1 b.1 hp0 (hab ▸ hp0)
        · have hb1 : b.1 = f 1 := eq_of_proj_of_deg_two hG f hdeg1
            (hab.symm.trans (ha1 ▸ c5_proj_self hG f 1))
          rw [Subtype.ext (ha1.trans hb1.symm)]; simp
        · have hb2 : b.1 = f 2 := eq_of_proj_of_deg_two hG f hdeg2
            (hab.symm.trans (ha2 ▸ c5_proj_self hG f 2))
          rw [Subtype.ext (ha2.trans hb2.symm)]; simp
        · exact False.elim (a.2 (by simp [ha3]))
        · exact False.elim (a.2 (by simp [ha4]))
      · have hpS : ∀ z : ↥S₃₄, ∃ hz : unicyclicProj hG z.1 ∈ S₃₄,
            (unicyclicProj hG z.1 = f 0 ∨ unicyclicProj hG z.1 = f 1 ∨
              unicyclicProj hG z.1 = f 2) ∧
            T'.dist z ⟨unicyclicProj hG z.1, hz⟩ ≤ G.dist z.1 (unicyclicProj hG z.1) := by
          intro z; rcases hfib z.1 with hp0 | hz1 | hz2 | hz3 | hz4
          · refine ⟨hp0 ▸ hf0S, Or.inl hp0, ?_⟩
            simpa [hp0] using hF_le z.1 (f 0) hp0 (c5_proj_self hG f 0)
          · have hzS : unicyclicProj hG z.1 ∈ S₃₄ := by rw [hz1, c5_proj_self]; exact hf1S
            refine ⟨hzS, Or.inr (Or.inl (hz1 ▸ c5_proj_self hG f 1)), ?_⟩
            have hzeq : (⟨unicyclicProj hG z.1, hzS⟩ : ↥S₃₄) = z := Subtype.ext
              (((congrArg (unicyclicProj hG) hz1).trans (c5_proj_self hG f 1)).trans hz1.symm)
            rw [hzeq]; simp
          · have hzS : unicyclicProj hG z.1 ∈ S₃₄ := by rw [hz2, c5_proj_self]; exact hf2S
            refine ⟨hzS, Or.inr (Or.inr (hz2 ▸ c5_proj_self hG f 2)), ?_⟩
            have hzeq : (⟨unicyclicProj hG z.1, hzS⟩ : ↥S₃₄) = z := Subtype.ext
              (((congrArg (unicyclicProj hG) hz2).trans (c5_proj_self hG f 2)).trans hz2.symm)
            rw [hzeq]; simp
          · exact False.elim (z.2 (by simp [hz3]))
          · exact False.elim (z.2 (by simp [hz4]))
        rw [unicyclic_dist_eq_of_proj_ne hG hab]
        obtain ⟨hpaS, hpa012, h1⟩ := hpS a; obtain ⟨hpbS, hpb012, h3⟩ := hpS b
        let pa : ↥S₃₄ := ⟨unicyclicProj hG a.1, hpaS⟩
        let pb : ↥S₃₄ := ⟨unicyclicProj hG b.1, hpbS⟩
        have h1' : T'.dist a pa ≤ G.dist a.1 (unicyclicProj hG a.1) := h1
        have h3' : T'.dist b pb ≤ G.dist b.1 (unicyclicProj hG b.1) := h3
        have h2' : T'.dist pa pb ≤ G.dist (unicyclicProj hG a.1) (unicyclicProj hG b.1) :=
          hcyc012 pa pb hpa012 hpb012
        have ht1 := hT'Conn.dist_triangle (u := a) (v := pa) (w := b)
        have ht2 := hT'Conn.dist_triangle (u := pa) (v := pb) (w := b)
        rw [SimpleGraph.dist_comm (G := T') (u := pb)] at ht2; omega
    · obtain ⟨w, hw⟩ := (hT'Conn a b).exists_walk_length_eq_dist
      have hle := G.dist_le (w.map (Embedding.induce S₃₄).toHom)
      rw [Walk.length_map, hw] at hle; exact hle
  refine ⟨fun hnot u v hu hv ↦ ?_, fun hdiv ↦ ?_⟩
  · by_contra hndvd
    have ht1 : 1 ≤ T'.dist u v := by
      by_contra h0; have huv : u = v := (hT'Conn u v).dist_eq_zero_iff.mp (by omega)
      subst huv; simp at hndvd
    obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, T'.dist u v = t := ⟨_, rfl⟩
    have hgcd : Nat.gcd t 3 = 1 := by
      have hdvd3 := Nat.gcd_dvd_right t 3
      have hpos := Nat.gcd_pos_of_pos_right t (by omega : 0 < 3)
      have hle3 := Nat.le_of_dvd (by omega) hdvd3
      rcases (by omega : Nat.gcd t 3 = 1 ∨ Nat.gcd t 3 = 2 ∨ Nat.gcd t 3 = 3) with h1 | h2 | h3
      · exact h1
      · rw [h2] at hdvd3; omega
      · exact False.elim (hndvd (ht_eq ▸ h3 ▸ Nat.gcd_dvd_left t 3))
    obtain ⟨fT, _⟩ := hasThreeInducedCopy_htGraph_of_isInnerNode hT'Tree hu hv (ht_eq ▸ ht1) ht_eq
    let gCopy : Copy (htGraph t) G := (Copy.induce G S₃₄).comp fT
    have hdist_g : ∀ a b : HtVert t, (htGraph t).dist a b = G.dist (gCopy a) (gCopy b) :=
      fun a b ↦ by
        change _ = G.dist (fT a).1 (fT b).1; rw [← hT'dist (fT a) (fT b)]
        exact Nat.cast_inj (R := ℕ∞).mp <| by
          rw [((htGraph_connected t) a b).coe_dist_eq_edist,
            (hT'Conn (fT a) (fT b)).coe_dist_eq_edist]
          exact edist_eq_of_isAcyclic_of_copy hT'Acyc (htGraph_connected t).preconnected fT a b
    have hInd : IsTInduced G gCopy.toSubgraph 3 := (isTInducedCopy_iff_toSubgraph gCopy).mp
      fun a b _ ↦ by
        rw [← ((htGraph_connected t) a b).coe_dist_eq_edist,
          ← (hG.1 (gCopy a) (gCopy b)).coe_dist_eq_edist, hdist_g a b]
    have hSubD3 := (gCopy.isoToSubgraph.distGraph 3).connected_iff.mp
      (distGraph_three_htGraph_connected hgcd)
    have hDist5 : 5 ≤ G.dist (gCopy.isoToSubgraph .a1).1 (gCopy.isoToSubgraph .b1).1 := by
      change 5 ≤ G.dist (gCopy .a1) (gCopy .b1)
      rw [← hdist_g .a1 .b1, htGraph_dist_a1_b1]; omega
    exact hnot (distGraph_three_connected_of_five_le_dist hG.1 gCopy.toSubgraph hDist5 hInd hSubD3)
  · let π : V → ↥S₃₄ := fun v ↦
      if hv3 : v = f 3 then ⟨f 2, hf2S⟩ else if hv4 : v = f 4 then ⟨f 1, hf1S⟩
      else ⟨v, fun hm ↦ hm.elim hv3 hv4⟩
    have hπ_coe : ∀ z : ↥S₃₄, π z.1 = z := fun ⟨z, hz⟩ ↦ by
      have hz3 : z ≠ f 3 := fun h ↦ hz (by simp [h])
      have hz4 : z ≠ f 4 := fun h ↦ hz (by simp [h])
      simp [π, hz3, hz4]
    have hπ_p0 : ∀ z : V, unicyclicProj hG z = f 0 → (π z).1 = z := fun z hz ↦
      congrArg Subtype.val (hπ_coe ⟨z, hmemS_of_p0 z hz⟩)
    have hπ_d3 : ∀ x y : V, (G.distGraph 3).Adj x y → T'.dist (π x) (π y) = 3 := by
      intro x y hxy; rw [hT'dist]
      have hd : G.dist x y = 3 :=
        Nat.cast_inj (R := ℕ∞).mp ((hG.1 x y).coe_dist_eq_edist.trans (distGraph_adj.mp hxy).2)
      have htwin : ∀ z : V, unicyclicProj hG z = f 0 →
          G.dist z (f 3) = G.dist z (f 2) ∧ G.dist z (f 4) = G.dist z (f 1) := fun z hz ↦ by
        have hzp : ∀ k : Fin 5, k ≠ 0 → unicyclicProj hG z ≠ unicyclicProj hG (f k) :=
          fun k hk ↦ by rw [hz, c5_proj_self]; exact f.injective.ne hk.symm
        rw [unicyclic_dist_eq_of_proj_ne hG (hzp 3 (by decide)),
          unicyclic_dist_eq_of_proj_ne hG (hzp 2 (by decide)),
          unicyclic_dist_eq_of_proj_ne hG (hzp 4 (by decide)),
          unicyclic_dist_eq_of_proj_ne hG (hzp 1 (by decide)),
          hz, c5_proj_self, c5_proj_self, c5_proj_self, c5_proj_self]
        have h02 : G.dist (f 0) (f 2) = 2 := by rw [c5_dist_eq]; decide
        have h03 : G.dist (f 0) (f 3) = 2 := by rw [c5_dist_eq]; decide
        have h01 : G.dist (f 0) (f 1) = 1 := by rw [c5_dist_eq]; decide
        have h04 : G.dist (f 0) (f 4) = 1 := by rw [c5_dist_eq]; decide
        simp [h02, h03, h01, h04]
      rcases hfib x with hx0 | rfl | rfl | rfl | rfl <;>
        rcases hfib y with hy0 | rfl | rfl | rfl | rfl
      · rwa [hπ_p0 x hx0, hπ_p0 y hy0]
      · rwa [hπ_p0 x hx0, hπ_coe ⟨f 1, hf1S⟩]
      · rwa [hπ_p0 x hx0, hπ_coe ⟨f 2, hf2S⟩]
      · rw [hπ_p0 x hx0]; simpa [π, ← (htwin x hx0).1] using hd
      · rw [hπ_p0 x hx0]; simpa [π, f.injective.eq_iff, ← (htwin x hx0).2] using hd
      · rwa [hπ_coe ⟨f 1, hf1S⟩, hπ_p0 y hy0]
      all_goals try (exfalso; rw [c5_dist_eq] at hd; exact absurd hd (by decide))
      · rwa [hπ_coe ⟨f 2, hf2S⟩, hπ_p0 y hy0]
      · rw [hπ_p0 y hy0, SimpleGraph.dist_comm]; rw [SimpleGraph.dist_comm] at hd
        simpa [π, ← (htwin y hy0).1] using hd
      · rw [hπ_p0 y hy0, SimpleGraph.dist_comm]; rw [SimpleGraph.dist_comm] at hd
        simpa [π, f.injective.eq_iff, ← (htwin y hy0).2] using hd
    obtain ⟨r₀, w₀, hr₀_adj, hr₀_2, hr₀_in⟩ : ∃ r₀ w₀ : ↥S₃₄,
        T'.Adj r₀ w₀ ∧ (∃ x₁ x₂ : ↥S₃₄, x₁ ≠ x₂ ∧ T'.Adj r₀ x₁ ∧ T'.Adj r₀ x₂) ∧
          (∀ m : ↥S₃₄, IsInnerNode T' m → 3 ∣ T'.dist r₀ m) := by
      by_cases hex : ∃ u₀ : ↥S₃₄, IsInnerNode T' u₀
      · obtain ⟨u₀, hu₀⟩ := hex
        obtain ⟨v₁, v₂, _, h12, _, _, hv1, hv2, _⟩ := hu₀.1
        exact ⟨u₀, v₁, hv1, ⟨v₁, v₂, h12, hv1, hv2⟩, fun m hm ↦ hdiv u₀ m hu₀ hm⟩
      · push Not at hex
        obtain ⟨y₀, hy₀_not, hy₀_adj, hy₀_p, _⟩ :=
          exists_off_cycle_adj_of_three_le_degree hG f hdeg0
        have hy₀S : y₀ ∈ S₃₄ := hmemS_of_p0 y₀ hy₀_p
        exact ⟨⟨f 0, hf0S⟩, ⟨f 1, hf1S⟩, hT'01,
          ⟨⟨f 1, hf1S⟩, ⟨y₀, hy₀S⟩, fun h ↦ hy₀_not ⟨1, Subtype.mk.inj h⟩, hT'01, hy₀_adj⟩,
          fun m hm ↦ False.elim (hex m hm)⟩
    refine not_connected_of_closed_set {v : V | 3 ∣ T'.dist r₀ (π v)} (a := r₀.1) (b := w₀.1)
      (by simp [hπ_coe])
      (by rw [Set.mem_ofPred_eq, hπ_coe, dist_eq_one_iff_adj.mpr hr₀_adj]; omega)
      fun x hx y hxy ↦ ?_
    exact dist_three_dvd_preserved hT'Acyc le_rfl r₀ hr₀_2 (hT'Conn r₀ (π x))
      (hπ_d3 x y hxy) hx fun m _ _ _ hm_in ↦ hr₀_in m hm_in

/-- Necessary and sufficient structural characterization of finite unicyclic graphs of girth $5$
whose $3$-distance graph is disconnected. -/
theorem not_connected_distGraph_three_c5_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f₀ : cycleGraph 5 ↪g G) :
    ¬(G.distGraph 3).Connected ↔ IsDisconnectedC5Unicyclic G := by
  classical
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hdeg_iff : ∀ (g : cycleGraph 5 ↪g G) (i : Fin 5),
        ¬(3 ≤ G.degree (g i)) ↔ G.degree (g i) = 2 := fun g i ↦ by
      have := c5_two_le_degree g i; omega
    have hcase_i : ∀ g : cycleGraph 5 ↪g G, 3 ≤ G.degree (g 0) → 3 ≤ G.degree (g 3) →
        IsC5TreeUnionIsolated G g →
        (G.degree (g 0) = 3 ∨ ∀ w : V, InC5RootComp G g w → G.dist w (g 0) ≤ 1) ∧
          ∀ u : V, InC5RootComp G g u → u ≠ g 0 → IsInnerNode G u →
            ∃ k : ℕ, G.dist u (g 0) = 3 * k + 1 := fun g hg0 hg3 hIso ↦ by
      refine ⟨?_, fun u hu_c hu_ne hu_in ↦ ?_⟩
      · by_cases hH1 : ∀ w : V, InC5RootComp G g w → G.dist w (g 0) ≤ 1
        · exact Or.inr hH1
        · refine Or.inl ?_; by_contra hne3
          have hg04 : 4 ≤ G.degree (g 0) := by omega
          push Not at hH1; obtain ⟨w₀, hw₀_c, hw₀_gt⟩ := hH1
          have hw₀_p := (inC5RootComp_iff_unicyclicProj_eq hG g w₀).mp hw₀_c
          have hw₀_not : ¬(w₀ = g 0 ∨ G.Adj (g 0) w₀) := by
            rintro (rfl | ha)
            · simp at hw₀_gt
            · have := dist_eq_one_iff_adj.mpr ha.symm; omega
          obtain ⟨u₁, u₂, hu₁_a, hu₂_a, hu₁_p, hu₁_d, hu₂_p, hu₂_d⟩ :=
            exists_off_cycle_two_step hG g hw₀_p hw₀_not
          obtain ⟨c, hc_ne, hc_a, hc_p, hc_d⟩ :=
            exists_second_off_cycle_of_four_le_degree hG g hg04 u₁
          obtain ⟨y, _, hy_a, hy_p, hy_d⟩ := exists_off_cycle_adj_of_three_le_degree hG g hg3
          let g' := g.comp (c5Rot 3)
          let cp : Copy c5Pat6 G := mkC5Pat9Copy hG g' (0, 5) (2, 6) (2, 7) (7, 8) (by decide)
            ![y, c, u₁, u₂] ![(0, 1), (2, 1), (2, 1), (2, 2)]
            (fun r ↦ by fin_cases r <;> assumption)
            (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
            (fun r₁ r₂ hr htag ↦ by
              fin_cases r₁ <;> fin_cases r₂
              all_goals try exact False.elim (hr rfl)
              all_goals try exact absurd htag (by decide)
              · exact hc_ne
              · exact hc_ne.symm)
            hy_a hc_a hu₁_a hu₂_a
          exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cp⟩)))))))
      · have hd_pos : 1 ≤ G.dist u (g 0) := by
          have := (hG.1 u (g 0)).dist_eq_zero_iff.not.mpr hu_ne; omega
        by_contra hnot1; push Not at hnot1
        have h02 : (∃ k : ℕ, 1 ≤ k ∧ G.dist u (g 0) = 3 * k) ∨
            ∃ k : ℕ, G.dist u (g 0) = 3 * k + 2 := by
          have h1 := hnot1 (G.dist u (g 0) / 3)
          rcases (by omega : G.dist u (g 0) % 3 = 0 ∨ G.dist u (g 0) % 3 = 1 ∨
            G.dist u (g 0) % 3 = 2) with hm0 | hm1 | hm2
          · exact Or.inl ⟨G.dist u (g 0) / 3, by omega, by omega⟩
          · omega
          · exact Or.inr ⟨G.dist u (g 0) / 3, by omega⟩
        let g' := g.comp c5Refl
        have hu_c' : InC5RootComp G g' u := (inC5RootComp_iff_unicyclicProj_eq hG g' u).mpr
          ((inC5RootComp_iff_unicyclicProj_eq hG g u).mp hu_c)
        exact hnot (distGraph_three_connected_of_c5_nonadj_innerNode hG g' hg3 hu_c' hu_in h02)
    have hcase_ii : ∀ g : cycleGraph 5 ↪g G, 3 ≤ G.degree (g 4) →
        ∀ u : V, InC5RootComp G g u → IsInnerNode G u → 3 ∣ G.dist u (g 0) :=
      fun g hg4 u hu_c hu_in ↦ by
        by_contra hndvd
        have h12 : ∃ k : ℕ, G.dist u (g 0) = 3 * k + 1 ∨ G.dist u (g 0) = 3 * k + 2 :=
          ⟨G.dist u (g 0) / 3, by omega⟩
        let g' := g.comp c5Refl
        have hu_c' : InC5RootComp G g' u := (inC5RootComp_iff_unicyclicProj_eq hG g' u).mpr
          ((inC5RootComp_iff_unicyclicProj_eq hG g u).mp hu_c)
        exact hnot (distGraph_three_connected_of_c5_adj_innerNode hG g' hg4 hu_c' hu_in h12)
    rcases c5_dihedral_cases (fun i ↦ decide (3 ≤ G.degree (f₀ i))) with
      hall0 | ⟨k, h0, h1, h2, h3, h4⟩ | ⟨k, h0, h1, h2, h3, h4⟩ | ⟨k, h0, h1, h2, h3, h4⟩ |
        ⟨k, h0, h1, h2, h3, h4⟩ | ⟨k, h0, h1, h2, h3, h4⟩ | ⟨k, h0, h1, h2, h4⟩
    · exact ⟨f₀, Or.inr (Or.inr (Or.inr fun i ↦
        (hdeg_iff f₀ i).mp (of_decide_eq_false (hall0 i))))⟩
    · let f := f₀.comp (c5Rot k)
      have hd0 : 3 ≤ G.degree (f 0) := by
        change 3 ≤ G.degree (f₀ (0 + k)); rw [zero_add]; exact of_decide_eq_true h0
      have hd1 : G.degree (f 1) = 2 := (hdeg_iff f 1).mp (of_decide_eq_false h1)
      have hd2 : G.degree (f 2) = 2 := (hdeg_iff f 2).mp (of_decide_eq_false h2)
      have hd3 : G.degree (f 3) = 2 := (hdeg_iff f 3).mp (of_decide_eq_false h3)
      have hd4 : G.degree (f 4) = 2 := (hdeg_iff f 4).mp (of_decide_eq_false h4)
      exact ⟨f, Or.inr (Or.inr (Or.inl ⟨hd0, hd1, hd2, hd3, hd4,
        (c5_induce_compl34_iff hG f hd0 hd1 hd2 hd3 hd4).mp hnot⟩))⟩
    · let f := f₀.comp (c5Rot k)
      have hd0 : 3 ≤ G.degree (f 0) := by
        change 3 ≤ G.degree (f₀ (0 + k)); rw [zero_add]; exact of_decide_eq_true h0
      have hd1 : G.degree (f 1) = 2 := (hdeg_iff f 1).mp (of_decide_eq_false h1)
      have hd2 : G.degree (f 2) = 2 := (hdeg_iff f 2).mp (of_decide_eq_false h2)
      have hd3 : 3 ≤ G.degree (f 3) := of_decide_eq_true h3
      have hd4 : G.degree (f 4) = 2 := (hdeg_iff f 4).mp (of_decide_eq_false h4)
      by_cases hF3 : ∀ v : V, unicyclicProj hG v = f 3 → v = f 3 ∨ G.Adj (f 3) v
      · have hIso : IsC5TreeUnionIsolated G f := (isC5TreeUnionIsolated_iff_proj_adj hG f).mpr
          fun i v hi hv ↦ by
            fin_cases i
            · exact False.elim (hi rfl)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd1 hv)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd2 hv)
            · exact hF3 v hv
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd4 hv)
        obtain ⟨h0_or, hIn⟩ := hcase_i f hd0 hd3 hIso
        exact ⟨f, Or.inr (Or.inl (Or.inl ⟨hd0, hd1, hd2, hd3, hd4, hIso, h0_or, hIn⟩))⟩
      · push Not at hF3; obtain ⟨v₃, hv₃_p, hv₃_ne, hv₃_na⟩ := hF3
        have hF0 : ∀ v : V, unicyclicProj hG v = f 0 → v = f 0 ∨ G.Adj (f 0) v := fun v hv_p ↦ by
          by_contra hv_not
          obtain ⟨u₁, u₂, hu₁_a, hu₂_a, hu₁_p, hu₁_d, hu₂_p, hu₂_d⟩ :=
            exists_off_cycle_two_step hG f hv_p hv_not
          obtain ⟨w₁, w₂, hw₁_a, hw₂_a, hw₁_p, hw₁_d, hw₂_p, hw₂_d⟩ :=
            exists_off_cycle_two_step hG f hv₃_p (not_or.mpr ⟨hv₃_ne, hv₃_na⟩)
          let g' := f.comp c5Refl
          let cp : Copy c5Pat1 G := mkC5Pat9Copy hG g' (0, 5) (5, 6) (2, 7) (7, 8) (by decide)
            ![u₁, u₂, w₁, w₂] ![(0, 1), (0, 2), (2, 1), (2, 2)]
            (fun r ↦ by fin_cases r <;> assumption)
            (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
            (fun r₁ r₂ hr htag ↦ by
              fin_cases r₁ <;> fin_cases r₂ <;>
                first | exact False.elim (hr rfl) | exact absurd htag (by decide))
            hu₁_a hu₂_a hw₁_a hw₂_a
          exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG (Or.inl ⟨cp⟩))
        let f' := (f.comp c5Refl).comp (c5Rot 2)
        have hIso' : IsC5TreeUnionIsolated G f' := (isC5TreeUnionIsolated_iff_proj_adj hG f').mpr
          fun i v hi hv ↦ by
            fin_cases i
            · exact False.elim (hi rfl)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd2 hv)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd1 hv)
            · exact hF0 v hv
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd4 hv)
        obtain ⟨h0_or, hIn⟩ := hcase_i f' hd3 hd0 hIso'
        exact ⟨f', Or.inr (Or.inl (Or.inl ⟨hd3, hd2, hd1, hd0, hd4, hIso', h0_or, hIn⟩))⟩
    · let f := f₀.comp (c5Rot k)
      have hd0 : 3 ≤ G.degree (f 0) := by
        change 3 ≤ G.degree (f₀ (0 + k)); rw [zero_add]; exact of_decide_eq_true h0
      have hd1 : G.degree (f 1) = 2 := (hdeg_iff f 1).mp (of_decide_eq_false h1)
      have hd2 : G.degree (f 2) = 2 := (hdeg_iff f 2).mp (of_decide_eq_false h2)
      have hd3 : G.degree (f 3) = 2 := (hdeg_iff f 3).mp (of_decide_eq_false h3)
      have hd4 : 3 ≤ G.degree (f 4) := of_decide_eq_true h4
      by_cases hF4 : ∀ v : V, unicyclicProj hG v = f 4 → v = f 4 ∨ G.Adj (f 4) v
      · have hIso : IsC5TreeUnionIsolated G f := (isC5TreeUnionIsolated_iff_proj_adj hG f).mpr
          fun i v hi hv ↦ by
            fin_cases i
            · exact False.elim (hi rfl)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd1 hv)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd2 hv)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd3 hv)
            · exact hF4 v hv
        exact ⟨f, Or.inr (Or.inl (Or.inr ⟨hd0, hd1, hd2, hd3, hd4, hIso, hcase_ii f hd4⟩))⟩
      · push Not at hF4; obtain ⟨v₄, hv₄_p, hv₄_ne, hv₄_na⟩ := hF4
        have hF0 : ∀ v : V, unicyclicProj hG v = f 0 → v = f 0 ∨ G.Adj (f 0) v := fun v hv_p ↦ by
          by_contra hv_not
          obtain ⟨u₁, u₂, hu₁_a, hu₂_a, hu₁_p, hu₁_d, hu₂_p, hu₂_d⟩ :=
            exists_off_cycle_two_step hG f hv_p hv_not
          obtain ⟨w₁, w₂, hw₁_a, hw₂_a, hw₁_p, hw₁_d, hw₂_p, hw₂_d⟩ :=
            exists_off_cycle_two_step hG f hv₄_p (not_or.mpr ⟨hv₄_ne, hv₄_na⟩)
          let g' := f.comp (c5Rot 4)
          let cp : Copy c5Pat3 G := mkC5Pat9Copy hG g' (0, 5) (5, 6) (1, 7) (7, 8) (by decide)
            ![w₁, w₂, u₁, u₂] ![(0, 1), (0, 2), (1, 1), (1, 2)]
            (fun r ↦ by fin_cases r <;> assumption)
            (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
            (fun r₁ r₂ hr htag ↦ by
              fin_cases r₁ <;> fin_cases r₂ <;>
                first | exact False.elim (hr rfl) | exact absurd htag (by decide))
            hw₁_a hw₂_a hu₁_a hu₂_a
          exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG
            (Or.inr (Or.inr (Or.inl ⟨cp⟩))))
        let f' := (f.comp c5Refl).comp (c5Rot 1)
        have hIso' : IsC5TreeUnionIsolated G f' := (isC5TreeUnionIsolated_iff_proj_adj hG f').mpr
          fun i v hi hv ↦ by
            fin_cases i
            · exact False.elim (hi rfl)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd3 hv)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd2 hv)
            · exact Or.inl (eq_of_proj_of_deg_two hG f hd1 hv)
            · exact hF0 v hv
        exact ⟨f', Or.inr (Or.inl (Or.inr ⟨hd4, hd3, hd2, hd1, hd0, hIso', hcase_ii f' hd0⟩))⟩
    · let f := f₀.comp (c5Rot k)
      have hd0 : 3 ≤ G.degree (f 0) := by
        change 3 ≤ G.degree (f₀ (0 + k)); rw [zero_add]; exact of_decide_eq_true h0
      have hd1 : G.degree (f 1) = 2 := (hdeg_iff f 1).mp (of_decide_eq_false h1)
      have hd2 : 3 ≤ G.degree (f 2) := of_decide_eq_true h2
      have hd3 : 3 ≤ G.degree (f 3) := of_decide_eq_true h3
      have hd4 : G.degree (f 4) = 2 := (hdeg_iff f 4).mp (of_decide_eq_false h4)
      have hIso : IsC5TreeUnionIsolated G f := (isC5TreeUnionIsolated_iff_proj_adj hG f).mpr
        fun i v hi hv ↦ by
          by_contra hv_not
          obtain ⟨u₁, u₂, hu₁_a, hu₂_a, hu₁_p, hu₁_d, hu₂_p, hu₂_d⟩ :=
            exists_off_cycle_two_step hG f hv hv_not
          obtain ⟨y₀, _, hy₀_a, hy₀_p, hy₀_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd0
          fin_cases i
          · exact hi rfl
          · exact hv_not (Or.inl (eq_of_proj_of_deg_two hG f hd1 hv))
          · obtain ⟨y₃, _, hy₃_a, hy₃_p, hy₃_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd3
            let g' := f.comp (c5Rot 2)
            let cp : Copy c5Pat5 G := mkC5Pat9Copy hG g' (0, 5) (5, 6) (1, 7) (3, 8) (by decide)
              ![u₁, u₂, y₃, y₀] ![(0, 1), (0, 2), (1, 1), (3, 1)]
              (fun r ↦ by fin_cases r <;> assumption)
              (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
              (fun r₁ r₂ hr htag ↦ by
                fin_cases r₁ <;> fin_cases r₂ <;>
                  first | exact False.elim (hr rfl) | exact absurd htag (by decide))
              hu₁_a hu₂_a hy₃_a hy₀_a
            exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cp⟩))))))
          · obtain ⟨y₂, _, hy₂_a, hy₂_p, hy₂_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd2
            let g' := (f.comp c5Refl).comp (c5Rot 2)
            let cp : Copy c5Pat5 G := mkC5Pat9Copy hG g' (0, 5) (5, 6) (1, 7) (3, 8) (by decide)
              ![u₁, u₂, y₂, y₀] ![(0, 1), (0, 2), (1, 1), (3, 1)]
              (fun r ↦ by fin_cases r <;> assumption)
              (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
              (fun r₁ r₂ hr htag ↦ by
                fin_cases r₁ <;> fin_cases r₂ <;>
                  first | exact False.elim (hr rfl) | exact absurd htag (by decide))
              hu₁_a hu₂_a hy₂_a hy₀_a
            exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cp⟩))))))
          · exact hv_not (Or.inl (eq_of_proj_of_deg_two hG f hd4 hv))
      obtain ⟨h0_or, hIn⟩ := hcase_i f hd0 hd3 hIso
      exact ⟨f, Or.inl (Or.inl ⟨hd0, hd1, hd2, hd3, hd4, hIso, h0_or, hIn⟩)⟩
    · let f := f₀.comp (c5Rot k)
      have hd0 : 3 ≤ G.degree (f 0) := by
        change 3 ≤ G.degree (f₀ (0 + k)); rw [zero_add]; exact of_decide_eq_true h0
      have hd1 : 3 ≤ G.degree (f 1) := of_decide_eq_true h1
      have hd2 : G.degree (f 2) = 2 := (hdeg_iff f 2).mp (of_decide_eq_false h2)
      have hd3 : G.degree (f 3) = 2 := (hdeg_iff f 3).mp (of_decide_eq_false h3)
      have hd4 : 3 ≤ G.degree (f 4) := of_decide_eq_true h4
      have hIso : IsC5TreeUnionIsolated G f := (isC5TreeUnionIsolated_iff_proj_adj hG f).mpr
        fun i v hi hv ↦ by
          by_contra hv_not
          obtain ⟨u₁, u₂, hu₁_a, hu₂_a, hu₁_p, hu₁_d, hu₂_p, hu₂_d⟩ :=
            exists_off_cycle_two_step hG f hv hv_not
          obtain ⟨y₀, _, hy₀_a, hy₀_p, hy₀_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd0
          fin_cases i
          · exact hi rfl
          · obtain ⟨y₄, _, hy₄_a, hy₄_p, hy₄_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd4
            let g' := (f.comp c5Refl).comp (c5Rot 4)
            let cp : Copy c5Pat4 G := mkC5Pat9Copy hG g' (0, 5) (5, 6) (1, 7) (2, 8) (by decide)
              ![u₁, u₂, y₀, y₄] ![(0, 1), (0, 2), (1, 1), (2, 1)]
              (fun r ↦ by fin_cases r <;> assumption)
              (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
              (fun r₁ r₂ hr htag ↦ by
                fin_cases r₁ <;> fin_cases r₂ <;>
                  first | exact False.elim (hr rfl) | exact absurd htag (by decide))
              hu₁_a hu₂_a hy₀_a hy₄_a
            exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨cp⟩)))))
          · exact hv_not (Or.inl (eq_of_proj_of_deg_two hG f hd2 hv))
          · exact hv_not (Or.inl (eq_of_proj_of_deg_two hG f hd3 hv))
          · obtain ⟨y₁, _, hy₁_a, hy₁_p, hy₁_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd1
            let g' := f.comp (c5Rot 4)
            let cp : Copy c5Pat4 G := mkC5Pat9Copy hG g' (0, 5) (5, 6) (1, 7) (2, 8) (by decide)
              ![u₁, u₂, y₀, y₁] ![(0, 1), (0, 2), (1, 1), (2, 1)]
              (fun r ↦ by fin_cases r <;> assumption)
              (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
              (fun r₁ r₂ hr htag ↦ by
                fin_cases r₁ <;> fin_cases r₂ <;>
                  first | exact False.elim (hr rfl) | exact absurd htag (by decide))
              hu₁_a hu₂_a hy₀_a hy₁_a
            exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨cp⟩)))))
      exact ⟨f, Or.inl (Or.inr ⟨hd0, hd1, hd2, hd3, hd4, hIso, hcase_ii f hd4⟩)⟩
    · exfalso
      let f := f₀.comp (c5Rot k)
      have hd0 : 3 ≤ G.degree (f 0) := by
        change 3 ≤ G.degree (f₀ (0 + k)); rw [zero_add]; exact of_decide_eq_true h0
      have hd1 : 3 ≤ G.degree (f 1) := of_decide_eq_true h1
      have hd2 : 3 ≤ G.degree (f 2) := of_decide_eq_true h2
      have hd4 : 3 ≤ G.degree (f 4) := of_decide_eq_true h4
      obtain ⟨y₀, _, hy₀_a, hy₀_p, hy₀_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd0
      obtain ⟨y₁, _, hy₁_a, hy₁_p, hy₁_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd1
      obtain ⟨y₂, _, hy₂_a, hy₂_p, hy₂_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd2
      obtain ⟨y₄, _, hy₄_a, hy₄_p, hy₄_d⟩ := exists_off_cycle_adj_of_three_le_degree hG f hd4
      let cp : Copy c5Pat2 G := mkC5Pat9Copy hG f (0, 5) (1, 6) (2, 7) (4, 8) (by decide)
        ![y₀, y₁, y₂, y₄] ![(0, 1), (1, 1), (2, 1), (4, 1)]
        (fun r ↦ by fin_cases r <;> assumption)
        (fun r ↦ by fin_cases r <;> exact ⟨by decide, by assumption⟩)
        (fun r₁ r₂ hr htag ↦ by
          fin_cases r₁ <;> fin_cases r₂ <;>
            first | exact False.elim (hr rfl) | exact absurd htag (by decide))
        hy₀_a hy₁_a hy₂_a hy₄_a
      exact hnot (distGraph_three_connected_of_hasC5PatternSubgraph hG (Or.inr (Or.inl ⟨cp⟩)))
  · rintro ⟨f, (⟨_, hd1, _, _, hd4, hIso, h0, hIn⟩ | ⟨_, _, hd2, hd3, _, hIso, hIn⟩) |
        (⟨_, hd1, _, _, hd4, hIso, h0, hIn⟩ | ⟨_, _, hd2, hd3, _, hIso, hIn⟩) |
        ⟨hd0, hd1, hd2, hd3, hd4, hdiv⟩ | hdeg2_all⟩
    · exact not_connected_of_c5_case_i hG f hd1 hd4 hIso h0 hIn
    · exact not_connected_of_c5_case_ii hG f hd2 hd3 hIso hIn
    · exact not_connected_of_c5_case_i hG f hd1 hd4 hIso h0 hIn
    · exact not_connected_of_c5_case_ii hG f hd2 hd3 hIso hIn
    · exact (c5_induce_compl34_iff hG f hd0 hd1 hd2 hd3 hd4).mpr hdiv
    · refine not_connected_of_closed_set {f 0} (a := f 0) (b := f 1) rfl
        (f.injective.ne (by decide)).symm fun u hu z huz ↦ ?_
      exfalso
      obtain ⟨i, hfi⟩ := (mem_cycleVerts_iff_range_c5 hG f).mp (unicyclicProj_mem_cycleVerts hG z)
      have hz_eq := eq_of_proj_of_deg_two hG f (hdeg2_all i) hfi.symm
      have hd : G.dist u z = 3 :=
        Nat.cast_inj (R := ℕ∞).mp ((hG.1 u z).coe_dist_eq_edist.trans (distGraph_adj.mp huz).2)
      rw [Set.mem_singleton_iff.mp hu, hz_eq, c5_dist_eq] at hd
      revert hd; fin_cases i <;> decide


/-- Walk-based formulation of `not_connected_distGraph_three_c5_iff` for a finite unicyclic graph
`G` equipped with a cycle `c` of length `5`. -/
theorem not_connected_distGraph_three_c5_iff_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hlen : c.length = 5) :
    ¬(G.distGraph 3).Connected ↔ IsDisconnectedC5Unicyclic G := by
  let e : cycleGraph 5 ≃g c.toSubgraph.coe := hlen ▸ isoCycleGraphOfIsCycle c hc
  have hInd := isInduced_toSubgraph_of_isCycle hG hc
  let fc : cycleGraph 5 ↪g G :=
    { toEmbedding := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
      map_rel_iff' := fun {i j} ↦
        ⟨fun hadj ↦ e.map_rel_iff.mp (hInd (e i).2 (e j).2 hadj),
          fun hadj ↦ c.toSubgraph.adj_sub (e.map_rel_iff.mpr hadj)⟩ }
  exact not_connected_distGraph_three_c5_iff hG fc

end DisconnectedC5Characterization

end Papers.arxiv_2403_06132
