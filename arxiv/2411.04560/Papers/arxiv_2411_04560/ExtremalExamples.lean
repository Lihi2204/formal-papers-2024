module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04560.MainTheorem

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Extremal Gap Examples, Edge-Count Bound, and $\mathcal{F}_3$ Counterexample

This module formalizes Section 4 (pp. 10–12) and the Section 1 vs. Section 3 $\mathcal{F}_3$
counterexample from Blázsik and Nagy (`arXiv:2411.04560v1`), using the general lower bound
`three_le_lowerOrientableTotalDomNumber` imported from `MainTheorem`:

1. **Figure 8 extremal-gap graph (`fig8Graph`)**:
   using $\dom_t(G) \ge 3$ (`three_le_lowerOrientableTotalDomNumber` from `MainTheorem`),
   the 12-vertex graph `fig8Graph` in $\mathcal{F}_2$ consisting of a hub vertex `0` joined
   to all $11$ vertices of $C_3 \sqcup C_4 \sqcup C_4$ achieves $\DOM_t(\mathrm{fig8Graph}) = 11$,
   $\dom_t(\mathrm{fig8Graph}) = 3$, and $|E(\mathrm{fig8Graph})| = 22 = 2|V| - 2$.
2. **Figure 9 parametric extremal-gap family (`fig9Family`)**:
   for all $n \ge 4$ and $3 \le m \le n - 1$, a graph in $\mathcal{F}_1$ on `Fin n` achieving
   $\DOM_t = n - 1$ and $\dom_t = m$ (maximizing $\DOM_t - \dom_t$ and $\DOM_t / \dom_t$ at
   $m = 3$).
3. **Edge-count upper bound (`card_edgeFinset_le_two_mul_card_sub_two`)**:
   every finite graph $G \in \mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3$ satisfies
   $|E(G)| \le 2|V(G)| - 2$, with sharpness for full-hub graphs in $\mathcal{F}_2$
   (`card_edgeFinset_eq_two_mul_card_sub_two_of_inFamilyF2_full`) and `fig8Graph`.
4. **Section 1 vs. Section 3 $\mathcal{F}_3$ counterexample (`f3LiteralCounterexample`)**:
   the 6-vertex triangular prism $C_3 \square K_2$, which belongs to class $\mathcal{C}$ and
   satisfies the literal Section 1 wording `InFamilyF3Literal`, yet has
   $\DOM_t = 4 \neq 5 = |V| - 1$ and hence does not belong to `InFamilyF3`.

## Main declarations

- `Papers.arxiv_2411_04560.fig8Graph`,
  `Papers.arxiv_2411_04560.fig8Graph_inFamilyF2`,
  `Papers.arxiv_2411_04560.fig8Graph_upperOrientableTotalDomNumber`,
  `Papers.arxiv_2411_04560.fig8Graph_lowerOrientableTotalDomNumber`,
  `Papers.arxiv_2411_04560.fig8Graph_card_edgeFinset`
- `Papers.arxiv_2411_04560.fig9Family`,
  `Papers.arxiv_2411_04560.fig9Family_inFamilyF1`,
  `Papers.arxiv_2411_04560.fig9Family_upperOrientableTotalDomNumber`,
  `Papers.arxiv_2411_04560.fig9Family_lowerOrientableTotalDomNumber`,
  `Papers.arxiv_2411_04560.exists_inFamilyF1_upper_and_lower`
- `Papers.arxiv_2411_04560.card_edgeFinset_le_two_mul_card_sub_two`,
  `Papers.arxiv_2411_04560.card_edgeFinset_eq_two_mul_card_sub_two_of_inFamilyF2_full`
- `Papers.arxiv_2411_04560.f3LiteralCounterexample`,
  `Papers.arxiv_2411_04560.f3LiteralCounterexample_connected`,
  `Papers.arxiv_2411_04560.f3LiteralCounterexample_inClassC`,
  `Papers.arxiv_2411_04560.f3LiteralCounterexample_inFamilyF3Literal`,
  `Papers.arxiv_2411_04560.f3LiteralCounterexample_upper_eq_four`,
  `Papers.arxiv_2411_04560.f3LiteralCounterexample_not_inFamilyF3`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`):
  - Section 4 (pp. 10–12, Figures 8 and 9): gap examples (`fig8Graph`, `fig9Family`) and edge
    bound $|E(G)| \le 2|V(G)| - 2$ (alongside $\dom_t(G) \ge 3$ from `MainTheorem`).
  - Section 1 (p. 2) vs. Section 3 (p. 9): literal wording of $\mathcal{F}_3$ and the
    triangular-prism counterexample.

## Formalization notes

- Section 1 (p. 2) states informally that when $R \in \mathcal{F}_1$ has $d_R(w_k) = 3$ and $x, y$
  lie on a cycle component, the two added edges from $s$ may choose neighbors of $x$ and $y$ on
  the cycle arbitrarily; Section 3 (p. 9) imposes cyclic consistency. `f3LiteralCounterexample`
  shows the Section 1 wording fails $\DOM_t(G) = |V| - 1$.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

private lemma degree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = (Finset.univ.filter fun u ↦ G.Adj v u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

private lemma induce_vertexDegree_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (v : S) :
    vertexDegree (G.induce S) v = (Finset.univ.filter fun u : V ↦ u ∈ S ∧ G.Adj v.1 u).card := by
  classical
  rw [vertexDegree_def, Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨⟨u, hu.1⟩, by simpa using hu.2, rfl⟩

/-! ### 1. Figure 8 Extremal-Gap Graph -/

section Fig8

/-- Directed cycle arcs of `C_3 ⊔ C_4 ⊔ C_4` on `{1..11} ⊆ Fin 12` for Figure 8. -/
def fig8CycleArc (u v : Fin 12) : Prop :=
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
  (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 4) ∨
  (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 8)

/-- Definitional unfolding of `fig8CycleArc`. -/
lemma fig8CycleArc_def (u v : Fin 12) :
    fig8CycleArc u v =
      ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
       (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 4) ∨
       (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 8)) := by rfl

@[simp, grind =]
theorem fig8CycleArc_iff {u v : Fin 12} :
    fig8CycleArc u v ↔
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 4) ∨
      (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 11) ∨ (u = 11 ∧ v = 8) := by rfl

instance instDecidableRelFig8CycleArc : DecidableRel fig8CycleArc :=
  fun _ _ ↦ decidable_of_decidable_of_iff fig8CycleArc_iff.symm

/-- The 12-vertex Figure 8 extremal-gap graph: hub vertex `0` joined to all vertices of
$C_3 \sqcup C_4 \sqcup C_4$ on `{1,2,3}`, `{4,5,6,7}`, and `{8,9,10,11}` (Section 4, p. 11). -/
def fig8Graph : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel fun u v ↦ u = 0 ∨ fig8CycleArc u v

/-- Definitional unfolding of `fig8Graph`. -/
lemma fig8Graph_def :
    fig8Graph = SimpleGraph.fromRel fun u v ↦ u = 0 ∨ fig8CycleArc u v := by rfl

@[simp, grind =]
theorem fig8Graph_adj {u v : Fin 12} :
    fig8Graph.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ fig8CycleArc u v ∨ fig8CycleArc v u) := by
  simp only [fig8Graph_def, SimpleGraph.fromRel_adj]
  tauto

instance instDecidableRelFig8Graph : DecidableRel fig8Graph.Adj :=
  fun _ _ ↦ decidable_of_decidable_of_iff fig8Graph_adj.symm

/-- `fig8Graph` belongs to $\mathcal{F}_2$ (with hub vertex `0`). -/
theorem fig8Graph_inFamilyF2 : InFamilyF2 fig8Graph := by
  refine inFamilyF2_iff.mpr ⟨?_, 0, ?_, ⟨⟨1, by decide⟩⟩, ?_⟩
  · refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 12, fig8Graph.Reachable 0 x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (fig8Graph_adj.mpr ⟨Ne.symm hx, Or.inl rfl⟩)
    exact (h0 u).symm.trans (h0 v)
  · rw [vertexDegree_eq_degree, degree_eq_card_filter]
    decide
  · rw [isDisjointUnionOfCycles_iff]
    intro v
    rw [induce_vertexDegree_eq_card_filter]
    have hdeg : ∀ x : Fin 12, x ≠ 0 →
        (Finset.univ.filter fun u : Fin 12 ↦ u ∈ ({w : Fin 12 | w ≠ 0} : Set (Fin 12)) ∧
          fig8Graph.Adj x u).card = 2 := by
      decide
    exact hdeg v.1 v.2

/-- `fig8Graph` satisfies $\DOM_t(\mathrm{fig8Graph}) = 11$. -/
theorem fig8Graph_upperOrientableTotalDomNumber :
    upperOrientableTotalDomNumber fig8Graph = 11 := by
  simpa using fig8Graph_inFamilyF2.upperOrientableTotalDomNumber_eq_card_sub_one

/-- `fig8Graph` satisfies $\dom_t(\mathrm{fig8Graph}) = 3$ (Section 4, Figure 8). -/
theorem fig8Graph_lowerOrientableTotalDomNumber :
    lowerOrientableTotalDomNumber fig8Graph = 3 := by
  apply le_antisymm _ (three_le_lowerOrientableTotalDomNumber fig8Graph_inFamilyF2.inClassC)
  let D : Digraph (Fin 12) :=
    { Adj := fun u v ↦ fig8CycleArc u v ∨ (u = 0 ∧ v ≠ 0 ∧ v ≠ 11) ∨ (u = 11 ∧ v = 0) }
  have hDor : D.IsOrientationOf fig8Graph := by
    refine ⟨?_, ?_⟩
    · have h : ∀ u v : Fin 12, D.Adj u v → ¬ D.Adj v u := by decide
      exact fun u v h1 h2 ↦ h u v h1 h2
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
      exact (show ∀ a b : Fin 12,
        (a ≠ b ∧ (D.Adj a b ∨ D.Adj b a)) ↔ fig8Graph.Adj a b by decide) u v
  have htds : IsTotalDominatingSet D ({0, 10, 11} : Finset (Fin 12)) := by
    rw [isTotalDominatingSet_iff]
    intro v
    fin_cases v
    · exact ⟨11, by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, Or.inr (Or.inl ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨10, by decide, Or.inl (by decide)⟩
  have hDval : IsValidOrientation fig8Graph D :=
    isValidOrientation_iff.mpr ⟨hDor, htds.one_le_inDegree⟩
  calc
    lowerOrientableTotalDomNumber fig8Graph ≤ totalDominationNumber D :=
      lowerOrientableTotalDomNumber_le_totalDominationNumber hDval
    _ ≤ ({0, 10, 11} : Finset (Fin 12)).card :=
      totalDominationNumber_le_of_isTotalDominatingSet htds
    _ = 3 := by decide

/-- `fig8Graph` has exactly `22 = 2 * 12 - 2` edges (attaining the Section 4 edge bound). -/
theorem fig8Graph_card_edgeFinset : fig8Graph.edgeFinset.card = 22 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges fig8Graph
  have hdeg : ∑ v : Fin 12, fig8Graph.degree v = 44 := by
    simp_rw [degree_eq_card_filter]
    decide
  omega

end Fig8

/-! ### 2. Figure 9 Parametric Extremal-Gap Family -/

section Fig9

/-- Parametric family of graphs in $\mathcal{F}_1$ on `Fin n` (Section 4, Figure 9 & p. 12):
spine path `0 - 1 - ... - (n - 1)` together with edges joining `n - 1` to every vertex `j` with
`m - 2 ≤ j ≤ n - 3`. Setting `m = 3` recovers Figure 9. -/
def fig9Family (n m : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v : Fin n ↦
    u.1 + 1 = v.1 ∨ (m - 2 ≤ u.1 ∧ u.1 + 2 ≤ n - 1 ∧ v.1 = n - 1)

/-- Definitional unfolding of `fig9Family`. -/
lemma fig9Family_def (n m : ℕ) :
    fig9Family n m =
      SimpleGraph.fromRel fun u v : Fin n ↦
        u.1 + 1 = v.1 ∨ (m - 2 ≤ u.1 ∧ u.1 + 2 ≤ n - 1 ∧ v.1 = n - 1) := by rfl

@[simp, grind =]
theorem fig9Family_adj {n m : ℕ} {u v : Fin n} :
    (fig9Family n m).Adj u v ↔
      u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨
        (m - 2 ≤ u.1 ∧ u.1 + 2 ≤ n - 1 ∧ v.1 = n - 1) ∨
        (m - 2 ≤ v.1 ∧ v.1 + 2 ≤ n - 1 ∧ u.1 = n - 1) := by
  simp only [fig9Family_def, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩ <;> tauto
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h with h | h | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
    · tauto

/-- For `4 ≤ n` and `3 ≤ m ≤ n - 1`, `fig9Family n m` belongs to $\mathcal{F}_1$. -/
theorem fig9Family_inFamilyF1 {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) (hmn : m ≤ n - 1) :
    InFamilyF1 (fig9Family n m) := by
  let k : ℕ := n - 1
  have hk_eq : k + 1 = n := by omega
  let w : Fin (k + 1) ↪ Fin n := (finCongr hk_eq).toEmbedding
  have hw_val : ∀ i : Fin (k + 1), (w i).1 = i.1 := fun _ ↦ rfl
  have hreach0 : ∀ j : ℕ, (hj : j < n) → (fig9Family n m).Reachable ⟨0, by omega⟩ ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ j ih =>
      intro hj
      have hadj : (fig9Family n m).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
        fig9Family_adj.mpr (Or.inl rfl)
      exact (ih (by omega)).trans hadj.reachable
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (fig9Family n m).Connected :=
    SimpleGraph.Connected.mk fun u v ↦ (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)
  refine inFamilyF1_iff.mpr ⟨hconn, k, w, isF1Spine_iff.mpr ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hnbr : (fig9Family n m).neighborSet (w 0) = {⟨1, by omega⟩} := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, fig9Family_adj, Set.mem_singleton_iff, Fin.ext_iff]
      change (0 + 1 = v.1 ∨ v.1 + 1 = 0 ∨
        (m - 2 ≤ 0 ∧ 0 + 2 ≤ n - 1 ∧ v.1 = n - 1) ∨
        (m - 2 ≤ v.1 ∧ v.1 + 2 ≤ n - 1 ∧ 0 = n - 1)) ↔ v.1 = 1
      omega
    rw [vertexDegree_def, hnbr, Set.ncard_singleton]
  · have hsub : ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin n)) ⊆
        (fig9Family n m).neighborSet (w (Fin.last k)) := by
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      simp only [SimpleGraph.mem_neighborSet, fig9Family_adj]
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [w, k]⟩))
      · exact Or.inr (Or.inl (by simp [w, k]; omega))
    have hpair : ({⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩} : Set (Fin n)).ncard = 2 :=
      Set.ncard_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    rw [vertexDegree_def, ← hpair]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  · intro i
    exact fig9Family_adj.mpr (Or.inl rfl)
  · intro u _ v huv
    rw [fig9Family_adj] at huv
    rcases huv with h | h | ⟨_, _, hv⟩ | ⟨_, _, hu⟩
    · refine Or.inr (Or.inr ⟨⟨u.1, by omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext (by simp [w, h])⟩⟩)
    · refine Or.inr (Or.inr ⟨⟨v.1, by omega⟩, Or.inr ⟨Fin.ext (by simp [w, h]), Fin.ext rfl⟩⟩)
    · exact Or.inr (Or.inl (Fin.ext (by simp [w, k, hv])))
    · exact Or.inl (Fin.ext (by simp [w, k, hu]))
  · rw [isDisjointUnionOfCycles_iff]
    intro x
    exact False.elim (x.2 ⟨⟨x.1.1, by omega⟩, Fin.ext rfl⟩)

/-- For `4 ≤ n` and `3 ≤ m ≤ n - 1`, `upperOrientableTotalDomNumber (fig9Family n m) = n - 1`. -/
theorem fig9Family_upperOrientableTotalDomNumber {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (hmn : m ≤ n - 1) :
    upperOrientableTotalDomNumber (fig9Family n m) = n - 1 := by
  simpa using (fig9Family_inFamilyF1 hn hm hmn).upperOrientableTotalDomNumber_eq_card_sub_one

/-- For `4 ≤ n` and `3 ≤ m ≤ n - 1`, `lowerOrientableTotalDomNumber (fig9Family n m) = m`
(Section 4, Figure 9 & p. 12). -/
theorem fig9Family_lowerOrientableTotalDomNumber {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (hmn : m ≤ n - 1) :
    lowerOrientableTotalDomNumber (fig9Family n m) = m := by
  have hF1 : InFamilyF1 (fig9Family n m) := fig9Family_inFamilyF1 hn hm hmn
  apply le_antisymm
  · let D : Digraph (Fin n) :=
      { Adj := fun u v ↦
          u.1 = v.1 + 1 ∨
          (u.1 = m - 2 ∧ v.1 = n - 1) ∨
          (u.1 = n - 1 ∧ m - 1 ≤ v.1 ∧ v.1 + 2 ≤ n - 1) }
    have hDor : D.IsOrientationOf (fig9Family n m) := by
      refine ⟨?_, ?_⟩
      · intro u v h1 h2
        rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c⟩ <;>
          rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩ <;> omega
      · ext u v
        simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, fig9Family_adj, ne_eq, Fin.ext_iff,
          D]
        constructor
        · rintro ⟨_, (h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)⟩
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, h3, h1⟩))
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h2⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, h1⟩))
        · intro h
          refine ⟨?_, ?_⟩
          · rcases h with h | h | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
          · rcases h with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inl (Or.inl h.symm)
            · by_cases hu : u.1 = m - 2
              · exact Or.inl (Or.inr (Or.inl ⟨hu, h3⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h3, by omega, h2⟩))
            · by_cases hv : v.1 = m - 2
              · exact Or.inr (Or.inr (Or.inl ⟨hv, h3⟩))
              · exact Or.inl (Or.inr (Or.inr ⟨h3, by omega, h2⟩))
    let S : Finset (Fin n) :=
      Finset.univ.filter fun v : Fin n ↦ (1 ≤ v.1 ∧ v.1 ≤ m - 1) ∨ v.1 = n - 1
    have htds : IsTotalDominatingSet D S := by
      rw [isTotalDominatingSet_iff]
      intro v
      by_cases hv1 : v.1 ≤ m - 2
      · refine ⟨⟨v.1 + 1, by omega⟩, ?_, Or.inl rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨by omega, by omega⟩
      · by_cases hv2 : v.1 + 2 ≤ n - 1
        · refine ⟨⟨n - 1, by omega⟩, ?_, Or.inr (Or.inr ⟨rfl, by omega, hv2⟩)⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr trivial
        · by_cases hv3 : v.1 = n - 2
          · refine ⟨⟨n - 1, by omega⟩, ?_, Or.inl (by dsimp; omega)⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr trivial
          · refine ⟨⟨m - 2, by omega⟩, ?_, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl ⟨by omega, by omega⟩
    have hScard : S.card = m := by
      let f : Fin m ↪ Fin n :=
        { toFun := fun i ↦ if hi : i.1 < m - 1 then ⟨i.1 + 1, by omega⟩ else ⟨n - 1, by omega⟩
          inj' := fun i j hij ↦ by
            dsimp only at hij
            split_ifs at hij with hi hj hj
            · exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
            · exfalso; have := congrArg Fin.val hij; dsimp at this; omega
            · exfalso; have := congrArg Fin.val hij; dsimp at this; omega
            · exact Fin.ext (by omega) }
      have hf_apply : ∀ i : Fin m,
          f i = if hi : i.1 < m - 1 then ⟨i.1 + 1, by omega⟩ else ⟨n - 1, by omega⟩ := fun _ ↦ rfl
      have hS_eq : S = Finset.univ.map f := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro (⟨h1, h2⟩ | hlast)
          · refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
            rw [hf_apply]
            split_ifs with hlt
            · exact Fin.ext (by dsimp; omega)
            · dsimp at hlt; omega
          · refine ⟨⟨m - 1, by omega⟩, ?_⟩
            rw [hf_apply]
            split_ifs with hlt
            · dsimp at hlt; omega
            · exact Fin.ext (by dsimp; omega)
        · rintro ⟨i, rfl⟩
          rw [hf_apply]
          split_ifs with hi
          · exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
          · exact Or.inr rfl
      rw [hS_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hDval : IsValidOrientation (fig9Family n m) D :=
      isValidOrientation_iff.mpr ⟨hDor, htds.one_le_inDegree⟩
    calc
      lowerOrientableTotalDomNumber (fig9Family n m) ≤ totalDominationNumber D :=
        lowerOrientableTotalDomNumber_le_totalDominationNumber hDval
      _ ≤ S.card := totalDominationNumber_le_of_isTotalDominatingSet htds
      _ = m := hScard
  · rw [le_lowerOrientableTotalDomNumber_iff hF1.inClassC]
    intro D hD
    obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hD
    have hforce : ∀ j : ℕ, (hj : j < m - 2) →
        D.inNeighborSet ⟨j, by omega⟩ = {⟨j + 1, by omega⟩} := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hpos : 0 < D.inDegree ⟨0, by omega⟩ := by have := hDin ⟨0, by omega⟩; omega
        obtain ⟨u, hu⟩ := D.inDegree_pos_iff.mp hpos
        have hu1 : u = ⟨1, by omega⟩ := by
          have hadj := fig9Family_adj.mp (hDor.adj_of_adj hu)
          exact Fin.ext (by dsimp at hadj ⊢; omega)
        ext x
        simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hu1 ▸ hu⟩
        have hadj := fig9Family_adj.mp (hDor.adj_of_adj hx)
        exact Fin.ext (by dsimp at hadj ⊢; omega)
      | succ j ih =>
        intro hj
        have hprev : D.Adj ⟨j + 1, by omega⟩ ⟨j, by omega⟩ := by
          have hmem : (⟨j + 1, by omega⟩ : Fin n) ∈ D.inNeighborSet ⟨j, by omega⟩ := by
            rw [ih (by omega)]; exact Set.mem_singleton _
          exact hmem
        have hnot : ¬ D.Adj ⟨j, by omega⟩ ⟨j + 1, by omega⟩ :=
          fun h ↦ hDor.1 hprev h
        have hpos : 0 < D.inDegree ⟨j + 1, by omega⟩ := by have := hDin ⟨j + 1, by omega⟩; omega
        obtain ⟨u, hu⟩ := D.inDegree_pos_iff.mp hpos
        have hu2 : u = ⟨j + 2, by omega⟩ := by
          have hadj := fig9Family_adj.mp (hDor.adj_of_adj hu)
          have hne : u.1 ≠ j := fun h ↦ hnot ((Fin.ext h : u = ⟨j, by omega⟩) ▸ hu)
          exact Fin.ext (by dsimp at hadj ⊢; omega)
        ext x
        simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hu2 ▸ hu⟩
        have hadj := fig9Family_adj.mp (hDor.adj_of_adj hx)
        have hne : x.1 ≠ j := fun h ↦ hnot ((Fin.ext h : x = ⟨j, by omega⟩) ▸ hx)
        exact Fin.ext (by dsimp at hadj ⊢; omega)
    rw [le_totalDominationNumber_iff ⟨Finset.univ, hD.isTotalDominatingSet_univ⟩]
    intro S hS
    let A : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ 1 ≤ v.1 ∧ v.1 ≤ m - 3
    let B : Finset (Fin n) := S.filter fun v : Fin n ↦ m - 2 ≤ v.1
    have hAS : A ⊆ S := by
      intro v hv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have huniq := hforce (v.1 - 1) (by omega)
      have hv_eq : (⟨v.1 - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp; omega)
      rw [hv_eq] at huniq
      exact hS.mem_of_inNeighborSet_eq_singleton huniq
    have hAcard : A.card = m - 3 := by
      let g : Fin (m - 3) ↪ Fin n :=
        { toFun := fun i ↦ ⟨i.1 + 1, by omega⟩
          inj' := fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }
      have hg_apply : ∀ i : Fin (m - 3), g i = ⟨i.1 + 1, by omega⟩ := fun _ ↦ rfl
      have hA_eq : A = Finset.univ.map g := by
        ext v
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨v.1 - 1, by omega⟩, ?_⟩
          rw [hg_apply]
          exact Fin.ext (by dsimp; omega)
        · rintro ⟨i, rfl⟩
          rw [hg_apply]
          exact ⟨by dsimp; omega, by have := i.2; dsimp; omega⟩
      rw [hA_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let D_H : Digraph {v : Fin n // m - 2 ≤ v.1} := { Adj := fun x y ↦ D.Adj x.1 y.1 }
    have hDH_or : D_H.IsOriented := fun _ _ h1 h2 ↦ hDor.1 h1 h2
    have hne_H : Nonempty {v : Fin n // m - 2 ≤ v.1} := ⟨⟨⟨n - 1, by omega⟩, by dsimp; omega⟩⟩
    let S_H : Finset {v : Fin n // m - 2 ≤ v.1} := Finset.univ.filter fun x ↦ x.1 ∈ S
    have hSH_tds : IsTotalDominatingSet D_H S_H := by
      rw [isTotalDominatingSet_iff]
      intro x
      obtain ⟨u, huS, hux⟩ := isTotalDominatingSet_iff.mp hS x.1
      have hu_ge : m - 2 ≤ u.1 := by
        by_contra hlt
        have hu_lt : u.1 < m - 2 := by omega
        have hadj := fig9Family_adj.mp (hDor.adj_of_adj hux)
        have hx_eq : x.1 = ⟨u.1 + 1, by omega⟩ := Fin.ext (by have := x.2; dsimp at hadj ⊢; omega)
        have hback : D.Adj x.1 u := by
          have hmem : (⟨u.1 + 1, by omega⟩ : Fin n) ∈ D.inNeighborSet ⟨u.1, u.2⟩ := by
            rw [hforce u.1 hu_lt]; exact Set.mem_singleton _
          exact hx_eq.symm ▸ hmem
        exact hDor.1 hback hux
      exact ⟨⟨u, hu_ge⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, hux⟩
    have hDH_val : IsValidOrientation D_H.toSimpleGraphInclusive D_H :=
      isValidOrientation_iff.mpr ⟨⟨hDH_or, rfl⟩, hSH_tds.one_le_inDegree⟩
    have hSH_ge : 3 ≤ S_H.card :=
      (three_le_totalDominationNumber_of_isValidOrientation hDH_val).trans
        (totalDominationNumber_le_of_isTotalDominatingSet hSH_tds)
    have hB_card : B.card = S_H.card := by
      have hB_eq : B = S_H.image Subtype.val := by
        ext v
        simp only [B, S_H, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hvS, hv⟩ ↦ ⟨⟨v, hv⟩, hvS, rfl⟩, fun ⟨x, hxS, hxv⟩ ↦ hxv ▸ ⟨hxS, x.2⟩⟩
      rw [hB_eq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
      omega
    have hunion : A ∪ B ⊆ S := Finset.union_subset hAS (Finset.filter_subset _ S)
    have hcard_le := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hB_card] at hcard_le
    omega

/-- Existence of a graph in $\mathcal{F}_1$ on `Fin n` realizing any target lower orientable total
domination number `m` with `3 ≤ m ≤ n - 1` alongside $\DOM_t(G) = n - 1$ (Section 4, p. 12). -/
theorem exists_inFamilyF1_upper_and_lower {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (hmn : m ≤ n - 1) :
    ∃ G : SimpleGraph (Fin n),
      InFamilyF1 G ∧ upperOrientableTotalDomNumber G = n - 1 ∧
        lowerOrientableTotalDomNumber G = m :=
  ⟨fig9Family n m, fig9Family_inFamilyF1 hn hm hmn,
    fig9Family_upperOrientableTotalDomNumber hn hm hmn,
    fig9Family_lowerOrientableTotalDomNumber hn hm hmn⟩

end Fig9

/-! ### 3. Edge-Count Upper Bound and Sharpness -/

section EdgeBound

/-- Exact edge count of a finite simple graph `G` with a vertex `s` whose deletion is 2-regular:
`|E(G)| = (|V| - 1) + d_G(s)`. -/
private lemma card_edgeFinset_eq_of_induce_erase_two_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (s : V)
    (hcyc : IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s})) :
    G.edgeFinset.card = (Fintype.card V - 1) + G.degree s := by
  classical
  have hdeg_other : ∀ v : V, v ≠ s →
      G.degree v = 2 + if G.Adj s v then 1 else 0 := by
    intro v hv
    have h2 : ((G.induce {x : V | x ≠ s}).neighborSet ⟨v, hv⟩).ncard = 2 := by
      simpa [vertexDegree_def] using isDisjointUnionOfCycles_iff.mp hcyc ⟨v, hv⟩
    let S₀ : Set V := Subtype.val '' (G.induce {x : V | x ≠ s}).neighborSet ⟨v, hv⟩
    have hS₀_card : S₀.ncard = 2 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, h2]
    have hs_not : s ∉ S₀ := by
      rintro ⟨⟨x, hx⟩, _, hxs⟩; exact hx hxs
    rw [← vertexDegree_eq_degree, vertexDegree_def]
    by_cases hadj : G.Adj s v
    · have hnbr : G.neighborSet v = insert s S₀ := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, S₀, Set.mem_image]
        constructor
        · intro huv
          by_cases hus : u = s
          · exact Or.inl hus
          · exact Or.inr ⟨⟨u, hus⟩, huv, rfl⟩
        · rintro (rfl | ⟨⟨u, _⟩, huv, rfl⟩)
          · exact hadj.symm
          · exact huv
      simp only [hnbr, Set.ncard_insert_of_notMem hs_not (Set.toFinite _), hS₀_card, hadj,
        ↓reduceIte]
    · have hnbr : G.neighborSet v = S₀ := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, S₀, Set.mem_image]
        constructor
        · intro huv
          have hus : u ≠ s := fun h ↦ hadj (h ▸ huv.symm)
          exact ⟨⟨u, hus⟩, huv, rfl⟩
        · rintro ⟨⟨u, _⟩, huv, rfl⟩; exact huv
      simp only [hnbr, hS₀_card, hadj, ↓reduceIte, add_zero]
  have hsum_erase : ∑ v ∈ Finset.univ.erase s, G.degree v =
      2 * (Fintype.card V - 1) + G.degree s := by
    calc
      ∑ v ∈ Finset.univ.erase s, G.degree v
        = ∑ v ∈ Finset.univ.erase s, (2 + if G.Adj s v then 1 else 0) :=
          Finset.sum_congr rfl fun v hv ↦ hdeg_other v (Finset.mem_erase.mp hv).1
      _ = ∑ _ ∈ Finset.univ.erase s, 2 +
            ∑ v ∈ Finset.univ.erase s, (if G.Adj s v then 1 else 0) := Finset.sum_add_distrib
      _ = 2 * (Fintype.card V - 1) + G.degree s := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ s),
            Finset.card_univ, mul_comm, Finset.sum_boole, Nat.cast_id]
          congr 1
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne.symm, h⟩⟩
  have hsum_all := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsplit := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ s)
  omega

/-- Sharpness of the edge-count bound for $\mathcal{F}_2$: if deleting `s` leaves a 2-regular graph
and `s` is full (`∀ v ≠ s, G.Adj s v`), then `G.edgeFinset.card = 2 * Fintype.card V - 2`
(Section 4, p. 12). -/
theorem card_edgeFinset_eq_two_mul_card_sub_two_of_inFamilyF2_full {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (s : V)
    (hcyc : IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s}))
    (hfull : ∀ v : V, v ≠ s → G.Adj s v) :
    G.edgeFinset.card = 2 * Fintype.card V - 2 := by
  classical
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hdegs : G.degree s = Fintype.card V - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnbr : G.neighborFinset s = Finset.univ.erase s := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.ne.symm, hfull v⟩
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
  rw [card_edgeFinset_eq_of_induce_erase_two_regular s hcyc, hdegs]
  omega

/-- Exact edge count of a finite simple graph `R` equipped with an $\mathcal{F}_1$-spine `w`:
`|E(R)| = |V| - 2 + d_R(w_k)`. -/
private lemma card_edgeFinset_eq_of_isF1Spine {V : Type*} [Fintype V]
    {R : SimpleGraph V} [DecidableRel R.Adj] {k : ℕ} {w : Fin (k + 1) ↪ V}
    (hsp : IsF1Spine R k w) :
    R.edgeFinset.card = Fintype.card V - 2 + R.degree (w (Fin.last k)) := by
  classical
  obtain ⟨hk, hdeg0, _, hpath, hedges, hcyc⟩ := isF1Spine_iff.mp hsp
  have hcard2 : 2 ≤ Fintype.card V := by
    have hle := Fintype.card_le_of_embedding w
    rw [Fintype.card_fin] at hle; omega
  have hdeg_out : ∀ v : V, v ∉ Set.range w →
      R.degree v = 2 + if R.Adj (w (Fin.last k)) v then 1 else 0 := by
    intro v hv
    have h2 : ((R.induce {x : V | x ∉ Set.range w}).neighborSet ⟨v, hv⟩).ncard = 2 := by
      simpa [vertexDegree_def] using isDisjointUnionOfCycles_iff.mp hcyc ⟨v, hv⟩
    let S₀ : Set V := Subtype.val '' (R.induce {x : V | x ∉ Set.range w}).neighborSet ⟨v, hv⟩
    have hS₀_card : S₀.ncard = 2 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, h2]
    have hlast_not : w (Fin.last k) ∉ S₀ := by
      rintro ⟨⟨x, hx⟩, _, hxw⟩; exact hx ⟨Fin.last k, hxw.symm⟩
    have honly : ∀ u : V, R.Adj v u → u ∈ Set.range w → u = w (Fin.last k) := by
      intro u hvu hu
      rcases hedges u hu v hvu.symm with rfl | rfl | ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · rfl
      · exact False.elim (hv ⟨Fin.last k, rfl⟩)
      · exact False.elim (hv ⟨i.succ, rfl⟩)
      · exact False.elim (hv ⟨i.castSucc, rfl⟩)
    rw [← vertexDegree_eq_degree, vertexDegree_def]
    by_cases hadj : R.Adj (w (Fin.last k)) v
    · have hnbr : R.neighborSet v = insert (w (Fin.last k)) S₀ := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, S₀, Set.mem_image]
        constructor
        · intro hvu
          by_cases hu : u ∈ Set.range w
          · exact Or.inl (honly u hvu hu)
          · exact Or.inr ⟨⟨u, hu⟩, hvu, rfl⟩
        · rintro (rfl | ⟨⟨u, _⟩, hvu, rfl⟩)
          · exact hadj.symm
          · exact hvu
      simp only [hnbr, Set.ncard_insert_of_notMem hlast_not (Set.toFinite _), hS₀_card, hadj,
        ↓reduceIte]
    · have hnbr : R.neighborSet v = S₀ := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, S₀, Set.mem_image]
        constructor
        · intro hvu
          have hu : u ∉ Set.range w := fun h ↦ hadj (honly u hvu h ▸ hvu.symm)
          exact ⟨⟨u, hu⟩, hvu, rfl⟩
        · rintro ⟨⟨u, _⟩, hvu, rfl⟩; exact hvu
      simp only [hnbr, hS₀_card, hadj, ↓reduceIte, add_zero]
  have hdeg_mid : ∀ i : Fin (k + 1), 0 < i.1 → i.1 < k →
      R.degree (w i) = (if i.1 = k - 1 then 1 else 2) +
        if R.Adj (w (Fin.last k)) (w i) then 1 else 0 := by
    intro i hi0 hik
    let p : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
    let q : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
    have hp_adj : R.Adj (w i) (w p) := by
      have h := (hpath ⟨i.1 - 1, by omega⟩).symm
      have h1 : (⟨i.1 - 1, by omega⟩ : Fin k).succ = i := Fin.ext (by simp; omega)
      have h2 : (⟨i.1 - 1, by omega⟩ : Fin k).castSucc = p := Fin.ext rfl
      rwa [h1, h2] at h
    have hq_adj : R.Adj (w i) (w q) := by
      have h := hpath ⟨i.1, hik⟩
      have h1 : (⟨i.1, hik⟩ : Fin k).castSucc = i := Fin.ext rfl
      have h2 : (⟨i.1, hik⟩ : Fin k).succ = q := Fin.ext rfl
      rwa [h1, h2] at h
    have hne_pq : w p ≠ w q := fun h ↦ by
      have := Fin.ext_iff.mp (w.injective h); dsimp [p, q] at this; omega
    have hnbr_sub : ∀ u : V, R.Adj (w i) u → u = w p ∨ u = w q ∨ u = w (Fin.last k) := by
      intro u hiu
      rcases hedges (w i) ⟨i, rfl⟩ u hiu with hlast | rfl | ⟨j, ⟨hj1, rfl⟩ | ⟨hj1, rfl⟩⟩
      · exfalso; have := Fin.ext_iff.mp (w.injective hlast); simp at this; omega
      · exact Or.inr (Or.inr rfl)
      · right; left; congr 1; apply Fin.ext
        have := Fin.ext_iff.mp (w.injective hj1); simp [q] at this ⊢; omega
      · left; congr 1; apply Fin.ext
        have := Fin.ext_iff.mp (w.injective hj1); simp [p] at this ⊢; omega
    rw [← vertexDegree_eq_degree, vertexDegree_def]
    by_cases hpred : i.1 = k - 1
    · have hq_last : w q = w (Fin.last k) := congrArg w (Fin.ext (by simp [q]; omega))
      have hlast_adj : R.Adj (w (Fin.last k)) (w i) := hq_last ▸ hq_adj.symm
      have hnbr : R.neighborSet (w i) = {w p, w (Fin.last k)} := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hiu ↦ ?_, ?_⟩
        · rcases hnbr_sub u hiu with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hq_last
          · exact Or.inr rfl
        · rintro (rfl | rfl); exacts [hp_adj, hlast_adj.symm]
      simp only [hnbr, Set.ncard_pair (hq_last ▸ hne_pq), hpred, hlast_adj, ↓reduceIte]
    · have hlast_not : w (Fin.last k) ∉ ({w p, w q} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ by have := Fin.ext_iff.mp (w.injective h); simp [p] at this; omega,
          fun h ↦ by have := Fin.ext_iff.mp (w.injective h); simp [q] at this; omega⟩
      by_cases hadj : R.Adj (w (Fin.last k)) (w i)
      · have hnbr : R.neighborSet (w i) = insert (w (Fin.last k)) {w p, w q} := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hiu ↦ ?_, ?_⟩
          · rcases hnbr_sub u hiu with rfl | rfl | rfl
            exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl]
          · rintro (rfl | rfl | rfl); exacts [hadj.symm, hp_adj, hq_adj]
        simp only [hnbr, Set.ncard_insert_of_notMem hlast_not (Set.toFinite _),
          Set.ncard_pair hne_pq, hpred, hadj, ↓reduceIte]
      · have hnbr : R.neighborSet (w i) = {w p, w q} := by
          ext u
          simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hiu ↦ ?_, ?_⟩
          · rcases hnbr_sub u hiu with rfl | rfl | rfl
            exacts [Or.inl rfl, Or.inr rfl, False.elim (hadj hiu.symm)]
          · rintro (rfl | rfl); exacts [hp_adj, hq_adj]
        simp only [hnbr, Set.ncard_pair hne_pq, hpred, hadj, ↓reduceIte, add_zero]
  have hdeg_w0 : R.degree (w 0) = 1 := by rwa [← vertexDegree_eq_degree]
  have hdef : ∀ v ∈ Finset.univ.erase (w (Fin.last k)),
      R.degree v + (if v = w 0 then 1 else 0) +
        (if v = w ⟨k - 1, by omega⟩ then 1 else 0) =
      2 + if R.Adj (w (Fin.last k)) v then 1 else 0 := by
    intro v hv
    have hv_last : v ≠ w (Fin.last k) := (Finset.mem_erase.mp hv).1
    by_cases hvw : v ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hvw
      have hik : i.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ i.2)
        (Fin.val_ne_of_ne fun h ↦ hv_last (congrArg w h))
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        simp only [hdeg_w0, ↓reduceIte]
        by_cases hk1 : k = 1
        · have heq : w (0 : Fin (k + 1)) = w ⟨k - 1, by omega⟩ :=
            congrArg w (Fin.ext (by simp; omega))
          have hadj0 : R.Adj (w (Fin.last k)) (w 0) := by
            have h := (hpath ⟨0, hk⟩).symm
            have h1 : (⟨0, hk⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
            have h2 : (⟨0, hk⟩ : Fin k).castSucc = 0 := rfl
            rwa [h1, h2] at h
          simp only [← heq, hadj0, ↓reduceIte]
        · have hne : w (0 : Fin (k + 1)) ≠ w ⟨k - 1, by omega⟩ := fun h ↦ by
            have := Fin.ext_iff.mp (w.injective h); simp at this; omega
          have hnot0 : ¬ R.Adj (w (Fin.last k)) (w 0) := by
            intro hadj0
            have h01 : R.Adj (w 0) (w ⟨1, by omega⟩) := hpath ⟨0, hk⟩
            have hne1 : w (Fin.last k) ≠ w ⟨1, by omega⟩ := fun h ↦ by
              have := Fin.ext_iff.mp (w.injective h); simp at this; omega
            have hsub : ({w (Fin.last k), w ⟨1, by omega⟩} : Set V) ⊆ R.neighborSet (w 0) := by
              intro u hu
              rcases hu with rfl | rfl
              exacts [hadj0.symm, h01]
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_pair hne1, ← vertexDegree_def, hdeg0] at hle
            omega
          simp only [hne, hnot0, ↓reduceIte]
      · have hne0 : w i ≠ w 0 := fun h ↦ hi0 (Fin.ext_iff.mp (w.injective h))
        simp only [hdeg_mid i (by omega) hik, hne0, ↓reduceIte]
        by_cases hpred : i.1 = k - 1
        · have heq : w i = w ⟨k - 1, by omega⟩ := congrArg w (Fin.ext hpred)
          simp only [hpred, heq, ↓reduceIte]; omega
        · have hne : w i ≠ w ⟨k - 1, by omega⟩ := fun h ↦
            hpred (Fin.ext_iff.mp (w.injective h))
          simp only [hpred, hne, ↓reduceIte]; omega
    · have hne0 : v ≠ w 0 := fun h ↦ hvw ⟨0, h.symm⟩
      have hne_pred : v ≠ w ⟨k - 1, by omega⟩ := fun h ↦ hvw ⟨⟨k - 1, by omega⟩, h.symm⟩
      simp only [hdeg_out v hvw, hne0, hne_pred, ↓reduceIte]; omega
  have hmem0 : w 0 ∈ Finset.univ.erase (w (Fin.last k)) :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.ext_iff.mp (w.injective h); simp at this; omega,
      Finset.mem_univ _⟩
  have hmem_pred : w ⟨k - 1, by omega⟩ ∈ Finset.univ.erase (w (Fin.last k)) :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.ext_iff.mp (w.injective h); simp at this; omega,
      Finset.mem_univ _⟩
  have hsum_eq :
      ∑ v ∈ Finset.univ.erase (w (Fin.last k)),
        (R.degree v + (if v = w 0 then 1 else 0) + (if v = w ⟨k - 1, by omega⟩ then 1 else 0)) =
      ∑ v ∈ Finset.univ.erase (w (Fin.last k)),
        (2 + if R.Adj (w (Fin.last k)) v then 1 else 0) :=
    Finset.sum_congr rfl hdef
  have hsum_lhs :
      ∑ v ∈ Finset.univ.erase (w (Fin.last k)),
        (R.degree v + (if v = w 0 then 1 else 0) + (if v = w ⟨k - 1, by omega⟩ then 1 else 0)) =
      (∑ v ∈ Finset.univ.erase (w (Fin.last k)), R.degree v) + 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hmem0, hmem_pred, ↓reduceIte]
  have hsum_rhs :
      ∑ v ∈ Finset.univ.erase (w (Fin.last k)),
        (2 + if R.Adj (w (Fin.last k)) v then 1 else 0) =
      2 * (Fintype.card V - 1) + R.degree (w (Fin.last k)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, mul_comm,
      Finset.sum_boole, Nat.cast_id]
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne.symm, h⟩⟩
  have hsum_all := SimpleGraph.sum_degrees_eq_twice_card_edges R
  have hsplit := Finset.add_sum_erase Finset.univ (fun v ↦ R.degree v)
    (Finset.mem_univ (w (Fin.last k)))
  omega

/-- Every finite graph $G \in \mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3$ satisfies
$|E(G)| \le 2|V(G)| - 2$ (Section 4, p. 12). -/
theorem card_edgeFinset_le_two_mul_card_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 2 := by
  classical
  rcases hG with h1 | h2 | h3
  · obtain ⟨_, k, w, hsp⟩ := inFamilyF1_iff.mp h1
    have hcard := card_edgeFinset_eq_of_isF1Spine hsp
    have hdeg_lt := G.degree_lt_card_verts (w (Fin.last k))
    omega
  · obtain ⟨_, s, _, _, hcyc⟩ := inFamilyF2_iff.mp h2
    have hcard := card_edgeFinset_eq_of_induce_erase_two_regular s hcyc
    have hdeg_lt := G.degree_lt_card_verts s
    omega
  · obtain ⟨_, R, k, w, _, hsp, hRG, hdiff, hcases⟩ := inFamilyF3_iff.mp h3
    obtain ⟨hk, hdeg0, hdeg_last, hpath, _, hcyc⟩ := isF1Spine_iff.mp hsp
    set added : Set V := {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
    have hcardR := card_edgeFinset_eq_of_isF1Spine hsp
    have hcardG : G.edgeFinset.card = R.edgeFinset.card + added.ncard := by
      have hdeg_w0 : G.degree (w 0) = R.degree (w 0) + added.ncard := by
        rw [← vertexDegree_eq_degree, ← vertexDegree_eq_degree, vertexDegree_def, vertexDegree_def]
        have hunion : G.neighborSet (w 0) = R.neighborSet (w 0) ∪ added := by
          ext v
          simp only [SimpleGraph.mem_neighborSet, Set.mem_union, added, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ by by_cases hr : R.Adj (w 0) v <;> [exact Or.inl hr; exact Or.inr ⟨hr, h⟩],
            fun h ↦ h.elim (fun hr ↦ hRG hr) fun ha ↦ ha.2⟩
        have hdisj : Disjoint (R.neighborSet (w 0)) added :=
          Set.disjoint_left.mpr fun _ hv ha ↦ ha.1 hv
        rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      have hdeg_other : ∀ v : V, v ≠ w 0 →
          G.degree v = R.degree v + if v ∈ added then 1 else 0 := by
        intro v hv
        rw [← vertexDegree_eq_degree, ← vertexDegree_eq_degree, vertexDegree_def, vertexDegree_def]
        by_cases hva : v ∈ added
        · have hnot : w 0 ∉ R.neighborSet v := fun h ↦ hva.1 h.symm
          have hnbr : G.neighborSet v = insert (w 0) (R.neighborSet v) := by
            ext u
            simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff]
            refine ⟨fun hvu ↦ ?_, ?_⟩
            · by_cases hr : R.Adj v u
              · exact Or.inr hr
              · exact Or.inl ((hdiff v u hvu hr).resolve_left hv)
            · rintro (rfl | hr); exacts [hva.2.symm, hRG hr]
          simp only [hnbr, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hva, ↓reduceIte]
        · have hnbr : G.neighborSet v = R.neighborSet v := by
            ext u
            simp only [SimpleGraph.mem_neighborSet]
            refine ⟨fun hvu ↦ ?_, fun hr ↦ hRG hr⟩
            by_contra hr
            have hu0 : u = w 0 := (hdiff v u hvu hr).resolve_left hv
            subst hu0
            exact hva ⟨fun h ↦ hr h.symm, hvu.symm⟩
          simp only [hnbr, hva, ↓reduceIte, add_zero]
      have hsum_other : ∑ v ∈ Finset.univ.erase (w 0), G.degree v =
          (∑ v ∈ Finset.univ.erase (w 0), R.degree v) + added.ncard := by
        calc
          ∑ v ∈ Finset.univ.erase (w 0), G.degree v
            = ∑ v ∈ Finset.univ.erase (w 0), (R.degree v + if v ∈ added then 1 else 0) :=
              Finset.sum_congr rfl fun v hv ↦ hdeg_other v (Finset.mem_erase.mp hv).1
          _ = (∑ v ∈ Finset.univ.erase (w 0), R.degree v) +
                ∑ v ∈ Finset.univ.erase (w 0), (if v ∈ added then 1 else 0) :=
              Finset.sum_add_distrib
          _ = (∑ v ∈ Finset.univ.erase (w 0), R.degree v) + added.ncard := by
              congr 1
              rw [Finset.sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card']
              congr 1
              ext v
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                Set.mem_toFinset]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ G.irrefl (heq ▸ h.2), h⟩⟩
      have hsG := SimpleGraph.sum_degrees_eq_twice_card_edges G
      have hsR := SimpleGraph.sum_degrees_eq_twice_card_edges R
      have hspG := Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ (w 0))
      have hspR := Finset.add_sum_erase Finset.univ (fun v ↦ R.degree v) (Finset.mem_univ (w 0))
      omega
    have hdeg_lt := R.degree_lt_card_verts (w (Fin.last k))
    have hcardV2 : 2 ≤ Fintype.card V := by
      have hle := Fintype.card_le_of_embedding w
      rw [Fintype.card_fin] at hle; omega
    rcases hcases with hcard1 | ⟨hcard2, hsub⟩
    · omega
    · by_cases hk1 : 1 < k
      · have hnot0 : ¬ R.Adj (w (Fin.last k)) (w 0) := by
          intro hadj0
          have h01 : R.Adj (w 0) (w ⟨1, by omega⟩) := hpath ⟨0, hk⟩
          have hne1 : w (Fin.last k) ≠ w ⟨1, by omega⟩ := fun h ↦ by
            have := Fin.ext_iff.mp (w.injective h); simp at this; omega
          have hsub' : ({w (Fin.last k), w ⟨1, by omega⟩} : Set V) ⊆ R.neighborSet (w 0) := by
            intro u hu; rcases hu with rfl | rfl; exacts [hadj0.symm, h01]
          have hle := Set.ncard_le_ncard hsub' (Set.toFinite _)
          rw [Set.ncard_pair hne1, ← vertexDegree_def, hdeg0] at hle; omega
        have hsub_nbr : R.neighborFinset (w (Fin.last k)) ⊆
            (Finset.univ.erase (w (Fin.last k))).erase (w 0) := by
          intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ hnot0 (h ▸ hv), Finset.mem_erase.mpr ⟨hv.ne.symm, Finset.mem_univ v⟩⟩
        have hne_0last : w 0 ≠ w (Fin.last k) := fun h ↦ by
          have := Fin.ext_iff.mp (w.injective h); simp at this; omega
        have hdeg_le : R.degree (w (Fin.last k)) ≤ Fintype.card V - 2 := by
          have hle := Finset.card_le_card hsub_nbr
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_0last, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
          omega
        omega
      · have hdeg_le3 : R.degree (w (Fin.last k)) ≤ 3 := by
          rcases hsub with ⟨hk', _⟩ | ⟨hle3, _⟩
          · exact False.elim (hk1 hk')
          · rwa [← vertexDegree_eq_degree]
        have hkeq1 : k = 1 := by omega
        have hex_out : ∃ z : V, z ∉ Set.range w := by
          have hcard_nbr : 2 ≤ (R.neighborFinset (w (Fin.last k))).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, ← vertexDegree_eq_degree]
            exact hdeg_last
          obtain ⟨a, ha, b, hb, hab⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < (R.neighborFinset (w (Fin.last k))).card)
          by_cases ha0 : a = w 0
          · refine ⟨b, ?_⟩
            rintro ⟨i, rfl⟩
            have hi : i = 0 ∨ i = Fin.last k := by
              have := i.2; by_cases h0 : i.1 = 0
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext (by simp; omega))
            rcases hi with rfl | rfl
            · exact hab (ha0.trans rfl)
            · rw [SimpleGraph.mem_neighborFinset] at hb; exact R.irrefl hb
          · refine ⟨a, ?_⟩
            rintro ⟨i, rfl⟩
            have hi : i = 0 ∨ i = Fin.last k := by
              have := i.2; by_cases h0 : i.1 = 0
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext (by simp; omega))
            rcases hi with rfl | rfl
            · exact ha0 rfl
            · rw [SimpleGraph.mem_neighborFinset] at ha; exact R.irrefl ha
        obtain ⟨z, hz⟩ := hex_out
        have h2 : ((R.induce {x : V | x ∉ Set.range w}).neighborSet ⟨z, hz⟩).ncard = 2 := by
          simpa [vertexDegree_def] using isDisjointUnionOfCycles_iff.mp hcyc ⟨z, hz⟩
        obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp h2
        have ha_adj : R.Adj z a.1 := show a ∈ (R.induce {x : V | x ∉ Set.range w}).neighborSet
          ⟨z, hz⟩ from hpair.symm ▸ Set.mem_insert a {b}
        have hb_adj : R.Adj z b.1 := show b ∈ (R.induce {x : V | x ∉ Set.range w}).neighborSet
          ⟨z, hz⟩ from hpair.symm ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
        have hza : z ≠ a.1 := fun h ↦ R.irrefl (h ▸ ha_adj)
        have hzb : z ≠ b.1 := fun h ↦ R.irrefl (h ▸ hb_adj)
        have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        have h5 : 5 ≤ Fintype.card V := by
          let T : Finset V := {w 0, w (Fin.last k), z, a.1, b.1}
          have hT : T.card = 5 := by
            have h0l : w 0 ≠ w (Fin.last k) := fun h ↦ by
              have := Fin.ext_iff.mp (w.injective h); simp at this; omega
            have h0z : w 0 ≠ z := fun h ↦ hz ⟨0, h⟩
            have h0a : w 0 ≠ a.1 := fun h ↦ a.2 ⟨0, h⟩
            have h0b : w 0 ≠ b.1 := fun h ↦ b.2 ⟨0, h⟩
            have hlz : w (Fin.last k) ≠ z := fun h ↦ hz ⟨Fin.last k, h⟩
            have hla : w (Fin.last k) ≠ a.1 := fun h ↦ a.2 ⟨Fin.last k, h⟩
            have hlb : w (Fin.last k) ≠ b.1 := fun h ↦ b.2 ⟨Fin.last k, h⟩
            simp [T, h0l, h0z, h0a, h0b, hlz, hla, hlb, hza, hzb, hab']
          exact hT ▸ T.card_le_univ
        omega

end EdgeBound

/-! ### 4. Section 1 vs. Section 3 $\mathcal{F}_3$ Counterexample (Triangular Prism) -/

section F3Counterexample

/-- The 6-vertex triangular prism $C_3 \square K_2$ on `Fin 6`: triangles `{0,1,2}` and `{3,4,5}`
joined by the matching `0-3, 1-4, 2-5` (Section 1 vs. Section 3 $\mathcal{F}_3$ counterexample).
-/
def f3LiteralCounterexample : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5)

/-- Definitional unfolding of `f3LiteralCounterexample`. -/
lemma f3LiteralCounterexample_def :
    f3LiteralCounterexample =
      SimpleGraph.fromRel fun u v : Fin 6 ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
        (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) := by rfl

@[simp, grind =]
theorem f3LiteralCounterexample_adj {u v : Fin 6} :
    f3LiteralCounterexample.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) := by
  simp only [f3LiteralCounterexample_def, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp

instance instDecidableRelF3LiteralCounterexample : DecidableRel f3LiteralCounterexample.Adj :=
  fun _ _ ↦ decidable_of_decidable_of_iff f3LiteralCounterexample_adj.symm

private lemma f3LiteralCounterexample_degree (v : Fin 6) :
    f3LiteralCounterexample.degree v = 3 := by
  rw [degree_eq_card_filter]
  revert v; decide

/-- `f3LiteralCounterexample` is connected. -/
theorem f3LiteralCounterexample_connected : f3LiteralCounterexample.Connected := by
  have h01 : f3LiteralCounterexample.Adj 0 1 := by decide
  have h02 : f3LiteralCounterexample.Adj 0 2 := by decide
  have h03 : f3LiteralCounterexample.Adj 0 3 := by decide
  have h14 : f3LiteralCounterexample.Adj 1 4 := by decide
  have h25 : f3LiteralCounterexample.Adj 2 5 := by decide
  have hreach0 : ∀ v : Fin 6, f3LiteralCounterexample.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
    · exact h01.reachable.trans h14.reachable
    · exact h02.reachable.trans h25.reachable
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

/-- Explicit valid orientation of `f3LiteralCounterexample` achieving $\gamma_t(D) = 4$. -/
private def prismWitnessDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5)

private lemma prismWitnessDigraph_adj {u v : Fin 6} :
    prismWitnessDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) := Iff.rfl

private instance instDecidableRelPrismWitnessDigraph : DecidableRel prismWitnessDigraph.Adj :=
  fun _ _ ↦ decidable_of_decidable_of_iff prismWitnessDigraph_adj.symm

private lemma prismWitnessDigraph_valid :
    IsValidOrientation f3LiteralCounterexample prismWitnessDigraph := by
  have hDor : prismWitnessDigraph.IsOrientationOf f3LiteralCounterexample := by
    refine ⟨?_, ?_⟩
    · have h : ∀ u v : Fin 6,
          prismWitnessDigraph.Adj u v → ¬ prismWitnessDigraph.Adj v u := by decide
      exact fun u v h1 h2 ↦ h u v h1 h2
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
      exact (show ∀ a b : Fin 6,
        (a ≠ b ∧ (prismWitnessDigraph.Adj a b ∨ prismWitnessDigraph.Adj b a)) ↔
          f3LiteralCounterexample.Adj a b by decide) u v
  have htds : IsTotalDominatingSet prismWitnessDigraph ({0, 1, 2, 5} : Finset (Fin 6)) := by
    rw [isTotalDominatingSet_iff]
    intro v
    fin_cases v
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  exact isValidOrientation_iff.mpr ⟨hDor, htds.one_le_inDegree⟩

/-- `f3LiteralCounterexample` belongs to class $\mathcal{C}$. -/
theorem f3LiteralCounterexample_inClassC : InClassC f3LiteralCounterexample :=
  inClassC_iff.mpr ⟨prismWitnessDigraph, prismWitnessDigraph_valid⟩

/-- Spanning subgraph of `f3LiteralCounterexample` obtained by deleting edges `0-1` and `0-2`. -/
private def prismSubgraphR : SimpleGraph (Fin 6) :=
  f3LiteralCounterexample.deleteEdges {s(0, 1), s(0, 2)}

private lemma prismSubgraphR_adj {u v : Fin 6} :
    prismSubgraphR.Adj u v ↔
      f3LiteralCounterexample.Adj u v ∧
        ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) := by
  simp only [prismSubgraphR, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.eq_iff]
  tauto

private instance instDecidableRelPrismSubgraphR : DecidableRel prismSubgraphR.Adj :=
  fun _ _ ↦ decidable_of_decidable_of_iff prismSubgraphR_adj.symm

/-- `f3LiteralCounterexample` satisfies the literal Section 1 wording `InFamilyF3Literal`
(using the spanning subgraph `R` obtained by deleting edges `0-1` and `0-2`). -/
theorem f3LiteralCounterexample_inFamilyF3Literal : InFamilyF3Literal f3LiteralCounterexample := by
  let w : Fin 2 ↪ Fin 6 :=
    { toFun := fun i ↦ if i.1 = 0 then 0 else 3
      inj' := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all }
  have hR_conn : prismSubgraphR.Connected := by
    have h03 : prismSubgraphR.Adj 0 3 := by decide
    have h34 : prismSubgraphR.Adj 3 4 := by decide
    have h41 : prismSubgraphR.Adj 4 1 := by decide
    have h12 : prismSubgraphR.Adj 1 2 := by decide
    have h25 : prismSubgraphR.Adj 2 5 := by decide
    have hreach0 : ∀ v : Fin 6, prismSubgraphR.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h03.reachable.trans (h34.reachable.trans h41.reachable)
      · exact h03.reachable.trans (h34.reachable.trans (h41.reachable.trans h12.reachable))
      · exact h03.reachable
      · exact h03.reachable.trans h34.reachable
      · exact h03.reachable.trans
          (h34.reachable.trans (h41.reachable.trans (h12.reachable.trans h25.reachable)))
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)
  have hrange_w : Set.range w = ({0, 3} : Set (Fin 6)) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [w]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hsp : IsF1Spine prismSubgraphR 1 w := by
    refine isF1Spine_iff.mpr ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [vertexDegree_eq_degree, degree_eq_card_filter]; decide
    · rw [vertexDegree_eq_degree, degree_eq_card_filter]; decide
    · intro i; fin_cases i; decide
    · intro u hu v huv
      obtain ⟨i, rfl⟩ := hu
      fin_cases i
      · have hv : v = 3 :=
          (show ∀ b : Fin 6, prismSubgraphR.Adj 0 b → b = 3 by decide) v huv
        exact Or.inr (Or.inl hv)
      · exact Or.inl rfl
    · rw [isDisjointUnionOfCycles_iff]
      intro x
      have hdeg_ind : vertexDegree (prismSubgraphR.induce {z : Fin 6 | z ∉ Set.range w}) x =
          (Finset.univ.filter fun u : Fin 6 ↦
            (u ≠ 0 ∧ u ≠ 3) ∧ prismSubgraphR.Adj x.1 u).card := by
        classical
        rw [vertexDegree_def, Set.ncard_eq_toFinset_card']
        refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj] at hy
          have hy' : y.1 ≠ 0 ∧ y.1 ≠ 3 :=
            ⟨fun h ↦ y.2 ⟨0, h.symm⟩, fun h ↦ y.2 ⟨1, h.symm⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy', hy⟩
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hu' : u ∉ Set.range w := by rw [hrange_w]; simpa [not_or] using hu.1
          exact ⟨⟨u, hu'⟩, by simpa using hu.2, rfl⟩
      rw [hdeg_ind]
      have hx' : x.1 ≠ 0 ∧ x.1 ≠ 3 :=
        ⟨fun h ↦ x.2 ⟨0, h.symm⟩, fun h ↦ x.2 ⟨1, h.symm⟩⟩
      exact (show ∀ a : Fin 6, a ≠ 0 ∧ a ≠ 3 →
        (Finset.univ.filter fun u : Fin 6 ↦ (u ≠ 0 ∧ u ≠ 3) ∧ prismSubgraphR.Adj a u).card = 2 by
        decide) x.1 hx'
  have hadded :
      {v : Fin 6 | ¬ prismSubgraphR.Adj (w 0) v ∧ f3LiteralCounterexample.Adj (w 0) v} =
        {1, 2} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (show ∀ b : Fin 6,
      (¬ prismSubgraphR.Adj 0 b ∧ f3LiteralCounterexample.Adj 0 b) ↔ b = 1 ∨ b = 2 by decide) v
  refine inFamilyF3Literal_iff.mpr ⟨f3LiteralCounterexample_connected, prismSubgraphR, 1, w,
    inFamilyF1_iff.mpr ⟨hR_conn, 1, w, hsp⟩, hsp, SimpleGraph.deleteEdges_le _, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiff : ∀ u v : Fin 6,
        f3LiteralCounterexample.Adj u v → ¬ prismSubgraphR.Adj u v → u = 0 ∨ v = 0 := by decide
    exact fun u v hG hR ↦ hdiff u v hG hR
  · rw [hadded, Set.ncard_pair (by decide)]
  · intro h; omega
  · rw [vertexDegree_eq_degree, degree_eq_card_filter]; decide
  · intro x hx_last hx_deg
    rw [vertexDegree_eq_degree, degree_eq_card_filter] at hx_deg
    rw [hadded]
    have hx_cases : x = 4 ∨ x = 5 := by
      have hne3 : x ≠ 3 := hx_last
      exact (show ∀ a : Fin 6, a ≠ 3 →
        (Finset.univ.filter fun u : Fin 6 ↦ prismSubgraphR.Adj a u).card = 3 →
        a = 4 ∨ a = 5 by decide) x hne3 hx_deg
    rcases hx_cases with rfl | rfl
    · refine Or.inr ⟨?_, 1, by simp, ?_, by decide⟩
      · rw [hrange_w]; decide
      · rw [hrange_w]; decide
    · refine Or.inr ⟨?_, 2, by simp, ?_, by decide⟩
      · rw [hrange_w]; decide
      · rw [hrange_w]; decide

/-- Helper for `f3LiteralCounterexample`: in an extremal orientation of the triangular prism, no
triangle can contain three vertices of outdegree `2`. -/
private lemma prism_no_three_outDeg_two_in_triangle {D : Digraph (Fin 6)}
    (hD : IsExtremalOrientation f3LiteralCounterexample D)
    {a b c : Fin 6}
    (ha : D.outDegree a = 2) (hb : D.outDegree b = 2) (hc : D.outDegree c = 2)
    (hab : a ≠ b) (hbc : b ≠ c)
    (huniq_ab : ∀ w : Fin 6,
      f3LiteralCounterexample.Adj a w → f3LiteralCounterexample.Adj b w → w = c)
    (huniq_bc : ∀ w : Fin 6,
      f3LiteralCounterexample.Adj b w → f3LiteralCounterexample.Adj c w → w = a) : False := by
  have hDor := (isValidOrientation_iff.mp (isExtremalOrientation_iff.mp hD).1).1
  obtain ⟨w1, hw1a, hw1b⟩ := hD.outNeighborSet_inter_nonempty hab ha hb
  have hw1 : w1 = c := huniq_ab w1 (hDor.adj_of_adj hw1a) (hDor.adj_of_adj hw1b)
  obtain ⟨w2, hw2b, hw2c⟩ := hD.outNeighborSet_inter_nonempty hbc hb hc
  have hw2 : w2 = a := huniq_bc w2 (hDor.adj_of_adj hw2b) (hDor.adj_of_adj hw2c)
  exact hDor.1 (hw1 ▸ hw1a) (hw2 ▸ hw2c)

/-- Helper for `f3LiteralCounterexample`: in an extremal orientation of the triangular prism, no
triangle can contain two vertices of outdegree `2` alongside an outdegree-`2` vertex non-adjacent
to both. -/
private lemma prism_no_two_outDeg_two_in_triangle {D : Digraph (Fin 6)}
    (hD : IsExtremalOrientation f3LiteralCounterexample D)
    (hout_pos : ∀ v : Fin 6, 1 ≤ D.outDegree v)
    {a b d : Fin 6} (c : Fin 6)
    (ha : D.outDegree a = 2) (hb : D.outDegree b = 2) (hd : D.outDegree d = 2)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hG_ab : f3LiteralCounterexample.Adj a b)
    (huniq_ab : ∀ w : Fin 6,
      f3LiteralCounterexample.Adj a w → f3LiteralCounterexample.Adj b w → w = c)
    (hnot_da : ¬ f3LiteralCounterexample.Adj d a)
    (hnot_db : ¬ f3LiteralCounterexample.Adj d b) : False := by
  have hDor := (isValidOrientation_iff.mp (isExtremalOrientation_iff.mp hD).1).1
  obtain ⟨w0, hwa, hwb⟩ := hD.outNeighborSet_inter_nonempty hab ha hb
  have hw0 : w0 = c := huniq_ab w0 (hDor.adj_of_adj hwa) (hDor.adj_of_adj hwb)
  subst w0
  have hstep : ∀ {x y : Fin 6}, D.outDegree x = 2 → x ≠ c → y ≠ c → x ≠ d →
      D.Adj x c → D.Adj x y → ¬ f3LiteralCounterexample.Adj d y → D.Adj d c := by
    intro x y hx hxc hyc hxd hxc_adj hxy hnot_dy
    have hout_x : D.outNeighborSet x = {y, c} := by
      have hsub : ({y, c} : Set (Fin 6)) ⊆ D.outNeighborSet x := by
        intro u hu; rcases hu with rfl | rfl; exacts [hxy, hxc_adj]
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [← D.outDegree_def, hx, Set.ncard_pair hyc])
        (Set.toFinite _)).symm
    obtain ⟨w, hwx, hwd⟩ := hD.outNeighborSet_inter_nonempty hxd hx hd
    have hw_mem : w ∈ ({y, c} : Set (Fin 6)) := hout_x ▸ hwx
    rcases hw_mem with rfl | rfl
    · exact False.elim (hnot_dy (hDor.adj_of_adj hwd))
    · exact hwd
  have hdc : D.Adj d c := by
    rcases hDor.adj_or_adj_of_adj hG_ab with h1 | h2
    · exact hstep ha hac hbc had hwa h1 hnot_db
    · exact hstep hb hbc hac hbd hwb h2 hnot_da
  have hsub_in : ({a, b, d} : Set (Fin 6)) ⊆ D.inNeighborSet c := by
    intro u hu; rcases hu with rfl | rfl | rfl; exacts [hwa, hwb, hdc]
  have hcard3 : ({a, b, d} : Set (Fin 6)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, had]) (Set.toFinite _), Set.ncard_pair hbd]
  have hin_ge : 3 ≤ D.inDegree c := by
    rw [D.inDegree_def, ← hcard3]
    exact Set.ncard_le_ncard hsub_in (Set.toFinite _)
  have hdeg3 : vertexDegree f3LiteralCounterexample c = 3 := by
    rw [vertexDegree_eq_degree, f3LiteralCounterexample_degree]
  have hsum := isOrientationOf_outDegree_add_inDegree hDor c
  have hpos := hout_pos c
  omega

/-- `f3LiteralCounterexample` has $\DOM_t = 4$ (strictly less than $|V| - 1 = 5$). -/
theorem f3LiteralCounterexample_upper_eq_four :
    upperOrientableTotalDomNumber f3LiteralCounterexample = 4 := by
  apply le_antisymm
  · have hnot_cyc : ¬ IsDisjointUnionOfCycles f3LiteralCounterexample := by
      intro hcyc
      have h2 := isDisjointUnionOfCycles_iff.mp hcyc 0
      rw [vertexDegree_eq_degree, f3LiteralCounterexample_degree] at h2
      omega
    have hle5 : upperOrientableTotalDomNumber f3LiteralCounterexample ≤ 5 :=
      upperOrientableTotalDomNumber_le_card_sub_one f3LiteralCounterexample_inClassC hnot_cyc
    by_contra hgt
    have heq5 : upperOrientableTotalDomNumber f3LiteralCounterexample = 5 := by omega
    obtain ⟨D, hD⟩ :=
      (upperOrientableTotalDomNumber_eq_card_sub_one_iff_exists_extremal
        f3LiteralCounterexample_inClassC).mp heq5
    have hDor := (isValidOrientation_iff.mp (isExtremalOrientation_iff.mp hD).1).1
    have hdeg3 : ∀ v : Fin 6, D.outDegree v + D.inDegree v = 3 := fun v ↦ by
      have h := isOrientationOf_outDegree_add_inDegree hDor v
      rw [vertexDegree_eq_degree, f3LiteralCounterexample_degree] at h
      omega
    have hsum_out : ∑ v : Fin 6, D.outDegree v = 9 := by
      have hs := D.sum_outDegree_eq_sum_inDegree
      have htot : ∑ v : Fin 6, (D.outDegree v + D.inDegree v) = 18 := by
        simp [hdeg3]
      rw [Finset.sum_add_distrib] at htot
      omega
    have hout_le : ∀ v : Fin 6, D.outDegree v ≤ 2 := hD.outDegree_le_two
    have hnot_pair : ∀ {u v : Fin 6}, u ≠ v →
        (∀ w : Fin 6, ¬ (f3LiteralCounterexample.Adj u w ∧ f3LiteralCounterexample.Adj v w)) →
        ¬ (D.outDegree u = 2 ∧ D.outDegree v = 2) := by
      intro u v huv hno ⟨hu, hv⟩
      obtain ⟨w, hwu, hwv⟩ := hD.outNeighborSet_inter_nonempty huv hu hv
      exact hno w ⟨hDor.adj_of_adj hwu, hDor.adj_of_adj hwv⟩
    have hp03 : ¬ (D.outDegree 0 = 2 ∧ D.outDegree 3 = 2) :=
      hnot_pair (by decide) (by decide)
    have hp14 : ¬ (D.outDegree 1 = 2 ∧ D.outDegree 4 = 2) :=
      hnot_pair (by decide) (by decide)
    have hp25 : ¬ (D.outDegree 2 = 2 ∧ D.outDegree 5 = 2) :=
      hnot_pair (by decide) (by decide)
    have hsum6 : D.outDegree 0 + D.outDegree 1 + D.outDegree 2 +
        D.outDegree 3 + D.outDegree 4 + D.outDegree 5 = 9 := by
      simpa [Fin.sum_univ_six] using hsum_out
    have h0 := hout_le 0; have h1 := hout_le 1; have h2 := hout_le 2
    have h3 := hout_le 3; have h4 := hout_le 4; have h5 := hout_le 5
    have hpair_sum : ∀ {u v : Fin 6}, D.outDegree u ≤ 2 → D.outDegree v ≤ 2 →
        ¬ (D.outDegree u = 2 ∧ D.outDegree v = 2) → D.outDegree u + D.outDegree v ≤ 3 := by
      intro u v hu hv hno; omega
    have hs03 := hpair_sum h0 h3 hp03
    have hs14 := hpair_sum h1 h4 hp14
    have hs25 := hpair_sum h2 h5 hp25
    have heq03 : D.outDegree 0 + D.outDegree 3 = 3 := by omega
    have heq14 : D.outDegree 1 + D.outDegree 4 = 3 := by omega
    have heq25 : D.outDegree 2 + D.outDegree 5 = 3 := by omega
    have hout_pos : ∀ v : Fin 6, 1 ≤ D.outDegree v := fun v ↦
      match v with
      | 0 => by omega
      | 1 => by omega
      | 2 => by omega
      | 3 => by omega
      | 4 => by omega
      | 5 => by omega
    have h03_or : D.outDegree 0 = 2 ∨ D.outDegree 3 = 2 := by omega
    have h14_or : D.outDegree 1 = 2 ∨ D.outDegree 4 = 2 := by omega
    have h25_or : D.outDegree 2 = 2 ∨ D.outDegree 5 = 2 := by omega
    rcases h03_or with hd0 | hd3 <;> rcases h14_or with hd1 | hd4 <;> rcases h25_or with hd2 | hd5
    · exact prism_no_three_outDeg_two_in_triangle hD hd0 hd1 hd2 (by decide) (by decide)
        (by decide) (by decide)
    · exact prism_no_two_outDeg_two_in_triangle hD hout_pos 2 hd0 hd1 hd5
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact prism_no_two_outDeg_two_in_triangle hD hout_pos 1 hd0 hd2 hd4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact prism_no_two_outDeg_two_in_triangle hD hout_pos 3 hd4 hd5 hd0
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact prism_no_two_outDeg_two_in_triangle hD hout_pos 0 hd1 hd2 hd3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact prism_no_two_outDeg_two_in_triangle hD hout_pos 4 hd3 hd5 hd1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact prism_no_two_outDeg_two_in_triangle hD hout_pos 5 hd3 hd4 hd2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact prism_no_three_outDeg_two_in_triangle hD hd3 hd4 hd5 (by decide) (by decide)
        (by decide) (by decide)
  · refine le_trans ?_
      (totalDominationNumber_le_upperOrientableTotalDomNumber prismWitnessDigraph_valid)
    rw [le_totalDominationNumber_iff
      ⟨Finset.univ, prismWitnessDigraph_valid.isTotalDominatingSet_univ⟩]
    intro S hS
    have h0 : (0 : Fin 6) ∈ S := by
      obtain ⟨u, huS, hu1⟩ := isTotalDominatingSet_iff.mp hS 1
      have : u = 0 := (show ∀ x : Fin 6, prismWitnessDigraph.Adj x 1 → x = 0 by decide) u hu1
      exact this ▸ huS
    have h1 : (1 : Fin 6) ∈ S := by
      obtain ⟨u, huS, hu2⟩ := isTotalDominatingSet_iff.mp hS 2
      have : u = 1 := (show ∀ x : Fin 6, prismWitnessDigraph.Adj x 2 → x = 1 by decide) u hu2
      exact this ▸ huS
    have h5 : (5 : Fin 6) ∈ S := by
      obtain ⟨u, huS, hu3⟩ := isTotalDominatingSet_iff.mp hS 3
      have : u = 5 := (show ∀ x : Fin 6, prismWitnessDigraph.Adj x 3 → x = 5 by decide) u hu3
      exact this ▸ huS
    obtain ⟨u, huS, hu0⟩ := isTotalDominatingSet_iff.mp hS 0
    have hu_in : u = 2 ∨ u = 3 :=
      (show ∀ x : Fin 6, prismWitnessDigraph.Adj x 0 → x = 2 ∨ x = 3 by decide) u hu0
    have hsub : insert u ({0, 1, 5} : Finset (Fin 6)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exacts [huS, h0, h1, h5]
    have hnot : u ∉ ({0, 1, 5} : Finset (Fin 6)) := by
      rcases hu_in with rfl | rfl <;> decide
    have hcard : (insert u ({0, 1, 5} : Finset (Fin 6))).card = 4 := by
      rw [Finset.card_insert_of_notMem hnot]; decide
    exact hcard ▸ Finset.card_le_card hsub

/-- `f3LiteralCounterexample` does not belong to `InFamilyF3`, witnessing that the literal
Section 1 wording is strictly weaker than Section 3's cyclic-consistency definition. -/
theorem f3LiteralCounterexample_not_inFamilyF3 : ¬ InFamilyF3 f3LiteralCounterexample := by
  intro hF3
  have h5 : upperOrientableTotalDomNumber f3LiteralCounterexample = 5 := by
    simpa using hF3.upperOrientableTotalDomNumber_eq_card_sub_one
  rw [f3LiteralCounterexample_upper_eq_four] at h5
  omega

end F3Counterexample

end Papers.arxiv_2411_04560
