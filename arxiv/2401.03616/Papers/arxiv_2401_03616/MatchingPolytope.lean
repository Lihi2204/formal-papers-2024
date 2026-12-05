module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, Ojas Parekh, "An improved
   Quantum Max Cut approximation via matching", arXiv:2401.03616,
   https://arxiv.org/abs/2401.03616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_03616.MGraphPolytope
import Papers.arxiv_2401_03616.PerfectMatchingPolytope

/-!
# Edmonds' Matching Polytope Theorem and 4/5 Matching Approximation Lemma

Formalization of the matching theory results in Lee and Parekh,
*An improved Quantum Max Cut approximation via Maximum Matching* (`arXiv:2401.03616`),
including a self-contained proof of Edmonds' Matching Polytope Theorem (`\cite{Ed65}`,
`main.tex:319-327`) via Schrijver's 1983 extreme-point contraction induction and graph doubling,
its bipartite counterpart (`main.tex:430-432`), and Lemma `\label{lem:matching_approx}`
(`main.tex:330-346`).

## Main definitions

* `Papers.arxiv_2401_03616.IsEdgeMatching`: an edge-set matching of a simple graph `G`.
* `Papers.arxiv_2401_03616.matchingWeight`, `Papers.arxiv_2401_03616.maxMatchingWeight`:
  the weight of a matching and the maximum weight of a matching in `G`.
* `Papers.arxiv_2401_03616.inducedEdges`: `E(S) = {(i, j) ∈ E | i, j ∈ S}`.
* `Papers.arxiv_2401_03616.IsFractionalMatching`: nonnegativity and vertex degree constraints
  `\eqref{eq:matching_nonneg}` and `\eqref{eq:matching_vertex}`.
* `Papers.arxiv_2401_03616.IsMatchingLPFeasible`: feasibility for Edmonds' matching LP
  `\eqref{eq:matching_lp}` (`main.tex:321-326`).

## Main results

* `Papers.arxiv_2401_03616.edmonds_matching_lp_le` and
  `Papers.arxiv_2401_03616.edmonds_matching_lp_eq_sSup`: **Theorem (Linear program for Maximum
  Weight Matching, `\cite{Ed65}`)** (`main.tex:319-327`).
* `Papers.arxiv_2401_03616.bipartite_fractionalMatching_le_maxMatchingWeight`: on bipartite
  graphs, fractional matchings without odd-set constraints already achieve at most
  `maxMatchingWeight G w` (`main.tex:430-432`).
* `Papers.arxiv_2401_03616.matching_approx_four_fifths`: **Lemma `\label{lem:matching_approx}`**
  (`main.tex:330-346`): if `x` satisfies vertex, nonnegativity, and triangle (`|S| = 3`)
  constraints, then `(4/5) x` is feasible for LP `\eqref{eq:matching_lp}`.
-/

public section

namespace Papers.arxiv_2401_03616

open scoped BigOperators
open Finset

/-! ### Simple-graph matchings and the Edmonds Matching LP -/

section MatchingDefs

/-- An edge-set matching `M ⊆ E(G)` whose edges are pairwise vertex-disjoint. -/
def IsEdgeMatching {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂))

theorem isEdgeMatching_iff {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsEdgeMatching G M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)) := by rfl

theorem isEdgeMatching_empty {V : Type*} (G : SimpleGraph V) : IsEdgeMatching G ∅ :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- The total weight `∑_{e ∈ M} w_e` of a matching `M`. -/
def matchingWeight {V : Type*} (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ M, w e

theorem matchingWeight_eq {V : Type*} (w : Sym2 V → ℝ) (M : Finset (Sym2 V)) :
    matchingWeight w M = ∑ e ∈ M, w e := by rfl

/-- The maximum weight of a matching in `(G, w)`. -/
noncomputable def maxMatchingWeight {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ M : Finset (Sym2 V), IsEdgeMatching G M ∧ matchingWeight w M = r }

theorem exists_maxWeightMatching {V : Type*} [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsEdgeMatching G M ∧
      matchingWeight w M = maxMatchingWeight G w ∧
      ∀ M' : Finset (Sym2 V), IsEdgeMatching G M' → matchingWeight w M' ≤ matchingWeight w M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset (Sym2 V)) := Finset.univ.filter (IsEdgeMatching G)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isEdgeMatching_empty G⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S (matchingWeight w) hS
  have hM_match : IsEdgeMatching G M := (Finset.mem_filter.mp hM).2
  have hle : ∀ M', IsEdgeMatching G M' → matchingWeight w M' ≤ matchingWeight w M := fun M' h' ↦
    hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have hsup : maxMatchingWeight G w = matchingWeight w M := by
    apply le_antisymm
    · refine csSup_le ⟨matchingWeight w M, M, hM_match, rfl⟩ ?_
      rintro r ⟨M', hM', rfl⟩
      exact hle M' hM'
    · refine le_csSup ?_ ⟨M, hM_match, rfl⟩
      refine ⟨matchingWeight w M, ?_⟩
      rintro r ⟨M', hM', rfl⟩
      exact hle M' hM'
  exact ⟨M, hM_match, hsup.symm, hle⟩

theorem matchingWeight_le_maxMatchingWeight {V : Type*} [Finite V]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    matchingWeight w M ≤ maxMatchingWeight G w := by
  obtain ⟨M₀, _, hEq, hmax⟩ := exists_maxWeightMatching G w
  rw [← hEq]
  exact hmax M hM

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced edge set `E(S) = { e ∈ E(G) | both endpoints of e lie in S }` (`main.tex:326`). -/
def inducedEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S

theorem mem_inducedEdges {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  simp [inducedEdges]

/-- Feasibility for the fractional matching relaxation (`\eqref{eq:matching_nonneg}` and
`\eqref{eq:matching_vertex}`). -/
structure IsFractionalMatching (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ) : Prop
    where
  /-- Nonnegativity on edges (`\eqref{eq:matching_nonneg}`). -/
  nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ x e
  /-- Vertex degree constraint `∑_{j ∈ N(i)} x_{ij} ≤ 1` (`\eqref{eq:matching_vertex}`). -/
  vertex_le : ∀ i : V, ∑ j ∈ G.neighborFinset i, x s(i, j) ≤ 1

/-- Feasibility for Edmonds' maximum weight matching LP `\eqref{eq:matching_lp}`
(`main.tex:321-326`). -/
structure IsMatchingLPFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ) : Prop
    extends IsFractionalMatching G x where
  /-- Odd-set constraint `∑_{e ∈ E(S)} x_e ≤ (|S| - 1)/2` (`\eqref{eq:matching_set}`). -/
  odd_set_le : ∀ S : Finset V, Odd S.card →
    ∑ e ∈ inducedEdges G S, x e ≤ ((S.card : ℝ) - 1) / 2

/-- Every edge-set matching indicator is feasible for Edmonds' matching LP. -/
theorem isMatchingLPFeasible_indicator {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    IsMatchingLPFeasible G (fun e ↦ if e ∈ M then 1 else 0) := by
  refine ⟨⟨fun _ _ ↦ by split_ifs <;> norm_num, fun i ↦ ?_⟩, fun S hodd ↦ ?_⟩
  · have hsub :
        ((G.neighborFinset i).filter fun j ↦ s(i, j) ∈ M).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
      have h1 : s(i, j₁) ∈ M := (Finset.mem_filter.mp hj₁).2
      have h2 : s(i, j₂) ∈ M := (Finset.mem_filter.mp hj₂).2
      by_contra hne
      have hene : s(i, j₁) ≠ s(i, j₂) := by
        intro hEq
        have hj1_mem : j₁ ∈ s(i, j₂) := hEq ▸ Sym2.mem_mk_right i j₁
        rw [Sym2.mem_iff] at hj1_mem
        rcases hj1_mem with h | h
        · have hadj := (SimpleGraph.mem_neighborFinset G i j₁).mp (Finset.mem_filter.mp hj₁).1
          exact G.ne_of_adj hadj h.symm
        · exact hne h
      exact hM.2 _ h1 _ h2 hene i ⟨Sym2.mem_mk_left i j₁, Sym2.mem_mk_left i j₂⟩
    have hsum : ∑ j ∈ G.neighborFinset i, (if s(i, j) ∈ M then (1 : ℝ) else 0) =
        (((G.neighborFinset i).filter fun j ↦ s(i, j) ∈ M).card : ℝ) := by
      simp [Finset.sum_boole]
    rw [hsum]
    exact_mod_cast hsub
  · have hsum : ∑ e ∈ inducedEdges G S, (if e ∈ M then (1 : ℝ) else 0) =
        (((inducedEdges G S).filter fun e ↦ e ∈ M).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    let T := (inducedEdges G S).filter fun e ↦ e ∈ M
    have h2card : 2 * T.card ≤ S.card := by
      have hdisj : (T : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ S.filter (· ∈ e)) := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint (S.filter (· ∈ e₁)) (S.filter (· ∈ e₂))
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hM.2 e₁ (Finset.mem_filter.mp he₁).2 e₂ (Finset.mem_filter.mp he₂).2 hne v
          ⟨(Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2⟩
      have hbi : (T.biUnion fun e ↦ S.filter (· ∈ e)) ⊆ S := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨_, _, hvS⟩
        exact (Finset.mem_filter.mp hvS).1
      have hcard_bi := Finset.card_le_card hbi
      rw [Finset.card_biUnion hdisj] at hcard_bi
      have htwo : ∀ e ∈ T, (S.filter (· ∈ e)).card = 2 := fun e he ↦ by
        have he_ind := (Finset.mem_filter.mp he).1
        have he_edge : e ∈ G.edgeFinset := (mem_inducedEdges.mp he_ind).1
        have he_sub : ∀ v ∈ e, v ∈ S := (mem_inducedEdges.mp he_ind).2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he_edge)
          have hEq : S.filter (· ∈ s(a, b)) = {a, b} := by
            ext v
            simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun h ↦ h.2
            · rintro (h | h)
              · exact ⟨h ▸ he_sub a (Sym2.mem_mk_left a b), Or.inl h⟩
              · exact ⟨h ▸ he_sub b (Sym2.mem_mk_right a b), Or.inr h⟩
          rw [hEq, Finset.card_pair hab]
      calc
        2 * T.card = ∑ _e ∈ T, 2 := by simp [mul_comm]
        _ = ∑ e ∈ T, (S.filter (· ∈ e)).card := Finset.sum_congr rfl fun e he ↦ (htwo e he).symm
        _ ≤ S.card := hcard_bi
    obtain ⟨k, hk⟩ := hodd
    have hk_le : T.card ≤ k := by omega
    have hreal : (T.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_le
    have hSreal : (S.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    linarith

end MatchingDefs

/-! ### Lemma `lem:matching_approx` (`main.tex:330-346`) -/

section MatchingApprox

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem two_mul_sum_inducedEdges_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : Sym2 V → ℝ} (hx : IsFractionalMatching G x) (S : Finset V) :
    2 * ∑ e ∈ inducedEdges G S, x e ≤ (S.card : ℝ) := by
  have hdouble :
      ∑ i ∈ S, ∑ j ∈ (G.neighborFinset i).filter (· ∈ S), x s(i, j) =
        2 * ∑ e ∈ inducedEdges G S, x e := by
    let P := (S ×ˢ S).filter fun p : V × V ↦ G.Adj p.1 p.2
    have hLHS : ∑ i ∈ S, ∑ j ∈ (G.neighborFinset i).filter (· ∈ S), x s(i, j) =
        ∑ p ∈ P, x s(p.1, p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hRHS : ∑ p ∈ P, x s(p.1, p.2) = 2 * ∑ e ∈ inducedEdges G S, x e := by
      have hmap : ∀ p ∈ P, s(p.1, p.2) ∈ inducedEdges G S := fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        rw [mem_inducedEdges]
        refine ⟨SimpleGraph.mem_edgeFinset.mpr hp.2, fun v hv ↦ ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact hp.1.1
        · exact hp.1.2
      rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he_edge : e ∈ G.edgeFinset := (mem_inducedEdges.mp he).1
      have he_sub : ∀ v ∈ e, v ∈ S := (mem_inducedEdges.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he_edge
        have hab : a ≠ b := G.ne_of_adj hadj
        have haS : a ∈ S := he_sub a (Sym2.mem_mk_left a b)
        have hbS : b ∈ S := he_sub b (Sym2.mem_mk_right a b)
        have hfib : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · exact fun h ↦ h.2
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨haS, hbS⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hbS, haS⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib, Finset.sum_pair (by intro h; exact hab (congrArg Prod.fst h)), Sym2.eq_swap]
        ring
    rw [hLHS, hRHS]
  rw [← hdouble]
  calc
    ∑ i ∈ S, ∑ j ∈ (G.neighborFinset i).filter (· ∈ S), x s(i, j)
      ≤ ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, x s(i, j) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ ↦ ?_
        exact hx.nonneg s(i, j)
          (SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G i j).mp hj))
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hx.vertex_le i
    _ = (S.card : ℝ) := by simp

/-- **Lemma (`lem:matching_approx`, `main.tex:330-346`)**:
If `x` satisfies the vertex constraints `\eqref{eq:matching_vertex}`, nonnegativity
`\eqref{eq:matching_nonneg}`, and the triangle odd-set constraints `\eqref{eq:matching_set}`
for `|S| = 3`, then `(4/5) x` is feasible for Edmonds' matching LP `\eqref{eq:matching_lp}`. -/
theorem matching_approx_four_fifths (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : Sym2 V → ℝ} (hx : IsFractionalMatching G x)
    (htri : ∀ S : Finset V, S.card = 3 → ∑ e ∈ inducedEdges G S, x e ≤ 1) :
    IsMatchingLPFeasible G (fun e ↦ (4 / 5 : ℝ) * x e) := by
  refine ⟨⟨fun e he ↦ mul_nonneg (by norm_num) (hx.nonneg e he), fun i ↦ ?_⟩, fun S hodd ↦ ?_⟩
  · rw [← Finset.mul_sum]
    have h1 := hx.vertex_le i
    linarith
  · rw [← Finset.mul_sum]
    obtain ⟨k, hk⟩ := hodd
    rcases k with _ | _ | k
    · have hcard1 : S.card = 1 := by omega
      have hempty : inducedEdges G S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have he_edge := (mem_inducedEdges.mp he).1
        have he_sub := (mem_inducedEdges.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he_edge)
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
          have ha : a = v := Finset.mem_singleton.mp (hv ▸ he_sub a (Sym2.mem_mk_left a b))
          have hb : b = v := Finset.mem_singleton.mp (hv ▸ he_sub b (Sym2.mem_mk_right a b))
          exact hab (ha.trans hb.symm)
      rw [hempty, Finset.sum_empty, mul_zero, hcard1]
      norm_num
    · have hcard3 : S.card = 3 := by omega
      have h3 := htri S hcard3
      rw [hcard3]
      norm_num
      linarith
    · have hge5 : (5 : ℝ) ≤ (S.card : ℝ) := by
        have : 5 ≤ S.card := by omega
        exact_mod_cast this
      have hhalf := two_mul_sum_inducedEdges_le G hx S
      linarith

end MatchingApprox

/-! ### Doubling Reduction & Theorem (`Ed65`, `main.tex:319-327`) + Bipartite Remark -/

section EdmondsTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Doubled multigraph `G̃` on `V ⊕ V` with edges `E(G) ⊕ E(G) ⊕ V`. -/
private def doubleMGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    MGraph (V ⊕ V) (G.edgeFinset ⊕ G.edgeFinset ⊕ V) where
  ends
    | .inl e => e.1.map Sum.inl
    | .inr (.inl e) => e.1.map Sum.inr
    | .inr (.inr v) => s(Sum.inl v, Sum.inr v)
  loopless
    | .inl e => by
      dsimp only
      rcases h : e.1 with ⟨a, b⟩
      have h0 : e.1 = s(a, b) := h
      have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (h0 ▸ e.2))
      change ¬s(Sum.inl a, Sum.inl b).IsDiag
      rw [Sym2.mk_isDiag_iff]
      intro hEq; exact hab (Sum.inl.inj hEq)
    | .inr (.inl e) => by
      dsimp only
      rcases h : e.1 with ⟨a, b⟩
      have h0 : e.1 = s(a, b) := h
      have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (h0 ▸ e.2))
      change ¬s(Sum.inr a, Sum.inr b).IsDiag
      rw [Sym2.mk_isDiag_iff]
      intro hEq; exact hab (Sum.inr.inj hEq)
    | .inr (.inr v) => by simp [Sym2.mk_isDiag_iff]

/-- Extended fractional vector on `G̃` assigning `x e` to both copies of `e` and
`1 - ∑_{j ∈ N(v)} x_{vj}` to the matching edge `{inl v, inr v}`. -/
private def doubleVec (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ) :
    (G.edgeFinset ⊕ G.edgeFinset ⊕ V) → ℝ
  | .inl e => x e.1
  | .inr (.inl e) => x e.1
  | .inr (.inr v) => 1 - ∑ j ∈ G.neighborFinset v, x s(v, j)

private theorem sum_inc_edgeFinset_eq_neighbor' (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (v : V) :
    ∑ e ∈ (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1), x e.1 =
      ∑ j ∈ G.neighborFinset v, x s(v, j) := by
  let f : (e : G.edgeFinset) → e ∈ (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1) → V :=
    fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2
  refine Finset.sum_bij f ?_ ?_ ?_ ?_
  · intro e he
    have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
    have hspec : s(v, f e he) = e.1 := Sym2.other_spec hv
    exact (SimpleGraph.mem_neighborFinset G v _).mpr
      (SimpleGraph.mem_edgeFinset.mp (hspec ▸ e.2))
  · intro e₁ he₁ e₂ he₂ hEq
    have hv₁ : v ∈ e₁.1 := (Finset.mem_filter.mp he₁).2
    have hv₂ : v ∈ e₂.1 := (Finset.mem_filter.mp he₂).2
    apply Subtype.ext
    rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂]
    exact congrArg (s(v, ·)) hEq
  · intro j hj
    have hadj : G.Adj v j := (SimpleGraph.mem_neighborFinset G v j).mp hj
    let e : G.edgeFinset := ⟨s(v, j), SimpleGraph.mem_edgeFinset.mpr hadj⟩
    have hv : v ∈ e.1 := Sym2.mem_mk_left v j
    have he : e ∈ (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    refine ⟨e, he, ?_⟩
    have hspec : s(v, f e he) = s(v, j) := Sym2.other_spec hv
    rw [Sym2.eq_iff] at hspec
    rcases hspec with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exfalso; exact G.ne_of_adj hadj h
  · intro e he
    have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
    rw [Sym2.other_spec hv]

private theorem sum_inc_doubleVec (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ) :
    ∀ u : V ⊕ V, ∑ e ∈ mInc (doubleMGraph G) u, doubleVec G x e = 1 := by
  intro u
  cases u with
  | inl v =>
    have hsplit : mInc (doubleMGraph G) (Sum.inl v) =
        insert (Sum.inr (Sum.inr v))
          ((Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1).image Sum.inl) := by
      ext e
      rw [mem_mInc]
      cases e with
      | inl f => simp [doubleMGraph]
      | inr g =>
        cases g with
        | inl f => simp [doubleMGraph]
        | inr w => simp [doubleMGraph, eq_comm]
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    simp only [doubleVec]
    rw [sum_inc_edgeFinset_eq_neighbor' G x v]
    ring
  | inr v =>
    have hsplit : mInc (doubleMGraph G) (Sum.inr v) =
        insert (Sum.inr (Sum.inr v))
          ((Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1).image (Sum.inr ∘ Sum.inl)) := by
      ext e
      rw [mem_mInc]
      cases e with
      | inl f => simp [doubleMGraph]
      | inr g =>
        cases g with
        | inl f => simp [doubleMGraph]
        | inr w => simp [doubleMGraph, eq_comm]
    rw [hsplit, Finset.sum_insert (by simp),
      Finset.sum_image (g := Sum.inr ∘ Sum.inl) (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))]
    simp only [Function.comp_apply, doubleVec]
    rw [sum_inc_edgeFinset_eq_neighbor' G x v]
    ring

private theorem doubleVec_mem_fracPMPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : Sym2 V → ℝ} (hx : IsFractionalMatching G x) :
    doubleVec G x ∈ FracPMPolytope (doubleMGraph G) := by
  rw [mem_fracPMPolytope_iff]
  refine ⟨?_, sum_inc_doubleVec G x⟩
  intro e
  cases e with
  | inl f => exact hx.nonneg f.1 f.2
  | inr g =>
    cases g with
    | inl f => exact hx.nonneg f.1 f.2
    | inr v =>
      simp only [doubleVec]
      linarith [hx.vertex_le v]

/-- Boolean indicator that `e` crosses `A` (exactly one endpoint in `A`). -/
private def crossesBool (A : Finset V) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ xor (decide (u ∈ A)) (decide (v ∈ A)),
    fun _ _ ↦ Bool.xor_comm _ _⟩ e

/-- Boolean indicator that both endpoints of `e` lie in `A`. -/
private def insideBool (A : Finset V) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (u ∈ A) && decide (v ∈ A),
    fun _ _ ↦ Bool.and_comm _ _⟩ e

private theorem doubleVec_mem_pmPolytope (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : Sym2 V → ℝ} (hx : IsMatchingLPFeasible G x) :
    doubleVec G x ∈ PMPolytope (doubleMGraph G) := by
  have hfrac := mem_fracPMPolytope_iff.mp (doubleVec_mem_fracPMPolytope G hx.toIsFractionalMatching)
  rw [mem_pmPolytope_iff]
  refine ⟨hfrac.1, hfrac.2, fun U hUodd ↦ ?_⟩
  let A : Finset V := Finset.univ.filter fun v ↦ Sum.inl v ∈ U
  let B : Finset V := Finset.univ.filter fun v ↦ Sum.inr v ∈ U
  let S : Finset V := symmDiff A B
  have hU_card : U.card = A.card + B.card := by
    have hEq : U = A.image Sum.inl ∪ B.image Sum.inr := by
      ext u; cases u with
      | inl v => simp [A]
      | inr v => simp [B]
    have hdisj : Disjoint (A.image Sum.inl) (B.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [hEq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hS_odd : Odd S.card := by
    have hsd : S.card + 2 * (A ∩ B).card = A.card + B.card := by
      have h1 : S = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
      have hdisj : Disjoint (A \ B) (B \ A) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      rw [h1, Finset.card_union_of_disjoint hdisj]
      have ha : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
      have hb : (B \ A).card + (A ∩ B).card = B.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
      omega
    rw [← hU_card] at hsd
    obtain ⟨k, hk⟩ := hUodd
    exact ⟨k - (A ∩ B).card, by omega⟩
  have hcut_eq :
      ∑ e ∈ mCut (doubleMGraph G) U, doubleVec G x e =
        (∑ e : G.edgeFinset,
          ((if crossesBool A e.1 then x e.1 else 0) +
           (if crossesBool B e.1 then x e.1 else 0))) +
        ∑ v ∈ S, (1 - ∑ j ∈ G.neighborFinset v, x s(v, j)) := by
    have hsum_all : ∑ e ∈ mCut (doubleMGraph G) U, doubleVec G x e =
        ∑ e : G.edgeFinset ⊕ G.edgeFinset ⊕ V,
          if e ∈ mCut (doubleMGraph G) U then doubleVec G x e else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_all, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    have h1 : ∀ e : G.edgeFinset,
        (if Sum.inl e ∈ mCut (doubleMGraph G) U then doubleVec G x (Sum.inl e) else 0) =
          if crossesBool A e.1 then x e.1 else 0 := fun e ↦ by
      rcases h : e.1 with ⟨a, b⟩
      have h0 : e.1 = s(a, b) := h
      have h' : (doubleMGraph G).ends (Sum.inl e) = s(Sum.inl a, Sum.inl b) := by
        change e.1.map Sum.inl = _; rw [h0]; rfl
      simp only [mem_mCut_mk _ U h', crossesBool, Sym2.lift_mk, doubleVec, h0, A, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases ha : Sum.inl a ∈ U <;> by_cases hb : Sum.inl b ∈ U <;> simp [ha, hb]
    have h2 : ∀ e : G.edgeFinset,
        (if Sum.inr (Sum.inl e) ∈ mCut (doubleMGraph G) U then
            doubleVec G x (Sum.inr (Sum.inl e)) else 0) =
          if crossesBool B e.1 then x e.1 else 0 := fun e ↦ by
      rcases h : e.1 with ⟨a, b⟩
      have h0 : e.1 = s(a, b) := h
      have h' : (doubleMGraph G).ends (Sum.inr (Sum.inl e)) = s(Sum.inr a, Sum.inr b) := by
        change e.1.map Sum.inr = _; rw [h0]; rfl
      simp only [mem_mCut_mk _ U h', crossesBool, Sym2.lift_mk, doubleVec, h0, B, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases ha : Sum.inr a ∈ U <;> by_cases hb : Sum.inr b ∈ U <;> simp [ha, hb]
    have h3 : (∑ v : V, if Sum.inr (Sum.inr v) ∈ mCut (doubleMGraph G) U then
        doubleVec G x (Sum.inr (Sum.inr v)) else 0) =
        ∑ v ∈ S, (1 - ∑ j ∈ G.neighborFinset v, x s(v, j)) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun v : V ↦
          Sum.inr (Sum.inr v) ∈ mCut (doubleMGraph G) U) = S := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_symmDiff]
        rw [mem_mCut_mk (doubleMGraph G) U
          (rfl : (doubleMGraph G).ends (Sum.inr (Sum.inr v)) = _)]
        simp [A, B]
      rw [hfilt]; rfl
    rw [h3]
    congr 1
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun e _ ↦ h1 e
    · exact Finset.sum_congr rfl fun e _ ↦ h2 e
  have hdeg_sum :
      ∑ v ∈ S, ∑ j ∈ G.neighborFinset v, x s(v, j) =
        ∑ e : G.edgeFinset,
          ((if insideBool S e.1 then (2 : ℝ) else if crossesBool S e.1 then 1 else 0) *
            x e.1) := by
    have hLHS : ∑ v ∈ S, ∑ j ∈ G.neighborFinset v, x s(v, j) =
        ∑ v ∈ S, ∑ e : G.edgeFinset, if v ∈ e.1 then x e.1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter, sum_inc_edgeFinset_eq_neighbor' G x v]
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases h : e.1 with ⟨a, b⟩
    have h0 : e.1 = s(a, b) := h
    have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (h0 ▸ e.2))
    rw [← Finset.sum_filter]
    have hfilt : S.filter (fun v ↦ v ∈ Quot.mk (Sym2.Rel V) (a, b)) =
        (if a ∈ S then {a} else ∅) ∪ (if b ∈ S then {b} else ∅) := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union]
      constructor
      · rintro ⟨hv, rfl | rfl⟩ <;> simp [hv]
      · intro hv
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
          simp only [ha, hb, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty,
            or_false, false_or] at hv
        · rcases hv with rfl | rfl <;> simp [ha, hb]
        · subst hv; exact ⟨ha, Or.inl rfl⟩
        · subst hv; exact ⟨hb, Or.inr rfl⟩
    rw [hfilt]
    simp only [insideBool, crossesBool, Sym2.lift_mk]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hab]
  rw [hcut_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hdeg_sum]
  have hpoint :
      ∑ e : G.edgeFinset,
        ((if crossesBool A e.1 then x e.1 else 0) +
         (if crossesBool B e.1 then x e.1 else 0) -
         (if insideBool S e.1 then (2 : ℝ) else if crossesBool S e.1 then 1 else 0) * x e.1) ≥
      -2 * ∑ e ∈ inducedEdges G S, x e := by
    have hRHS : -2 * ∑ e ∈ inducedEdges G S, x e =
        ∑ e : G.edgeFinset, if insideBool S e.1 then -2 * x e.1 else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun e he ↦ ⟨e, (mem_inducedEdges.mp he).1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        have hsub := (mem_inducedEdges.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          simp only [insideBool, Sym2.lift_mk, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hsub a (Sym2.mem_mk_left _ _), hsub b (Sym2.mem_mk_right _ _)⟩
      · intro e₁ _ e₂ _ hEq; exact congrArg Subtype.val hEq
      · intro e he
        have hsub := (Finset.mem_filter.mp he).2
        refine ⟨e.1, mem_inducedEdges.mpr ⟨e.2, ?_⟩, rfl⟩
        rcases h : e.1 with ⟨a, b⟩
        simp only [insideBool, h, Sym2.lift_mk, Bool.and_eq_true, decide_eq_true_eq] at hsub
        intro v hv; rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact hsub.1
        · exact hsub.2
    rw [hRHS]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hxe : 0 ≤ x e.1 := hx.nonneg e.1 e.2
    rcases h : e.1 with ⟨a, b⟩
    rw [h] at hxe
    simp only [crossesBool, insideBool, Sym2.lift_mk, S, Finset.mem_symmDiff]
    by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;>
      by_cases hbA : b ∈ A <;> by_cases hbB : b ∈ B <;>
      simp [haA, haB, hbA, hbB] <;> linarith
  have hodd_bound := hx.odd_set_le S hS_odd
  have hsub_eq :
      (∑ e : G.edgeFinset,
        ((if crossesBool A e.1 then x e.1 else 0) +
         (if crossesBool B e.1 then x e.1 else 0))) -
      (∑ e : G.edgeFinset,
        (if insideBool S e.1 then (2 : ℝ) else if crossesBool S e.1 then 1 else 0) * x e.1) =
      ∑ e : G.edgeFinset,
        ((if crossesBool A e.1 then x e.1 else 0) +
         (if crossesBool B e.1 then x e.1 else 0) -
         (if insideBool S e.1 then (2 : ℝ) else if crossesBool S e.1 then 1 else 0) * x e.1) :=
    (Finset.sum_sub_distrib _ _).symm
  linarith

/-- Extracting a simple-graph matching bound from a perfect matching convex combination on `G̃`. -/
private theorem sum_le_maxMatchingWeight_of_double_mem_pmConvexHull
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) {x : Sym2 V → ℝ}
    (hmem : doubleVec G x ∈ PMConvexHull (doubleMGraph G)) :
    ∑ e ∈ G.edgeFinset, w e * x e ≤ maxMatchingWeight G w := by
  rw [pmConvexHull_eq, mem_convexHull_iff_exists_fintype] at hmem
  rcases hmem with ⟨ι, _, lam, z, hlam, hsum_lam, hz, hcomb⟩
  choose M hM hzEq using hz
  let projM : ι → Finset (Sym2 V) := fun i ↦
    (Finset.univ.filter fun f : G.edgeFinset ↦ Sum.inl f ∈ M i).image Subtype.val
  have hproj_match : ∀ i : ι, IsEdgeMatching G (projM i) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mp f.2
    · intro e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩
      rcases Finset.mem_image.mp he₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨f₂, hf₂, rfl⟩
      have h1 : Sum.inl f₁ ∈ (M i).filter fun e ↦ Sum.inl v ∈ (doubleMGraph G).ends e :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf₁).2, by simp [doubleMGraph, hv₁]⟩
      have h2 : Sum.inl f₂ ∈ (M i).filter fun e ↦ Sum.inl v ∈ (doubleMGraph G).ends e :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf₂).2, by simp [doubleMGraph, hv₂]⟩
      have hEq := Finset.card_le_one.mp (le_of_eq (isPM_iff.mp (hM i) (Sum.inl v)))
        (Sum.inl f₁) h1 (Sum.inl f₂) h2
      exact hne (congrArg Subtype.val (Sum.inl.inj hEq))
  have hexp : ∑ e ∈ G.edgeFinset, w e * x e = ∑ i : ι, lam i * matchingWeight w (projM i) := by
    have hattach : ∑ e ∈ G.edgeFinset, w e * x e = ∑ e : G.edgeFinset, w e.1 * x e.1 :=
      (Finset.sum_coe_sort G.edgeFinset (fun e ↦ w e * x e)).symm
    rw [hattach]
    have hx_comb : ∀ e : G.edgeFinset,
        x e.1 = ∑ i : ι, lam i * if Sum.inl e ∈ M i then 1 else 0 := fun e ↦ by
      have hval := congrFun hcomb (Sum.inl e)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, doubleVec] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hzEq i, pmInd_apply]
    calc
      ∑ e : G.edgeFinset, w e.1 * x e.1
        = ∑ e : G.edgeFinset, ∑ i : ι, lam i * (if Sum.inl e ∈ M i then w e.1 else 0) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hx_comb e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ i : ι, lam i * ∑ e : G.edgeFinset, (if Sum.inl e ∈ M i then w e.1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : ι, lam i * matchingWeight w (projM i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [matchingWeight, ← Finset.sum_filter]
          exact (Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)).symm
  rw [hexp]
  calc
    ∑ i : ι, lam i * matchingWeight w (projM i)
      ≤ ∑ i : ι, lam i * maxMatchingWeight G w :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (matchingWeight_le_maxMatchingWeight (hproj_match i)) (hlam i)
    _ = maxMatchingWeight G w := by
        rw [← Finset.sum_mul, hsum_lam, one_mul]

/-- **Theorem (Linear program for Maximum Weight Matching, `\cite{Ed65}`, `main.tex:319-327`)**:
Every feasible solution `x` to Edmonds' matching LP `\eqref{eq:matching_lp}` has objective value
at most the weight of a maximum weight matching in `(G, w)`. -/
theorem edmonds_matching_lp_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {x : Sym2 V → ℝ} (hx : IsMatchingLPFeasible G x) :
    ∑ e ∈ G.edgeFinset, w e * x e ≤ maxMatchingWeight G w := by
  let H := doubleMGraph G
  let eV := Fintype.equivFin (V ⊕ V)
  let eE := Fintype.equivFin (G.edgeFinset ⊕ G.edgeFinset ⊕ V)
  have heven : Even (Fintype.card (V ⊕ V)) := by
    rw [Fintype.card_sum]; exact ⟨Fintype.card V, by omega⟩
  have hx_pm := doubleVec_mem_pmPolytope G hx
  have hx_fin := pmPolytope_of_equiv eV eE H hx_pm
  have hconv_fin :=
    pmPolytope_subset_pmConvexHull_fin _ _ _ (equivMGraph eV eE H) rfl heven hx_fin
  have hconv := mem_pmConvexHull_of_equiv eV eE H (x := doubleVec G x) hconv_fin
  exact sum_le_maxMatchingWeight_of_double_mem_pmConvexHull G w hconv

/-- **Theorem (Linear program for Maximum Weight Matching, `\cite{Ed65}`, `main.tex:319-327`)**:
The supremum of `∑_{e ∈ E} w_e x_e` over Edmonds' matching LP `\eqref{eq:matching_lp}` equals
the maximum weight of a matching in `(G, w)`. -/
theorem edmonds_matching_lp_eq_sSup (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    sSup { r : ℝ | ∃ x : Sym2 V → ℝ, IsMatchingLPFeasible G x ∧
      ∑ e ∈ G.edgeFinset, w e * x e = r } = maxMatchingWeight G w := by
  obtain ⟨M, hM, hMeq, _⟩ := exists_maxWeightMatching G w
  have hM_sum : ∑ e ∈ G.edgeFinset, w e * (if e ∈ M then (1 : ℝ) else 0) = matchingWeight w M := by
    rw [matchingWeight]
    have hsub : M ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hM.1 e he)
    calc
      ∑ e ∈ G.edgeFinset, w e * (if e ∈ M then (1 : ℝ) else 0)
        = ∑ e ∈ G.edgeFinset, if e ∈ M then w e else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      _ = ∑ e ∈ G.edgeFinset.filter (· ∈ M), w e := (Finset.sum_filter _ _).symm
      _ = ∑ e ∈ M, w e := by
          congr 1; ext e; simp only [Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  apply le_antisymm
  · refine csSup_le ⟨matchingWeight w M, fun e ↦ if e ∈ M then 1 else 0,
      isMatchingLPFeasible_indicator hM, hM_sum⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact edmonds_matching_lp_le G w hx
  · rw [← hMeq]
    refine le_csSup ⟨maxMatchingWeight G w, ?_⟩
      ⟨fun e ↦ if e ∈ M then 1 else 0, isMatchingLPFeasible_indicator hM, hM_sum⟩
    rintro r ⟨x, hx, rfl⟩
    exact edmonds_matching_lp_le G w hx

end EdmondsTheorem

/-- **Bipartite matching LP theorem** (`main.tex:430-432`):
When `G` is bipartite, any fractional matching `x` (satisfying only vertex constraints and
nonnegativity, without odd-set constraints) has weight at most `maxMatchingWeight G w`. -/
theorem bipartite_fractionalMatching_le_maxMatchingWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) (w : Sym2 V → ℝ) {x : Sym2 V → ℝ}
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e)
    (hdeg : ∀ i : V, ∑ j ∈ G.neighborFinset i, x s(i, j) ≤ 1) :
    ∑ e ∈ G.edgeFinset, w e * x e ≤ maxMatchingWeight G w := by
  classical
  have hx' : IsFractionalMatching G x := ⟨hx, hdeg⟩
  obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
  let colV : V → Bool := fun v ↦ decide (v ∈ s)
  have hcolG : ∀ u v : V, G.Adj u v → colV u ≠ colV v := fun u v hadj ↦ by
    rcases hst.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hv_not : v ∉ s := fun h ↦ Set.disjoint_left.mp hst.disjoint h hv
      simp [colV, hu, hv_not]
    · have hu_not : u ∉ s := fun h ↦ Set.disjoint_left.mp hst.disjoint h hu
      simp [colV, hv, hu_not]
  let H := doubleMGraph G
  let colD : V ⊕ V → Bool := Sum.elim colV (fun v ↦ !colV v)
  have hcolD : ∀ e u v, H.ends e = s(u, v) → colD u ≠ colD v := fun e u v h ↦ by
    cases e with
    | inl f =>
      rcases hf : f.1 with ⟨a, b⟩
      have hf0 : f.1 = s(a, b) := hf
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hf0 ▸ f.2)
      have h' : H.ends (Sum.inl f) = s(Sum.inl a, Sum.inl b) := by
        change f.1.map Sum.inl = _; rw [hf0]; rfl
      rw [h', Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcolG a b hadj
      · exact (hcolG a b hadj).symm
    | inr g =>
      cases g with
      | inl f =>
        rcases hf : f.1 with ⟨a, b⟩
        have hf0 : f.1 = s(a, b) := hf
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hf0 ▸ f.2)
        have h' : H.ends (Sum.inr (Sum.inl f)) = s(Sum.inr a, Sum.inr b) := by
          change f.1.map Sum.inr = _; rw [hf0]; rfl
        rw [h', Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [colD] using hcolG a b hadj
        · simpa [colD] using (hcolG a b hadj).symm
      | inr w =>
        simp only [H, doubleMGraph, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [colD]
  let eV := Fintype.equivFin (V ⊕ V)
  let eE := Fintype.equivFin (G.edgeFinset ⊕ G.edgeFinset ⊕ V)
  have hx_frac := doubleVec_mem_fracPMPolytope G hx'
  have hx_fin := fracPMPolytope_of_equiv eV eE H hx_frac
  have hcol_fin : ∀ e u v, (equivMGraph eV eE H).ends e = s(u, v) →
      colD (eV.symm u) ≠ colD (eV.symm v) := fun e u v h ↦ by
    rcases h0_raw : H.ends (eE.symm e) with ⟨a, b⟩
    have h0 : H.ends (eE.symm e) = s(a, b) := h0_raw
    have h' := equivMGraph_ends_mk eV eE H h0
    rw [h', Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hcolD (eE.symm e) a b h0
    · simpa using (hcolD (eE.symm e) a b h0).symm
  have hconv_fin := bipartite_fracPMPolytope_subset_pmConvexHull_fin _ _ _
    (equivMGraph eV eE H) (fun v ↦ colD (eV.symm v)) rfl hcol_fin hx_fin
  have hconv := mem_pmConvexHull_of_equiv eV eE H (x := doubleVec G x) hconv_fin
  exact sum_le_maxMatchingWeight_of_double_mem_pmConvexHull G w hconv

end Papers.arxiv_2401_03616
