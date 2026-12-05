module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhao, Xiao-Dong Zhang, "Localized
   version of hypergraph Erdős-Gallai Theorem", arXiv:2404.00873,
   https://arxiv.org/abs/2404.00873v1, DOI: https://doi.org/10.1016/j.disc.2024.114293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00873.EdgeWeight

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berge-Path Rearrangements and the Real Binomial Weight Inequality

This module formalizes the Berge-path rearrangement incident-edge bound and the real binomial
lower bound on `edgeWeightFn r k - 2` for Kai Zhao and Xiao-Dong Zhang, *Localized version of
hypergraph Erdős-Gallai Theorem* (`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.pathRearrangements`,
  `Papers.arxiv_2404_00873.terminalVerts`: the family $\mathcal{P}(P, v_0)$ of Berge paths
  starting at $v_0$ obtained by rearranging the defining vertices and defining hyperedges of $P$,
  together with the set $\tau(\mathcal{P}')$ of opposite terminal vertices.
- `Papers.arxiv_2404_00873.exists_pathRearrangement_subset_incEdges_le`,
  `Papers.arxiv_2404_00873.exists_pathRearrangement_subset_incEdges_le_real`: existence of a
  nonempty subfamily $\mathcal{P}' \subseteq \mathcal{P}(P, v_0)$ satisfying
  $|N_{E(P)}(\tau(\mathcal{P}'))| \le 2|\tau(\mathcal{P}')| - 1$, proved via maximal
  unoriented-segment preservation and segment suffix reversal.
- `Papers.arxiv_2404_00873.realChoose`,
  `Papers.arxiv_2404_00873.appendix_edgeWeightFn_sub_two_ge`,
  `Papers.arxiv_2404_00873.half_lt_of_edgeWeightFn_sub_two_lt_choose`: the real falling
  binomial function $\binom{x}{m}$ (zero for $x < m$) and the inequality
  $\binom{k / 2}{r - 1} \le f_r(k) - 2$ for $(r \ge 4 \land k \ge r + 1) \lor (r = 3 \land
  k \ge 6)$.

## Source correspondence

- `main.tex`, Section 3, Lemma 3.8 (`\label{le1}`, L462–511,
  including Claims 1 and 2): `pathRearrangements`, `terminalVerts`,
  `exists_pathRearrangement_subset_incEdges_le`.
- `main.tex`, Section 3 (`\eqref{inequality}`, L579–593) and
  Appendix (L841–903): `realChoose`, `appendix_edgeWeightFn_sub_two_ge`,
  `half_lt_of_edgeWeightFn_sub_two_lt_choose`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

/-! ### Berge-path rearrangements and terminal vertex sets -/

section PathRearrangement

variable {V : Type*}

/-- For a Berge walk `P : H.Walk v₀ v_l`, `pathRearrangements P` is the set `P(P, v₀)` of pairs
`⟨v, Q⟩` where `Q : H.Walk v₀ v` is a Berge path with the same defining vertex set and defining
hyperedge set as `P`. -/
def pathRearrangements {H : Hypergraph V} {v₀ v_l : V} (P : H.Walk v₀ v_l) :
    Set (Σ v : V, H.Walk v₀ v) :=
  {q | q.2.IsPath ∧
    {x : V | x ∈ q.2.vertices} = {x : V | x ∈ P.vertices} ∧
    {e : Set V | e ∈ q.2.edges} = {e : Set V | e ∈ P.edges}}

lemma pathRearrangements_def {H : Hypergraph V} {v₀ v_l : V} (P : H.Walk v₀ v_l) :
    pathRearrangements P =
      {q | q.2.IsPath ∧
        {x : V | x ∈ q.2.vertices} = {x : V | x ∈ P.vertices} ∧
        {e : Set V | e ∈ q.2.edges} = {e : Set V | e ∈ P.edges}} := by rfl

@[simp, grind =]
theorem mem_pathRearrangements_iff {H : Hypergraph V} {v₀ v_l : V} {P : H.Walk v₀ v_l}
    {q : Σ v : V, H.Walk v₀ v} :
    q ∈ pathRearrangements P ↔
      q.2.IsPath ∧
        {x : V | x ∈ q.2.vertices} = {x : V | x ∈ P.vertices} ∧
        {e : Set V | e ∈ q.2.edges} = {e : Set V | e ∈ P.edges} := by rfl

/-- Every Berge path `P : H.Walk v₀ v_l` belongs to its own rearrangement family
`pathRearrangements P`. -/
theorem self_mem_pathRearrangements {H : Hypergraph V} {v₀ v_l : V} {P : H.Walk v₀ v_l}
    (hP : P.IsPath) : ⟨v_l, P⟩ ∈ pathRearrangements P :=
  ⟨hP, rfl, rfl⟩

/-- Every rearrangement `q ∈ pathRearrangements P` of a Berge path `P` has the same length as
`P`. -/
theorem length_eq_of_mem_pathRearrangements {H : Hypergraph V} {v₀ v_l : V} {P : H.Walk v₀ v_l}
    (hP : P.IsPath) {q : Σ v : V, H.Walk v₀ v} (hq : q ∈ pathRearrangements P) :
    q.2.length = P.length := by
  rw [mem_pathRearrangements_iff] at hq
  have hperm : q.2.edges.Perm P.edges := by
    rw [List.perm_ext_iff_of_nodup hq.1.2 hP.2]
    intro e
    exact Set.ext_iff.mp hq.2.2 e
  rw [← q.2.length_edges, ← P.length_edges, hperm.length_eq]

/-- Reversing a path in `pathRearrangements P` yields a Berge path from its opposite terminal
vertex `q.1` to `v₀` with the same defining vertex set and defining hyperedge set as `P`. -/
theorem reverse_of_mem_pathRearrangements {H : Hypergraph V} {v₀ v_l : V} {P : H.Walk v₀ v_l}
    {q : Σ v : V, H.Walk v₀ v} (hq : q ∈ pathRearrangements P) :
    q.2.reverse.IsPath ∧
      {x : V | x ∈ q.2.reverse.vertices} = {x : V | x ∈ P.vertices} ∧
      {e : Set V | e ∈ q.2.reverse.edges} = {e : Set V | e ∈ P.edges} := by
  rw [mem_pathRearrangements_iff] at hq
  refine ⟨hq.1.reverse, ?_, ?_⟩
  · rw [← hq.2.1]; ext x; simp [Walk.vertices_reverse]
  · rw [← hq.2.2]; ext e; simp [Walk.edges_reverse]

/-- For a family `F` of walks starting at `v₀`, `terminalVerts F` is the set `τ(F)` of opposite
terminal vertices `{q.1 | q ∈ F}`. -/
def terminalVerts {H : Hypergraph V} {v₀ : V} (F : Set (Σ v : V, H.Walk v₀ v)) : Set V :=
  Sigma.fst '' F

lemma terminalVerts_def {H : Hypergraph V} {v₀ : V} (F : Set (Σ v : V, H.Walk v₀ v)) :
    terminalVerts F = Sigma.fst '' F := by rfl

@[simp, grind =]
theorem mem_terminalVerts_iff {H : Hypergraph V} {v₀ : V} {F : Set (Σ v : V, H.Walk v₀ v)}
    {v : V} : v ∈ terminalVerts F ↔ ∃ Q : H.Walk v₀ v, ⟨v, Q⟩ ∈ F := by
  simp only [terminalVerts_def, Set.mem_image, Sigma.exists]
  exact ⟨fun ⟨w, Q, hQ, hw⟩ ↦ hw ▸ ⟨Q, hQ⟩, fun ⟨Q, hQ⟩ ↦ ⟨v, Q, hQ, rfl⟩⟩

@[simp]
theorem terminalVerts_singleton {H : Hypergraph V} {v₀ v : V} (Q : H.Walk v₀ v) :
    terminalVerts ({⟨v, Q⟩} : Set (Σ w : V, H.Walk v₀ w)) = {v} := by
  simp [terminalVerts_def]

@[simp]
theorem terminalVerts_insert {H : Hypergraph V} {v₀ v : V} (Q : H.Walk v₀ v)
    (F : Set (Σ w : V, H.Walk v₀ w)) :
    terminalVerts (insert ⟨v, Q⟩ F) = insert v (terminalVerts F) := by
  simp [terminalVerts_def]

theorem terminalVerts_nonempty {H : Hypergraph V} {v₀ : V} {F : Set (Σ v : V, H.Walk v₀ v)}
    (hF : F.Nonempty) : (terminalVerts F).Nonempty :=
  hF.image Sigma.fst

theorem terminalVerts_subset_vertices {H : Hypergraph V} {v₀ v_l : V} {P : H.Walk v₀ v_l}
    {F : Set (Σ v : V, H.Walk v₀ v)} (hF : F ⊆ pathRearrangements P) :
    terminalVerts F ⊆ {x : V | x ∈ P.vertices} := by
  intro v hv
  obtain ⟨Q, hQ⟩ := mem_terminalVerts_iff.mp hv
  have hmem := (mem_pathRearrangements_iff.mp (hF hQ)).2.1
  exact (Set.ext_iff.mp hmem v).mp Q.end_mem_vertices

private lemma setOf_mem_list_eq_range {α : Type*} (L : List α) :
    {x : α | x ∈ L} = Set.range (fun i : Fin L.length ↦ L[i.val]) := by
  ext x; simp [List.mem_iff_getElem, Fin.exists_iff]

private lemma finite_setOf_mem_list {α : Type*} (L : List α) : {x : α | x ∈ L}.Finite := by
  rw [setOf_mem_list_eq_range]; exact Set.finite_range _

theorem finite_terminalVerts {H : Hypergraph V} {v₀ v_l : V} {P : H.Walk v₀ v_l}
    {F : Set (Σ v : V, H.Walk v₀ v)} (hF : F ⊆ pathRearrangements P) :
    (terminalVerts F).Finite :=
  (finite_setOf_mem_list P.vertices).subset (terminalVerts_subset_vertices hF)

/-- When `1 ≤ P.length`, the fixed starting vertex `v₀` never belongs to `terminalVerts F` for
any `F ⊆ pathRearrangements P`. -/
theorem start_notMem_terminalVerts {H : Hypergraph V} {v₀ v_l : V} {P : H.Walk v₀ v_l}
    {F : Set (Σ v : V, H.Walk v₀ v)} (hF : F ⊆ pathRearrangements P) (hlen : 1 ≤ P.length) :
    v₀ ∉ terminalVerts F := by
  rintro hv₀
  obtain ⟨Q, hQ⟩ := mem_terminalVerts_iff.mp hv₀
  obtain ⟨hQpath, _, hEdges⟩ := mem_pathRearrangements_iff.mp (hF hQ)
  rcases Nat.eq_zero_or_pos Q.length with h0 | hpos
  · have hQnil : Q.edges = [] := List.length_eq_zero_iff.mp (by rw [Q.length_edges, h0])
    have hPnil : P.edges = [] := List.eq_nil_iff_forall_not_mem.mpr fun e heP ↦ by
      have heQ : e ∈ Q.edges := (Set.ext_iff.mp hEdges e).mpr heP
      simp [hQnil] at heQ
    rw [← P.length_edges, hPnil] at hlen
    simp at hlen
  · have h0lt : 0 < Q.vertices.length := by rw [Q.length_vertices]; omega
    have hLlt : Q.length < Q.vertices.length := by rw [Q.length_vertices]; omega
    have hEq : Q.vertices[0]'h0lt = Q.vertices[Q.length]'hLlt := by
      rw [walk_vertices_getElem_eq_getVert Q 0 h0lt,
        walk_vertices_getElem_eq_getVert Q Q.length hLlt, Walk.getVert_zero, walk_getVert_length]
    have := (List.Nodup.getElem_inj_iff hQpath.1).mp hEq
    omega

/-! ### Unoriented segment preservation and suffix reversal -/

/-- Step `j` of `P` occurs as an unoriented 1-edge segment of `Q` (either forward or reversed). -/
private def HasUnorientedSegment {H : Hypergraph V} {v₀ v_l v : V} (P : H.Walk v₀ v_l)
    (j : Fin P.length) (Q : H.Walk v₀ v) : Prop :=
  ∃ m : Fin Q.length,
    Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt) =
      P.edges[j.val]'(by rw [P.length_edges]; exact j.isLt) ∧
    ((Q.getVert m.val = P.getVert j.val ∧ Q.getVert (m.val + 1) = P.getVert (j.val + 1)) ∨
     (Q.getVert m.val = P.getVert (j.val + 1) ∧ Q.getVert (m.val + 1) = P.getVert j.val))

private lemma hasUnorientedSegment_self {H : Hypergraph V} {v₀ v_l : V} (P : H.Walk v₀ v_l)
    (j : Fin P.length) : HasUnorientedSegment P j P :=
  ⟨j, rfl, Or.inl ⟨rfl, rfl⟩⟩

private lemma walk_vertices_append_eq {H : Hypergraph V} {u v w : V} (w₁ : H.Walk u v)
    (w₂ : H.Walk v w) : (w₁.append w₂).vertices = w₁.vertices ++ w₂.vertices.tail := by
  rw [Walk.vertices_append, ← List.cons_append, ← w₁.vertices_eq_cons_tail]

/-- Given a Berge path `Q : H.Walk v₀ v`, a step `m : Fin Q.length`, and `hv : v ∈ Q.edges[m]`,
reroutes `Q` by keeping `Q.take m`, stepping from `Q.getVert m` to `v` along `Q.edges[m]`, and
traversing `(walkDrop Q (m + 1) _).reverse` to `Q.getVert (m + 1)`. -/
private def rerouteAtStep {H : Hypergraph V} {v₀ v : V} (Q : H.Walk v₀ v) (hQ : Q.IsPath)
    (m : Fin Q.length)
    (hv : v ∈ Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt)) :
    H.Walk v₀ (Q.getVert (m.val + 1)) :=
  let e_m := Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt)
  have he_m : e_m ∈ E(H) := Q.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hu_m : Q.getVert m.val ∈ e_m := (walk_getVert_adj_getEdge Q m).1
  have hne_m : Q.getVert m.val ≠ v := by
    intro hEq
    have hm_lt : m.val < Q.vertices.length := by rw [Q.length_vertices]; omega
    have hL_lt : Q.length < Q.vertices.length := by rw [Q.length_vertices]; omega
    have hV : Q.vertices[m.val]'hm_lt = Q.vertices[Q.length]'hL_lt := by
      rw [walk_vertices_getElem_eq_getVert Q m.val hm_lt,
        walk_vertices_getElem_eq_getVert Q Q.length hL_lt, walk_getVert_length, hEq]
    have := (List.Nodup.getElem_inj_iff hQ.1).mp hV
    omega
  (Q.take m.val (Nat.le_of_lt m.isLt)).append
    (Walk.cons e_m he_m hu_m hv hne_m
      (walkDrop Q (m.val + 1) (Nat.succ_le_of_lt m.isLt)).reverse)

private lemma rerouteAtStep_vertices {H : Hypergraph V} {v₀ v : V} (Q : H.Walk v₀ v)
    (hQ : Q.IsPath) (m : Fin Q.length)
    (hv : v ∈ Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt)) :
    (rerouteAtStep Q hQ m hv).vertices =
      Q.vertices.take (m.val + 1) ++ (Q.vertices.drop (m.val + 1)).reverse := by
  simp [rerouteAtStep, walk_vertices_append_eq, Walk.vertices_take, Walk.vertices_cons,
    Walk.vertices_reverse, vertices_walkDrop]

private lemma rerouteAtStep_edges {H : Hypergraph V} {v₀ v : V} (Q : H.Walk v₀ v)
    (hQ : Q.IsPath) (m : Fin Q.length)
    (hv : v ∈ Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt)) :
    (rerouteAtStep Q hQ m hv).edges =
      Q.edges.take m.val ++
        (Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt) ::
          (Q.edges.drop (m.val + 1)).reverse) := by
  simp [rerouteAtStep, Walk.edges_append, Walk.edges_take, Walk.edges_cons, Walk.edges_reverse,
    edges_walkDrop]

private lemma rerouteAtStep_length {H : Hypergraph V} {v₀ v : V} (Q : H.Walk v₀ v)
    (hQ : Q.IsPath) (m : Fin Q.length)
    (hv : v ∈ Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt)) :
    (rerouteAtStep Q hQ m hv).length = Q.length := by
  simp only [rerouteAtStep, Walk.length_append, Walk.length_take, Walk.length_cons,
    Walk.length_reverse, length_walkDrop]
  omega

private lemma rerouteAtStep_mem_pathRearrangements {H : Hypergraph V} {v₀ v_l v : V}
    {P : H.Walk v₀ v_l} {Q : H.Walk v₀ v} (hQ : Q.IsPath)
    (hq : ⟨v, Q⟩ ∈ pathRearrangements P) (m : Fin Q.length)
    (hv : v ∈ Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt)) :
    ⟨Q.getVert (m.val + 1), rerouteAtStep Q hQ m hv⟩ ∈ pathRearrangements P := by
  obtain ⟨_, hvSet, heSet⟩ := mem_pathRearrangements_iff.mp hq
  have hvPerm : (rerouteAtStep Q hQ m hv).vertices.Perm Q.vertices := by
    rw [rerouteAtStep_vertices]
    exact ((List.Perm.refl _).append (List.reverse_perm _)).trans
      (by rw [List.take_append_drop])
  have hm_edges : m.val < Q.edges.length := by rw [Q.length_edges]; exact m.isLt
  have hePerm : (rerouteAtStep Q hQ m hv).edges.Perm Q.edges := by
    rw [rerouteAtStep_edges]
    refine ((List.Perm.refl _).append (List.Perm.cons _ (List.reverse_perm _))).trans ?_
    rw [← List.drop_eq_getElem_cons hm_edges, List.take_append_drop]
  rw [mem_pathRearrangements_iff]
  refine ⟨⟨hvPerm.nodup_iff.mpr hQ.1, hePerm.nodup_iff.mpr hQ.2⟩, ?_, ?_⟩
  · dsimp only; rw [← hvSet]; ext x; exact hvPerm.mem_iff
  · dsimp only; rw [← heSet]; ext e; exact hePerm.mem_iff

private lemma rerouteAtStep_preserves_segment {H : Hypergraph V} {v₀ v_l v : V}
    {P : H.Walk v₀ v_l} {Q : H.Walk v₀ v} (hQ : Q.IsPath) (m : Fin Q.length)
    (hv : v ∈ Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt))
    {t : Fin P.length} (htQ : HasUnorientedSegment P t Q)
    (hne_edge : P.edges[t.val]'(by rw [P.length_edges]; exact t.isLt) ≠
      Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt)) :
    HasUnorientedSegment P t (rerouteAtStep Q hQ m hv) := by
  obtain ⟨m', hm'_edge, hm'_verts⟩ := htQ
  have hm'_ne : m'.val ≠ m.val := by
    intro hEq
    apply hne_edge
    rw [← hm'_edge]
    congr 1
  let Q' := rerouteAtStep Q hQ m hv
  change HasUnorientedSegment P t Q'
  have hlenQ' : Q'.length = Q.length := rerouteAtStep_length Q hQ m hv
  have hvlenQ : Q.vertices.length = Q.length + 1 := Q.length_vertices
  have helenQ : Q.edges.length = Q.length := Q.length_edges
  rcases lt_trichotomy m'.val m.val with hlt | hEq | hgt
  · -- `m' < m`: step `m'` stays intact in `Q.take m`.
    have htake_vlen : (Q.vertices.take (m.val + 1)).length = m.val + 1 := by
      rw [List.length_take]; omega
    have hget_left : ∀ a, a < m.val + 1 → Q'.getVert a = Q.getVert a := fun a ha ↦ by
      rw [← walk_vertices_getElem_eq_getVert Q' a (by rw [Q'.length_vertices]; omega),
        ← walk_vertices_getElem_eq_getVert Q a (by omega)]
      simp only [Q', rerouteAtStep_vertices]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    refine ⟨⟨m'.val, by omega⟩, ?_, ?_⟩
    · have htake_len : (Q.edges.take m.val).length = m.val := by rw [List.length_take]; omega
      have h1 : Q'.edges[m'.val]'(by rw [Q'.length_edges]; omega) =
          Q.edges[m'.val]'(by omega) := by
        simp only [Q', rerouteAtStep_edges]
        rw [List.getElem_append_left (by omega), List.getElem_take]
      exact h1.trans hm'_edge
    · rw [hget_left m'.val (by omega), hget_left (m'.val + 1) (by omega)]
      exact hm'_verts
  · exact absurd hEq hm'_ne
  · -- `m < m'`: step `m'` appears reversed at index `k' := Q.length + m - m'` in `Q'`.
    let k' : ℕ := Q.length + m.val - m'.val
    have hk'_lt : k' < Q'.length := by omega
    have htake_vlen : (Q.vertices.take (m.val + 1)).length = m.val + 1 := by
      rw [List.length_take]; omega
    have hdrop_vlen : (Q.vertices.drop (m.val + 1)).length = Q.length - m.val := by
      rw [List.length_drop]; omega
    have hget_right : ∀ a, m.val + 1 ≤ a → a ≤ Q.length →
        Q'.getVert a = Q.getVert (Q.length + m.val + 1 - a) := fun a ha1 ha2 ↦ by
      rw [← walk_vertices_getElem_eq_getVert Q' a (by rw [Q'.length_vertices]; omega),
        ← walk_vertices_getElem_eq_getVert Q (Q.length + m.val + 1 - a) (by omega)]
      simp only [Q', rerouteAtStep_vertices]
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_reverse, htake_vlen, hdrop_vlen, List.getElem_drop]
      congr 1; omega
    refine ⟨⟨k', hk'_lt⟩, ?_, ?_⟩
    · have htake_len : (Q.edges.take m.val).length = m.val := by rw [List.length_take]; omega
      have hdrop_len : (Q.edges.drop (m.val + 1)).length = Q.length - (m.val + 1) := by
        rw [List.length_drop]; omega
      have h1 : Q'.edges[k']'(by rw [Q'.length_edges]; exact hk'_lt) =
          Q.edges[m'.val]'(by omega) := by
        simp only [Q', rerouteAtStep_edges]
        rw [List.getElem_append_right (by omega)]
        have hidx : k' - (Q.edges.take m.val).length = (k' - (m.val + 1)) + 1 := by omega
        simp only [hidx, List.getElem_cons_succ, List.getElem_reverse, hdrop_len,
          List.getElem_drop]
        congr 1; omega
      exact h1.trans hm'_edge
    · rw [hget_right k' (by omega) (by omega), hget_right (k' + 1) (by omega) (by omega),
        show Q.length + m.val + 1 - k' = m'.val + 1 by omega,
        show Q.length + m.val + 1 - (k' + 1) = m'.val by omega]
      rcases hm'_verts with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨hb, ha⟩

private lemma ncard_setOf_mem_vertices_of_isPath {H : Hypergraph V} {v₀ v_l : V}
    {P : H.Walk v₀ v_l} (hP : P.IsPath) :
    {x : V | x ∈ P.vertices}.ncard = P.length + 1 := by
  have hf_inj : Function.Injective (fun i : Fin P.vertices.length ↦ P.vertices[i.val]) :=
    fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hP.1).mp hij)
  rw [setOf_mem_list_eq_range, Set.ncard_range_of_injective hf_inj, Nat.card_fin,
    P.length_vertices]

/-- For every Berge path `P : H.Walk v₀ v_l`, there exists a nonempty subfamily
`F ⊆ pathRearrangements P` of rearrangements of `P` starting at `v₀` such that
`1 ≤ (terminalVerts F).ncard` and at most `2 * (terminalVerts F).ncard - 1` hyperedges of `P`
meet `terminalVerts F`. -/
theorem exists_pathRearrangement_subset_incEdges_le {H : Hypergraph V} {v₀ v_l : V}
    {P : H.Walk v₀ v_l} (hP : P.IsPath) :
    ∃ F : Set (Σ v : V, H.Walk v₀ v),
      F.Nonempty ∧
      F ⊆ pathRearrangements P ∧
      1 ≤ (terminalVerts F).ncard ∧
      (setIncEdges {e : Set V | e ∈ P.edges} (terminalVerts F)).ncard ≤
        2 * (terminalVerts F).ncard - 1 := by
  classical
  let l : ℕ := P.length
  let Valid : Set (Σ v : V, H.Walk v₀ v) → Prop := fun F ↦
    F ⊆ pathRearrangements P ∧ ⟨v_l, P⟩ ∈ F ∧
    ∀ j : Fin l, P.getVert j.val ∉ terminalVerts F → P.getVert (j.val + 1) ∉ terminalVerts F →
      ∀ q ∈ F, HasUnorientedSegment P j q.2
  have hValid_init : Valid {⟨v_l, P⟩} :=
    ⟨Set.singleton_subset_iff.mpr (self_mem_pathRearrangements hP), rfl,
      fun j _ _ _ hq ↦ hq ▸ hasUnorientedSegment_self P j⟩
  let S_card : Set ℕ := {c : ℕ | ∃ F, Valid F ∧ (terminalVerts F).ncard = c}
  have hS_ne : S_card.Nonempty := ⟨_, {⟨v_l, P⟩}, hValid_init, rfl⟩
  have hS_bdd : BddAbove S_card := ⟨l + 1, fun _ ⟨F, hVF, hc⟩ ↦ hc ▸
    (Set.ncard_le_ncard (terminalVerts_subset_vertices hVF.1)
      (finite_setOf_mem_list P.vertices)).trans_eq (ncard_setOf_mem_vertices_of_isPath hP)⟩
  obtain ⟨F, hVF, hF_max⟩ := Nat.sSup_mem hS_ne hS_bdd
  -- Claim 1: if neither endpoint of `e_j` lies in `terminalVerts F`, then `e_j` is disjoint
  -- from `terminalVerts F`.
  have hClaim1 : ∀ j : Fin l, P.getVert j.val ∉ terminalVerts F →
      P.getVert (j.val + 1) ∉ terminalVerts F →
      Disjoint (terminalVerts F) (P.edges[j.val]'(by rw [P.length_edges]; exact j.isLt)) := by
    intro j hj0 hj1
    rw [Set.disjoint_left]
    intro v hvT hve
    obtain ⟨Q, hQF⟩ := mem_terminalVerts_iff.mp hvT
    have hqP : ⟨v, Q⟩ ∈ pathRearrangements P := hVF.1 hQF
    have hQpath : Q.IsPath := (mem_pathRearrangements_iff.mp hqP).1
    obtain ⟨m, hm_edge, hm_verts⟩ := hVF.2.2 j hj0 hj1 ⟨v, Q⟩ hQF
    have hv_em : v ∈ Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt) := hm_edge ▸ hve
    let w : V := Q.getVert (m.val + 1)
    let Q' : H.Walk v₀ w := rerouteAtStep Q hQpath m hv_em
    have hw_notMem : w ∉ terminalVerts F := by
      change Q.getVert (m.val + 1) ∉ terminalVerts F
      rcases hm_verts with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hw.symm ▸ hj1
      · exact hw.symm ▸ hj0
    let F' : Set (Σ u : V, H.Walk v₀ u) := insert ⟨w, Q'⟩ F
    have hVF' : Valid F' := by
      refine ⟨Set.insert_subset (rerouteAtStep_mem_pathRearrangements hQpath hqP m hv_em) hVF.1,
        Set.mem_insert_of_mem _ hVF.2.1, fun t ht0 ht1 q' hq' ↦ ?_⟩
      rw [terminalVerts_insert, Set.mem_insert_iff, not_or] at ht0 ht1
      rcases Set.mem_insert_iff.mp hq' with rfl | hq'F
      · have htj : t ≠ j := fun hEq ↦ by
          subst hEq
          rcases hm_verts with ⟨_, hw⟩ | ⟨_, hw⟩
          · exact ht1.1 hw.symm
          · exact ht0.1 hw.symm
        have hne_edge : P.edges[t.val]'(by rw [P.length_edges]; exact t.isLt) ≠
            Q.edges[m.val]'(by rw [Q.length_edges]; exact m.isLt) := by
          rw [hm_edge]
          exact fun hEq ↦ htj (Fin.ext ((List.Nodup.getElem_inj_iff hP.2).mp hEq))
        exact rerouteAtStep_preserves_segment hQpath m hv_em
          (hVF.2.2 t ht0.2 ht1.2 ⟨v, Q⟩ hQF) hne_edge
      · exact hVF.2.2 t ht0.2 ht1.2 q' hq'F
    have hcard_F' : (terminalVerts F').ncard = (terminalVerts F).ncard + 1 := by
      rw [terminalVerts_insert, Set.ncard_insert_of_notMem hw_notMem (finite_terminalVerts hVF.1)]
    have hle_sup : (terminalVerts F').ncard ≤ sSup S_card := le_csSup hS_bdd ⟨F', hVF', rfl⟩
    omega
  -- Claim 2 and counting via index sets `I` and `J`.
  let I : Finset ℕ := (Finset.range (l + 1)).filter (fun i ↦ P.getVert i ∈ terminalVerts F)
  have hTF_fin : (terminalVerts F).Finite := finite_terminalVerts hVF.1
  have hI_card : I.card = (terminalVerts F).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hTF_fin]
    refine Finset.card_bij (fun i _ ↦ P.getVert i)
      (fun i hi ↦ hTF_fin.mem_toFinset.mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_) (fun v hv ↦ ?_)
    · have h1 : i₁ < P.vertices.length := by
        rw [P.length_vertices]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have h2 : i₂ < P.vertices.length := by
        rw [P.length_vertices]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      rw [← walk_vertices_getElem_eq_getVert P i₁ h1,
        ← walk_vertices_getElem_eq_getVert P i₂ h2] at hEq
      exact (List.Nodup.getElem_inj_iff hP.1).mp hEq
    · have hvT : v ∈ terminalVerts F := hTF_fin.mem_toFinset.mp hv
      obtain ⟨i, hi_lt, hi_eq⟩ :=
        List.mem_iff_getElem.mp (terminalVerts_subset_vertices hVF.1 hvT)
      have hi_get : P.getVert i = v :=
        (walk_vertices_getElem_eq_getVert P i hi_lt).symm.trans hi_eq
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (P.length_vertices ▸ hi_lt), hi_get.symm ▸ hvT⟩, hi_get⟩
  have hl_mem : l ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self l),
      (walk_getVert_length P).symm ▸ mem_terminalVerts_iff.mpr ⟨P, hVF.2.1⟩⟩
  have h1_le_I : 1 ≤ I.card := Finset.card_pos.mpr ⟨l, hl_mem⟩
  let J : Finset (Fin l) := Finset.univ.filter (fun j : Fin l ↦ j.val ∈ I ∨ j.val + 1 ∈ I)
  let edgeAt : Fin l → Set V := fun j ↦ P.edges[j.val]'(by rw [P.length_edges]; exact j.isLt)
  -- Claim 2: `setIncEdges {e | e ∈ P.edges} (terminalVerts F) = edgeAt '' J`.
  have hClaim2 :
      setIncEdges {e : Set V | e ∈ P.edges} (terminalVerts F) = edgeAt '' (J : Set (Fin l)) := by
    ext e
    simp only [mem_setIncEdges_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, J,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨heP, x, hxe, hxT⟩
      obtain ⟨j_nat, hj_lt, rfl⟩ := List.mem_iff_getElem.mp heP
      let j : Fin l := ⟨j_nat, by rwa [P.length_edges] at hj_lt⟩
      refine ⟨j, ?_, rfl⟩
      by_contra hnot
      rw [not_or] at hnot
      exact Set.disjoint_left.mp (hClaim1 j
        (fun h0 ↦ hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩))
        (fun h1 ↦ hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩))) hxT hxe
    · rintro ⟨j, hjI | hjI, rfl⟩
      · exact ⟨List.getElem_mem _, P.getVert j.val, (walk_getVert_adj_getEdge P j).1,
          (Finset.mem_filter.mp hjI).2⟩
      · exact ⟨List.getElem_mem _, P.getVert (j.val + 1), (walk_getVert_adj_getEdge P j).2.1,
          (Finset.mem_filter.mp hjI).2⟩
  have hJ_card : J.card ≤ 2 * I.card - 1 := by
    have hsub : J.map ⟨Fin.val, Fin.val_injective⟩ ⊆ I.erase l ∪ I.image (· - 1) := by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
      rcases (Finset.mem_filter.mp hj).2 with hj0 | hj1
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨Nat.ne_of_lt j.isLt, hj0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j.val + 1, hj1, rfl⟩)
    have h1 := (Finset.card_map ⟨Fin.val, Fin.val_injective⟩ (s := J)).symm.trans_le
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    have h2 : (I.erase l).card = I.card - 1 := Finset.card_erase_of_mem hl_mem
    have h3 : (I.image (· - 1)).card ≤ I.card := Finset.card_image_le
    omega
  refine ⟨F, ⟨⟨v_l, P⟩, hVF.2.1⟩, hVF.1, hI_card ▸ h1_le_I, ?_⟩
  rw [hClaim2, ← hI_card]
  exact (Set.ncard_image_le (Finset.finite_toSet J)).trans
    ((Set.ncard_coe_finset J).trans_le hJ_card)

/-- Real-cast corollary of `exists_pathRearrangement_subset_incEdges_le`. -/
theorem exists_pathRearrangement_subset_incEdges_le_real {H : Hypergraph V} {v₀ v_l : V}
    {P : H.Walk v₀ v_l} (hP : P.IsPath) :
    ∃ F : Set (Σ v : V, H.Walk v₀ v),
      F.Nonempty ∧
      F ⊆ pathRearrangements P ∧
      1 ≤ (terminalVerts F).ncard ∧
      ((setIncEdges {e : Set V | e ∈ P.edges} (terminalVerts F)).ncard : ℝ) ≤
        2 * ((terminalVerts F).ncard : ℝ) - 1 := by
  obtain ⟨F, hne, hsub, h1, hle⟩ := exists_pathRearrangement_subset_incEdges_le hP
  refine ⟨F, hne, hsub, h1, ?_⟩
  have hcast : ((2 * (terminalVerts F).ncard - 1 : ℕ) : ℝ) =
      2 * ((terminalVerts F).ncard : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hcast]
  exact_mod_cast hle

end PathRearrangement

/-! ### Real falling binomial coefficients and the Appendix weight inequality -/

section AppendixInequality

/-- The truncated real binomial coefficient `x(x - 1)...(x - m + 1) / m!` for `x ≥ m`, and `0`
for `x < m`. -/
noncomputable def realChoose (x : ℝ) (m : ℕ) : ℝ :=
  if x < (m : ℝ) then 0
  else (∏ i ∈ Finset.range m, (x - (i : ℝ))) / (m.factorial : ℝ)

lemma realChoose_def (x : ℝ) (m : ℕ) :
    realChoose x m =
      if x < (m : ℝ) then 0
      else (∏ i ∈ Finset.range m, (x - (i : ℝ))) / (m.factorial : ℝ) := by rfl

theorem realChoose_of_lt {x : ℝ} {m : ℕ} (hx : x < (m : ℝ)) :
    realChoose x m = 0 := by
  simp [realChoose_def, hx]

theorem realChoose_of_ge {x : ℝ} {m : ℕ} (hx : (m : ℝ) ≤ x) :
    realChoose x m = (∏ i ∈ Finset.range m, (x - (i : ℝ))) / (m.factorial : ℝ) := by
  rw [realChoose_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hx)]

theorem realChoose_nonneg (x : ℝ) (m : ℕ) : 0 ≤ realChoose x m := by
  rcases lt_or_ge x (m : ℝ) with hx | hx
  · rw [realChoose_of_lt hx]
  · rw [realChoose_of_ge hx]
    refine div_nonneg (Finset.prod_nonneg fun i hi ↦ ?_) (Nat.cast_nonneg _)
    have hi' : (i : ℝ) < (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    linarith

private lemma prod_range_sub_eq_descFactorial (n : ℕ) :
    ∀ {m : ℕ}, m ≤ n →
      (∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ))) = (n.descFactorial m : ℝ)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [Finset.prod_range_succ, prod_range_sub_eq_descFactorial n (Nat.le_of_succ_le hm),
      Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le hm), mul_comm]

/-- On natural numbers `n`, `realChoose (n : ℝ) m` coincides with `(n.choose m : ℝ)`. -/
@[simp]
theorem realChoose_natCast (n m : ℕ) : realChoose (n : ℝ) m = (n.choose m : ℝ) := by
  rcases lt_or_ge n m with hlt | hge
  · rw [realChoose_of_lt (by exact_mod_cast hlt), Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · rw [realChoose_of_ge (by exact_mod_cast hge), prod_range_sub_eq_descFactorial n hge,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- `realChoose · m` is monotone on `ℝ` for every `m : ℕ`. -/
theorem realChoose_mono_left {x y : ℝ} (m : ℕ) (hxy : x ≤ y) :
    realChoose x m ≤ realChoose y m := by
  rcases lt_or_ge x (m : ℝ) with hx | hx
  · rw [realChoose_of_lt hx]
    exact realChoose_nonneg y m
  · rw [realChoose_of_ge hx, realChoose_of_ge (hx.trans hxy)]
    refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ ?_))
      (Nat.cast_nonneg _)
    · have hi' : (i : ℝ) < (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      linarith
    · linarith

private lemma three_mul_succ_le_centralBinom {m : ℕ} (hm : 3 ≤ m) :
    3 * (m + 1) ≤ (2 * m).choose m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1) := by
      have h := Nat.add_one_mul_choose_eq (2 * k + 1) k
      have h2 : (2 * k + 1 + 1) * (2 * k + 1).choose k =
          2 * (2 * k + 1).choose k * (k + 1) := by ring
      rw [h2] at h
      have h3 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h3] at h
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h
    have hmono : (2 * k).choose k ≤ (2 * k + 1).choose k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.choose_succ_succ (2 * (j + 1)) j]
      exact Nat.le_add_left _ _
    omega

private lemma prod_odd_shift_sub_le :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {X : ℝ}, 2 * (d : ℝ) ≤ X →
      (∏ i ∈ Finset.range d, (X + 1 - 2 * (i : ℝ))) -
        (∏ i ∈ Finset.range d, (X - 2 * (i : ℝ))) ≤
      (d : ℝ) * ∏ t ∈ Finset.range (d - 1), (X - (t : ℝ)) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => intro X _; simp
  | succ m hm ih =>
    intro X hX
    have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hXm : 2 * (m : ℝ) ≤ X := by linarith
    let P₁ : ℝ := ∏ i ∈ Finset.range m, (X + 1 - 2 * (i : ℝ))
    let P₀ : ℝ := ∏ i ∈ Finset.range m, (X - 2 * (i : ℝ))
    let Q₀ : ℝ := ∏ t ∈ Finset.range (m - 1), (X - (t : ℝ))
    let Q₁ : ℝ := ∏ t ∈ Finset.range m, (X - (t : ℝ))
    change (∏ i ∈ Finset.range (m + 1), (X + 1 - 2 * (i : ℝ))) -
        (∏ i ∈ Finset.range (m + 1), (X - 2 * (i : ℝ))) ≤ ((m + 1 : ℕ) : ℝ) * Q₁
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    change P₁ * (X + 1 - 2 * (m : ℝ)) - P₀ * (X - 2 * (m : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) * Q₁
    have hsplit : P₁ * (X + 1 - 2 * (m : ℝ)) - P₀ * (X - 2 * (m : ℝ)) =
        (P₁ - P₀) * (X + 1 - 2 * (m : ℝ)) + P₀ := by ring
    have hfactor_le : X + 1 - 2 * (m : ℝ) ≤ X - ((m - 1 : ℕ) : ℝ) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hQ₀_nonneg : 0 ≤ Q₀ := Finset.prod_nonneg fun t ht ↦ by
      have : (t : ℝ) < (m : ℝ) := by
        have := Finset.mem_range.mp ht; exact_mod_cast (by omega : t < m)
      linarith
    have hQ_join : Q₀ * (X - ((m - 1 : ℕ) : ℝ)) = Q₁ := by
      dsimp only [Q₀, Q₁]
      conv_rhs => rw [← Nat.sub_add_cancel hm, Finset.prod_range_succ]
    have hterm1 : (P₁ - P₀) * (X + 1 - 2 * (m : ℝ)) ≤ (m : ℝ) * Q₁ := by
      calc (P₁ - P₀) * (X + 1 - 2 * (m : ℝ))
        _ ≤ ((m : ℝ) * Q₀) * (X + 1 - 2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (ih hXm) (by linarith)
        _ ≤ ((m : ℝ) * Q₀) * (X - ((m - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hfactor_le (mul_nonneg (Nat.cast_nonneg m) hQ₀_nonneg)
        _ = (m : ℝ) * Q₁ := by rw [mul_assoc, hQ_join]
    have hterm2 : P₀ ≤ Q₁ := Finset.prod_le_prod₀
      (fun i hi ↦ by
        have : (i : ℝ) < (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
        linarith)
      (fun i _ ↦ by have := Nat.cast_nonneg (α := ℝ) i; linarith)
    rw [hsplit, hm_cast]
    linarith

private lemma appendix_diff_step_ge {r n : ℕ} (hr : 4 ≤ r) (hn : 2 * (r - 1) ≤ n) :
    edgeWeightFn r n - realChoose ((n : ℝ) / 2) (r - 1) ≤
      edgeWeightFn r (n + 1) - realChoose (((n + 1 : ℕ) : ℝ) / 2) (r - 1) := by
  suffices h1 :
      realChoose (((n + 1 : ℕ) : ℝ) / 2) (r - 1) - realChoose ((n : ℝ) / 2) (r - 1) ≤
        edgeWeightFn r (n + 1) - edgeWeightFn r n by linarith
  have hn_cast : 2 * ((r - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_half : ((r - 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by linarith
  have hn1_half : ((r - 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
    have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    linarith
  rw [realChoose_of_ge hn1_half, realChoose_of_ge hn_half,
    edgeWeightFn_of_ge (by omega) (by omega), edgeWeightFn_of_ge (by omega) (by omega)]
  have hchoose_diff :
      (((n + 1).choose (r - 1) : ℕ) : ℝ) / (r : ℝ) -
        ((n.choose (r - 1) : ℕ) : ℝ) / (r : ℝ) =
      ((n.choose (r - 2) : ℕ) : ℝ) / (r : ℝ) := by
    rw [show r - 1 = (r - 2) + 1 by omega, Nat.choose_succ_succ n (r - 2), Nat.cast_add]
    ring
  rw [hchoose_diff]
  let A : ℝ := ∏ i ∈ Finset.range (r - 1), ((n : ℝ) + 1 - 2 * (i : ℝ))
  let B : ℝ := ∏ i ∈ Finset.range (r - 1), ((n : ℝ) - 2 * (i : ℝ))
  let C : ℝ := ∏ t ∈ Finset.range (r - 2), ((n : ℝ) - (t : ℝ))
  have hprod1 :
      (∏ i ∈ Finset.range (r - 1), (((n + 1 : ℕ) : ℝ) / 2 - (i : ℝ))) = A / (2 : ℝ) ^ (r - 1) := by
    trans (∏ i ∈ Finset.range (r - 1), (((n : ℝ) + 1 - 2 * (i : ℝ)) / 2))
    · refine Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hprod0 :
      (∏ i ∈ Finset.range (r - 1), ((n : ℝ) / 2 - (i : ℝ))) = B / (2 : ℝ) ^ (r - 1) := by
    trans (∏ i ∈ Finset.range (r - 1), (((n : ℝ) - 2 * (i : ℝ)) / 2))
    · exact Finset.prod_congr rfl fun _ _ ↦ by ring
    · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod1, hprod0]
  have hbound : A - B ≤ ((r - 1 : ℕ) : ℝ) * C := by
    simpa [A, B, C, show r - 1 - 1 = r - 2 by omega] using
      prod_odd_shift_sub_le (d := r - 1) (by omega) (X := (n : ℝ)) hn_cast
  have hC : C = ((r - 2).factorial : ℝ) * ((n.choose (r - 2) : ℕ) : ℝ) := by
    dsimp only [C]
    rw [prod_range_sub_eq_descFactorial n (by omega),
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : ((r - 1).factorial : ℝ) = ((r - 1 : ℕ) : ℝ) * ((r - 2).factorial : ℝ) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [show ((r - 2 + 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) by congr 1; omega]
  have hfac1_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : r - 1 ≠ 0)
  have hfac_ne : ((r - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlhs_le :
      (A / (2 : ℝ) ^ (r - 1)) / ((r - 1).factorial : ℝ) -
        (B / (2 : ℝ) ^ (r - 1)) / ((r - 1).factorial : ℝ) ≤
      ((n.choose (r - 2) : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) := by
    calc (A / (2 : ℝ) ^ (r - 1)) / ((r - 1).factorial : ℝ) -
          (B / (2 : ℝ) ^ (r - 1)) / ((r - 1).factorial : ℝ)
      _ = (A - B) / ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)) := by ring
      _ ≤ (((r - 1 : ℕ) : ℝ) * C) / ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_right hbound (by positivity)
      _ = ((n.choose (r - 2) : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) := by
          rw [hC, hfac]; field_simp [hr1_ne, hfac_ne]
  have hr_pow : (r : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
    have hlt := Nat.lt_two_pow_self (n := r - 1)
    exact_mod_cast (by omega : r ≤ 2 ^ (r - 1))
  exact hlhs_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hr_pow)

/-- If `(4 ≤ r ∧ r + 1 ≤ k)` or `(r = 3 ∧ 6 ≤ k)`, then
`realChoose (k / 2) (r - 1) ≤ edgeWeightFn r k - 2`. -/
theorem appendix_edgeWeightFn_sub_two_ge {r k : ℕ}
    (h : (4 ≤ r ∧ r + 1 ≤ k) ∨ (r = 3 ∧ 6 ≤ k)) :
    realChoose ((k : ℝ) / 2) (r - 1) ≤ edgeWeightFn r k - 2 := by
  rcases h with ⟨hr, hk⟩ | ⟨rfl, hk⟩
  · rcases lt_or_ge k (2 * (r - 1)) with hk_lt | hk_ge
    · -- Case 1: `k / 2 < r - 1`, so `realChoose (k / 2) (r - 1) = 0`.
      have hlt_real : (k : ℝ) / 2 < ((r - 1 : ℕ) : ℝ) := by
        have : (k : ℝ) < 2 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hk_lt
        linarith
      rw [realChoose_of_lt hlt_real]
      have hmono : edgeWeightFn r (r + 1) ≤ edgeWeightFn r k :=
        edgeWeightFn_mono (by omega) (by omega) hk
      have hr1 : edgeWeightFn r (r + 1) = ((r : ℝ) + 1) / 2 := by
        rw [edgeWeightFn_of_ge (by omega) (by omega)]
        have hsymm : (r + 1).choose (r - 1) = (r + 1).choose 2 := by
          rw [← Nat.choose_symm (by omega : r - 1 ≤ r + 1)]
          congr 1
          omega
        rw [hsymm, ← realChoose_natCast (r + 1) 2,
          realChoose_of_ge (by exact_mod_cast (by omega : 2 ≤ r + 1))]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
          sub_zero, Nat.cast_one, Nat.factorial]
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hr_ne]
        ring
      have hr_real : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    · -- Case 2: `k ≥ 2 * (r - 1)`, proved by induction from `2 * (r - 1)`.
      clear hk
      suffices hdiff : 2 ≤ edgeWeightFn r k - realChoose ((k : ℝ) / 2) (r - 1) by linarith
      induction k, hk_ge using Nat.le_induction with
      | base =>
        let m : ℕ := r - 1
        have hm3 : 3 ≤ m := by omega
        have hr_eq : r = m + 1 := by omega
        have hhalf : (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) := by push_cast; ring
        change 2 ≤ edgeWeightFn r (2 * m) - realChoose (((2 * m : ℕ) : ℝ) / 2) m
        rw [hhalf, realChoose_natCast m m, Nat.choose_self, Nat.cast_one,
          edgeWeightFn_of_ge (by omega) (by omega)]
        have hcb : (3 * (m + 1) : ℝ) ≤ (((2 * m).choose m : ℕ) : ℝ) := by
          exact_mod_cast three_mul_succ_le_centralBinom hm3
        have hr_cast : (r : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [hr_eq]
        rw [show r - 1 = m from rfl, hr_cast]
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have h3 : (3 : ℝ) ≤ (((2 * m).choose m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hm1_pos]
          push_cast at hcb ⊢
          linarith
        linarith
      | succ n hn ih =>
        exact ih.trans (appendix_diff_step_ge hr hn)
  · -- `r = 3 ∧ 6 ≤ k`: exact quadratic identity `((k + 8) * (k - 6)) / 24 ≥ 0`.
    have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : ((2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hk2_half : ((2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by push_cast; linarith
    rw [show (3 - 1 : ℕ) = 2 from rfl, edgeWeightFn_of_ge (by omega) (by omega),
      show (3 - 1 : ℕ) = 2 from rfl, ← realChoose_natCast k 2,
      realChoose_of_ge hk2_half, realChoose_of_ge hk2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
      Nat.cast_one, Nat.factorial]
    push_cast
    nlinarith

/-- If `(4 ≤ r ∧ r + 1 ≤ k)` or `(r = 3 ∧ 6 ≤ k)` and `edgeWeightFn r k - 2 < m.choose (r - 1)`,
then `(k : ℝ) / 2 < (m : ℝ)`. -/
theorem half_lt_of_edgeWeightFn_sub_two_lt_choose {r k m : ℕ}
    (h : (4 ≤ r ∧ r + 1 ≤ k) ∨ (r = 3 ∧ 6 ≤ k))
    (hlt : edgeWeightFn r k - 2 < ((m.choose (r - 1) : ℕ) : ℝ)) :
    (k : ℝ) / 2 < (m : ℝ) := by
  by_contra hge
  have hle : (m : ℝ) ≤ (k : ℝ) / 2 := le_of_not_gt hge
  have h1 : ((m.choose (r - 1) : ℕ) : ℝ) ≤ realChoose ((k : ℝ) / 2) (r - 1) := by
    rw [← realChoose_natCast m (r - 1)]
    exact realChoose_mono_left (r - 1) hle
  have h2 := appendix_edgeWeightFn_sub_two_ge h
  linarith

end AppendixInequality

end Papers.arxiv_2404_00873
