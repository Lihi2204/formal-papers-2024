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

/-!
# Berge Cycle Structural Lemmas and Terminal-Edge Reroutings

This module formalizes the structural lemmas on Berge cycles and terminal-edge reroutings on
longest Berge paths from Section 3 of Kai Zhao and Xiao-Dong Zhang, *Localized version of
hypergraph Erdős-Gallai Theorem* (`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.vertexSet_eq_of_bergeCycle_succ`,
  `Papers.arxiv_2404_00873.edgeBergePathWeight_eq_of_bergeCycle_succ`,
  `Papers.arxiv_2404_00873.vertexSet_eq_and_edgeBergePathWeight_eq_of_bergeCycle_succ`: in a
  finite connected hypergraph whose longest Berge path has length $k$, any Berge cycle $C$ of
  length $k + 1$ spans $V(\mathcal{H}) = V(C)$ (`|\mathcal{H}| = k + 1`) and forces
  $p_{\mathcal{H}}(e) = k$ for every hyperedge $e \in E(\mathcal{H})$ of size at least $2$.
- `Papers.arxiv_2404_00873.isCompleteUniform_of_bergeCycle_succ`: a finite connected $r$-uniform
  hypergraph with longest Berge path length $r$ and a Berge cycle of length $r + 1$ is complete of
  order $r + 1$.
- `Papers.arxiv_2404_00873.isCompleteUniform_of_incEdges_start_sdiff_nonempty`: if a longest
  Berge path $P$ of length $r$ has an incident edge at its start vertex outside $E(P)$, then
  $\mathcal{H}$ is complete $r$-uniform of order $r + 1$.
- `Papers.arxiv_2404_00873.isCompleteUniform_or_edgeSet_eq_of_bergeCycle_ge`,
  `Papers.arxiv_2404_00873.bergeCycle_length_eq_r_not_complete_counterexample`: sharp dichotomy
  when $\mathcal{H}$ contains a Berge cycle of length at least $r$, together with the explicit
  $4$-vertex $3$-uniform $3$-edge counterexample when $E(\mathcal{H}) = E(C)$.

## Source correspondence

- `main.tex`, Section 3, Lemma 3.2 (`\label{le4}`, L266–275):
  `vertexSet_eq_of_bergeCycle_succ`, `edgeBergePathWeight_eq_of_bergeCycle_succ`,
  `vertexSet_eq_and_edgeBergePathWeight_eq_of_bergeCycle_succ`.
- `main.tex`, Section 3, Corollary 3.3 (`\label{le5}`, L277–282):
  `isCompleteUniform_of_bergeCycle_succ`.
- `main.tex`, Section 3, Corollary 3.4 (`\label{l5c1}`, L284–290):
  `isCompleteUniform_of_incEdges_start_sdiff_nonempty`.
- `main.tex`, Section 3, Corollary 3.5 (`\label{l5c2}`, L292–299):
  `isCompleteUniform_or_edgeSet_eq_of_bergeCycle_ge` and
  `bergeCycle_length_eq_r_not_complete_counterexample`.

## Formalization Notes

In `arXiv:2404.00873v1` Section 3, Corollary 3.5 (`\label{l5c2}`, L292–299), when the Berge cycle
$C$ has length $r$ and $E(\mathcal{H}) = E(C)$ (with $|V(\mathcal{H})| \ge r + 1$ covered by the
$r$ cycle edges), no hyperedge outside $E(C)$ exists to trigger Corollary 3.4: for example, on
`Fin 4` with $r = 3$, the $3$-uniform hypergraph with hyperedges $\{0, 1, 3\}$, $\{1, 2, 3\}$, and
$\{2, 0, 3\}$ is connected, has longest Berge path length $3$, and contains a Berge $3$-cycle, yet
has $3 < \binom{4}{3} = 4$ edges (`bergeCycle_length_eq_r_not_complete_counterexample`). The sharp
repaired statement `isCompleteUniform_or_edgeSet_eq_of_bergeCycle_ge` records both outcomes:
either $\mathcal{H}$ is complete of order $r + 1$, or $E(\mathcal{H}) = E(C)$ of size $r$ with
$|\mathcal{H}| \ge r + 1$ and $p_{\mathcal{H}}(e) = r$ for every $e \in E(\mathcal{H})$.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

/-! ### Cycle rotation and list-slice helpers -/

section CycleHelpers

variable {V : Type*}

private lemma list_eq_zero_cons_drop_one {α : Type*} :
    ∀ (xs : List α) (h : 0 < xs.length), xs = xs[0] :: xs.drop 1
  | [], h => by simp at h
  | _ :: _, _ => rfl

private lemma list_drop_pred_eq_singleton {α : Type*} :
    ∀ (xs : List α) (n : ℕ) (hn : n + 1 = xs.length), xs.drop n = [xs[n]'(by omega)]
  | [], _, hn => by simp at hn
  | [_], 0, _ => rfl
  | _ :: _ :: _, 0, hn => by simp at hn
  | _ :: xs, n + 1, hn => list_drop_pred_eq_singleton xs n (by simp at hn; omega)

private lemma list_split_one {α : Type*} :
    ∀ (xs : List α) (m : ℕ) (hm : m < xs.length), xs = xs.take m ++ xs[m] :: xs.drop (m + 1)
  | [], _, hm => by simp at hm
  | _ :: _, 0, _ => rfl
  | a :: xs, m + 1, hm => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (a :: ·) (list_split_one xs m (Nat.lt_of_succ_lt_succ hm))

private lemma list_split_two {α : Type*} (xs : List α) {m : ℕ} (hm : 1 ≤ m)
    (hlt : m < xs.length) :
    xs = xs[0]'(by omega) :: (xs.take m).drop 1 ++ xs[m] :: xs.drop (m + 1) := by
  have h1 := list_eq_zero_cons_drop_one (xs.take m) (by rw [List.length_take]; omega)
  rw [List.getElem_take] at h1
  have h2 := list_split_one xs m hlt
  rw [h1] at h2
  simpa using h2

private lemma cons_drop_tail_eq {α : Type*} (a : α) (l : List α) :
    ∀ i : ℕ, ((a :: l).drop i).tail = l.drop i
  | 0 => rfl
  | i + 1 => by simp [List.tail_drop]

private lemma two_le_of_isUniform_of_walk_length_pos {H : Hypergraph V} {r : ℕ}
    (hu : H.IsUniform r) {u v : V} (w : H.Walk u v) (hw : 1 ≤ w.length) : 2 ≤ r := by
  have h0 : 0 < w.edges.length := by rw [w.length_edges]; omega
  have he : w.edges[0] ∈ E(H) := w.mem_edgeSet_of_mem_edges (List.getElem_mem h0)
  obtain ⟨h0m, h1m, hne⟩ := walk_getVert_adj_getEdge w ⟨0, by omega⟩
  have hsub : ({w.getVert 0, w.getVert 1} : Set V) ⊆ w.edges[0] := by
    intro x hx; rcases hx with rfl | rfl <;> assumption
  calc 2 = ({w.getVert 0, w.getVert 1} : Set V).ncard := (Set.ncard_pair hne).symm
    _ ≤ (w.edges[0]).ncard := Set.ncard_le_ncard hsub (hu.finite_of_mem he)
    _ = r := hu.ncard_eq he

private lemma walk_vertices_append_eq {H : Hypergraph V} {u v w : V}
    (w₁ : H.Walk u v) (w₂ : H.Walk v w) :
    (w₁.append w₂).vertices = w₁.vertices ++ w₂.vertices.tail := by
  rw [Walk.vertices_append, ← List.cons_append, ← w₁.vertices_eq_cons_tail]

private lemma walk_tail_getElem_eq_getVert :
    ∀ {H : Hypergraph V} {u v : V} (w : H.Walk u v) (m : ℕ)
      (_hm : m < w.vertices.tail.length), w.vertices.tail[m] = w.getVert (m + 1)
  | _, _, _, Walk.nil _, _, hm => by simp at hm
  | _, _, _, Walk.cons _ _ _ _ _ p, m, hm => by
    simp only [Walk.vertices_cons, List.tail_cons, Walk.getVert_cons_succ] at hm ⊢
    exact walk_vertices_getElem_eq_getVert p m hm

private lemma isPath_getVert_ne {H : Hypergraph V} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length) (hab : a ≠ b) :
    w.getVert a ≠ w.getVert b := by
  have ha' : a < w.vertices.length := by rw [w.length_vertices]; omega
  have hb' : b < w.vertices.length := by rw [w.length_vertices]; omega
  rw [← walk_vertices_getElem_eq_getVert w a ha', ← walk_vertices_getElem_eq_getVert w b hb']
  exact fun h ↦ hab ((List.Nodup.getElem_inj_iff hw.1).mp h)

private lemma isCycle_close_isPath {H : Hypergraph V} {a b : V} {q : H.Walk a b}
    (hq : q.IsPath) (hqlen : 1 ≤ q.length) {f : Set V} (hf : f ∈ E(H))
    (hb : b ∈ f) (ha : a ∈ f) (hf_not : f ∉ q.edges) :
    ∃ c : H.Walk b b, c.IsCycle ∧ c.length = q.length + 1 := by
  have hba : b ≠ a := by
    have hneq := isPath_getVert_ne hq (Nat.zero_le _) le_rfl (by omega)
    simpa [Walk.getVert_zero, walk_getVert_length] using hneq.symm
  refine ⟨Walk.cons f hf hb ha hba q, ?_, Walk.length_cons _ _ _ _ _ _⟩
  rw [Walk.isCycle_iff, Walk.length_cons, Walk.vertices_cons, List.tail_cons, Walk.edges_cons]
  exact ⟨by omega, hq.1, List.nodup_cons.mpr ⟨hf_not, hq.2⟩⟩

private def rotateCycle {H : Hypergraph V} {v₀ : V} (c : H.Walk v₀ v₀) (i : ℕ)
    (hi : i ≤ c.length) : H.Walk (c.getVert i) (c.getVert i) :=
  (walkDrop c i hi).append (c.take i hi)

private lemma rotateCycle_length {H : Hypergraph V} {v₀ : V} (c : H.Walk v₀ v₀) (i : ℕ)
    (hi : i ≤ c.length) : (rotateCycle c i hi).length = c.length := by
  simp only [rotateCycle, Walk.length_append, length_walkDrop, Walk.length_take]; omega

private lemma rotateCycle_edges {H : Hypergraph V} {v₀ : V} (c : H.Walk v₀ v₀) (i : ℕ)
    (hi : i ≤ c.length) : (rotateCycle c i hi).edges = c.edges.drop i ++ c.edges.take i := by
  simp [rotateCycle, Walk.edges_append, edges_walkDrop, Walk.edges_take]

private lemma rotateCycle_edges_perm {H : Hypergraph V} {v₀ : V} (c : H.Walk v₀ v₀) (i : ℕ)
    (hi : i ≤ c.length) : (rotateCycle c i hi).edges.Perm c.edges := by
  rw [rotateCycle_edges]
  exact List.perm_append_comm.trans (by rw [List.take_append_drop])

private lemma rotateCycle_vertices_tail_perm {H : Hypergraph V} {v₀ : V} (c : H.Walk v₀ v₀)
    (i : ℕ) (hi : i ≤ c.length) :
    (rotateCycle c i hi).vertices.tail.Perm c.vertices.tail := by
  have htail : (rotateCycle c i hi).vertices.tail =
      c.vertices.tail.drop i ++ c.vertices.tail.take i := by
    rw [rotateCycle, Walk.vertices_tail_append, vertices_walkDrop, Walk.vertices_take]
    conv_lhs => rw [c.vertices_eq_cons_tail]
    rw [cons_drop_tail_eq, List.take_succ_cons, List.tail_cons]
  rw [htail]
  exact List.perm_append_comm.trans (by rw [List.take_append_drop])

private lemma isCycle_mem_vertices_iff_mem_tail {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) {x : V} : x ∈ c.vertices ↔ x ∈ c.vertices.tail := by
  conv_lhs => rw [c.vertices_eq_cons_tail]
  simp only [List.mem_cons, or_iff_right_iff_imp]
  rintro rfl
  have hlen : c.length - 1 < c.vertices.tail.length := by
    rw [List.length_tail, c.length_vertices]; have := hc.1; omega
  have hget := walk_tail_getElem_eq_getVert c (c.length - 1) hlen
  have hsub : c.length - 1 + 1 = c.length := by have := hc.1; omega
  rw [hsub, walk_getVert_length] at hget
  exact List.mem_iff_getElem.mpr ⟨c.length - 1, hlen, hget⟩

private lemma rotateCycle_isCycle {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) (i : ℕ) (hi : i ≤ c.length) : (rotateCycle c i hi).IsCycle := by
  rw [Walk.isCycle_iff, rotateCycle_length]
  exact ⟨hc.1, (rotateCycle_vertices_tail_perm c i hi).nodup_iff.mpr hc.2.1,
    (rotateCycle_edges_perm c i hi).nodup_iff.mpr hc.2.2⟩

private lemma rotateCycle_mem_vertices_iff {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) (i : ℕ) (hi : i ≤ c.length) {x : V} :
    x ∈ (rotateCycle c i hi).vertices ↔ x ∈ c.vertices := by
  rw [isCycle_mem_vertices_iff_mem_tail (rotateCycle_isCycle hc i hi),
    isCycle_mem_vertices_iff_mem_tail hc]
  exact (rotateCycle_vertices_tail_perm c i hi).mem_iff

private lemma rotateCycle_firstEdge {H : Hypergraph V} {v₀ : V} (c : H.Walk v₀ v₀) (i : ℕ)
    (hi : i < c.length) :
    (rotateCycle c i hi.le).edges[0]'(by rw [Walk.length_edges, rotateCycle_length]; omega) =
      c.edges[i]'(by rw [c.length_edges]; exact hi) := by
  have hd : 0 < (c.edges.drop i).length := by rw [List.length_drop, c.length_edges]; omega
  simp only [rotateCycle_edges, List.getElem_append_left hd, List.getElem_drop, Nat.add_zero]

private lemma isCycle_vertices_finite_and_ncard {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) :
    {x : V | x ∈ c.vertices}.Finite ∧ {x : V | x ∈ c.vertices}.ncard = c.length := by
  classical
  have hset : {x : V | x ∈ c.vertices} = (c.vertices.tail.toFinset : Set V) := by
    ext x; simp [isCycle_mem_vertices_iff_mem_tail hc]
  rw [hset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.2.1, List.length_tail,
    c.length_vertices]
  omega

private lemma isCycle_exists_getVert_lt {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.vertices) :
    ∃ i < c.length, c.getVert i = x := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [walk_vertices_getElem_eq_getVert c m hm]
  rw [c.length_vertices] at hm
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
  · exact ⟨0, by have := hc.1; omega, by simp [Walk.getVert_zero, walk_getVert_length]⟩
  · exact ⟨m, hlt, rfl⟩

private lemma isCycle_take_pred_vertices_perm {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) :
    (c.take (c.length - 1) (Nat.sub_le _ _)).vertices.Perm c.vertices.tail := by
  have hc2 := hc.1
  rw [Walk.vertices_take]
  conv_lhs => rw [c.vertices_eq_cons_tail, List.take_succ_cons]
  have hdrop := list_drop_pred_eq_singleton c.vertices.tail (c.length - 1)
    (by rw [List.length_tail, c.length_vertices]; omega)
  have hlast : c.vertices.tail[c.length - 1]'(by
      rw [List.length_tail, c.length_vertices]; omega) = v₀ := by
    rw [walk_tail_getElem_eq_getVert]
    have hs : c.length - 1 + 1 = c.length := by omega
    rw [hs, walk_getVert_length]
  rw [hlast] at hdrop
  conv_rhs => rw [← List.take_append_drop (c.length - 1) c.vertices.tail, hdrop]
  simpa using List.perm_append_comm (l₁ := [v₀])

private lemma isPath_take_pred_of_isCycle {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) : (c.take (c.length - 1) (Nat.sub_le _ _)).IsPath := by
  rw [Walk.isPath_iff, Walk.edges_take]
  exact ⟨(isCycle_take_pred_vertices_perm hc).nodup_iff.mpr hc.2.1, hc.2.2.take⟩

private lemma isPath_walkDrop_one_of_isCycle {H : Hypergraph V} {v₀ : V} {c : H.Walk v₀ v₀}
    (hc : c.IsCycle) : (walkDrop c 1 (by have := hc.1; omega)).IsPath := by
  rw [Walk.isPath_iff, vertices_walkDrop, edges_walkDrop]
  have hv : c.vertices.drop 1 = c.vertices.tail := by simp
  rw [hv]
  exact ⟨hc.2.1, hc.2.2.drop⟩

private lemma firstEdge_notMem_walkDrop_one_of_isCycle {H : Hypergraph V} {v₀ : V}
    {c : H.Walk v₀ v₀} (hc : c.IsCycle) :
    c.edges[0]'(by rw [c.length_edges]; have := hc.1; omega) ∉
      (walkDrop c 1 (by have := hc.1; omega)).edges := by
  rw [edges_walkDrop]
  have hnd := hc.2.2
  rw [list_eq_zero_cons_drop_one c.edges (by rw [c.length_edges]; have := hc.1; omega),
    List.nodup_cons] at hnd
  exact hnd.1

private lemma exists_isPath_of_mem_cycle_edge_sdiff {H : Hypergraph V} {v₀ : V}
    {c : H.Walk v₀ v₀} (hc : c.IsCycle) {e : Set V} (he : e ∈ c.edges) {x : V}
    (hxe : x ∈ e) (hx_not : x ∉ c.vertices) :
    ∃ (z : V) (w : H.Walk x z), w.IsPath ∧ w.length = c.length ∧
      (∀ y ∈ w.vertices, y = x ∨ y ∈ c.vertices) ∧ ∀ f ∈ w.edges, f ∈ c.edges := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hic : i < c.length := by rwa [c.length_edges] at hi
  let c' := rotateCycle c i hic.le
  have hc' : c'.IsCycle := rotateCycle_isCycle hc i hic.le
  have he0 : c'.edges[0]'(by rw [c'.length_edges, rotateCycle_length]; omega) = c.edges[i] :=
    rotateCycle_firstEdge c i hic
  have h1_mem : c'.getVert 1 ∈ c.edges[i] := by
    simpa [he0] using (walk_getVert_adj_getEdge c' ⟨0, by
      rw [rotateCycle_length]; have := hc.1; omega⟩).2.1
  let q := walkDrop c' 1 (by rw [rotateCycle_length]; have := hc.1; omega)
  have hq : q.IsPath := isPath_walkDrop_one_of_isCycle hc'
  have hx_not_q : x ∉ q.vertices := by
    rw [vertices_walkDrop]
    exact fun hm ↦ hx_not
      ((rotateCycle_mem_vertices_iff hc i hic.le).mp (List.mem_of_mem_drop hm))
  have hx_ne : x ≠ c'.getVert 1 := fun hEq ↦ hx_not_q (hEq ▸ q.start_mem_vertices)
  let w : H.Walk x (c.getVert i) := Walk.cons (c.edges[i])
    (c.mem_edgeSet_of_mem_edges (List.getElem_mem hi)) hxe h1_mem hx_ne q
  refine ⟨c.getVert i, w, ?_, ?_, ?_, ?_⟩
  · rw [Walk.isPath_iff, Walk.vertices_cons, Walk.edges_cons]
    refine ⟨List.nodup_cons.mpr ⟨hx_not_q, hq.1⟩, List.nodup_cons.mpr ⟨?_, hq.2⟩⟩
    rw [← he0]
    exact firstEdge_notMem_walkDrop_one_of_isCycle hc'
  · simp only [w, q, c', Walk.length_cons, length_walkDrop, rotateCycle_length]
    have := hc.1; omega
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hyq
    · exact Or.inl rfl
    · rw [vertices_walkDrop] at hyq
      exact Or.inr ((rotateCycle_mem_vertices_iff hc i hic.le).mp (List.mem_of_mem_drop hyq))
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hfq
    · exact List.getElem_mem hi
    · rw [edges_walkDrop] at hfq
      exact (rotateCycle_edges_perm c i hic.le).mem_iff.mp (List.mem_of_mem_drop hfq)

private lemma exists_crossing_edge_of_walk {H : Hypergraph V} {S : Set V}
    {a b : V} (w : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ g ∈ E(H), (g ∩ S).Nonempty ∧ (g \ S).Nonempty := by
  induction w with
  | nil => exact absurd ha hb
  | @cons u v _ g hg hug hvg _ p ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨g, hg, ⟨u, hug, ha⟩, ⟨v, hvg, hv⟩⟩

end CycleHelpers

/-! ### Berge cycles of length `k + 1` (Lemma 3.2 and Corollaries 3.3–3.5) -/

section BergeCycleLemmas

variable {V : Type*}

private lemma subset_cycle_vertices_of_mem_edges {H : Hypergraph V} (hV : V(H).Finite) {k : ℕ}
    (hk : maxBergePathLength H = k) {v₀ : V} {c : H.Walk v₀ v₀} (hc : c.IsCycle)
    (hclen : c.length = k + 1) {e : Set V} (he : e ∈ c.edges) :
    e ⊆ {x : V | x ∈ c.vertices} := by
  intro u hue
  by_contra hunot
  obtain ⟨_, w, hw, hwlen, -, -⟩ := exists_isPath_of_mem_cycle_edge_sdiff hc he hue hunot
  have hle := Walk.IsPath.length_le_maxBergePathLength hw hV
  omega

/-- In a finite connected hypergraph `H` whose longest Berge path has length `k`, if `c` is a
Berge cycle of length `k + 1`, then `V(H)` coincides with the vertex set of `c` and
`H.order = k + 1`. -/
theorem vertexSet_eq_of_bergeCycle_succ {H : Hypergraph V} (hV : V(H).Finite)
    (hconn : H.IsConnected) {k : ℕ} (hk : maxBergePathLength H = k) {v₀ : V}
    {c : H.Walk v₀ v₀} (hc : c.IsCycle) (hclen : c.length = k + 1) :
    V(H) = {x : V | x ∈ c.vertices} ∧ H.order = k + 1 := by
  have hVeq : V(H) = {x : V | x ∈ c.vertices} := by
    refine Set.Subset.antisymm (fun w₀ hw₀ ↦ ?_) (fun x hx ↦ c.mem_vertexSet_of_mem_vertices hx)
    by_contra hw₀_not
    obtain ⟨-, hreach⟩ := isConnected_iff_exists_isPath.mp hconn
    obtain ⟨p₀, hp₀⟩ := hreach hw₀ c.start_mem
    obtain ⟨z, hzC, q', hq', -, hq'_only⟩ :=
      hp₀.reverse.exists_suffix_disjoint_tail (S₁ := {x : V | x ∈ c.vertices})
        ⟨v₀, p₀.reverse.start_mem_vertices, c.start_mem_vertices⟩
    let q : H.Walk w₀ z := q'.reverse
    have hq : q.IsPath := hq'.reverse
    have hq_only : ∀ x ∈ q.vertices, x ∈ c.vertices → x = z := fun x hx hxC ↦ by
      rw [Walk.vertices_reverse, List.mem_reverse] at hx
      exact hq'_only x hx hxC
    have hq_pos : 1 ≤ q.length := q.length_pos_of_ne (fun h ↦ hw₀_not (h ▸ hzC))
    obtain ⟨i, hi, hgi⟩ := isCycle_exists_getVert_lt hc hzC
    subst hgi
    let c' := rotateCycle c i hi.le
    have hc' : c'.IsCycle := rotateCycle_isCycle hc i hi.le
    have hc'len : c'.length = k + 1 := (rotateCycle_length c i hi.le).trans hclen
    let rPath := c'.take (c'.length - 1) (Nat.sub_le _ _)
    have hrPath : rPath.IsPath := isPath_take_pred_of_isCycle hc'
    have hcomb : (q.append rPath).IsPath := by
      refine Walk.IsPath.append hq hrPath ?_ ?_
      · intro x hx₁ hx₂
        have hx_r : x ∈ rPath.vertices := by
          rw [rPath.vertices_eq_cons_tail]; exact List.mem_cons_of_mem _ hx₂
        have hxC : x ∈ c.vertices :=
          (rotateCycle_mem_vertices_iff hc i hi.le).mp
            ((isCycle_mem_vertices_iff_mem_tail hc').mpr
              ((isCycle_take_pred_vertices_perm hc').mem_iff.mp hx_r))
        have hxz : x = c.getVert i := hq_only x hx₁ hxC
        have hnd := hrPath.1
        rw [rPath.vertices_eq_cons_tail, List.nodup_cons] at hnd
        exact hnd.1 (hxz ▸ hx₂)
      · intro e he₁ he₂
        rw [Walk.edges_take] at he₂
        have he_c : e ∈ c.edges :=
          (rotateCycle_edges_perm c i hi.le).mem_iff.mp (List.mem_of_mem_take he₂)
        have he_sub := subset_cycle_vertices_of_mem_edges hV hk hc hclen he_c
        obtain ⟨x, hxq, y, hyq, hxy, hxe, hye⟩ := q.exists_mem_vertices_of_mem_edges he₁
        exact hxy ((hq_only x hxq (he_sub hxe)).trans (hq_only y hyq (he_sub hye)).symm)
    have hle := Walk.IsPath.length_le_maxBergePathLength hcomb hV
    simp only [rPath, Walk.length_append, Walk.length_take, hc'len, hk] at hle
    omega
  refine ⟨hVeq, ?_⟩
  rw [order_def, hVeq, (isCycle_vertices_finite_and_ncard hc).2, hclen]

/-- In a finite connected hypergraph `H` whose hyperedges all have size at least `2` and whose
longest Berge path has length `k`, if `H` contains a Berge cycle of length `k + 1`, then every
hyperedge `e ∈ E(H)` satisfies `edgeBergePathWeight H e = k`. -/
theorem edgeBergePathWeight_eq_of_bergeCycle_succ {H : Hypergraph V} (hV : V(H).Finite)
    (hconn : H.IsConnected) (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) {k : ℕ}
    (hk : maxBergePathLength H = k) {v₀ : V} {c : H.Walk v₀ v₀} (hc : c.IsCycle)
    (hclen : c.length = k + 1) :
    ∀ e ∈ E(H), edgeBergePathWeight H e = k := by
  classical
  obtain ⟨hVeq, -⟩ := vertexSet_eq_of_bergeCycle_succ hV hconn hk hc hclen
  have hk1 : 1 ≤ k := by have := hc.1; omega
  intro e he
  by_cases hec : e ∈ c.edges
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hec
    have hic : i < c.length := by rwa [c.length_edges] at hi
    let c' := rotateCycle c i hic.le
    have hc' : c'.IsCycle := rotateCycle_isCycle hc i hic.le
    have hc'len : c'.length = k + 1 := (rotateCycle_length c i hic.le).trans hclen
    let p := c'.take (c'.length - 1) (Nat.sub_le _ _)
    have hp : p.IsPath := isPath_take_pred_of_isCycle hc'
    have hplen : p.length = maxBergePathLength H := by
      simp only [p, Walk.length_take, hc'len, hk]; omega
    have hep : c.edges[i] ∈ p.edges := by
      rw [← rotateCycle_firstEdge c i hic]
      simp only [p, Walk.edges_take]
      have h0 : 0 < (c'.edges.take (c'.length - 1)).length := by
        rw [List.length_take, c'.length_edges]; omega
      have hget : (c'.edges.take (c'.length - 1))[0]'h0 =
          c'.edges[0]'(by rw [c'.length_edges]; omega) := List.getElem_take
      rw [← hget]
      exact List.getElem_mem h0
    exact (edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hp hplen hep).trans hk
  · have hefin : e.Finite := H.finite_of_mem_edgeSet hV he
    obtain ⟨x, hxe, y, hye, hxy⟩ :=
      (Set.one_lt_ncard hefin).mp (Nat.lt_of_lt_of_le Nat.one_lt_two (h2 e he))
    have hxC : x ∈ c.vertices := by
      change x ∈ {z : V | z ∈ c.vertices}; rw [← hVeq]
      exact H.mem_vertexSet_of_mem_edgeSet he hxe
    have hyC : y ∈ c.vertices := by
      change y ∈ {z : V | z ∈ c.vertices}; rw [← hVeq]
      exact H.mem_vertexSet_of_mem_edgeSet he hye
    obtain ⟨i, hi, hgi⟩ := isCycle_exists_getVert_lt hc hxC
    subst hgi
    let c' := rotateCycle c i hi.le
    have hc' : c'.IsCycle := rotateCycle_isCycle hc i hi.le
    have hc'len : c'.length = k + 1 := (rotateCycle_length c i hi.le).trans hclen
    obtain ⟨j, hj, hgj⟩ := isCycle_exists_getVert_lt hc'
      ((rotateCycle_mem_vertices_iff hc i hi.le).mpr hyC)
    subst hgj
    have hj_pos : 1 ≤ j := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
      · exact absurd (Walk.getVert_zero c').symm hxy
      · exact hpos
    have he_not_c' : e ∉ c'.edges :=
      fun h ↦ hec ((rotateCycle_edges_perm c i hi.le).mem_iff.mp h)
    let p₁ := walkDrop c' (j + 1) (by omega)
    let s := walkSubsegment c' 1 j hj_pos (by omega)
    let p₂ : H.Walk (c.getVert i) (c'.getVert 1) := Walk.cons e he hxe hye hxy s.reverse
    let w := p₁.append p₂
    have hw_v : w.vertices.Perm c'.vertices.tail := by
      rw [walk_vertices_append_eq]
      have hp₁v : p₁.vertices = c'.vertices.tail.drop j := by
        simp only [p₁, vertices_walkDrop]; conv_lhs => rw [c'.vertices_eq_cons_tail]
        simp
      have hp₂v : p₂.vertices.tail = (c'.vertices.tail.take j).reverse := by
        simp only [p₂, s, Walk.vertices_cons, List.tail_cons, Walk.vertices_reverse,
          vertices_walkSubsegment]
        congr 1; conv_lhs => rw [c'.vertices_eq_cons_tail]; simp
      rw [hp₁v, hp₂v]
      conv_rhs => rw [← List.take_append_drop j c'.vertices.tail]
      rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_reverse]; omega
    have hw_e : (c'.edges[0]'(by rw [c'.length_edges]; omega) ::
        c'.edges[j]'(by rw [c'.length_edges]; omega) :: w.edges).Perm (e :: c'.edges) := by
      have hsp := list_split_two c'.edges hj_pos (by rwa [c'.length_edges])
      simp only [w, p₁, p₂, s, Walk.edges_append, edges_walkDrop, Walk.edges_cons,
        Walk.edges_reverse, edges_walkSubsegment]
      conv_rhs => rw [hsp]
      rw [List.perm_iff_count]
      intro f; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hw : w.IsPath := by
      have hnd := hw_e.nodup_iff.mpr (List.nodup_cons.mpr ⟨he_not_c', hc'.2.2⟩)
      exact ⟨hw_v.nodup_iff.mpr hc'.2.1, (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    have hw_len : w.length = maxBergePathLength H := by
      simp only [w, p₁, p₂, s, Walk.length_append, length_walkDrop, Walk.length_cons,
        Walk.length_reverse, length_walkSubsegment, hc'len, hk]
      omega
    have he_w : e ∈ w.edges := by simp [w, p₂, Walk.edges_append]
    exact (edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hw hw_len he_w).trans hk

/-- Combined form of the `(k + 1)`-cycle structure theorem: `V(H) = {x | x ∈ c.vertices}`,
`H.order = k + 1`, and `edgeBergePathWeight H e = k` for every `e ∈ E(H)` when edges have size at
least `2`. -/
theorem vertexSet_eq_and_edgeBergePathWeight_eq_of_bergeCycle_succ {H : Hypergraph V}
    (hV : V(H).Finite) (hconn : H.IsConnected) (h2 : ∀ e ∈ E(H), 2 ≤ e.ncard) {k : ℕ}
    (hk : maxBergePathLength H = k) {v₀ : V} {c : H.Walk v₀ v₀} (hc : c.IsCycle)
    (hclen : c.length = k + 1) :
    V(H) = {x : V | x ∈ c.vertices} ∧ H.order = k + 1 ∧
      ∀ e ∈ E(H), edgeBergePathWeight H e = k :=
  let ⟨h1, h2'⟩ := vertexSet_eq_of_bergeCycle_succ hV hconn hk hc hclen
  ⟨h1, h2', edgeBergePathWeight_eq_of_bergeCycle_succ hV hconn h2 hk hc hclen⟩

/-- If a finite connected `r`-uniform hypergraph `H` has longest Berge path length `r` and
contains a Berge cycle of length `r + 1`, then `H` is complete `r`-uniform of order `r + 1`. -/
theorem isCompleteUniform_of_bergeCycle_succ {H : Hypergraph V} (hV : V(H).Finite) {r : ℕ}
    (hu : H.IsUniform r) (hconn : H.IsConnected) (hk : maxBergePathLength H = r) {v₀ : V}
    {c : H.Walk v₀ v₀} (hc : c.IsCycle) (hclen : c.length = r + 1) :
    IsCompleteUniform H r ∧ H.order = r + 1 := by
  classical
  obtain ⟨-, horder⟩ := vertexSet_eq_of_bergeCycle_succ hV hconn hk hc hclen
  refine ⟨(isCompleteUniform_iff_size_eq_choose hV hu).mpr ?_, horder⟩
  have hle : H.size ≤ (r + 1).choose r := by simpa [horder] using size_le_choose_order hV hu
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hsub : c.edges.toFinset ⊆ hE.toFinset := fun e he ↦
    hE.mem_toFinset.mpr (c.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp he))
  have hge : r + 1 ≤ H.size := by
    calc r + 1 = c.edges.length := by rw [c.length_edges, hclen]
      _ = c.edges.toFinset.card := (List.toFinset_card_of_nodup hc.2.2).symm
      _ ≤ hE.toFinset.card := Finset.card_le_card hsub
      _ = H.size := by rw [size_def, Set.ncard_eq_toFinset_card E(H) hE]
  rw [Nat.choose_succ_self_right r] at hle
  rw [horder, Nat.choose_succ_self_right r]
  omega

/-- If a finite connected `r`-uniform hypergraph `H` has longest Berge path length `r`, and some
longest Berge path `P : H.Walk u v` of length `r` has an incident hyperedge at `u` outside
`P.edges`, then `H` is complete `r`-uniform of order `r + 1`. -/
theorem isCompleteUniform_of_incEdges_start_sdiff_nonempty {H : Hypergraph V} (hV : V(H).Finite)
    {r : ℕ} (hu : H.IsUniform r) (hconn : H.IsConnected) (hk : maxBergePathLength H = r)
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = r)
    (hinc : (H.incEdges u \ {e : Set V | e ∈ P.edges}).Nonempty) :
    IsCompleteUniform H r ∧ H.order = r + 1 := by
  classical
  obtain ⟨h, hh_inc, hh_not⟩ := hinc
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · have hempty := (Set.ncard_eq_zero (hu.finite_of_mem hh_inc.1)).mp (hu.ncard_eq hh_inc.1)
      exact absurd (hempty ▸ hh_inc.2) (Set.notMem_empty u)
    · exact hpos
  have hr : 2 ≤ r := two_le_of_isUniform_of_walk_length_pos hu P (by omega)
  have hh_sub := subset_vertices_of_mem_incEdges_start_longest hV hP (hPlen.trans hk.symm)
    hh_inc hh_not
  by_cases hvh : v ∈ h
  · obtain ⟨c, hc, hclen⟩ := isCycle_close_isPath hP (by omega) hh_inc.1 hvh hh_inc.2 hh_not
    exact isCompleteUniform_of_bergeCycle_succ hV hu hconn hk hc (by omega)
  · let pre := P.take (r - 1) (by omega)
    let A : Set V := {x : V | x ∈ pre.vertices}
    have hPv_split : P.vertices = pre.vertices ++ [v] := by
      have hdrop := list_drop_pred_eq_singleton P.vertices r
        (by rw [P.length_vertices, hPlen])
      have hlast : P.vertices[r]'(by rw [P.length_vertices]; omega) = v := by
        rw [walk_vertices_getElem_eq_getVert, ← hPlen, walk_getVert_length]
      rw [hlast] at hdrop
      simp only [pre, Walk.vertices_take]
      have hsub : r - 1 + 1 = r := by omega
      rw [hsub, ← hdrop, List.take_append_drop]
    have hA_fin : A.Finite ∧ A.ncard = r := by
      have hpre_path : pre.IsPath := hP.take (r - 1) (by omega)
      have hset : A = (pre.vertices.toFinset : Set V) := by ext x; simp [A]
      rw [hset]
      refine ⟨Finset.finite_toSet _, ?_⟩
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hpre_path.1, pre.length_vertices,
        Walk.length_take]
      omega
    have hh_sub_A : h ⊆ A := fun x hxh ↦ by
      have hxP : x ∈ P.vertices := hh_sub hxh
      rw [hPv_split, List.mem_append, List.mem_singleton] at hxP
      exact hxP.resolve_right (fun hxv ↦ hvh (hxv ▸ hxh))
    have hh_eq_A : h = A := Set.eq_of_subset_of_ncard_le hh_sub_A
      (by rw [hA_fin.2, hu.ncard_eq hh_inc.1]) hA_fin.1
    have hv_rm1_A : P.getVert (r - 1) ∈ h := by
      rw [hh_eq_A]; exact pre.end_mem_vertices
    have hne_0_rm1 : u ≠ P.getVert (r - 1) := by
      simpa [Walk.getVert_zero] using isPath_getVert_ne hP (Nat.zero_le _) (by omega) (by omega)
    let p₁ := (P.take (r - 2) (by omega)).reverse
    let p₂ : H.Walk u v :=
      Walk.cons h hh_inc.1 hh_inc.2 hv_rm1_A hne_0_rm1 (walkDrop P (r - 1) (by omega))
    let P' : H.Walk (P.getVert (r - 2)) v := p₁.append p₂
    have hP'_v : P'.vertices.Perm P.vertices := by
      rw [walk_vertices_append_eq]
      simp only [p₁, p₂, Walk.vertices_reverse, Walk.vertices_take, Walk.vertices_cons,
        List.tail_cons, vertices_walkDrop]
      have hsub : r - 2 + 1 = r - 1 := by omega
      rw [hsub]
      conv_rhs => rw [← List.take_append_drop (r - 1) P.vertices]
      rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_reverse]
    let e_rm1 := P.edges[r - 2]'(by rw [P.length_edges]; omega)
    have hP'_e : (e_rm1 :: P'.edges).Perm (h :: P.edges) := by
      have hsp := list_split_one P.edges (r - 2) (by rw [P.length_edges]; omega)
      have hidx : r - 2 + 1 = r - 1 := by omega
      rw [hidx] at hsp
      simp only [P', p₁, p₂, e_rm1, Walk.edges_append, Walk.edges_reverse, Walk.edges_take,
        Walk.edges_cons, edges_walkDrop]
      conv_rhs => rw [hsp]
      rw [List.perm_iff_count]
      intro f; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hnd_e := List.nodup_cons.mp (hP'_e.nodup_iff.mpr (List.nodup_cons.mpr ⟨hh_not, hP.2⟩))
    have hP'_path : P'.IsPath := ⟨hP'_v.nodup_iff.mpr hP.1, hnd_e.2⟩
    have hP'_len : P'.length = r := by
      simp only [P', p₁, p₂, Walk.length_append, Walk.length_reverse, Walk.length_take,
        Walk.length_cons, length_walkDrop, hPlen]
      omega
    have he_rm1_mem : e_rm1 ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
    have he_rm1_inc : e_rm1 ∈ H.incEdges (P.getVert (r - 2)) :=
      ⟨he_rm1_mem, (walk_getVert_adj_getEdge P ⟨r - 2, by omega⟩).1⟩
    have he_rm1_sub : e_rm1 ⊆ {x : V | x ∈ P.vertices} := fun x hx ↦
      hP'_v.mem_iff.mp (subset_vertices_of_mem_incEdges_start_longest hV hP'_path
        (hP'_len.trans hk.symm) he_rm1_inc hnd_e.1 hx)
    have hv_erm1 : v ∈ e_rm1 := by
      by_contra hvn
      have hsubA : e_rm1 ⊆ A := fun x hxe ↦ by
        have hxP : x ∈ P.vertices := he_rm1_sub hxe
        rw [hPv_split, List.mem_append, List.mem_singleton] at hxP
        exact hxP.resolve_right (fun hxv ↦ hvn (hxv ▸ hxe))
      have heqA : e_rm1 = A := Set.eq_of_subset_of_ncard_le hsubA
        (by rw [hA_fin.2, hu.ncard_eq he_rm1_mem]) hA_fin.1
      exact hh_not (hh_eq_A.trans heqA.symm ▸ List.getElem_mem _)
    obtain ⟨c, hc, hclen⟩ :=
      isCycle_close_isPath hP'_path (by omega) he_rm1_mem hv_erm1 he_rm1_inc.2 hnd_e.1
    exact isCompleteUniform_of_bergeCycle_succ hV hu hconn hk hc (by omega)

private lemma isCompleteUniform_of_bergeCycle_eq_and_crossing_edge {H : Hypergraph V}
    (hV : V(H).Finite) {r : ℕ} (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hk : maxBergePathLength H = r) {z : V} {c : H.Walk z z} (hc : c.IsCycle)
    (hclen : c.length = r) {h : Set V} (hh : h ∈ E(H)) (hh_not : h ∉ c.edges)
    (hinter : (h ∩ {x : V | x ∈ c.vertices}).Nonempty)
    (hsdiff : (h \ {x : V | x ∈ c.vertices}).Nonempty) :
    IsCompleteUniform H r ∧ H.order = r + 1 := by
  obtain ⟨x, hxh, hxC⟩ := hinter
  obtain ⟨u, huh, hu_notC⟩ := hsdiff
  obtain ⟨i, hi, hgi⟩ := isCycle_exists_getVert_lt hc hxC
  subst hgi
  let c' := rotateCycle c i hi.le
  have hc' : c'.IsCycle := rotateCycle_isCycle hc i hi.le
  have hc'len : c'.length = r := (rotateCycle_length c i hi.le).trans hclen
  let q := walkDrop c' 1 (by have := hc'.1; omega)
  have hq : q.IsPath := isPath_walkDrop_one_of_isCycle hc'
  have hxu : c.getVert i ≠ u := fun hEq ↦ hu_notC (hEq ▸ hxC)
  let P := q.append (Walk.single h hh hxh huh hxu)
  have hP : P.IsPath := by
    refine Walk.IsPath.append hq (Walk.isPath_single h hh hxh huh hxu) ?_ ?_
    · intro y hy₁ hy₂
      simp only [Walk.vertices_single, List.tail_cons, List.mem_singleton] at hy₂
      subst hy₂; rw [vertices_walkDrop] at hy₁
      exact hu_notC ((rotateCycle_mem_vertices_iff hc i hi.le).mp (List.mem_of_mem_drop hy₁))
    · intro f hf₁ hf₂
      simp only [Walk.edges_single, List.mem_singleton] at hf₂
      subst hf₂; rw [edges_walkDrop] at hf₁
      exact hh_not ((rotateCycle_edges_perm c i hi.le).mem_iff.mp (List.mem_of_mem_drop hf₁))
  have hPlen : P.length = r := by
    simp only [P, q, Walk.length_append, length_walkDrop, Walk.length_single, hc'len]
    have := hc'.1; omega
  let e₀ := c'.edges[0]'(by rw [c'.length_edges]; have := hc'.1; omega)
  have he₀_inc : e₀ ∈ H.incEdges (c'.getVert 1) :=
    ⟨c'.mem_edgeSet_of_mem_edges (List.getElem_mem _),
      (walk_getVert_adj_getEdge c' ⟨0, by have := hc'.1; omega⟩).2.1⟩
  have he₀_not : e₀ ∉ P.edges := by
    simp only [P, Walk.edges_append, Walk.edges_single, List.mem_append, List.mem_singleton]
    rintro (h1 | h2)
    · exact firstEdge_notMem_walkDrop_one_of_isCycle hc' h1
    · exact hh_not (h2 ▸ (rotateCycle_edges_perm c i hi.le).mem_iff.mp (List.getElem_mem _))
  exact isCompleteUniform_of_incEdges_start_sdiff_nonempty hV hu hconn hk hP hPlen
    ⟨e₀, he₀_inc, he₀_not⟩

/-- Sharp dichotomy for a finite connected `r`-uniform hypergraph `H` with longest Berge path
length `r` containing a Berge cycle `c` of length at least `r`: either `H` is complete `r`-uniform
of order `r + 1`, or `c` has length `r` and `E(H) = {e | e ∈ c.edges}` of size `r`, with
`r + 1 ≤ H.order` and `edgeBergePathWeight H e = r` for all `e ∈ E(H)`. -/
theorem isCompleteUniform_or_edgeSet_eq_of_bergeCycle_ge {H : Hypergraph V} (hV : V(H).Finite)
    {r : ℕ} (hu : H.IsUniform r) (hconn : H.IsConnected) (hk : maxBergePathLength H = r)
    {v₀ : V} {c : H.Walk v₀ v₀} (hc : c.IsCycle) (hclen : r ≤ c.length) :
    (IsCompleteUniform H r ∧ H.order = r + 1) ∨
      (c.length = r ∧ E(H) = {e : Set V | e ∈ c.edges} ∧ H.size = r ∧ r + 1 ≤ H.order ∧
        ∀ e ∈ E(H), edgeBergePathWeight H e = r) := by
  classical
  have hr : 2 ≤ r := two_le_of_isUniform_of_walk_length_pos hu c (by have := hc.1; omega)
  have hle_succ : c.length ≤ r + 1 := by
    have hle := Walk.IsPath.length_le_maxBergePathLength (isPath_take_pred_of_isCycle hc) hV
    rw [Walk.length_take, hk] at hle; omega
  rcases eq_or_lt_of_le hclen with hlen_r | hgt
  · have hclen_eq : c.length = r := hlen_r.symm
    obtain ⟨_, _, P₀, hP₀, hP₀len⟩ :=
      exists_isPath_length_eq_maxBergePathLength hV ((isConnected_def H).mp hconn).1
    have horder_ge : r + 1 ≤ H.order := by have := hP₀.length_add_one_le_order hV; omega
    have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
    have hc_edges_ncard : {e : Set V | e ∈ c.edges}.ncard = r := by
      have hset : {e : Set V | e ∈ c.edges} = (c.edges.toFinset : Set (Set V)) := by ext e; simp
      rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.2.2, c.length_edges,
        hclen_eq]
    by_cases hE_eq : E(H) = {e : Set V | e ∈ c.edges}
    · right
      have hsize : H.size = r := by rw [size_def, hE_eq, hc_edges_ncard]
      refine ⟨hclen_eq, hE_eq, hsize, horder_ge, fun e he ↦ ?_⟩
      have hP₀_sub : {f : Set V | f ∈ P₀.edges} ⊆ E(H) :=
        fun _ hf ↦ P₀.mem_edgeSet_of_mem_edges hf
      have hP₀_ncard : {f : Set V | f ∈ P₀.edges}.ncard = r := by
        have hset : {f : Set V | f ∈ P₀.edges} = (P₀.edges.toFinset : Set (Set V)) := by
          ext f; simp
        rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hP₀.2, P₀.length_edges,
          hP₀len, hk]
      have hP₀_eq : {f : Set V | f ∈ P₀.edges} = E(H) :=
        Set.eq_of_subset_of_ncard_le hP₀_sub (by rw [hP₀_ncard, ← size_def, hsize]) hE_fin
      have he_P₀ : e ∈ P₀.edges := by change e ∈ {f : Set V | f ∈ P₀.edges}; rwa [hP₀_eq]
      exact (edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hP₀ hP₀len he_P₀).trans
        hk
    · left
      have hC_sub_E : {e : Set V | e ∈ c.edges} ⊆ E(H) := fun _ he ↦ c.mem_edgeSet_of_mem_edges he
      have hex_out : (E(H) \ {e : Set V | e ∈ c.edges}).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr (fun h0 ↦ hE_eq (Set.Subset.antisymm
          (Set.sdiff_eq_empty.mp h0) hC_sub_E))
      let U : Set V := ⋃ e ∈ {f : Set V | f ∈ c.edges}, e
      have hv₀U : v₀ ∈ U := by
        have h0lt : 0 < c.edges.length := by rw [c.length_edges]; omega
        refine Set.mem_biUnion (List.getElem_mem h0lt) ?_
        simpa [Walk.getVert_zero] using (walk_getVert_adj_getEdge c ⟨0, by omega⟩).1
      have hex_meet_U : ∃ h ∈ E(H) \ {f : Set V | f ∈ c.edges}, (h ∩ U).Nonempty := by
        by_contra hnone
        obtain ⟨h₀, hh₀E, hh₀_not⟩ := hex_out
        obtain ⟨y₀, hy₀⟩ := (hu.hasNonemptyEdges (by omega)) h₀ hh₀E
        have hy₀_notU : y₀ ∉ U := fun hyU ↦ hnone ⟨h₀, ⟨hh₀E, hh₀_not⟩, ⟨y₀, hy₀, hyU⟩⟩
        obtain ⟨-, hreach⟩ := isConnected_iff_exists_walk.mp hconn
        obtain ⟨w⟩ := hreach c.start_mem (H.mem_vertexSet_of_mem_edgeSet hh₀E hy₀)
        obtain ⟨g, hgE, hg_in, z, hzg, hz_notU⟩ := exists_crossing_edge_of_walk w hv₀U hy₀_notU
        have hg_not_c : g ∉ c.edges := fun hgc ↦ hz_notU (Set.mem_biUnion hgc hzg)
        exact hnone ⟨g, ⟨hgE, hg_not_c⟩, hg_in⟩
      obtain ⟨h, ⟨hhE, hh_not_c⟩, hhU⟩ := hex_meet_U
      let VC : Set V := {x : V | x ∈ c.vertices}
      have hVC_fin : VC.Finite ∧ VC.ncard = r := by
        obtain ⟨hf, hnc⟩ := isCycle_vertices_finite_and_ncard hc
        exact ⟨hf, hnc.trans hclen_eq⟩
      by_cases hinter : (h ∩ VC).Nonempty
      · by_cases hsdiff : (h \ VC).Nonempty
        · exact isCompleteUniform_of_bergeCycle_eq_and_crossing_edge hV hu hconn hk hc hclen_eq
            hhE hh_not_c hinter hsdiff
        · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hsdiff
          have hh_eq_VC : h = VC := Set.eq_of_subset_of_ncard_le hsdiff
            (by rw [hVC_fin.2, hu.ncard_eq hhE]) hVC_fin.1
          have hVC_sub_V : VC ⊆ V(H) := fun _ hx ↦ c.mem_vertexSet_of_mem_vertices hx
          have hV_sdiff : (V(H) \ VC).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
            have hle_ord := Set.ncard_le_ncard hempty hVC_fin.1
            rw [← order_def, hVC_fin.2] at hle_ord
            omega
          obtain ⟨z₀, hz₀V, hz₀_notVC⟩ := hV_sdiff
          obtain ⟨-, hreach⟩ := isConnected_iff_exists_walk.mp hconn
          obtain ⟨w⟩ := hreach c.start_mem hz₀V
          obtain ⟨g, hgE, hg_in, hg_out⟩ :=
            exists_crossing_edge_of_walk w c.start_mem_vertices hz₀_notVC
          by_cases hgc : g ∈ c.edges
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgc
            have hic : i < c.length := by rwa [c.length_edges] at hi
            let c' := rotateCycle c i hic.le
            have hc' : c'.IsCycle := rotateCycle_isCycle hc i hic.le
            have hc'len : c'.length = r := (rotateCycle_length c i hic.le).trans hclen_eq
            have h0_h : c.getVert i ∈ h := hh_eq_VC ▸
              (rotateCycle_mem_vertices_iff hc i hic.le).mp c'.start_mem_vertices
            have h1_h : c'.getVert 1 ∈ h := by
              rw [hh_eq_VC]
              have h1lt : 1 < c'.vertices.length := by rw [c'.length_vertices]; omega
              have h1c' : c'.getVert 1 ∈ c'.vertices := by
                rw [← walk_vertices_getElem_eq_getVert c' 1 h1lt]; exact List.getElem_mem h1lt
              exact (rotateCycle_mem_vertices_iff hc i hic.le).mp h1c'
            have hne01 : c.getVert i ≠ c'.getVert 1 := by
              simpa [Walk.getVert_zero] using (walk_getVert_adj_getEdge c' ⟨0, by omega⟩).2.2
            let c'' : H.Walk (c.getVert i) (c.getVert i) :=
              Walk.cons h hhE h0_h h1_h hne01 (walkDrop c' 1 (by omega))
            have hc'' : c''.IsCycle := by
              rw [Walk.isCycle_iff, Walk.length_cons, length_walkDrop, Walk.vertices_cons,
                List.tail_cons, vertices_walkDrop, Walk.edges_cons, edges_walkDrop]
              have hv : c'.vertices.drop 1 = c'.vertices.tail := by simp
              rw [hv]
              refine ⟨by omega, hc'.2.1, List.nodup_cons.mpr ⟨?_, hc'.2.2.drop⟩⟩
              exact fun hm ↦ hh_not_c
                ((rotateCycle_edges_perm c i hic.le).mem_iff.mp (List.mem_of_mem_drop hm))
            have hc''len : c''.length = r := by
              simp only [c'', Walk.length_cons, length_walkDrop, hc'len]; omega
            have hc''_V : {x : V | x ∈ c''.vertices} = VC := by
              ext x
              rw [Set.mem_ofPred_eq, isCycle_mem_vertices_iff_mem_tail hc'']
              simp only [c'', Walk.vertices_cons, List.tail_cons, vertices_walkDrop]
              have hv : c'.vertices.drop 1 = c'.vertices.tail := by simp
              rw [hv, ← isCycle_mem_vertices_iff_mem_tail hc',
                rotateCycle_mem_vertices_iff hc i hic.le]
              rfl
            have hg_not_c'' : c.edges[i] ∉ c''.edges := by
              simp only [c'', Walk.edges_cons, edges_walkDrop, List.mem_cons]
              rintro (hEq | hm)
              · exact hh_not_c (hEq ▸ List.getElem_mem hi)
              · rw [← rotateCycle_firstEdge c i hic, ← edges_walkDrop c' 1 (by omega)] at hm
                exact firstEdge_notMem_walkDrop_one_of_isCycle hc' hm
            exact isCompleteUniform_of_bergeCycle_eq_and_crossing_edge hV hu hconn hk hc'' hc''len
              hgE hg_not_c'' (hc''_V ▸ hg_in) (hc''_V ▸ hg_out)
          · exact isCompleteUniform_of_bergeCycle_eq_and_crossing_edge hV hu hconn hk hc hclen_eq
              hgE hgc hg_in hg_out
      · exfalso
        rw [Set.not_nonempty_iff_eq_empty] at hinter
        obtain ⟨x, hxh, hxU⟩ := hhU
        obtain ⟨e_mem, he_c, hxe⟩ := Set.mem_iUnion₂.mp hxU
        have hx_notVC : x ∉ c.vertices := fun hxV ↦ Set.notMem_empty x (hinter ▸ ⟨hxh, hxV⟩)
        obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (hu.finite_of_mem hhE)).mp
          (Nat.lt_of_lt_of_le Nat.one_lt_two (hr.trans (hu.ncard_eq hhE).symm.le))
        obtain ⟨y, hyh, hyx⟩ : ∃ y ∈ h, y ≠ x :=
          if hax : a = x then ⟨b, hb, fun hbx ↦ hab (hax.trans hbx.symm)⟩ else ⟨a, ha, hax⟩
        have hy_notVC : y ∉ c.vertices := fun hyV ↦ Set.notMem_empty y (hinter ▸ ⟨hyh, hyV⟩)
        obtain ⟨z₁, w₁, hw₁, hw₁len, hw₁v, hw₁e⟩ :=
          exists_isPath_of_mem_cycle_edge_sdiff hc he_c hxe hx_notVC
        let w₂ : H.Walk y z₁ := Walk.cons h hhE hyh hxh hyx w₁
        have hw₂ : w₂.IsPath := by
          rw [Walk.isPath_iff, Walk.vertices_cons, Walk.edges_cons]
          refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ (hw₁v y hm).elim hyx hy_notVC, hw₁.1⟩,
            List.nodup_cons.mpr ⟨fun hm ↦ hh_not_c (hw₁e h hm), hw₁.2⟩⟩
        have hle := Walk.IsPath.length_le_maxBergePathLength hw₂ hV
        simp only [w₂, Walk.length_cons, hw₁len, hclen_eq, hk] at hle
        omega
  · left
    exact isCompleteUniform_of_bergeCycle_succ hV hu hconn hk hc (by omega)

/-- Explicit `4`-vertex `3`-uniform hypergraph with `3` hyperedges `{0, 1, 3}`, `{1, 2, 3}`, and
`{2, 0, 3}` witnessing the second branch of `isCompleteUniform_or_edgeSet_eq_of_bergeCycle_ge`:
it is connected, has `maxBergePathLength = 3`, and contains a Berge cycle of length `3`, yet is
not complete (`size = 3 ≠ 4`). -/
theorem bergeCycle_length_eq_r_not_complete_counterexample :
    ∃ H : TauCeti.UniformHypergraph 3 (Fin 4),
      H.toHypergraph.IsConnected ∧
      maxBergePathLength H.toHypergraph = 3 ∧
      (∃ c : H.toHypergraph.Walk 0 0, c.IsCycle ∧ c.length = 3) ∧
      H.toHypergraph.size = 3 ∧
      ¬ IsCompleteUniform H.toHypergraph 3 := by
  let e₀ : Finset (Fin 4) := {0, 1, 3}
  let e₁ : Finset (Fin 4) := {1, 2, 3}
  let e₂ : Finset (Fin 4) := {2, 0, 3}
  let H : TauCeti.UniformHypergraph 3 (Fin 4) :=
    { edges := {e₀, e₁, e₂}
      edge_card := by intro e he; fin_cases he <;> decide }
  have he₀ : (e₀ : Set (Fin 4)) ∈ E(H.toHypergraph) :=
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [H])
  have he₁ : (e₁ : Set (Fin 4)) ∈ E(H.toHypergraph) :=
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [H])
  have he₂ : (e₂ : Set (Fin 4)) ∈ E(H.toHypergraph) :=
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [H])
  have hVfin : V(H.toHypergraph).Finite := V(H.toHypergraph).toFinite
  have hsize : H.toHypergraph.size = 3 := by
    rw [H.toHypergraph_size]
    change #({e₀, e₁, e₂} : Finset (Finset (Fin 4))) = 3
    decide
  have hnd_edges : ([(e₀ : Set (Fin 4)), (e₁ : Set (Fin 4)), (e₂ : Set (Fin 4))]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Finset.coe_inj,
      List.nodup_nil, and_true]
    exact ⟨fun h ↦ h.elim (by decide) (by decide), by decide⟩
  refine ⟨H, ?_, ?_, ?_, hsize, ?_⟩
  · rw [isConnected_def, H.toHypergraph_vertexSet]
    refine ⟨⟨0, trivial⟩, fun u _ v _ ↦ ?_⟩
    have hr3 : ∀ x : Fin 4, H.toHypergraph.VertReachable x 3 := by
      intro x
      fin_cases x
      · exact VertReachable.of_mem_edgeSet he₀ (by simp [e₀]) (by simp [e₀])
      · exact VertReachable.of_mem_edgeSet he₀ (by simp [e₀]) (by simp [e₀])
      · exact VertReachable.of_mem_edgeSet he₁ (by simp [e₁]) (by simp [e₁])
      · exact VertReachable.refl (by simp)
    exact (hr3 u).trans (hr3 v).symm
  · refine le_antisymm ?_ ?_
    · rw [maxBergePathLength_def]
      refine csSup_le ⟨0, 0, 0, Walk.nil (by simp), Walk.isPath_nil _, rfl⟩ ?_
      rintro _ ⟨_, _, w, hw, rfl⟩
      exact (Walk.IsPath.length_le_size hw hVfin).trans hsize.le
    · let p₂ : H.toHypergraph.Walk 2 3 :=
        Walk.single (e₂ : Set (Fin 4)) he₂ (by simp [e₂]) (by simp [e₂]) (by decide)
      let p₁ : H.toHypergraph.Walk 1 3 :=
        Walk.cons (e₁ : Set (Fin 4)) he₁ (by simp [e₁]) (by simp [e₁]) (by decide) p₂
      let p : H.toHypergraph.Walk 0 3 :=
        Walk.cons (e₀ : Set (Fin 4)) he₀ (by simp [e₀]) (by simp [e₀]) (by decide) p₁
      have hp : p.IsPath := by
        rw [Walk.isPath_iff]
        exact ⟨by change ([0, 1, 2, 3] : List (Fin 4)).Nodup; decide, hnd_edges⟩
      simpa [p, p₁, p₂] using Walk.IsPath.length_le_maxBergePathLength hp hVfin
  · let c₂ : H.toHypergraph.Walk 2 0 :=
      Walk.single (e₂ : Set (Fin 4)) he₂ (by simp [e₂]) (by simp [e₂]) (by decide)
    let c₁ : H.toHypergraph.Walk 1 0 :=
      Walk.cons (e₁ : Set (Fin 4)) he₁ (by simp [e₁]) (by simp [e₁]) (by decide) c₂
    let c : H.toHypergraph.Walk 0 0 :=
      Walk.cons (e₀ : Set (Fin 4)) he₀ (by simp [e₀]) (by simp [e₀]) (by decide) c₁
    refine ⟨c, ?_, rfl⟩
    rw [Walk.isCycle_iff]
    exact ⟨by simp [c, c₁, c₂], by change ([1, 2, 0] : List (Fin 4)).Nodup; decide, hnd_edges⟩
  · intro hcomp
    have horder : H.toHypergraph.order = 4 := by
      rw [order_def, H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hsz := (isCompleteUniform_iff_size_eq_choose hVfin H.isUniform_toHypergraph).mp hcomp
    rw [hsize, horder] at hsz
    exact absurd hsz (by decide)

end BergeCycleLemmas

end Papers.arxiv_2404_00873
