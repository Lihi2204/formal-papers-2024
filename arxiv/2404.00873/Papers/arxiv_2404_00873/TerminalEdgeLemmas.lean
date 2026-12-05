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
# Terminal-Edge Reroutings on Longest Berge Paths

This module formalizes the four terminal-edge rerouting claims on longest Berge paths (Lemma 3.6)
from Section 3 of Kai Zhao and Xiao-Dong Zhang, *Localized version of hypergraph Erdős-Gallai
Theorem* (`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.exists_bergeCycle_ge_of_mem_firstEdge_subset`: if $v_i \in e_1 \cap W$
  and $e_i \setminus W = \emptyset$ ($W = V(P) \setminus \{v_0\}$), then $\mathcal{H}$ contains a
  Berge cycle of length at least $r$.
- `Papers.arxiv_2404_00873.incEdgesSet_sdiff_subset_of_mem_firstEdge`: under terminal-edge
  containment on longest Berge paths, if $v_i \in e_1 \cap W$ and $e_i \setminus W \neq \emptyset$,
  then $e_i$ is the first edge of a longest Berge path $Q$ with $E(Q) = E(P)$ and
  $V(Q) \setminus \{a\} = W$, and $N(e_i \setminus W) \subseteq E(P)$.
- `Papers.arxiv_2404_00873.incEdges_pred_subset_of_mem_firstEdge_inter`: under terminal-edge
  containment, if $1 \le i < j \le k$, $v_i \in e_1 \cap W$, and
  $(e_i \cap e_j) \setminus W \neq \emptyset$, then $N(v_{j-1}) \subseteq E(P)$.
- `Papers.arxiv_2404_00873.incEdges_subset_of_mem_firstEdge_inter`: under terminal-edge
  containment, if $1 \le i < j \le k$, $v_j \in e_1 \cap W$, and
  $(e_i \cap e_j) \setminus W \neq \emptyset$, then $N(v_i) \subseteq E(P)$.

## Source correspondence

- `main.tex`, Section 3, Lemma 3.6 (`\label{le3}`, L301–331):
  `exists_bergeCycle_ge_of_mem_firstEdge_subset`, `incEdgesSet_sdiff_subset_of_mem_firstEdge`,
  `incEdges_pred_subset_of_mem_firstEdge_inter`, `incEdges_subset_of_mem_firstEdge_inter`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

section TerminalEdgeReroutings

variable {V : Type*}

private lemma list_eq_zero_cons_drop_one {α : Type*} :
    ∀ (xs : List α) (h : 0 < xs.length), xs = xs[0] :: xs.drop 1
  | [], h => by simp at h
  | _ :: _, _ => rfl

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

private lemma list_split_three {α : Type*} (xs : List α) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    (hm₁₂ : m₁ < m₂) (hm₂ : m₂ < xs.length) :
    xs = xs[0]'(by omega) :: (xs.take m₁).drop 1 ++
      xs[m₁] :: (xs.take m₂).drop (m₁ + 1) ++ xs[m₂] :: xs.drop (m₂ + 1) := by
  have hlen : (xs.take m₂).length = m₂ := List.length_take_of_le hm₂.le
  have hsub := list_split_two (xs.take m₂) hm₁ (by omega)
  have h0 : (xs.take m₂)[0]'(by omega) = xs[0]'(by omega) := List.getElem_take
  have hm₁' : (xs.take m₂)[m₁]'(by omega) = xs[m₁] := List.getElem_take
  have htk : (xs.take m₂).take m₁ = xs.take m₁ := List.take_take.trans (by simp [hm₁₂.le])
  rw [h0, hm₁', htk] at hsub
  have htop := list_split_one xs m₂ hm₂
  rw [hsub] at htop
  simpa [List.append_assoc] using htop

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

private lemma walkSubsegment_pos_vertices_eq {H : Hypergraph V} {u v : V} (P : H.Walk u v)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ P.length) :
    (walkSubsegment P a b hab hb).vertices = (P.vertices.tail.take b).drop (a - 1) := by
  rw [vertices_walkSubsegment]
  conv_lhs => rw [P.vertices_eq_cons_tail]
  rw [List.take_succ_cons]
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  simp

private lemma walkDrop_pos_vertices_eq {H : Hypergraph V} {u v : V} (P : H.Walk u v)
    (a : ℕ) (ha : 1 ≤ a) (hal : a ≤ P.length) :
    (walkDrop P a hal).vertices = P.vertices.tail.drop (a - 1) := by
  rw [vertices_walkDrop]
  conv_lhs => rw [P.vertices_eq_cons_tail]
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  simp

private lemma mem_sdiff_start_iff_mem_tail {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) {x : V} :
    x ∈ ({y : V | y ∈ P.vertices} \ {u}) ↔ x ∈ P.vertices.tail := by
  have hnd := hP.1
  rw [P.vertices_eq_cons_tail, List.nodup_cons] at hnd
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  conv_lhs => rw [P.vertices_eq_cons_tail]
  simp only [List.mem_cons]
  exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun hEq ↦ hnd.1 (hEq ▸ hx)⟩⟩

private lemma getVert_mem_tail_of_pos {H : Hypergraph V} {u v : V} (P : H.Walk u v)
    {m : ℕ} (hm1 : 1 ≤ m) (hml : m ≤ P.length) :
    P.getVert m ∈ P.vertices.tail := by
  have hlt : m - 1 < P.vertices.tail.length := by
    rw [List.length_tail, P.length_vertices]; omega
  have hget := walk_tail_getElem_eq_getVert P (m - 1) hlt
  have hs : m - 1 + 1 = m := by omega
  rw [hs] at hget
  exact List.mem_iff_getElem.mpr ⟨m - 1, hlt, hget⟩

private lemma list_split_three_parts {α : Type*} (xs : List α) {a b : ℕ} (hab : a ≤ b) :
    xs = xs.take a ++ (xs.take b).drop a ++ xs.drop b := by
  have htk : (xs.take b).take a = xs.take a := by simp [List.take_take, hab]
  have h1 := List.take_append_drop a (xs.take b)
  rw [htk] at h1
  rw [h1, List.take_append_drop]

/-- Let `P : H.Walk u v` be a Berge path of length `k` in an `r`-uniform hypergraph `H`, and let
`W = {x | x ∈ P.vertices} \ {u}`. If `1 ≤ i ≤ k`, `P.getVert i ∈ P.edges[0] ∩ W`, and
`P.edges[i - 1] \ W = ∅`, then `H` contains a Berge cycle of length at least `r`. -/
theorem exists_bergeCycle_ge_of_mem_firstEdge_subset {H : Hypergraph V} {r k : ℕ}
    (hu : H.IsUniform r) {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hvi : P.getVert i ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u}))
    (hei : P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega) \
      ({x : V | x ∈ P.vertices} \ {u}) = ∅) :
    ∃ (z : V) (c : H.Walk z z), c.IsCycle ∧ r ≤ c.length := by
  classical
  let W : Set V := {x : V | x ∈ P.vertices} \ {u}
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  let eᵢ := P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have heᵢ_mem : eᵢ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hi2 : 2 ≤ i := by
    rcases eq_or_lt_of_le hi1 with hEq | hgt
    · exfalso
      have hu_e₁ : u ∈ eᵢ := by
        subst hEq
        simpa [eᵢ, Walk.getVert_zero] using (walk_getVert_adj_getEdge P ⟨0, by omega⟩).1
      exact Set.notMem_empty u (hei ▸ ⟨hu_e₁, fun h ↦ h.2 rfl⟩)
    · exact hgt
  have hei_sub : eᵢ ⊆ W := Set.sdiff_eq_empty.mp hei
  let S : Finset ℕ := (Finset.Icc 1 k).filter (fun m ↦ P.getVert m ∈ eᵢ)
  have hi_mem_eᵢ : P.getVert i ∈ eᵢ := by
    have hadj := (walk_getVert_adj_getEdge P ⟨i - 1, by omega⟩).2.1
    have hs : i - 1 + 1 = i := by omega
    rwa [hs] at hadj
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hik⟩, hi_mem_eᵢ⟩
  let t : ℕ := S.max' ⟨i, hiS⟩
  have hit : i ≤ t := Finset.le_max' S i hiS
  have htS : t ∈ S := Finset.max'_mem S ⟨i, hiS⟩
  have htk : t ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp htS).1).2
  have hvt_eᵢ : P.getVert t ∈ eᵢ := (Finset.mem_filter.mp htS).2
  have hrt : r ≤ t := by
    have hsub_img : eᵢ ⊆ (fun m ↦ P.getVert m) '' (S : Set ℕ) := fun x hxe ↦ by
      obtain ⟨hxP, hxu⟩ := hei_sub hxe
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxP
      rw [walk_vertices_getElem_eq_getVert P m hm] at hxe hxP hxu ⊢
      rw [P.length_vertices, hPlen] at hm
      have hm1 : 1 ≤ m := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
        · exact absurd (Walk.getVert_zero P) hxu
        · exact hpos
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hxe⟩), rfl⟩
    have hS_sub : S ⊆ Finset.Icc 1 t := fun m hm ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
        Finset.le_max' S m hm⟩
    calc r = eᵢ.ncard := (hu.ncard_eq heᵢ_mem).symm
      _ ≤ ((fun m ↦ P.getVert m) '' (S : Set ℕ)).ncard :=
          Set.ncard_le_ncard hsub_img (S.finite_toSet.image _)
      _ ≤ (S : Set ℕ).ncard := Set.ncard_image_le S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ (Finset.Icc 1 t).card := Finset.card_le_card hS_sub
      _ = t := by rw [Nat.card_Icc]; omega
  have hv1_e₁ : P.getVert 1 ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
  have he₁_not_drop : e₁ ∉ P.edges.drop 1 := by
    have hnd := hP.2
    rw [list_eq_zero_cons_drop_one P.edges (by rw [P.length_edges]; omega),
      List.nodup_cons] at hnd
    exact hnd.1
  rcases eq_or_lt_of_le hit with hEq_it | hlt
  · let q := walkSubsegment P 1 i hi1 (by omega)
    have hq : q.IsPath := isPath_walkSubsegment hP 1 i hi1 (by omega)
    have he₁_not_q : e₁ ∉ q.edges := by
      rw [edges_walkSubsegment, List.drop_take]
      exact fun hm ↦ he₁_not_drop (List.mem_of_mem_take hm)
    obtain ⟨c, hc, hclen⟩ :=
      isCycle_close_isPath hq (by simp [q]; omega) he₁_mem hvi.1 hv1_e₁ he₁_not_q
    exact ⟨P.getVert i, c, hc, by simp only [q, length_walkSubsegment] at hclen; omega⟩
  · have hvim1_eᵢ : P.getVert (i - 1) ∈ eᵢ :=
      (walk_getVert_adj_getEdge P ⟨i - 1, by omega⟩).1
    have hne_im1_t : P.getVert (i - 1) ≠ P.getVert t :=
      isPath_getVert_ne hP (by omega) (by omega) (by omega)
    let q₁ := walkSubsegment P 1 (i - 1) (by omega) (by omega)
    let q₂ : H.Walk (P.getVert (i - 1)) (P.getVert i) :=
      Walk.cons eᵢ heᵢ_mem hvim1_eᵢ hvt_eᵢ hne_im1_t
        (walkSubsegment P i t (by omega) (by omega)).reverse
    let q := q₁.append q₂
    have hqv : q.vertices.Perm (P.vertices.tail.take t) := by
      rw [walk_vertices_append_eq]
      simp only [q₁, q₂, Walk.vertices_cons, List.tail_cons, Walk.vertices_reverse,
        walkSubsegment_pos_vertices_eq P 1 (i - 1) le_rfl (by omega) (by omega),
        walkSubsegment_pos_vertices_eq P i t hi1 hlt.le (by omega), Nat.sub_self, List.drop_zero]
      have htk' : (P.vertices.tail.take t).take (i - 1) = P.vertices.tail.take (i - 1) := by
        simp [List.take_take, (by omega : i - 1 ≤ t)]
      conv_rhs => rw [← List.take_append_drop (i - 1) (P.vertices.tail.take t), htk']
      rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_reverse]
    have hqe : (e₁ :: q.edges).Perm (P.edges.take t) := by
      have hlen_t : (P.edges.take t).length = t :=
        List.length_take_of_le (by rw [P.length_edges]; omega)
      have hsp := list_split_two (P.edges.take t) (m := i - 1) (by omega) (by omega)
      have hs : i - 1 + 1 = i := by omega
      have h0 : (P.edges.take t)[0]'(by omega) = e₁ := List.getElem_take
      have hm : (P.edges.take t)[i - 1]'(by omega) = eᵢ := List.getElem_take
      have htk_e : (P.edges.take t).take (i - 1) = P.edges.take (i - 1) := by
        simp [List.take_take, (by omega : i - 1 ≤ t)]
      rw [hs, h0, hm, htk_e] at hsp
      refine List.perm_iff_count.mpr fun f ↦ ?_
      rw [hsp]
      simp only [q, q₁, q₂, Walk.edges_append, edges_walkSubsegment, Walk.edges_cons,
        Walk.edges_reverse, List.count_append, List.count_cons, List.count_reverse]
      omega
    have hnd_q := List.nodup_cons.mp (hqe.nodup_iff.mpr hP.2.take)
    have hq : q.IsPath := ⟨hqv.nodup_iff.mpr hP.1.tail.take, hnd_q.2⟩
    obtain ⟨c, hc, hclen⟩ :=
      isCycle_close_isPath hq (by simp [q, q₁, q₂]; omega) he₁_mem hvi.1 hv1_e₁ hnd_q.1
    refine ⟨P.getVert i, c, hc, ?_⟩
    simp only [q, q₁, q₂, Walk.length_append, length_walkSubsegment, Walk.length_cons,
      Walk.length_reverse] at hclen
    omega

private lemma exists_rerouted_firstEdge_of_mem_sdiff {H : Hypergraph V} {k : ℕ}
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hvi : P.getVert i ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u}))
    {z : V} (hz : z ∈ P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega) \
      ({x : V | x ∈ P.vertices} \ {u})) :
    ∃ Q : H.Walk z v, Q.IsPath ∧ Q.length = k ∧
      Q.edges[0]? = some (P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega)) ∧
      {e : Set V | e ∈ Q.edges} = {e : Set V | e ∈ P.edges} ∧
      {x : V | x ∈ Q.vertices} \ {z} = {x : V | x ∈ P.vertices} \ {u} := by
  classical
  have hz_not_tail : z ∉ P.vertices.tail :=
    fun hm ↦ hz.2 ((mem_sdiff_start_iff_mem_tail hP).mpr hm)
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  let eᵢ := P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have heᵢ_mem : eᵢ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hv1_e₁ : P.getVert 1 ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · have hzv1 : z ≠ P.getVert 1 :=
      fun hEq ↦ hz_not_tail (hEq ▸ getVert_mem_tail_of_pos P le_rfl (by omega))
    let Q : H.Walk z v := Walk.cons e₁ he₁_mem hz.1 hv1_e₁ hzv1 (walkDrop P 1 (by omega))
    have hQe : Q.edges = P.edges := by
      simp only [Q, e₁, Walk.edges_cons, edges_walkDrop]
      exact (list_eq_zero_cons_drop_one P.edges (by rw [P.length_edges]; omega)).symm
    have hQv : Q.vertices = z :: P.vertices.tail := by
      simp [Q, walkDrop_pos_vertices_eq P 1 le_rfl (by omega)]
    have hQ : Q.IsPath :=
      ⟨by rw [hQv]; exact List.nodup_cons.mpr ⟨hz_not_tail, hP.1.tail⟩, hQe ▸ hP.2⟩
    refine ⟨Q, hQ, by rw [← Q.length_edges, hQe, P.length_edges, hPlen],
      by simp [Q, e₁], by rw [hQe], ?_⟩
    ext x
    rw [mem_sdiff_start_iff_mem_tail hQ, mem_sdiff_start_iff_mem_tail hP, hQv, List.tail_cons]
  · have hvim1_eᵢ : P.getVert (i - 1) ∈ eᵢ :=
      (walk_getVert_adj_getEdge P ⟨i - 1, by omega⟩).1
    have hzv_im1 : z ≠ P.getVert (i - 1) :=
      fun hEq ↦ hz_not_tail (hEq ▸ getVert_mem_tail_of_pos P (by omega) (by omega))
    have hne_1_i : P.getVert 1 ≠ P.getVert i :=
      isPath_getVert_ne hP (by omega) (by omega) (by omega)
    let q₁ : H.Walk z (P.getVert 1) :=
      Walk.cons eᵢ heᵢ_mem hz.1 hvim1_eᵢ hzv_im1
        (walkSubsegment P 1 (i - 1) (by omega) (by omega)).reverse
    let q₂ : H.Walk (P.getVert 1) v :=
      Walk.cons e₁ he₁_mem hv1_e₁ hvi.1 hne_1_i (walkDrop P i (by omega))
    let Q := q₁.append q₂
    have hQv : Q.vertices.Perm (z :: P.vertices.tail) := by
      rw [walk_vertices_append_eq]
      simp only [q₁, q₂, Walk.vertices_cons, List.tail_cons, Walk.vertices_reverse,
        walkSubsegment_pos_vertices_eq P 1 (i - 1) le_rfl (by omega) (by omega),
        walkDrop_pos_vertices_eq P i (by omega) (by omega), Nat.sub_self, List.drop_zero]
      conv_rhs => rw [← List.take_append_drop (i - 1) P.vertices.tail]
      rw [List.perm_iff_count]
      intro a; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hQe : Q.edges.Perm P.edges := by
      have hsp := list_split_two P.edges (m := i - 1) (by omega) (by rw [P.length_edges]; omega)
      have hs : i - 1 + 1 = i := by omega
      rw [hs] at hsp
      refine List.perm_iff_count.mpr fun f ↦ ?_
      rw [hsp]
      simp only [Q, q₁, q₂, e₁, eᵢ, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
        edges_walkSubsegment, edges_walkDrop, List.count_append, List.count_cons,
        List.count_reverse]
      omega
    have hQ : Q.IsPath :=
      ⟨hQv.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz_not_tail, hP.1.tail⟩),
        hQe.nodup_iff.mpr hP.2⟩
    have hQtail : Q.vertices.tail.Perm P.vertices.tail := by
      rw [Q.vertices_eq_cons_tail] at hQv
      exact (List.perm_cons z).mp hQv
    refine ⟨Q, hQ,
      by rw [← Q.length_edges, hQe.length_eq, P.length_edges, hPlen],
      by simp [Q, q₁, eᵢ, Walk.edges_append], by ext e; exact hQe.mem_iff, ?_⟩
    ext x
    rw [mem_sdiff_start_iff_mem_tail hQ, mem_sdiff_start_iff_mem_tail hP]
    exact hQtail.mem_iff

/-- Suppose every Berge path of maximum length `k` contains all hyperedges incident to its start
vertex, and let `P : H.Walk u v` be a Berge path of length `k` with
`W = {x | x ∈ P.vertices} \ {u}`. If `1 ≤ i ≤ k`, `P.getVert i ∈ P.edges[0] ∩ W`, and
`(P.edges[i - 1] \ W).Nonempty`, then `P.edges[i - 1]` is the first hyperedge of some Berge path
`Q` of length `k` having the same edge set as `P` and `{x | x ∈ Q.vertices} \ {a} = W`, and
`incEdgesSet H (P.edges[i - 1] \ W)` is contained in `{e | e ∈ P.edges}`. -/
theorem incEdgesSet_sdiff_subset_of_mem_firstEdge {H : Hypergraph V} {k : ℕ}
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hvi : P.getVert i ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u}))
    (hei : (P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega) \
      ({x : V | x ∈ P.vertices} \ {u})).Nonempty) :
    (∃ (a b : V) (Q : H.Walk a b), Q.IsPath ∧ Q.length = k ∧
      Q.edges[0]? = some (P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega)) ∧
      {e : Set V | e ∈ Q.edges} = {e : Set V | e ∈ P.edges} ∧
      {x : V | x ∈ Q.vertices} \ {a} = {x : V | x ∈ P.vertices} \ {u}) ∧
    incEdgesSet H (P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega) \
      ({x : V | x ∈ P.vertices} \ {u})) ⊆ {e : Set V | e ∈ P.edges} := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hei
    obtain ⟨Q₀, hQ₀, hQ₀len, hQ₀first, hQ₀edges, hQ₀W⟩ :=
      exists_rerouted_firstEdge_of_mem_sdiff hP hPlen hi1 hik hvi hz₀
    exact ⟨z₀, v, Q₀, hQ₀, hQ₀len, hQ₀first, hQ₀edges, hQ₀W⟩
  · intro e he
    obtain ⟨heE, z, hze, hz_sdiff⟩ := mem_incEdgesSet_iff.mp he
    obtain ⟨Q, hQ, hQlen, -, hQedges, -⟩ :=
      exists_rerouted_firstEdge_of_mem_sdiff hP hPlen hi1 hik hvi hz_sdiff
    exact hQedges ▸ hterm Q hQ hQlen ⟨heE, hze⟩

/-- Under the terminal-edge containment hypothesis for Berge paths of length `k`, if
`1 ≤ i < j ≤ k`, `P.getVert i ∈ P.edges[0] ∩ W`, and `((P.edges[i - 1] ∩ P.edges[j - 1]) \ W)` is
nonempty (`W = {x | x ∈ P.vertices} \ {u}`), then `H.incEdges (P.getVert (j - 1))` is contained in
`{e | e ∈ P.edges}`. -/
theorem incEdges_pred_subset_of_mem_firstEdge_inter {H : Hypergraph V} {k : ℕ}
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k)
    (hvi : P.getVert i ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u}))
    (heij : ((P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega) ∩
      P.edges[j - 1]'(by rw [P.length_edges, hPlen]; omega)) \
      ({x : V | x ∈ P.vertices} \ {u})).Nonempty) :
    H.incEdges (P.getVert (j - 1)) ⊆ {e : Set V | e ∈ P.edges} := by
  classical
  obtain ⟨z, ⟨hzi, hzj⟩, hz_notW⟩ := heij
  have hz_not_tail : z ∉ P.vertices.tail :=
    fun hm ↦ hz_notW ((mem_sdiff_start_iff_mem_tail hP).mpr hm)
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  let eᵢ := P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega)
  let eⱼ := P.edges[j - 1]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have heᵢ_mem : eᵢ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have heⱼ_mem : eⱼ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hv1_e₁ : P.getVert 1 ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
  have hvj_eⱼ : P.getVert j ∈ eⱼ := by
    have hadj := (walk_getVert_adj_getEdge P ⟨j - 1, by omega⟩).2.1
    have hs : j - 1 + 1 = j := by omega
    rwa [hs] at hadj
  have hzvj : z ≠ P.getVert j :=
    fun hEq ↦ hz_not_tail (hEq ▸ getVert_mem_tail_of_pos P (by omega) (by omega))
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · have hv1z : P.getVert 1 ≠ z :=
      fun hEq ↦ hz_not_tail (hEq.symm ▸ getVert_mem_tail_of_pos P le_rfl (by omega))
    let q₁ := (walkSubsegment P 1 (j - 1) (by omega) (by omega)).reverse
    let q₂ : H.Walk (P.getVert 1) v :=
      Walk.cons e₁ he₁_mem hv1_e₁ hzi hv1z
        (Walk.cons eⱼ heⱼ_mem hzj hvj_eⱼ hzvj (walkDrop P j (by omega)))
    let Q := q₁.append q₂
    have hQv : Q.vertices.Perm (z :: P.vertices.tail) := by
      rw [walk_vertices_append_eq]
      simp only [q₁, q₂, Walk.vertices_reverse,
        walkSubsegment_pos_vertices_eq P 1 (j - 1) le_rfl (by omega) (by omega),
        Walk.vertices_cons, List.tail_cons, walkDrop_pos_vertices_eq P j (by omega) (by omega),
        Nat.sub_self, List.drop_zero]
      conv_rhs => rw [← List.take_append_drop (j - 1) P.vertices.tail]
      rw [List.perm_iff_count]
      intro a; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hQe : Q.edges.Perm P.edges := by
      have hsp := list_split_two P.edges (m := j - 1) (by omega) (by rw [P.length_edges]; omega)
      have hs : j - 1 + 1 = j := by omega
      rw [hs] at hsp
      simp only [Q, q₁, q₂, e₁, eⱼ, Walk.edges_append, Walk.edges_reverse, edges_walkSubsegment,
        Walk.edges_cons, edges_walkDrop]
      conv_rhs => rw [hsp]
      rw [List.perm_iff_count]
      intro f; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hQ : Q.IsPath :=
      ⟨hQv.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz_not_tail, hP.1.tail⟩),
        hQe.nodup_iff.mpr hP.2⟩
    have hQlen : Q.length = k := by rw [← Q.length_edges, hQe.length_eq, P.length_edges, hPlen]
    exact fun e he ↦ hQe.mem_iff.mp (hterm Q hQ hQlen he)
  · have hvim1_eᵢ : P.getVert (i - 1) ∈ eᵢ :=
      (walk_getVert_adj_getEdge P ⟨i - 1, by omega⟩).1
    have hvim1_z : P.getVert (i - 1) ≠ z :=
      fun hEq ↦ hz_not_tail (hEq.symm ▸ getVert_mem_tail_of_pos P (by omega) (by omega))
    have hvi_1 : P.getVert i ≠ P.getVert 1 :=
      isPath_getVert_ne hP (by omega) (by omega) (by omega)
    let q₁ := (walkSubsegment P i (j - 1) (by omega) (by omega)).reverse
    let q₂ : H.Walk (P.getVert i) (P.getVert (i - 1)) :=
      Walk.cons e₁ he₁_mem hvi.1 hv1_e₁ hvi_1 (walkSubsegment P 1 (i - 1) (by omega) (by omega))
    let q₃ : H.Walk (P.getVert (i - 1)) v :=
      Walk.cons eᵢ heᵢ_mem hvim1_eᵢ hzi hvim1_z
        (Walk.cons eⱼ heⱼ_mem hzj hvj_eⱼ hzvj (walkDrop P j (by omega)))
    let Q := q₁.append (q₂.append q₃)
    have hQv : Q.vertices.Perm (z :: P.vertices.tail) := by
      rw [walk_vertices_append_eq, walk_vertices_append_eq]
      simp only [q₁, q₂, q₃, Walk.vertices_reverse,
        walkSubsegment_pos_vertices_eq P i (j - 1) (by omega) (by omega) (by omega),
        walkSubsegment_pos_vertices_eq P 1 (i - 1) le_rfl (by omega) (by omega),
        Walk.vertices_cons, List.cons_append, List.tail_cons,
        walkDrop_pos_vertices_eq P j (by omega) (by omega), Nat.sub_self, List.drop_zero]
      conv_rhs => rw [list_split_three_parts P.vertices.tail (a := i - 1) (b := j - 1) (by omega)]
      rw [List.perm_iff_count]
      intro a; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hQe : Q.edges.Perm P.edges := by
      have hsp := list_split_three P.edges (m₁ := i - 1) (m₂ := j - 1)
        (by omega) (by omega) (by rw [P.length_edges]; omega)
      have hsi : i - 1 + 1 = i := by omega
      have hsj : j - 1 + 1 = j := by omega
      rw [hsi, hsj] at hsp
      simp only [Q, q₁, q₂, q₃, e₁, eᵢ, eⱼ, Walk.edges_append, Walk.edges_reverse,
        edges_walkSubsegment, Walk.edges_cons, edges_walkDrop]
      conv_rhs => rw [hsp]
      rw [List.perm_iff_count]
      intro f; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hQ : Q.IsPath :=
      ⟨hQv.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz_not_tail, hP.1.tail⟩),
        hQe.nodup_iff.mpr hP.2⟩
    have hQlen : Q.length = k := by rw [← Q.length_edges, hQe.length_eq, P.length_edges, hPlen]
    exact fun e he ↦ hQe.mem_iff.mp (hterm Q hQ hQlen he)

/-- Under the terminal-edge containment hypothesis for Berge paths of length `k`, if
`1 ≤ i < j ≤ k`, `P.getVert j ∈ P.edges[0] ∩ W`, and `((P.edges[i - 1] ∩ P.edges[j - 1]) \ W)` is
nonempty (`W = {x | x ∈ P.vertices} \ {u}`), then `H.incEdges (P.getVert i)` is contained in
`{e | e ∈ P.edges}`. -/
theorem incEdges_subset_of_mem_firstEdge_inter {H : Hypergraph V} {k : ℕ}
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k)
    (hvj : P.getVert j ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u}))
    (heij : ((P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega) ∩
      P.edges[j - 1]'(by rw [P.length_edges, hPlen]; omega)) \
      ({x : V | x ∈ P.vertices} \ {u})).Nonempty) :
    H.incEdges (P.getVert i) ⊆ {e : Set V | e ∈ P.edges} := by
  classical
  obtain ⟨z, ⟨hzi, hzj⟩, hz_notW⟩ := heij
  have hz_not_tail : z ∉ P.vertices.tail :=
    fun hm ↦ hz_notW ((mem_sdiff_start_iff_mem_tail hP).mpr hm)
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  let eᵢ := P.edges[i - 1]'(by rw [P.length_edges, hPlen]; omega)
  let eⱼ := P.edges[j - 1]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have heᵢ_mem : eᵢ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have heⱼ_mem : eⱼ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hv1_e₁ : P.getVert 1 ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
  have hvjm1_eⱼ : P.getVert (j - 1) ∈ eⱼ :=
    (walk_getVert_adj_getEdge P ⟨j - 1, by omega⟩).1
  have hvjm1_z : P.getVert (j - 1) ≠ z :=
    fun hEq ↦ hz_not_tail (hEq.symm ▸ getVert_mem_tail_of_pos P (by omega) (by omega))
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · have hzvj : z ≠ P.getVert j :=
      fun hEq ↦ hz_not_tail (hEq ▸ getVert_mem_tail_of_pos P (by omega) (by omega))
    let q₁ := walkSubsegment P 1 (j - 1) (by omega) (by omega)
    let q₂ : H.Walk (P.getVert (j - 1)) v :=
      Walk.cons eⱼ heⱼ_mem hvjm1_eⱼ hzj hvjm1_z
        (Walk.cons e₁ he₁_mem hzi hvj.1 hzvj (walkDrop P j (by omega)))
    let Q := q₁.append q₂
    have hQv : Q.vertices.Perm (z :: P.vertices.tail) := by
      rw [walk_vertices_append_eq]
      simp only [q₁, q₂, walkSubsegment_pos_vertices_eq P 1 (j - 1) le_rfl (by omega) (by omega),
        Walk.vertices_cons, List.tail_cons, walkDrop_pos_vertices_eq P j (by omega) (by omega),
        Nat.sub_self, List.drop_zero]
      conv_rhs => rw [← List.take_append_drop (j - 1) P.vertices.tail]
      rw [List.perm_iff_count]
      intro a; simp only [List.count_append, List.count_cons]; omega
    have hQe : Q.edges.Perm P.edges := by
      have hsp := list_split_two P.edges (m := j - 1) (by omega) (by rw [P.length_edges]; omega)
      have hs : j - 1 + 1 = j := by omega
      rw [hs] at hsp
      simp only [Q, q₁, q₂, e₁, eⱼ, Walk.edges_append, edges_walkSubsegment, Walk.edges_cons,
        edges_walkDrop]
      conv_rhs => rw [hsp]
      rw [List.perm_iff_count]
      intro f; simp only [List.count_append, List.count_cons]; omega
    have hQ : Q.IsPath :=
      ⟨hQv.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz_not_tail, hP.1.tail⟩),
        hQe.nodup_iff.mpr hP.2⟩
    have hQlen : Q.length = k := by rw [← Q.length_edges, hQe.length_eq, P.length_edges, hPlen]
    exact fun e he ↦ hQe.mem_iff.mp (hterm Q hQ hQlen he)
  · have hvim1_eᵢ : P.getVert (i - 1) ∈ eᵢ :=
      (walk_getVert_adj_getEdge P ⟨i - 1, by omega⟩).1
    have hzv_im1 : z ≠ P.getVert (i - 1) :=
      fun hEq ↦ hz_not_tail (hEq ▸ getVert_mem_tail_of_pos P (by omega) (by omega))
    have hv1_j : P.getVert 1 ≠ P.getVert j :=
      isPath_getVert_ne hP (by omega) (by omega) (by omega)
    let q₁ := walkSubsegment P i (j - 1) (by omega) (by omega)
    let q₂ : H.Walk (P.getVert (j - 1)) (P.getVert 1) :=
      Walk.cons eⱼ heⱼ_mem hvjm1_eⱼ hzj hvjm1_z
        (Walk.cons eᵢ heᵢ_mem hzi hvim1_eᵢ hzv_im1
          (walkSubsegment P 1 (i - 1) (by omega) (by omega)).reverse)
    let q₃ : H.Walk (P.getVert 1) v :=
      Walk.cons e₁ he₁_mem hv1_e₁ hvj.1 hv1_j (walkDrop P j (by omega))
    let Q := q₁.append (q₂.append q₃)
    have hQv : Q.vertices.Perm (z :: P.vertices.tail) := by
      rw [walk_vertices_append_eq, walk_vertices_append_eq]
      simp only [q₁, q₂, q₃, Walk.vertices_cons, List.cons_append, List.tail_cons,
        Walk.vertices_reverse,
        walkSubsegment_pos_vertices_eq P i (j - 1) (by omega) (by omega) (by omega),
        walkSubsegment_pos_vertices_eq P 1 (i - 1) le_rfl (by omega) (by omega),
        walkDrop_pos_vertices_eq P j (by omega) (by omega), Nat.sub_self, List.drop_zero]
      conv_rhs => rw [list_split_three_parts P.vertices.tail (a := i - 1) (b := j - 1) (by omega)]
      rw [List.perm_iff_count]
      intro a; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hQe : Q.edges.Perm P.edges := by
      have hsp := list_split_three P.edges (m₁ := i - 1) (m₂ := j - 1)
        (by omega) (by omega) (by rw [P.length_edges]; omega)
      have hsi : i - 1 + 1 = i := by omega
      have hsj : j - 1 + 1 = j := by omega
      rw [hsi, hsj] at hsp
      simp only [Q, q₁, q₂, q₃, e₁, eᵢ, eⱼ, Walk.edges_append, edges_walkSubsegment,
        Walk.edges_cons, Walk.edges_reverse, edges_walkDrop]
      conv_rhs => rw [hsp]
      rw [List.perm_iff_count]
      intro f; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
    have hQ : Q.IsPath :=
      ⟨hQv.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz_not_tail, hP.1.tail⟩),
        hQe.nodup_iff.mpr hP.2⟩
    have hQlen : Q.length = k := by rw [← Q.length_edges, hQe.length_eq, P.length_edges, hPlen]
    exact fun e he ↦ hQe.mem_iff.mp (hterm Q hQ hQlen he)

end TerminalEdgeReroutings

end Papers.arxiv_2404_00873
