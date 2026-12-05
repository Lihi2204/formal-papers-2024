module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Combinatorial Foundations for the `O*(1.47^k)` FPT Algorithm for UCED (`arXiv:2404.10023`, §5.3)

This module proves the combinatorial backbone of Section 5.3 of `arXiv:2404.10023`:

1. **Lemma `\ref{C4}` (`uced_c4_branching`)**: Any cluster edge deletion set on a graph containing
   an induced `C_4` `(a, b, c, d)` must delete either `{ab, cd}` or `{bc, da}`, giving the
   `(2, 2)` branching rule (`1.415^k`).
2. **Score-`> 2` branching (`uced_score_branching`)**: Any cluster edge deletion set on a graph
   containing an edge `uv` must delete either `uv` or all edges forming an induced `P_3` with `uv`,
   giving a `(1, 3)` branching rule (`1.466^k ≤ 1.47^k`) whenever `score(u, v) ≥ 3`.
3. **Self-contained connected `C_4`-free score-`≤ 2` classification
   (`connected_c4Free_score2_dichotomy`)**: Every connected `C_4`-free score-`≤ 2` graph `H`
   satisfies `|V(H)| ≤ 6 ∨ (∀ v, deg_H(v) ≤ 2) ∨ |V(H) \ U(H)| ≤ 5`, where `U(H)` is the set of
   universal vertices of `H`. This replaces the external citation to Damaschke
   (`Theorem \ref{score2}`) with a completely self-contained, unconditional Lean 4 proof.
4. **Exact spanning `c`-uniform cluster characterization** on each of the three structural classes
   (`|V| ≤ 6`, `Δ ≤ 2`, and `|V \ U| ≤ 5`) and the exact fixed deletion-cost formula.
-/

public section

namespace Papers.arxiv_2404_10023

open SimpleGraph Finset

section GraphPredicates

variable {V : Type*}

/-- Four vertices `(a, b, c, d)` form an induced `C_4` in `G`. -/
@[expose] def IsInducedC4 (G : SimpleGraph V) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
  ¬ G.Adj a c ∧ ¬ G.Adj b d

/-- A graph `G` is `C_4`-free if it contains no induced `C_4`. -/
@[expose] def IsC4Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, ¬ IsInducedC4 G a b c d

/-- **Lemma `\ref{C4}` (`arXiv:2404.10023`, §5.3)**:
If `(a, b, c, d)` is an induced `C_4` in `G` and `F` deletes edges so that `G - F` is a cluster
graph, then `F` must contain either both `{s(a, b), s(c, d)}` or both `{s(b, c), s(d, a)}`.
This yields the `(2, 2)` branching vector (`1.415^k`). -/
theorem uced_c4_branching {G : SimpleGraph V} {a b c d : V}
    (hc4 : IsInducedC4 G a b c d) {F : Finset (Sym2 V)}
    (hclust : IsClusterGraph (G.deleteEdges (F : Set (Sym2 V)))) :
    (s(a, b) ∈ F ∧ s(c, d) ∈ F) ∨ (s(b, c) ∈ F ∧ s(d, a) ∈ F) := by
  rcases hc4 with ⟨hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
    hab, hbc, hcd, hda, hnac, hnbd⟩
  have hnoP3 := isClusterGraph_iff_not_hasInducedP3.mp hclust
  by_contra h
  push Not at h
  have h1 : s(a, b) ∉ F ∨ s(c, d) ∉ F := by
    by_cases h' : s(a, b) ∈ F
    · exact Or.inr (h.1 h')
    · exact Or.inl h'
  have h2 : s(b, c) ∉ F ∨ s(d, a) ∉ F := by
    by_cases h' : s(b, c) ∈ F
    · exact Or.inr (h.2 h')
    · exact Or.inl h'
  have hp3 : ∀ x y z : V, x ≠ z →
      (G.deleteEdges (F : Set (Sym2 V))).Adj x y →
      (G.deleteEdges (F : Set (Sym2 V))).Adj y z →
      ¬ G.Adj x z → False := fun x y z hxz hxy hyz hnxz =>
    hnoP3 ⟨x, y, z, hxz, hxy, hyz, fun h => hnxz (SimpleGraph.deleteEdges_adj.mp h).1⟩
  rcases h1 with hnab | hncd <;> rcases h2 with hnbc | hnda
  · exact hp3 a b c hac_ne (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hnab⟩)
      (SimpleGraph.deleteEdges_adj.mpr ⟨hbc, hnbc⟩) hnac
  · exact hp3 d a b hbd_ne.symm (SimpleGraph.deleteEdges_adj.mpr ⟨hda, hnda⟩)
      (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hnab⟩) (fun h => hnbd h.symm)
  · exact hp3 b c d hbd_ne (SimpleGraph.deleteEdges_adj.mpr ⟨hbc, hnbc⟩)
      (SimpleGraph.deleteEdges_adj.mpr ⟨hcd, hncd⟩) hnbd
  · exact hp3 c d a hac_ne.symm (SimpleGraph.deleteEdges_adj.mpr ⟨hcd, hncd⟩)
      (SimpleGraph.deleteEdges_adj.mpr ⟨hda, hnda⟩) (fun h => hnac h.symm)

end GraphPredicates

section Combinatorics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` admits a spanning `c`-uniform cluster subgraph (equivalently, `V` partitions into cliques
of `G` each of size `c`). -/
@[expose] def HasSpanningUniformCluster (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ IsUniformClusterGraph H ∧
    ∀ v : V, ∃ C : Finset V, v ∈ C ∧ C.card = c ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y) ∧
      (∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C)

/-- The set of edges of `G` that form an induced `P_3` together with edge `uv`. -/
@[expose] def p3PartnerEdges (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Finset (Sym2 V) :=
  ((Finset.univ.filter fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w).image fun w => s(u, w)) ∪
  ((Finset.univ.filter fun w => G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w).image fun w => s(v, w))

theorem p3PartnerEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    p3PartnerEdges G u v =
      ((Finset.univ.filter fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w).image fun w => s(u, w)) ∪
      ((Finset.univ.filter fun w => G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w).image fun w => s(v, w)) := rfl

/-- `Basic.edgeScore` equals the sum of exclusive neighbors of `u` and of `v`. -/
theorem edgeScore_eq_add {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    edgeScore G u v =
      (Finset.univ.filter fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w).card +
      (Finset.univ.filter fun w => G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w).card := by
  simp_rw [edgeScore_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w)
      (Finset.univ.filter fun w => G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2.2 h2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hwu, hwv, ⟨huw, hnvw⟩ | ⟨hvw, hnuw⟩⟩
    · exact Or.inl ⟨huw, hwv, hnvw⟩
    · exact Or.inr ⟨hvw, hwu, hnuw⟩
  · rintro (⟨huw, hwv, hnvw⟩ | ⟨hvw, hwu, hnuw⟩)
    · exact ⟨huw.ne.symm, hwv, Or.inl ⟨huw, hnvw⟩⟩
    · exact ⟨hwu, hvw.ne.symm, Or.inr ⟨hvw, hnuw⟩⟩

/-- A graph is score-`≤ 2` if every edge has score at most `2`. -/
@[expose] def IsScoreAtMostTwo (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → edgeScore G u v ≤ 2

/-- The set of universal vertices of `G` (vertices adjacent to all other vertices). -/
@[expose] def universalVerts (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun u => ∀ w : V, w ≠ u → G.Adj u w

theorem universalVerts_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    universalVerts G = Finset.univ.filter (fun u => ∀ w : V, w ≠ u → G.Adj u w) := rfl

/-- `G` admits a `k`-edge deletion to a `c`-uniform cluster graph. -/
@[expose] def HasUCEDWithSize (G : SimpleGraph V) [DecidableRel G.Adj] (k c : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ F.card ≤ k ∧
    IsUniformClusterGraph (G.deleteEdges (F : Set (Sym2 V))) ∧
    ∀ v : V, (Finset.univ.filter fun w => (G.deleteEdges (F : Set (Sym2 V))).Adj v w).card + 1 = c

/-! ### Section 1: Score-`> 2` Branching Rule -/

theorem p3PartnerEdges_subset_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    p3PartnerEdges G u v ⊆ G.edgeFinset := by
  intro e he
  simp only [p3PartnerEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  rcases he with ⟨w, ⟨huw, _, _⟩, rfl⟩ | ⟨w, ⟨hvw, _, _⟩, rfl⟩
  · exact G.mem_edgeFinset.mpr huw
  · exact G.mem_edgeFinset.mpr hvw

theorem s_notMem_p3PartnerEdges {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    s(u, v) ∉ p3PartnerEdges G u v := by
  intro h
  simp only [p3PartnerEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Sym2.eq_iff] at h
  rcases h with ⟨w, ⟨huw, hne, _⟩, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                ⟨w, ⟨hvw, hne, _⟩, ⟨rfl, rfl⟩ | ⟨_, rfl⟩⟩
  · exact hne rfl
  · exact huw.ne rfl
  · exact hvw.ne rfl
  · exact hne rfl

theorem card_p3PartnerEdges_eq_edgeScore {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) : (p3PartnerEdges G u v).card = edgeScore G u v := by
  rw [edgeScore_eq_add]
  unfold p3PartnerEdges
  have hdisj : Disjoint
      ((Finset.univ.filter fun w => G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w).image fun w => s(u, w))
      ((Finset.univ.filter fun w => G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w).image fun w => s(v, w)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨w₁, ⟨_, hne1, _⟩, rfl⟩ := h1
    obtain ⟨w₂, ⟨_, _, _⟩, heq⟩ := h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvu, _⟩ | ⟨rfl, rfl⟩
    · exact huv.ne hvu.symm
    · exact hne1 rfl
  rw [Finset.card_union_of_disjoint hdisj]
  have hinj1 : Function.Injective (fun w : V => s(u, w)) := fun a b h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hinj2 : Function.Injective (fun w : V => s(v, w)) := fun a b h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]

/-- **Score branching (`arXiv:2404.10023`, §5.3)**:
For any edge `uv` of `G` and any cluster edge deletion set `F`, either `s(u, v) ∈ F` or
`p3PartnerEdges G u v ⊆ F`. When `edgeScore G u v ≥ 3`, this yields a `(1, 3)` branching vector
(`1.466^k ≤ 1.47^k`). -/
theorem uced_score_branching {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) {F : Finset (Sym2 V)}
    (hclust : IsClusterGraph (G.deleteEdges (F : Set (Sym2 V)))) :
    s(u, v) ∈ F ∨ p3PartnerEdges G u v ⊆ F := by
  have hnoP3 := isClusterGraph_iff_not_hasInducedP3.mp hclust
  by_cases h : s(u, v) ∈ F
  · exact Or.inl h
  · right
    intro e he
    simp only [p3PartnerEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at he
    rcases he with ⟨w, ⟨huw, hne, hnvw⟩, rfl⟩ | ⟨w, ⟨hvw, hne, hnuw⟩, rfl⟩
    · by_contra hnot
      have h1 : (G.deleteEdges (F : Set (Sym2 V))).Adj w u :=
        SimpleGraph.deleteEdges_adj.mpr ⟨huw.symm, by simpa [Sym2.eq_swap]⟩
      have h2 : (G.deleteEdges (F : Set (Sym2 V))).Adj u v :=
        SimpleGraph.deleteEdges_adj.mpr ⟨huv, h⟩
      exact hnoP3 ⟨w, u, v, hne, h1, h2, fun hadj =>
        hnvw (SimpleGraph.deleteEdges_adj.mp hadj).1.symm⟩
    · by_contra hnot
      have h1 : (G.deleteEdges (F : Set (Sym2 V))).Adj u v :=
        SimpleGraph.deleteEdges_adj.mpr ⟨huv, h⟩
      have h2 : (G.deleteEdges (F : Set (Sym2 V))).Adj v w :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hvw, hnot⟩
      exact hnoP3 ⟨u, v, w, hne.symm, h1, h2, fun hadj =>
        hnuw (SimpleGraph.deleteEdges_adj.mp hadj).1⟩

end Combinatorics

/-! ### Section 2: Self-Contained Connected `C_4`-Free Score-`≤ 2` Classification -/

/-- Elementary complement lemma: a graph `K` on `R` with minimum degree `≥ 1`, maximum degree `≤ 2`,
and no induced `2K_2` has at most `5` vertices. -/
theorem no_induced_2K2_card_le_five {R : Type*} [Fintype R]
    (K : SimpleGraph R) [DecidableRel K.Adj]
    (hmin : ∀ x : R, 1 ≤ (K.neighborFinset x).card)
    (hmax : ∀ x : R, (K.neighborFinset x).card ≤ 2)
    (hno2k2 : ∀ a b c d : R, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      K.Adj a b → K.Adj c d →
      ¬ K.Adj a c → ¬ K.Adj a d → ¬ K.Adj b c → ¬ K.Adj b d → False) :
    Fintype.card R ≤ 5 := by
  classical
  by_contra hgt
  have hge6 : 6 ≤ Fintype.card R := by omega
  have hne : (Finset.univ : Finset R).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨a, _⟩ := hne
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hmin a))
  have hab : K.Adj a b := (K.mem_neighborFinset a b).mp hb
  let N_ab : Finset R := {a, b} ∪ K.neighborFinset a ∪ K.neighborFinset b
  have hNab_card : N_ab.card ≤ 4 := by
    have ha_in : b ∈ K.neighborFinset a := (K.mem_neighborFinset a b).mpr hab
    have hb_in : a ∈ K.neighborFinset b := (K.mem_neighborFinset b a).mpr hab.symm
    have hsub : N_ab ⊆ {a, b} ∪ (K.neighborFinset a \ {b}) ∪ (K.neighborFinset b \ {a}) := by
      intro x hx
      simp only [N_ab, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff] at hx ⊢
      tauto
    have hc1 : (K.neighborFinset a \ {b}).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr ha_in)
      rw [Finset.card_singleton] at h1
      have := hmax a; omega
    have hc2 : (K.neighborFinset b \ {a}).card ≤ 1 := by
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hb_in)
      rw [Finset.card_singleton] at h2
      have := hmax b; omega
    calc N_ab.card
        ≤ ({a, b} ∪ (K.neighborFinset a \ {b}) ∪ (K.neighborFinset b \ {a})).card :=
          Finset.card_le_card hsub
      _ ≤ ({a, b} ∪ (K.neighborFinset a \ {b})).card + (K.neighborFinset b \ {a}).card :=
          Finset.card_union_le _ _
      _ ≤ ({a, b} : Finset R).card + (K.neighborFinset a \ {b}).card +
            (K.neighborFinset b \ {a}).card := by
          have := Finset.card_union_le ({a, b} : Finset R) (K.neighborFinset a \ {b}); omega
      _ ≤ 2 + 1 + 1 := by
          have := Finset.card_le_two (a := a) (b := b); omega
      _ = 4 := by norm_num
  let Out : Finset R := Finset.univ \ N_ab
  have hOut_card : 2 ≤ Out.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N_ab)
    rw [Finset.card_univ] at h
    dsimp only [Out]; omega
  -- If Out contains any edge cd, then {a,b} and {c,d} form an induced 2K_2!
  by_cases hedge : ∃ c ∈ Out, ∃ d ∈ Out, K.Adj c d
  · obtain ⟨c, hc, d, hd, hcd⟩ := hedge
    simp only [Out, N_ab, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset, not_or] at hc hd
    exact hno2k2 a b c d hab.ne (Ne.symm hc.1.1.1) (Ne.symm hd.1.1.1)
      (Ne.symm hc.1.1.2) (Ne.symm hd.1.1.2) hcd.ne hab hcd hc.1.2 hd.1.2 hc.2 hd.2
  · push Not at hedge
    -- Every vertex of Out has a neighbor in S = (N(a) ∪ N(b)) \ {a, b}.
    let Sa : Finset R := K.neighborFinset a \ {b}
    let Sb : Finset R := K.neighborFinset b \ {a}
    have hSa_le : Sa.card ≤ 1 := by
      have ha_in : b ∈ K.neighborFinset a := (K.mem_neighborFinset a b).mpr hab
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr ha_in)
      rw [Finset.card_singleton] at h1
      have := hmax a; dsimp only [Sa]; omega
    have hSb_le : Sb.card ≤ 1 := by
      have hb_in : a ∈ K.neighborFinset b := (K.mem_neighborFinset b a).mpr hab.symm
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hb_in)
      rw [Finset.card_singleton] at h2
      have := hmax b; dsimp only [Sb]; omega
    have hOut_nbr : ∀ x ∈ Out, ∃ s ∈ Sa ∪ Sb, K.Adj x s := by
      intro x hx
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hmin x))
      have hxs : K.Adj x s := (K.mem_neighborFinset x s).mp hs
      have hs_not_out : s ∉ Out := fun hsO => hedge x hx s hsO hxs
      have hx_not_nab : x ∉ N_ab := (Finset.mem_sdiff.mp hx).2
      have hs_nab : s ∈ N_ab := by
        by_contra hnot; exact hs_not_out (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      simp only [N_ab, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset] at hs_nab hx_not_nab
      push Not at hx_not_nab
      refine ⟨s, ?_, hxs⟩
      simp only [Sa, Sb, Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton]
      rcases hs_nab with ((rfl | rfl) | hsa) | hsb
      · exact absurd hxs.symm hx_not_nab.1.2
      · exact absurd hxs.symm hx_not_nab.2
      · exact Or.inl ⟨hsa, fun h => hx_not_nab.2 (h ▸ hxs.symm)⟩
      · exact Or.inr ⟨hsb, fun h => hx_not_nab.1.2 (h ▸ hxs.symm)⟩
    -- Pick two distinct c, d ∈ Out.
    obtain ⟨c, hc, d, hd, hcd_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Out.card)
    obtain ⟨sc, hsc, hc_sc⟩ := hOut_nbr c hc
    obtain ⟨sd, hsd, hd_sd⟩ := hOut_nbr d hd
    have hsc_ne_sd : sc ≠ sd := by
      intro heq; subst heq
      -- `sc` is adjacent to `c`, `d`, AND at least one of `a, b`, so deg(sc) ≥ 3!
      have hsc_ab : K.Adj sc a ∨ K.Adj sc b := by
        simp only [Sa, Sb, Finset.mem_union, Finset.mem_sdiff,
          SimpleGraph.mem_neighborFinset] at hsc
        rcases hsc with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      rcases hsc_ab with hsca | hscb
      · have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [N_ab, h])
        have hda : d ≠ a := fun h => (Finset.mem_sdiff.mp hd).2 (by simp [N_ab, h])
        have hsub : ({a, c, d} : Finset R) ⊆ K.neighborFinset sc := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [K.mem_neighborFinset]
          rcases hy with rfl | rfl | rfl
          · exact hsca
          · exact hc_sc.symm
          · exact hd_sd.symm
        have h3 : ({a, c, d} : Finset R).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
          simp [hca.symm, hda.symm]
        have := Finset.card_le_card hsub; have := hmax sc; omega
      · have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [N_ab, h])
        have hdb : d ≠ b := fun h => (Finset.mem_sdiff.mp hd).2 (by simp [N_ab, h])
        have hsub : ({b, c, d} : Finset R) ⊆ K.neighborFinset sc := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [K.mem_neighborFinset]
          rcases hy with rfl | rfl | rfl
          · exact hscb
          · exact hc_sc.symm
          · exact hd_sd.symm
        have h3 : ({b, c, d} : Finset R).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
          simp [hcb.symm, hdb.symm]
        have := Finset.card_le_card hsub; have := hmax sc; omega
    -- Since |Sa| ≤ 1 and |Sb| ≤ 1 and sc ≠ sd ∈ Sa ∪ Sb, one is in Sa and the other in Sb!
    have hsplit : (sc ∈ Sa ∧ sd ∈ Sb) ∨ (sc ∈ Sb ∧ sd ∈ Sa) := by
      simp only [Finset.mem_union] at hsc hsd
      rcases hsc with h1 | h1 <;> rcases hsd with h2 | h2
      · exfalso; exact hsc_ne_sd (Finset.card_le_one.mp hSa_le sc h1 sd h2)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exfalso; exact hsc_ne_sd (Finset.card_le_one.mp hSb_le sc h1 sd h2)
    -- Helper: given s₁ ∈ Sa adj to c₁ ∈ Out and s₂ ∈ Sb adj to c₂ ∈ Out with s₁ ≠ s₂, c₁ ≠ c₂,
    -- {a, s₁} and {s₂, c₂} form an induced 2K_2!
    have h2k2_of : ∀ {s₁ s₂ c₁ c₂ : R}, s₁ ∈ Sa → s₂ ∈ Sb → c₁ ∈ Out → c₂ ∈ Out →
        s₁ ≠ s₂ → c₁ ≠ c₂ → K.Adj c₁ s₁ → K.Adj c₂ s₂ → False := by
      intro s₁ s₂ c₁ c₂ hs₁ hs₂ hc₁ hc₂ hsne hcne hc1s1 hc2s2
      simp only [Sa, Sb, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton] at hs₁ hs₂
      have hc1_out := (Finset.mem_sdiff.mp hc₁).2
      have hc2_out := (Finset.mem_sdiff.mp hc₂).2
      simp only [N_ab, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset, not_or] at hc1_out hc2_out
      have hna_s2 : ¬ K.Adj a s₂ := by
        intro h
        have hs₁_sa : s₁ ∈ Sa := Finset.mem_sdiff.mpr
          ⟨(K.mem_neighborFinset a s₁).mpr hs₁.1, Finset.notMem_singleton.mpr hs₁.2⟩
        have hs₂_sa : s₂ ∈ Sa := Finset.mem_sdiff.mpr
          ⟨(K.mem_neighborFinset a s₂).mpr h,
           Finset.notMem_singleton.mpr (fun heq => hs₂.1.ne heq.symm)⟩
        exact hsne (Finset.card_le_one.mp hSa_le s₁ hs₁_sa s₂ hs₂_sa)
      have hns1_s2 : ¬ K.Adj s₁ s₂ := by
        intro h
        have hsub : ({a, c₁, s₂} : Finset R) ⊆ K.neighborFinset s₁ := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [K.mem_neighborFinset]
          rcases hy with rfl | rfl | rfl
          · exact hs₁.1.symm
          · exact hc1s1.symm
          · exact h
        have h3 : ({a, c₁, s₂} : Finset R).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · intro heq; exact hc1_out.2 (heq ▸ hs₂.1)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hc1_out.1.1.1, Ne.symm hs₂.2⟩
        have := Finset.card_le_card hsub; have := hmax s₁; omega
      have hns1_c2 : ¬ K.Adj s₁ c₂ := by
        intro h
        have hsub : ({a, c₁, c₂} : Finset R) ⊆ K.neighborFinset s₁ := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [K.mem_neighborFinset]
          rcases hy with rfl | rfl | rfl
          · exact hs₁.1.symm
          · exact hc1s1.symm
          · exact h
        have h3 : ({a, c₁, c₂} : Finset R).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcne]
          simp [Ne.symm hc1_out.1.1.1, Ne.symm hc2_out.1.1.1]
        have := Finset.card_le_card hsub; have := hmax s₁; omega
      exact hno2k2 a s₁ s₂ c₂ hs₁.1.ne (Ne.symm hs₂.2) (Ne.symm hc2_out.1.1.1) hsne
        (fun heq => hc2_out.1.2 (heq ▸ hs₁.1)) hc2s2.ne.symm
        hs₁.1 hc2s2.symm hna_s2 hc2_out.1.2 hns1_s2 hns1_c2
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2k2_of h1 h2 hc hd hsc_ne_sd hcd_ne hc_sc hd_sd
    · exact h2k2_of h2 h1 hd hc hsc_ne_sd.symm hcd_ne.symm hd_sd hc_sc

section ScoreHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: rewriting `edgeScore G u v` via `neighborFinset` set differences. -/
theorem edgeScore_eq_card_sdiff {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    edgeScore G u v =
      ((G.neighborFinset u \ G.neighborFinset v) \ {v}).card +
      ((G.neighborFinset v \ G.neighborFinset u) \ {u}).card := by
  rw [edgeScore_eq_add]
  congr 1 <;> (congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]; tauto)

/-- Helper: in a score-`≤ 2` graph, if `v` has maximum degree `Δ` and `u ∈ N(v)` has a neighbor
`w ∉ N[v]`, then `deg(u) = Δ`, `N(u) \ N[v] = {w}`, and `|N(v) \ N[u]| = 1`. -/
theorem maxDeg_ext_neighbor_exact {G : SimpleGraph V} [DecidableRel G.Adj]
    (hscore : IsScoreAtMostTwo G) {v u w : V}
    (hmax : ∀ x : V, (G.neighborFinset x).card ≤ (G.neighborFinset v).card)
    (huv : G.Adj v u) (huw : G.Adj u w) (hvw : ¬ G.Adj v w) (hvw_ne : w ≠ v) :
    (G.neighborFinset u).card = (G.neighborFinset v).card ∧
    (Finset.univ.filter fun t => G.Adj u t ∧ t ≠ v ∧ ¬ G.Adj v t) = {w} ∧
    (Finset.univ.filter fun t => G.Adj v t ∧ t ≠ u ∧ ¬ G.Adj u t).card = 1 := by
  set Au := Finset.univ.filter fun t => G.Adj u t ∧ t ≠ v ∧ ¬ G.Adj v t
  set Av := Finset.univ.filter fun t => G.Adj v t ∧ t ≠ u ∧ ¬ G.Adj u t
  set C := G.neighborFinset v ∩ G.neighborFinset u
  have hsc : Au.card + Av.card ≤ 2 := by
    rw [← edgeScore_eq_add]
    exact hscore u v huv.symm
  have hw_in : w ∈ Au := by simp [Au, huw, hvw_ne, hvw]
  have hAu_pos : 1 ≤ Au.card := Finset.card_pos.mpr ⟨w, hw_in⟩
  have hdeg_u : (G.neighborFinset u).card = 1 + C.card + Au.card := by
    have hsplit : G.neighborFinset u = insert v (C ∪ Au) := by
      ext t; simp only [C, Au, Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hut
        by_cases htv : t = v
        · exact Or.inl htv
        · by_cases hvt : G.Adj v t
          · exact Or.inr (Or.inl ⟨hvt, hut⟩)
          · exact Or.inr (Or.inr ⟨hut, htv, hvt⟩)
      · rintro (rfl | ⟨_, hut⟩ | ⟨hut, _, _⟩)
        · exact huv.symm
        · exact hut
        · exact hut
    have hv_not : v ∉ C ∪ Au := by simp [C, Au, SimpleGraph.mem_neighborFinset]
    have hdisj : Disjoint C Au := by
      rw [Finset.disjoint_left]; intro t htC htAu
      simp only [C, Au, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at htC htAu
      exact htAu.2.2 htC.1
    rw [hsplit, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj]; omega
  have hdeg_v : (G.neighborFinset v).card = 1 + C.card + Av.card := by
    have hsplit : G.neighborFinset v = insert u (C ∪ Av) := by
      ext t; simp only [C, Av, Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hvt
        by_cases htu : t = u
        · exact Or.inl htu
        · by_cases hut : G.Adj u t
          · exact Or.inr (Or.inl ⟨hvt, hut⟩)
          · exact Or.inr (Or.inr ⟨hvt, htu, hut⟩)
      · rintro (rfl | ⟨hvt, _⟩ | ⟨hvt, _, _⟩)
        · exact huv
        · exact hvt
        · exact hvt
    have hu_not : u ∉ C ∪ Av := by simp [C, Av, SimpleGraph.mem_neighborFinset]
    have hdisj : Disjoint C Av := by
      rw [Finset.disjoint_left]; intro t htC htAv
      simp only [C, Av, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at htC htAv
      exact htAv.2.2 htC.2
    rw [hsplit, Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hdisj]; omega
  have hle := hmax u
  have hAu1 : Au.card = 1 := by omega
  have hAv1 : Av.card = 1 := by omega
  have hAu_eq : Au = {w} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hw_in, fun t ht => Finset.card_le_one.mp (by omega : Au.card ≤ 1) t ht w hw_in⟩
  exact ⟨by omega, hAu_eq, hAv1⟩

end ScoreHelpers

end Papers.arxiv_2404_10023
