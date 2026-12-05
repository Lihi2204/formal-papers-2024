module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.PartiteOverlap

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gadget Multigraph and Reduction for Bounded $K^p_q$-Free $t$-Matchings ($q \ge 3$)

This module constructs the gadget multigraph $G'$, capacity bounds $l$ and $b$, and potential-based
edge weights $w'$ for augmenting pairwise vertex-disjoint $K^p_q$ subgraphs, and proves the
bidirectional weight-preserving reduction between $K^p_q$-covering co-$t$-matchings ($t = (p - 1)q$)
and $(l, b)$-matchings of $G'$, end-to-end optimality for $p \ge 3$, $q \ge 3$, linear vertex/edge
size bounds, the unweighted cardinality-minus-weight identity, and existence of a linear-cardinality
initial $(l, b)$-matching.

## Main declarations

- `Papers.arxiv_2405_00429.problematicPartiteFinset`,
  `Papers.arxiv_2405_00429.problematicPartiteFinset_pairwiseDisjoint`.
- `Papers.arxiv_2405_00429.PartiteVert`, `Papers.arxiv_2405_00429.PartiteEdge`,
  `Papers.arxiv_2405_00429.partiteAuxGraph`, `Papers.arxiv_2405_00429.partiteLower`,
  `Papers.arxiv_2405_00429.partiteUpper`, `Papers.arxiv_2405_00429.partiteWeight`,
  `Papers.arxiv_2405_00429.partiteCanonicalWeight`,
  `Papers.arxiv_2405_00429.partiteCanonicalWeight_def`.
- `Papers.arxiv_2405_00429.partiteAuxGraph_card_verts`,
  `Papers.arxiv_2405_00429.partiteAuxGraph_card_edges`,
  `Papers.arxiv_2405_00429.partiteAuxGraph_card_verts_le`,
  `Papers.arxiv_2405_00429.partiteAuxGraph_card_edges_le`.
- `Papers.arxiv_2405_00429.partite_opt_to_matching_of_disjoint`,
  `Papers.arxiv_2405_00429.partite_matching_to_coTMatching_of_disjoint`,
  `Papers.arxiv_2405_00429.thm_partite_opt_to_matching`,
  `Papers.arxiv_2405_00429.thm_partite_matching_to_opt`,
  `Papers.arxiv_2405_00429.partiteAuxGraph_admits_intervalMatching`,
  `Papers.arxiv_2405_00429.partite_minWeight_matching_to_maxWeight_partiteFree`,
  `Papers.arxiv_2405_00429.exists_maxWeight_partiteFreeTMatching`.
- `Papers.arxiv_2405_00429.partite_unweighted_card_sub_weight`,
  `Papers.arxiv_2405_00429.partite_isMinWeightIntervalMatching_iff_minCard`,
  `Papers.arxiv_2405_00429.partite_exists_linear_card_intervalMatching`.

## Source correspondence

`partite.tex` (`arXiv:2405.00429v1`, Subsection 5.1, `thm:partite`),
`outline.tex` (`alg:main`), and `running.tex` (Section 6, Subsection 6.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset
open scoped Graph

/-! ### 1. Problematic Finset and Gadget Multigraph Construction -/

section GadgetMultigraph

variable {V : Type*}

/-- The finset of all problematic `K^p_q` subgraphs of `G` with respect to edge weights `w`. -/
noncomputable def problematicPartiteFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (p q : ℕ) (w : Sym2 V → ℝ) : Finset (G.EquipartiteSubgraph p q) :=
  @Finset.filter _ (IsProblematicPartite G w) (Classical.decPred _) Finset.univ

/-- Membership in `problematicPartiteFinset` is equivalent to `IsProblematicPartite`. -/
@[simp] theorem mem_problematicPartiteFinset {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {p q : ℕ} {w : Sym2 V → ℝ} {H : G.EquipartiteSubgraph p q} :
    H ∈ problematicPartiteFinset G p q w ↔ IsProblematicPartite G w H := by
  simp only [problematicPartiteFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct problematic `K^p_q` subgraphs in `problematicPartiteFinset` have disjoint vertex
sets. -/
theorem problematicPartiteFinset_pairwiseDisjoint (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (p q : ℕ) (w : Sym2 V → ℝ) :
    (problematicPartiteFinset G p q w : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint
      EquipartiteSubgraph.verts :=
  fun _ h₁ _ h₂ hne ↦ partite_disjoint_problematic hne
    (mem_problematicPartiteFinset.mp h₁) (mem_problematicPartiteFinset.mp h₂)

/-- Vertex type of the `K^p_q` gadget auxiliary graph augmenting each `H ∈ Hcal` with one
subdivision vertex per color class `c ∈ H.classes` and one global vertex. -/
inductive PartiteVert (G : SimpleGraph V) (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) : Type _ where
  /-- An original vertex of `G`. -/
  | orig (v : V)
  /-- The subdivision vertex associated with color class `c ∈ H.classes` of `H ∈ Hcal`. -/
  | sub (H : G.EquipartiteSubgraph p q) (hH : H ∈ Hcal) (c : Finset V) (hc : c ∈ H.classes)
  /-- The global gadget vertex associated with `H ∈ Hcal`. -/
  | glob (H : G.EquipartiteSubgraph p q) (hH : H ∈ Hcal)

namespace PartiteVert

variable {G : SimpleGraph V} {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}

/-- Equality characterization for `PartiteVert.sub`. -/
theorem sub_eq_sub_iff {H₁ H₂ : G.EquipartiteSubgraph p q} {hH₁ : H₁ ∈ Hcal}
    {hH₂ : H₂ ∈ Hcal} {c₁ c₂ : Finset V} {hc₁ : c₁ ∈ H₁.classes} {hc₂ : c₂ ∈ H₂.classes} :
    PartiteVert.sub H₁ hH₁ c₁ hc₁ = PartiteVert.sub H₂ hH₂ c₂ hc₂ ↔ H₁ = H₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩

/-- Equality characterization for `PartiteVert.glob`. -/
theorem glob_eq_glob_iff {H₁ H₂ : G.EquipartiteSubgraph p q}
    {hH₁ : H₁ ∈ Hcal} {hH₂ : H₂ ∈ Hcal} :
    PartiteVert.glob H₁ hH₁ = PartiteVert.glob H₂ hH₂ ↔ H₁ = H₂ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩

/-- Decidable equality on `PartiteVert`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (PartiteVert G p q Hcal)
  | .orig v₁, .orig v₂ => decidable_of_iff (v₁ = v₂) ⟨congrArg orig, orig.inj⟩
  | .sub H₁ hH₁ c₁ hc₁, .sub H₂ hH₂ c₂ hc₂ =>
      decidable_of_iff (H₁ = H₂ ∧ c₁ = c₂) sub_eq_sub_iff.symm
  | .glob H₁ hH₁, .glob H₂ hH₂ => decidable_of_iff (H₁ = H₂) glob_eq_glob_iff.symm
  | .orig _, .sub _ _ _ _ | .orig _, .glob _ _ | .sub _ _ _ _, .orig _
  | .sub _ _ _ _, .glob _ _ | .glob _ _, .orig _ | .glob _ _, .sub _ _ _ _ =>
      isFalse fun h ↦ by cases h

/-- Canonical equivalence decomposing `PartiteVert` into original, subdivision, and global
vertices. -/
def equivSum (G : SimpleGraph V) (p q : ℕ) (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    PartiteVert G p q Hcal ≃
      V ⊕ (Σ H : {H // H ∈ Hcal}, {c // c ∈ H.1.classes}) ⊕ {H // H ∈ Hcal} where
  toFun | .orig v => .inl v | .sub H hH c hc => .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩⟩)
        | .glob H hH => .inr (.inr ⟨H, hH⟩)
  invFun | .inl v => .orig v | .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩⟩) => .sub H hH c hc
         | .inr (.inr ⟨H, hH⟩) => .glob H hH
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with v | (⟨⟨H, hH⟩, ⟨c, hc⟩⟩ | ⟨H, hH⟩) <;> rfl

/-- Finiteness of `PartiteVert` when `V` is finite. -/
noncomputable instance instFintype [Fintype V] : Fintype (PartiteVert G p q Hcal) :=
  Fintype.ofEquiv _ (equivSum G p q Hcal).symm

end PartiteVert

/-- Edge type of the `K^p_q` gadget auxiliary graph consisting of original edges of `G`,
half-edges joining each vertex `v ∈ c` of `H ∈ Hcal` to its class subdivision vertex, and
zero-weight gadget edges joining each class subdivision vertex to the global vertex of `H`. -/
inductive PartiteEdge (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) : Type _ where
  /-- An original edge `e ∈ G.edgeFinset`. -/
  | orig (e : Sym2 V) (he : e ∈ G.edgeFinset)
  /-- A gadget half-edge joining `PartiteVert.orig v` to `PartiteVert.sub H hH c hc`. -/
  | half (H : G.EquipartiteSubgraph p q) (hH : H ∈ Hcal)
      (c : Finset V) (hc : c ∈ H.classes) (v : V) (hv : v ∈ c)
  /-- A zero-weight gadget edge joining `PartiteVert.sub H hH c hc` to `PartiteVert.glob H hH`. -/
  | conn (H : G.EquipartiteSubgraph p q) (hH : H ∈ Hcal) (c : Finset V) (hc : c ∈ H.classes)

namespace PartiteEdge
section EqAPI
variable {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
  {Hcal : Finset (G.EquipartiteSubgraph p q)}

/-- Equality characterization for `PartiteEdge.orig`. -/
theorem orig_eq_orig_iff {e₁ e₂ : Sym2 V} {he₁ : e₁ ∈ G.edgeFinset} {he₂ : e₂ ∈ G.edgeFinset} :
    PartiteEdge.orig (p := p) (q := q) (Hcal := Hcal) e₁ he₁ = PartiteEdge.orig e₂ he₂ ↔ e₁ = e₂ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩

/-- Equality characterization for `PartiteEdge.half`. -/
theorem half_eq_half_iff {H₁ H₂ : G.EquipartiteSubgraph p q} {hH₁ : H₁ ∈ Hcal}
    {hH₂ : H₂ ∈ Hcal} {c₁ c₂ : Finset V} {hc₁ : c₁ ∈ H₁.classes} {hc₂ : c₂ ∈ H₂.classes}
    {v₁ v₂ : V} {hv₁ : v₁ ∈ c₁} {hv₂ : v₂ ∈ c₂} :
    PartiteEdge.half (G := G) H₁ hH₁ c₁ hc₁ v₁ hv₁ = PartiteEdge.half H₂ hH₂ c₂ hc₂ v₂ hv₂ ↔
      H₁ = H₂ ∧ c₁ = c₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨h1, h2, h3⟩ ↦ by subst h1; subst h2; subst h3; rfl⟩

/-- Equality characterization for `PartiteEdge.conn`. -/
theorem conn_eq_conn_iff {H₁ H₂ : G.EquipartiteSubgraph p q} {hH₁ : H₁ ∈ Hcal}
    {hH₂ : H₂ ∈ Hcal} {c₁ c₂ : Finset V} {hc₁ : c₁ ∈ H₁.classes} {hc₂ : c₂ ∈ H₂.classes} :
    PartiteEdge.conn (G := G) H₁ hH₁ c₁ hc₁ = PartiteEdge.conn H₂ hH₂ c₂ hc₂ ↔ H₁ = H₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩

/-- Decidable equality on `PartiteEdge`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (PartiteEdge G p q Hcal)
  | .orig e₁ he₁, .orig e₂ he₂ => decidable_of_iff (e₁ = e₂) orig_eq_orig_iff.symm
  | .half H₁ hH₁ c₁ hc₁ v₁ hv₁, .half H₂ hH₂ c₂ hc₂ v₂ hv₂ =>
      decidable_of_iff (H₁ = H₂ ∧ c₁ = c₂ ∧ v₁ = v₂) half_eq_half_iff.symm
  | .conn H₁ hH₁ c₁ hc₁, .conn H₂ hH₂ c₂ hc₂ =>
      decidable_of_iff (H₁ = H₂ ∧ c₁ = c₂) conn_eq_conn_iff.symm
  | .orig _ _, .half _ _ _ _ _ _ | .orig _ _, .conn _ _ _ _ | .half _ _ _ _ _ _, .orig _ _
  | .half _ _ _ _ _ _, .conn _ _ _ _ | .conn _ _ _ _, .orig _ _
  | .conn _ _ _ _, .half _ _ _ _ _ _ => isFalse fun h ↦ by cases h
end EqAPI

/-- Canonical equivalence decomposing `PartiteEdge` into original, half, and connection edges. -/
def equivSum (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    PartiteEdge G p q Hcal ≃ {e // e ∈ G.edgeFinset} ⊕
      (Σ H : {H // H ∈ Hcal}, Σ c : {c // c ∈ H.1.classes}, {v // v ∈ c.1}) ⊕
      (Σ H : {H // H ∈ Hcal}, {c // c ∈ H.1.classes}) where
  toFun | .orig e he => .inl ⟨e, he⟩
        | .half H hH c hc v hv => .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩, ⟨v, hv⟩⟩)
        | .conn H hH c hc => .inr (.inr ⟨⟨H, hH⟩, ⟨c, hc⟩⟩)
  invFun | .inl ⟨e, he⟩ => .orig e he
         | .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩, ⟨v, hv⟩⟩) => .half H hH c hc v hv
         | .inr (.inr ⟨⟨H, hH⟩, ⟨c, hc⟩⟩) => .conn H hH c hc
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨e, he⟩ | (⟨⟨H, hH⟩, ⟨c, hc⟩, ⟨v, hv⟩⟩ | ⟨⟨H, hH⟩, ⟨c, hc⟩⟩) <;> rfl

/-- Finiteness of `PartiteEdge` when `G.edgeSet` is finite. -/
noncomputable instance instFintype {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)} : Fintype (PartiteEdge G p q Hcal) :=
  Fintype.ofEquiv _ (equivSum G p q Hcal).symm

end PartiteEdge

/-- The gadget auxiliary graph augmenting `G` with a `K^p_q` gadget for each `H ∈ Hcal`. -/
def partiteAuxGraph (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    Graph (PartiteVert G p q Hcal) (PartiteEdge G p q Hcal) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | .orig e₀ _ => ∃ u v : V, e₀ = s(u, v) ∧ x = .orig u ∧ y = .orig v
    | .half H hH c hc v _ =>
        (x = .orig v ∧ y = .sub H hH c hc) ∨ (x = .sub H hH c hc ∧ y = .orig v)
    | .conn H hH c hc =>
        (x = .sub H hH c hc ∧ y = .glob H hH) ∨ (x = .glob H hH ∧ y = .sub H hH c hc)
  isLink_symm e _ := ⟨fun x y h ↦ by
    cases e with
    | orig _ _ => obtain ⟨u, v, rfl, rfl, rfl⟩ := h; exact ⟨v, u, Sym2.eq_swap, rfl, rfl⟩
    | half _ _ _ _ _ _ | conn _ _ _ _ =>
      exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h1 h2 := by
    cases e with
    | orig _ _ =>
      obtain ⟨u₁, v₁, rfl, rfl, rfl⟩ := h1; obtain ⟨u₂, v₂, heq, rfl, rfl⟩ := h2
      exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, _⟩ ↦ Or.inl (congrArg _ h1))
        (fun ⟨h1, _⟩ ↦ Or.inr (congrArg _ h1))
    | half _ _ _ _ _ _ | conn _ _ _ _ =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    cases e with
    | orig e₀ _ =>
      induction e₀ using Sym2.ind with | _ u v => exact ⟨.orig u, .orig v, u, v, rfl, rfl, rfl⟩
    | half H hH c hc v _ => exact ⟨.orig v, .sub H hH c hc, Or.inl ⟨rfl, rfl⟩⟩
    | conn H hH c hc => exact ⟨.sub H hH c hc, .glob H hH, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `partiteAuxGraph G p q Hcal` is `Set.univ`. -/
@[simp] theorem vertexSet_partiteAuxGraph (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) : V(partiteAuxGraph G p q Hcal) = Set.univ := rfl

/-- The edge set of `partiteAuxGraph G p q Hcal` is `Set.univ`. -/
@[simp] theorem edgeSet_partiteAuxGraph (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) : E(partiteAuxGraph G p q Hcal) = Set.univ := rfl

/-- Finiteness of `V(partiteAuxGraph G p q Hcal)`. -/
noncomputable instance instFintypePartiteAuxGraphVert (G : SimpleGraph V) [Fintype V]
    [Fintype G.edgeSet] (p q : ℕ) (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    Fintype V(partiteAuxGraph G p q Hcal) :=
  Fintype.ofEquiv (PartiteVert G p q Hcal) (Equiv.Set.univ _).symm

/-- Finiteness of `E(partiteAuxGraph G p q Hcal)`. -/
noncomputable instance instFintypePartiteAuxGraphEdge (G : SimpleGraph V) [Fintype G.edgeSet]
    (p q : ℕ) (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    Fintype E(partiteAuxGraph G p q Hcal) :=
  Fintype.ofEquiv (PartiteEdge G p q Hcal) (Equiv.Set.univ _).symm

/-- `partiteAuxGraph G p q Hcal` is a simple (and hence loopless) graph: it has no loops and no
parallel edges. -/
instance instSimplePartiteAuxGraph (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) : (partiteAuxGraph G p q Hcal).Simple where
  not_isLoopAt e x h := by
    cases e with
    | orig e₀ he₀ =>
      obtain ⟨_, _, rfl, rfl, heq⟩ := h
      exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₀) (PartiteVert.orig.inj heq)
    | half _ _ _ _ _ _ | conn _ _ _ _ =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2
  eq_of_isLink e f x y he hf := by
    cases e with
    | orig _ _ =>
      obtain ⟨_, _, rfl, rfl, rfl⟩ := he
      cases f with
      | orig _ _ =>
        obtain ⟨_, _, rfl, hu, hv⟩ := hf
        cases PartiteVert.orig.inj hu; cases PartiteVert.orig.inj hv; rfl
      | half _ _ _ _ _ _ => rcases hf with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      | conn _ _ _ _ => rcases hf with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | half _ _ _ _ _ _ =>
      cases f with
      | orig _ _ => obtain ⟨_, _, _, rfl, rfl⟩ := hf; rcases he with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      | half _ _ _ _ _ _ =>
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases PartiteVert.orig.inj h1; obtain ⟨rfl, rfl⟩ := PartiteVert.sub_eq_sub_iff.mp h2; rfl
        · cases h1
        · cases h1
        · cases PartiteVert.orig.inj h2; obtain ⟨rfl, rfl⟩ := PartiteVert.sub_eq_sub_iff.mp h1; rfl
      | conn _ _ _ _ =>
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    | conn _ _ _ _ =>
      cases f with
      | orig _ _ => obtain ⟨_, _, _, rfl, rfl⟩ := hf; rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      | half _ _ _ _ _ _ =>
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
        · rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      | conn _ _ _ _ =>
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := PartiteVert.sub_eq_sub_iff.mp h1; rfl
        · cases h1
        · cases h1
        · obtain ⟨rfl, rfl⟩ := PartiteVert.sub_eq_sub_iff.mp h2; rfl

section AuxGraphAPI
variable {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
  {Hcal : Finset (G.EquipartiteSubgraph p q)}

/-- Incidence of `PartiteEdge.orig` on `PartiteVert.orig`. -/
@[simp] theorem partiteAuxGraph_inc_orig_orig {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) (v : V) :
    (partiteAuxGraph G p q Hcal).Inc (.orig e₀ he₀) (.orig v) ↔ v ∈ e₀ := by
  refine ⟨fun ⟨_, _, _, h1, h2, _⟩ ↦ ?_, fun hv ↦ ?_⟩
  · subst h1; cases PartiteVert.orig.inj h2; exact Sym2.mem_mk_left _ _
  · induction e₀ using Sym2.ind with | _ u₁ u₂ =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨.orig u₂, v, u₂, rfl, rfl, rfl⟩
      · exact ⟨.orig u₁, v, u₁, Sym2.eq_swap, rfl, rfl⟩

/-- `PartiteEdge.orig` is never incident to `PartiteVert.sub`. -/
@[simp] theorem partiteAuxGraph_not_inc_orig_sub {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset)
    {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal) {c : Finset V} (hc : c ∈ H.classes) :
    ¬ (partiteAuxGraph G p q Hcal).Inc (.orig e₀ he₀) (.sub H hH c hc) :=
  fun ⟨_, _, _, _, h, _⟩ ↦ by cases h
/-- `PartiteEdge.orig` is never incident to `PartiteVert.glob`. -/
@[simp] theorem partiteAuxGraph_not_inc_orig_glob {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset)
    {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal) :
    ¬ (partiteAuxGraph G p q Hcal).Inc (.orig e₀ he₀) (.glob H hH) :=
  fun ⟨_, _, _, _, h, _⟩ ↦ by cases h
/-- Incidence of `PartiteEdge.half` on `PartiteVert.orig`. -/
@[simp] theorem partiteAuxGraph_inc_half_orig {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal)
    {c : Finset V} (hc : c ∈ H.classes) {v₀ : V} (hv₀ : v₀ ∈ c) (v : V) :
    (partiteAuxGraph G p q Hcal).Inc (.half H hH c hc v₀ hv₀) (.orig v) ↔ v = v₀ :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ PartiteVert.orig.inj h1) (fun ⟨h1, _⟩ ↦ by cases h1),
    fun h ↦ by subst h; exact ⟨.sub H hH c hc, Or.inl ⟨rfl, rfl⟩⟩⟩
/-- Incidence of `PartiteEdge.half` on `PartiteVert.sub`. -/
@[simp] theorem partiteAuxGraph_inc_half_sub {H H' : G.EquipartiteSubgraph p q}
    (hH : H ∈ Hcal) (hH' : H' ∈ Hcal) {c c' : Finset V} (hc : c ∈ H.classes)
    (hc' : c' ∈ H'.classes) {v₀ : V} (hv₀ : v₀ ∈ c) :
    (partiteAuxGraph G p q Hcal).Inc (.half H hH c hc v₀ hv₀) (.sub H' hH' c' hc') ↔
      H' = H ∧ c' = c :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ by cases h1)
    (fun ⟨h1, _⟩ ↦ PartiteVert.sub_eq_sub_iff.mp h1),
    fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; exact ⟨.orig v₀, Or.inr ⟨rfl, rfl⟩⟩⟩
/-- `PartiteEdge.half` is never incident to `PartiteVert.glob`. -/
@[simp] theorem partiteAuxGraph_not_inc_half_glob {H H' : G.EquipartiteSubgraph p q}
    (hH : H ∈ Hcal) (hH' : H' ∈ Hcal) {c : Finset V} (hc : c ∈ H.classes) {v₀ : V} (hv₀ : v₀ ∈ c) :
    ¬ (partiteAuxGraph G p q Hcal).Inc (.half H hH c hc v₀ hv₀) (.glob H' hH') := by
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
/-- `PartiteEdge.conn` is never incident to `PartiteVert.orig`. -/
@[simp] theorem partiteAuxGraph_not_inc_conn_orig {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal)
    {c : Finset V} (hc : c ∈ H.classes) (v : V) :
    ¬ (partiteAuxGraph G p q Hcal).Inc (.conn H hH c hc) (.orig v) := by
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h
/-- Incidence of `PartiteEdge.conn` on `PartiteVert.sub`. -/
@[simp] theorem partiteAuxGraph_inc_conn_sub {H H' : G.EquipartiteSubgraph p q}
    (hH : H ∈ Hcal) (hH' : H' ∈ Hcal) {c c' : Finset V} (hc : c ∈ H.classes)
    (hc' : c' ∈ H'.classes) :
    (partiteAuxGraph G p q Hcal).Inc (.conn H hH c hc) (.sub H' hH' c' hc') ↔ H' = H ∧ c' = c :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ PartiteVert.sub_eq_sub_iff.mp h1)
    (fun ⟨h1, _⟩ ↦ by cases h1),
    fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; exact ⟨.glob H' hH', Or.inl ⟨rfl, rfl⟩⟩⟩
/-- Incidence of `PartiteEdge.conn` on `PartiteVert.glob`. -/
@[simp] theorem partiteAuxGraph_inc_conn_glob {H H' : G.EquipartiteSubgraph p q}
    (hH : H ∈ Hcal) (hH' : H' ∈ Hcal) {c : Finset V} (hc : c ∈ H.classes) :
    (partiteAuxGraph G p q Hcal).Inc (.conn H hH c hc) (.glob H' hH') ↔ H' = H :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ by cases h1)
    (fun ⟨h1, _⟩ ↦ PartiteVert.glob_eq_glob_iff.mp h1),
    fun h ↦ by subst h; exact ⟨.sub H' hH' c hc, Or.inr ⟨rfl, rfl⟩⟩⟩

end AuxGraphAPI

/-- Lower degree capacity function `l` on `V(partiteAuxGraph G p q Hcal)` for `t = (p - 1) * q`. -/
def partiteLower (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) (x : V(partiteAuxGraph G p q Hcal)) : ℕ :=
  match x.1 with
  | .orig v => origLower G ((p - 1) * q) v | .sub _ _ _ _ => 1 | .glob _ _ => p - 2

/-- Upper degree capacity function `b` on `V(partiteAuxGraph G p q Hcal)` for `t = (p - 1) * q`. -/
def partiteUpper (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (p q : ℕ)
    (Hcal : Finset (G.EquipartiteSubgraph p q)) (x : V(partiteAuxGraph G p q Hcal)) : ℕ :=
  match x.1 with
  | .orig v => origUpper G v | .sub _ _ _ _ => 1 | .glob _ _ => p - 2

section CapWeightAPI
variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (p q : ℕ)
  (Hcal : Finset (G.EquipartiteSubgraph p q))

/-- `partiteLower` on an original vertex. -/
@[simp] theorem partiteLower_orig (v : V) :
    partiteLower G p q Hcal ⟨.orig v, Set.mem_univ _⟩ = origLower G ((p - 1) * q) v := rfl
/-- `partiteLower` on a subdivision vertex. -/
@[simp] theorem partiteLower_sub {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal)
    {c : Finset V} (hc : c ∈ H.classes) :
    partiteLower G p q Hcal ⟨.sub H hH c hc, Set.mem_univ _⟩ = 1 := rfl
/-- `partiteLower` on a global vertex. -/
@[simp] theorem partiteLower_glob {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal) :
    partiteLower G p q Hcal ⟨.glob H hH, Set.mem_univ _⟩ = p - 2 := rfl
/-- `partiteUpper` on an original vertex. -/
@[simp] theorem partiteUpper_orig (v : V) :
    partiteUpper G p q Hcal ⟨.orig v, Set.mem_univ _⟩ = origUpper G v := rfl
/-- `partiteUpper` on a subdivision vertex. -/
@[simp] theorem partiteUpper_sub {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal)
    {c : Finset V} (hc : c ∈ H.classes) :
    partiteUpper G p q Hcal ⟨.sub H hH c hc, Set.mem_univ _⟩ = 1 := rfl
/-- `partiteUpper` on a global vertex. -/
@[simp] theorem partiteUpper_glob {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal) :
    partiteUpper G p q Hcal ⟨.glob H hH, Set.mem_univ _⟩ = p - 2 := rfl

/-- Pointwise bound `partiteLower ≤ partiteUpper` at every vertex of `partiteAuxGraph`. -/
theorem partiteLower_le_partiteUpper (x : V(partiteAuxGraph G p q Hcal)) :
    partiteLower G p q Hcal x ≤ partiteUpper G p q Hcal x := by
  rcases x with ⟨v | ⟨H, hH, c, hc⟩ | ⟨H, hH⟩, _⟩
  · exact origLower_le_origUpper G ((p - 1) * q) v
  · exact le_rfl
  · exact le_rfl

end CapWeightAPI

/-- Edge weight function `w'` on `partiteAuxGraph G p q Hcal` induced by original edge weights `w`
and potential functions `pot`. -/
def partiteWeight {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)} (w : Sym2 V → ℝ)
    (pot : G.EquipartiteSubgraph p q → V → ℝ) (e : E(partiteAuxGraph G p q Hcal)) : ℝ :=
  match e.1 with
  | .orig e₀ _ => w e₀ | .half H _ _ _ v _ => pot H v | .conn _ _ _ _ => 0

section WeightSimp
variable {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
  {Hcal : Finset (G.EquipartiteSubgraph p q)}
  (w : Sym2 V → ℝ) (pot : G.EquipartiteSubgraph p q → V → ℝ)

/-- `partiteWeight` on an original edge. -/
@[simp] theorem partiteWeight_orig {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    partiteWeight (Hcal := Hcal) w pot ⟨.orig e₀ he₀, Set.mem_univ _⟩ = w e₀ := rfl
/-- `partiteWeight` on a half-edge. -/
@[simp] theorem partiteWeight_half {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal)
    {c : Finset V} (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) :
    partiteWeight w pot ⟨.half H hH c hc v hv, Set.mem_univ _⟩ = pot H v := rfl
/-- `partiteWeight` on a global-subdivision connection edge. -/
@[simp] theorem partiteWeight_conn {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal)
    {c : Finset V} (hc : c ∈ H.classes) :
    partiteWeight w pot ⟨.conn H hH c hc, Set.mem_univ _⟩ = 0 := rfl

end WeightSimp

/-- Canonical gadget edge weight function obtained by extracting a potential on each `H ∈ Hcal` via
`EquipartiteSubgraph.extractPotential`. -/
noncomputable def partiteCanonicalWeight (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (w : Sym2 V → ℝ) (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    E(partiteAuxGraph G p q Hcal) → ℝ :=
  partiteWeight w fun H ↦ H.extractPotential w

/-- Definitional unfolding of `partiteCanonicalWeight`. -/
theorem partiteCanonicalWeight_def (G : SimpleGraph V) [Fintype G.edgeSet] (p q : ℕ)
    (w : Sym2 V → ℝ) (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    partiteCanonicalWeight G p q w Hcal = partiteWeight w fun H ↦ H.extractPotential w := rfl

/-- Unit edge weights (`w e = 1` on `G.edgeSet`) are vertex-induced on every `K^p_q` subgraph of
`G`, witnessed by the constant vertex potential `1 / 2`. -/
theorem isPartiteVertexInduced_of_const_one {G : SimpleGraph V} (p q : ℕ) {w : Sym2 V → ℝ}
    (hw1 : ∀ e ∈ G.edgeSet, w e = 1) : IsPartiteVertexInduced G p q w := fun H ↦
  (EquipartiteSubgraph.isVertexInduced_iff H w).mpr
    ⟨fun _ ↦ (1 / 2 : ℝ), (H.isPotential_iff w _).mpr fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      rw [hw1 s(u, v) (H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv)]; ring⟩

end GadgetMultigraph

/-! ### 2. Exact Cardinalities and Linear Size Bounds -/

section SizeBounds
variable {V : Type*}

/-- Exact vertex count of `partiteAuxGraph G p q Hcal`: each `H ∈ Hcal` contributes `p` subdivision
vertices and `1` global vertex. -/
theorem partiteAuxGraph_card_verts (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (p q : ℕ) (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    Fintype.card V(partiteAuxGraph G p q Hcal) = Fintype.card V + (p + 1) * Hcal.card := by
  classical
  have heq : Fintype.card V(partiteAuxGraph G p q Hcal) = Fintype.card (PartiteVert G p q Hcal) :=
    Fintype.card_congr (Equiv.Set.univ _)
  rw [heq, Fintype.card_congr (PartiteVert.equivSum G p q Hcal), Fintype.card_sum,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
  have hsub : ∑ H : {H // H ∈ Hcal}, Fintype.card {c // c ∈ H.1.classes} = Hcal.card * p := by
    simp [Fintype.card_coe, EquipartiteSubgraph.card_classes]
  rw [hsub]; ring

/-- Exact edge count of `partiteAuxGraph G p q Hcal`: each `H ∈ Hcal` contributes `p * q`
half-edges and `p` global-subdivision connection edges. -/
theorem partiteAuxGraph_card_edges (G : SimpleGraph V) [Fintype G.edgeSet]
    (p q : ℕ) (Hcal : Finset (G.EquipartiteSubgraph p q)) :
    Fintype.card E(partiteAuxGraph G p q Hcal) =
      G.edgeFinset.card + (p * q + p) * Hcal.card := by
  classical
  have heq : Fintype.card E(partiteAuxGraph G p q Hcal) = Fintype.card (PartiteEdge G p q Hcal) :=
    Fintype.card_congr (Equiv.Set.univ _)
  rw [heq, Fintype.card_congr (PartiteEdge.equivSum G p q Hcal), Fintype.card_sum,
    Fintype.card_sum, Fintype.card_coe]; simp_rw [Fintype.card_sigma]
  have hhalf : ∑ H : {H // H ∈ Hcal}, ∑ c : {c // c ∈ H.1.classes},
      Fintype.card {v // v ∈ c.1} = Hcal.card * (p * q) := by
    calc ∑ H : {H // H ∈ Hcal}, ∑ c : {c // c ∈ H.1.classes}, Fintype.card {v // v ∈ c.1}
        = ∑ H : {H // H ∈ Hcal}, ∑ _ : {c // c ∈ H.1.classes}, q :=
          Finset.sum_congr rfl fun H _ ↦ Finset.sum_congr rfl fun c _ ↦
            (Fintype.card_coe _).trans (H.1.card_mem c.1 c.2)
      _ = Hcal.card * (p * q) := by simp [EquipartiteSubgraph.card_classes]
  have hconn : ∑ H : {H // H ∈ Hcal}, Fintype.card {c // c ∈ H.1.classes} = Hcal.card * p := by
    simp [Fintype.card_coe, EquipartiteSubgraph.card_classes]
  rw [hhalf, hconn]; ring

/-- For `2 ≤ q` and any pairwise vertex-disjoint family `Hcal` of `K^p_q` subgraphs of `G`, the
gadget graph has at most `2 * Fintype.card V` vertices. -/
theorem partiteAuxGraph_card_verts_le {G : SimpleGraph V} [Fintype V] [Fintype G.edgeSet]
    {p q : ℕ} (hq : 2 ≤ q) {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts) :
    Fintype.card V(partiteAuxGraph G p q Hcal) ≤ 2 * Fintype.card V := by
  classical
  rw [partiteAuxGraph_card_verts]
  have hle : (p + 1) * Hcal.card ≤ Fintype.card V := by
    calc (p + 1) * Hcal.card
        = ∑ _ ∈ Hcal, (p + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ Hcal, H.verts.card := Finset.sum_le_sum fun H _ ↦ by
          rw [H.card_verts]; have := H.two_le; have : 2 * p ≤ p * q := by nlinarith
          omega
      _ = (Hcal.biUnion EquipartiteSubgraph.verts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := (Finset.card_le_card (Finset.subset_univ _)).trans Finset.card_univ.le
  omega

/-- For `2 ≤ q` and any pairwise vertex-disjoint family `Hcal` of `K^p_q` subgraphs of `G`, the
gadget graph has at most `3 * G.edgeFinset.card` edges. -/
theorem partiteAuxGraph_card_edges_le {G : SimpleGraph V} [Fintype G.edgeSet]
    {p q : ℕ} (hq : 2 ≤ q) {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts) :
    Fintype.card E(partiteAuxGraph G p q Hcal) ≤ 3 * G.edgeFinset.card := by
  classical
  rw [partiteAuxGraph_card_edges]
  have hdisjE : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint (fun H ↦ H.edges) :=
    fun H₁ h₁ H₂ h₂ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      induction e using Sym2.ind with | _ u v =>
        exact Finset.disjoint_left.mp (hdisj h₁ h₂ hne)
          (EquipartiteSubgraph.mem_verts_of_mem_edges he₁ (Sym2.mem_mk_left u v))
          (EquipartiteSubgraph.mem_verts_of_mem_edges he₂ (Sym2.mem_mk_left u v))
  have hle : (p * q + p) * Hcal.card ≤ 2 * G.edgeFinset.card := by
    calc (p * q + p) * Hcal.card
        = ∑ _ ∈ Hcal, (p * q + p) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ Hcal, 2 * H.edges.card := Finset.sum_le_sum fun H _ ↦ by
          rw [H.two_mul_card_edges]; have hp : 1 ≤ p - 1 := by have := H.two_le; omega
          have : 2 ≤ (p - 1) * q := by nlinarith
          have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
          nlinarith
      _ = 2 * (Hcal.biUnion fun H ↦ H.edges).card := by
          rw [← Finset.mul_sum, Finset.card_biUnion hdisjE]
      _ ≤ 2 * G.edgeFinset.card := Nat.mul_le_mul_left 2
          (Finset.card_le_card (Finset.biUnion_subset.mpr fun H _ ↦ H.edges_subset_edgeFinset))
  omega

end SizeBounds

/-! ### 3. From Covering Co-$t$-Matchings to $(l, b)$-Matchings -/

section CoveringToMatching
variable {V : Type*}

private lemma disjoint_biUnion_of_pairwiseDisjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {a : ι} {s : Finset ι} (ha : a ∉ s) {f : ι → Finset α}
    (hs : ((insert a s : Finset ι) : Set ι).PairwiseDisjoint f) :
    Disjoint (f a) (s.biUnion f) :=
  Finset.disjoint_left.mpr fun _ he hmem ↦ by
    obtain ⟨b, hb, heb⟩ := Finset.mem_biUnion.mp hmem
    exact Finset.disjoint_left.mp
      (hs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) fun h ↦ ha (h ▸ hb)) he heb

private lemma edgeIncCard_biUnion_of_pairwiseDisjoint {α β ι : Type*} {G' : Graph α β}
    [DecidableEq E(G')] {s : Finset ι} {f : ι → Finset E(G')}
    (hs : (s : Set ι).PairwiseDisjoint f) (x : V(G')) :
    G'.edgeIncCard (s.biUnion f) x = ∑ i ∈ s, G'.edgeIncCard (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha,
      Graph.edgeIncCard_union_of_disjoint (disjoint_biUnion_of_pairwiseDisjoint ha hs),
      ih (hs.subset (Finset.subset_insert a s))]

private lemma edgeWeightSum_biUnion_of_pairwiseDisjoint {α β ι : Type*} {G' : Graph α β}
    [DecidableEq E(G')] (w' : E(G') → ℝ) {s : Finset ι} {f : ι → Finset E(G')}
    (hs : (s : Set ι).PairwiseDisjoint f) :
    G'.edgeWeightSum w' (s.biUnion f) = ∑ i ∈ s, G'.edgeWeightSum w' (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha,
      Graph.edgeWeightSum_union_of_disjoint w' (disjoint_biUnion_of_pairwiseDisjoint ha hs),
      ih (hs.subset (Finset.subset_insert a s))]

private def liftOrig {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    (Hcal : Finset (G.EquipartiteSubgraph p q)) (S : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) : Finset E(partiteAuxGraph G p q Hcal) :=
  S.attach.map ⟨fun e ↦ ⟨.orig e.1 (hS e.2), Set.mem_univ _⟩,
    fun _ _ h ↦ Subtype.ext (PartiteEdge.orig_eq_orig_iff.mp (Subtype.mk.inj h))⟩
private lemma card_liftOrig {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    (Hcal : Finset (G.EquipartiteSubgraph p q)) (S : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) : (liftOrig Hcal S hS).card = S.card := by
  rw [liftOrig, Finset.card_map, Finset.card_attach]
private lemma edgeWeightSum_liftOrig {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    (Hcal : Finset (G.EquipartiteSubgraph p q)) (w : Sym2 V → ℝ)
    (pot : G.EquipartiteSubgraph p q → V → ℝ) (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot) (liftOrig Hcal S hS) =
      SimpleGraph.edgeSetWeight w S := by
  rw [Graph.edgeWeightSum_def, SimpleGraph.edgeSetWeight_def, liftOrig, Finset.sum_map]
  exact Finset.sum_attach S w

private lemma edgeIncCard_liftOrig_orig {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet]
    {p q : ℕ} (Hcal : Finset (G.EquipartiteSubgraph p q)) (S : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) (v : V) :
    (partiteAuxGraph G p q Hcal).edgeIncCard (liftOrig Hcal S hS) ⟨.orig v, Set.mem_univ _⟩ =
      SimpleGraph.edgeDegree S v := by
  classical
  rw [Graph.edgeIncCard_def, SimpleGraph.edgeDegree_def, liftOrig, Finset.filter_map,
    Finset.card_map]
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ Finset.mem_filter.mpr
      ⟨e.2, (partiteAuxGraph_inc_orig_orig _ v).mp (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ ↦ Subtype.ext)
    (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, (partiteAuxGraph_inc_orig_orig _ v).mpr (Finset.mem_filter.mp he).2⟩,
      rfl⟩)
private lemma edgeIncCard_liftOrig_sub {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    (Hcal : Finset (G.EquipartiteSubgraph p q)) (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal) {c : Finset V} (hc : c ∈ H.classes) :
    (partiteAuxGraph G p q Hcal).edgeIncCard (liftOrig Hcal S hS)
      ⟨.sub H hH c hc, Set.mem_univ _⟩ = 0 := by
  classical
  rw [Graph.edgeIncCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he
  exact partiteAuxGraph_not_inc_orig_sub _ hH hc
private lemma edgeIncCard_liftOrig_glob {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    (Hcal : Finset (G.EquipartiteSubgraph p q)) (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    {H : G.EquipartiteSubgraph p q} (hH : H ∈ Hcal) :
    (partiteAuxGraph G p q Hcal).edgeIncCard (liftOrig Hcal S hS)
      ⟨.glob H hH, Set.mem_univ _⟩ = 0 := by
  classical
  rw [Graph.edgeIncCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he
  exact partiteAuxGraph_not_inc_orig_glob _ hH

private structure CrossEdgeChoice {G : SimpleGraph V} {p q : ℕ}
    (H : G.EquipartiteSubgraph p q) where
  (c₁ : Finset V) (hc₁ : c₁ ∈ H.classes) (c₂ : Finset V) (hc₂ : c₂ ∈ H.classes) (hne : c₁ ≠ c₂)
  (a : V) (ha : a ∈ c₁) (b : V) (hb : b ∈ c₂)

namespace CrossEdgeChoice
variable {G : SimpleGraph V} {p q : ℕ} {H : G.EquipartiteSubgraph p q}

private noncomputable def ofMemEdges [DecidableEq V] {e : Sym2 V} (he : e ∈ H.edges) :
    {ch : CrossEdgeChoice H // s(ch.a, ch.b) = e} :=
  let h := EquipartiteSubgraph.mem_edges.mp he
  let h1 := h.choose_spec; let h2 := h1.2.choose_spec
  let h3 := h2.2.2.choose_spec; let hb := h3.2.choose_spec
  ⟨⟨h.choose, h1.1, h1.2.choose, h2.1, h2.2.1, h2.2.2.choose, h3.1, h3.2.choose, hb.1⟩, hb.2.symm⟩
private lemma edge_mem_edges [DecidableEq V] (ch : CrossEdgeChoice H) : s(ch.a, ch.b) ∈ H.edges :=
  EquipartiteSubgraph.mk_mem_edges.mpr ⟨ch.c₁, ch.hc₁, ch.c₂, ch.hc₂, ch.hne, ch.ha, ch.hb⟩
private lemma a_ne_b (ch : CrossEdgeChoice H) : ch.a ≠ ch.b := fun h ↦
  Finset.disjoint_left.mp (H.pairwiseDisjoint ch.hc₁ ch.hc₂ ch.hne) ch.ha (h ▸ ch.hb)

section WithGraph
variable [DecidableEq V] [Fintype G.edgeSet] {Hcal : Finset (G.EquipartiteSubgraph p q)}

private def connSet (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) :
    Finset E(partiteAuxGraph G p q Hcal) :=
  let rem : Finset (Finset V) := (H.classes.erase ch.c₁).erase ch.c₂
  rem.attach.map ⟨fun (c : {x // x ∈ rem}) ↦
      ⟨.conn H hH c.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase c.2)), Set.mem_univ _⟩,
    fun _ _ h ↦ Subtype.ext (PartiteEdge.conn_eq_conn_iff.mp (Subtype.mk.inj h)).2⟩
private def gadEdges (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) :
    Finset E(partiteAuxGraph G p q Hcal) :=
  insert ⟨.half H hH ch.c₁ ch.hc₁ ch.a ch.ha, Set.mem_univ _⟩
    (insert ⟨.half H hH ch.c₂ ch.hc₂ ch.b ch.hb, Set.mem_univ _⟩ (ch.connSet hH))
private lemma half1_notMem (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) :
    (⟨.half H hH ch.c₁ ch.hc₁ ch.a ch.ha, Set.mem_univ _⟩ : E(partiteAuxGraph G p q Hcal)) ∉
      insert ⟨.half H hH ch.c₂ ch.hc₂ ch.b ch.hb, Set.mem_univ _⟩ (ch.connSet hH) := by
  rw [Finset.mem_insert]; rintro (h | h)
  · exact ch.hne (PartiteEdge.half_eq_half_iff.mp (Subtype.mk.inj h)).2.1
  · rw [connSet, Finset.mem_map] at h; obtain ⟨_, _, hEq⟩ := h; cases Subtype.mk.inj hEq
private lemma half2_notMem (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) :
    (⟨.half H hH ch.c₂ ch.hc₂ ch.b ch.hb, Set.mem_univ _⟩ : E(partiteAuxGraph G p q Hcal)) ∉
      ch.connSet hH := by
  rw [connSet, Finset.mem_map]; rintro ⟨_, _, hEq⟩; cases Subtype.mk.inj hEq
private lemma card_connSet (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) :
    (ch.connSet hH).card = p - 2 := by
  rw [connSet, Finset.card_map, Finset.card_attach,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ch.hne.symm, ch.hc₂⟩),
    Finset.card_erase_of_mem ch.hc₁, H.card_classes]; omega
private lemma card_gadEdges (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) :
    (ch.gadEdges hH).card = p := by
  rw [gadEdges, Finset.card_insert_of_notMem (ch.half1_notMem hH),
    Finset.card_insert_of_notMem (ch.half2_notMem hH), ch.card_connSet hH]
  have := H.two_le; omega

private lemma edgeWeightSum_gadEdges (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) {w : Sym2 V → ℝ}
    {pot : G.EquipartiteSubgraph p q → V → ℝ} (hr : H.IsPotential w (pot H)) :
    (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot) (ch.gadEdges hH) =
      w s(ch.a, ch.b) := by
  rw [gadEdges, Graph.edgeWeightSum_insert_of_notMem _ (ch.half1_notMem hH),
    Graph.edgeWeightSum_insert_of_notMem _ (ch.half2_notMem hH),
    partiteWeight_half, partiteWeight_half]
  have hzero : (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot)
      (ch.connSet hH) = 0 := by
    rw [Graph.edgeWeightSum_def, connSet, Finset.sum_map]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
  rw [hzero, add_zero, ← (H.isPotential_iff w (pot H)).mp hr ch.c₁ ch.hc₁ ch.c₂ ch.hc₂
    ch.hne ch.a ch.ha ch.b ch.hb]

private lemma edgeIncCard_gadEdges_orig (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) (v : V) :
    (partiteAuxGraph G p q Hcal).edgeIncCard (ch.gadEdges hH) ⟨.orig v, Set.mem_univ _⟩ =
      if v ∈ s(ch.a, ch.b) then 1 else 0 := by
  classical
  rw [gadEdges, Graph.edgeIncCard_insert_of_notMem (ch.half1_notMem hH),
    Graph.edgeIncCard_insert_of_notMem (ch.half2_notMem hH),
    partiteAuxGraph_inc_half_orig, partiteAuxGraph_inc_half_orig]
  have hzero : (partiteAuxGraph G p q Hcal).edgeIncCard (ch.connSet hH)
      ⟨.orig v, Set.mem_univ _⟩ = 0 := by
    rw [Graph.edgeIncCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he; rw [connSet, Finset.mem_map] at he; obtain ⟨_, _, rfl⟩ := he
    exact partiteAuxGraph_not_inc_conn_orig hH _ v
  rw [hzero, zero_add]; simp only [Sym2.mem_iff]; have hne := ch.a_ne_b
  by_cases hva : v = ch.a <;> by_cases hvb : v = ch.b <;> simp_all

private lemma edgeIncCard_gadEdges_sub_ne {H' : G.EquipartiteSubgraph p q}
    (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) (hH' : H' ∈ Hcal) (hneH : H' ≠ H)
    {c' : Finset V} (hc' : c' ∈ H'.classes) :
    (partiteAuxGraph G p q Hcal).edgeIncCard (ch.gadEdges hH)
      ⟨.sub H' hH' c' hc', Set.mem_univ _⟩ = 0 := by
  classical
  rw [Graph.edgeIncCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he; rw [gadEdges, Finset.mem_insert, Finset.mem_insert] at he
  rcases he with rfl | rfl | he
  · simp [hneH]
  · simp [hneH]
  · rw [connSet, Finset.mem_map] at he; obtain ⟨_, _, rfl⟩ := he
    exact fun h ↦ hneH ((partiteAuxGraph_inc_conn_sub hH hH' _ hc').mp h).1

private lemma edgeIncCard_gadEdges_sub_self (ch : CrossEdgeChoice H) (hH : H ∈ Hcal)
    {c : Finset V} (hc : c ∈ H.classes) :
    (partiteAuxGraph G p q Hcal).edgeIncCard (ch.gadEdges hH)
      ⟨.sub H hH c hc, Set.mem_univ _⟩ = 1 := by
  classical
  rw [gadEdges, Graph.edgeIncCard_insert_of_notMem (ch.half1_notMem hH),
    Graph.edgeIncCard_insert_of_notMem (ch.half2_notMem hH),
    partiteAuxGraph_inc_half_sub, partiteAuxGraph_inc_half_sub]
  have hconn : (partiteAuxGraph G p q Hcal).edgeIncCard (ch.connSet hH)
      ⟨.sub H hH c hc, Set.mem_univ _⟩ = if c ≠ ch.c₁ ∧ c ≠ ch.c₂ then 1 else 0 := by
    rw [Graph.edgeIncCard_def]; split_ifs with hne12
    · have hmem : c ∈ (H.classes.erase ch.c₁).erase ch.c₂ :=
        Finset.mem_erase.mpr ⟨hne12.2, Finset.mem_erase.mpr ⟨hne12.1, hc⟩⟩
      rw [Finset.card_eq_one]; refine ⟨⟨.conn H hH c hc, Set.mem_univ _⟩, ?_⟩
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨he, hinc⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [connSet, Finset.mem_map] at he; obtain ⟨_, _, rfl⟩ := he
        exact Subtype.ext (PartiteEdge.conn_eq_conn_iff.mpr
          ⟨rfl, ((partiteAuxGraph_inc_conn_sub hH hH _ hc).mp hinc).2.symm⟩)
      · subst h; refine ⟨?_, (partiteAuxGraph_inc_conn_sub hH hH hc hc).mpr ⟨rfl, rfl⟩⟩
        rw [connSet, Finset.mem_map]; exact ⟨⟨c, hmem⟩, Finset.mem_attach _ _, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hinc; rw [connSet, Finset.mem_map] at he; obtain ⟨⟨_, hx⟩, _, rfl⟩ := he
      obtain ⟨_, rfl⟩ := (partiteAuxGraph_inc_conn_sub hH hH _ hc).mp hinc
      exact hne12 ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
  rw [hconn]; have hne := ch.hne
  by_cases hc1 : c = ch.c₁ <;> by_cases hc2 : c = ch.c₂ <;> simp_all

private lemma edgeIncCard_gadEdges_glob {H' : G.EquipartiteSubgraph p q}
    (ch : CrossEdgeChoice H) (hH : H ∈ Hcal) (hH' : H' ∈ Hcal) :
    (partiteAuxGraph G p q Hcal).edgeIncCard (ch.gadEdges hH)
      ⟨.glob H' hH', Set.mem_univ _⟩ = if H' = H then p - 2 else 0 := by
  classical
  rw [gadEdges, Graph.edgeIncCard_insert_of_notMem (ch.half1_notMem hH),
    Graph.edgeIncCard_insert_of_notMem (ch.half2_notMem hH)]
  simp only [partiteAuxGraph_not_inc_half_glob, ↓reduceIte, add_zero]
  rw [Graph.edgeIncCard_def]; split_ifs with hEq
  · subst hEq
    have hfilt : ((ch.connSet hH).filter fun e ↦
        (partiteAuxGraph G p q Hcal).Inc e.1 (.glob H' hH')) = ch.connSet hH :=
      Finset.filter_eq_self.mpr fun e he ↦ by
        rw [connSet, Finset.mem_map] at he; obtain ⟨_, _, rfl⟩ := he
        exact (partiteAuxGraph_inc_conn_glob hH hH' _).mpr rfl
    rw [hfilt, ch.card_connSet hH]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hinc; rw [connSet, Finset.mem_map] at he; obtain ⟨_, _, rfl⟩ := he
    exact hEq ((partiteAuxGraph_inc_conn_glob hH hH' _).mp hinc)

end WithGraph
end CrossEdgeChoice

private def edgeGadgetOwner {G : SimpleGraph V} [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)} (e : PartiteEdge G p q Hcal) :
    Option (G.EquipartiteSubgraph p q) :=
  match e with | .orig _ _ => none | .half H _ _ _ _ _ => some H | .conn H _ _ _ => some H

private def constructIntervalMatching {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet]
    {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)} (Mbar : Finset (Sym2 V))
    (hMbar_sub : Mbar ⊆ G.edgeFinset) (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1) :
    Finset E(partiteAuxGraph G p q Hcal) :=
  let Ech := Hcal.attach.image fun H ↦ s((ch H).a, (ch H).b)
  liftOrig Hcal (Mbar \ Ech) (Finset.sdiff_subset.trans hMbar_sub) ∪
    Hcal.attach.biUnion fun H ↦ (ch H).gadEdges H.2

private lemma mem_gadEdges_owner {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)} {H : {H // H ∈ Hcal}} {ch : CrossEdgeChoice H.1}
    {e : E(partiteAuxGraph G p q Hcal)} (he : e ∈ ch.gadEdges H.2) :
    edgeGadgetOwner e.1 = some H.1 := by
  rw [CrossEdgeChoice.gadEdges, Finset.mem_insert, Finset.mem_insert] at he
  rcases he with rfl | rfl | he
  · rfl
  · rfl
  · rw [CrossEdgeChoice.connSet, Finset.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; rfl

private lemma pairwiseDisjoint_gadEdges {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet]
    {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1) :
    (Hcal.attach : Set {H // H ∈ Hcal}).PairwiseDisjoint fun H ↦ (ch H).gadEdges H.2 :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
    hne (Subtype.ext (Option.some.inj ((mem_gadEdges_owner he₁).symm.trans
      (mem_gadEdges_owner he₂))))

private lemma disjoint_liftOrig_gadEdges {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet]
    {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)} {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1) :
    Disjoint (liftOrig Hcal S hS) (Hcal.attach.biUnion fun H ↦ (ch H).gadEdges H.2) :=
  Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he₁
    obtain ⟨_, _, heH⟩ := Finset.mem_biUnion.mp he₂
    cases mem_gadEdges_owner heH

private lemma injOn_chosenEdge {G : SimpleGraph V} {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts)
    (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1) :
    Set.InjOn (fun H : {H // H ∈ Hcal} ↦ s((ch H).a, (ch H).b)) Hcal.attach :=
  fun H₁ _ H₂ _ heq ↦ by
    classical
    by_contra hne
    have ha₁ := EquipartiteSubgraph.mem_verts_of_mem (ch H₁).hc₁ (ch H₁).ha
    have hmem : s((ch H₁).a, (ch H₁).b) ∈ H₂.1.edges := by
      dsimp only at heq; rw [heq]; exact (ch H₂).edge_mem_edges
    exact Finset.disjoint_left.mp (hdisj H₁.2 H₂.2 (Subtype.coe_ne_coe.mpr hne)) ha₁
      (EquipartiteSubgraph.mem_verts_of_mem_edges hmem (Sym2.mem_mk_left _ _))

private lemma constructIntervalMatching_isIntervalMatching {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts)
    {Mbar : Finset (Sym2 V)} (hMbar : G.IsCoTMatching ((p - 1) * q) Mbar)
    (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1)
    (hchM : ∀ H : {H // H ∈ Hcal}, s((ch H).a, (ch H).b) ∈ Mbar) :
    (partiteAuxGraph G p q Hcal).IsIntervalMatching
      (partiteLower G p q Hcal) (partiteUpper G p q Hcal)
      (constructIntervalMatching Mbar ((SimpleGraph.isCoTMatching_iff _ _ _).mp hMbar).1 ch) := by
  rw [Graph.isIntervalMatching_def]
  set Ech := Hcal.attach.image fun H ↦ s((ch H).a, (ch H).b)
  have hEch_sub : Ech ⊆ Mbar := Finset.image_subset_iff.mpr fun H _ ↦ hchM H
  have hdisjU := disjoint_liftOrig_gadEdges (S := Mbar \ Ech)
    (Finset.sdiff_subset.trans ((SimpleGraph.isCoTMatching_iff _ _ _).mp hMbar).1) ch
  have hdisjG := pairwiseDisjoint_gadEdges (G := G) ch
  rintro ⟨v | ⟨H, hH, c, hc⟩ | ⟨H, hH⟩, _⟩
  · rw [partiteLower_orig, partiteUpper_orig, constructIntervalMatching,
      Graph.edgeIncCard_union_of_disjoint hdisjU, edgeIncCard_liftOrig_orig,
      edgeIncCard_biUnion_of_pairwiseDisjoint hdisjG]
    have hsumE : ∑ H ∈ Hcal.attach, (partiteAuxGraph G p q Hcal).edgeIncCard
        ((ch H).gadEdges H.2) ⟨.orig v, Set.mem_univ _⟩ = SimpleGraph.edgeDegree Ech v := by
      simp_rw [CrossEdgeChoice.edgeIncCard_gadEdges_orig]
      rw [SimpleGraph.edgeDegree_def, Finset.filter_image,
        Finset.card_image_of_injOn ((injOn_chosenEdge hdisj ch).mono (Finset.filter_subset _ _)),
        Finset.sum_boole, Nat.cast_id]
    rw [hsumE, SimpleGraph.edgeDegree_sdiff_of_subset hEch_sub,
      Nat.sub_add_cancel (edgeDegree_mono hEch_sub v), origLower_def, origUpper_def]
    have ⟨hMsub, hMt⟩ := (SimpleGraph.isCoTMatching_iff _ _ _).mp hMbar
    refine ⟨?_, SimpleGraph.edgeDegree_edgeFinset G (v := v) ▸ edgeDegree_mono hMsub v⟩
    split_ifs with hdeg
    · have hcompl := ((SimpleGraph.isTMatching_iff _ _ _).mp hMt).2 v
      rw [SimpleGraph.edgeDegree_sdiff_of_subset hMsub,
        SimpleGraph.edgeDegree_edgeFinset, hdeg] at hcompl; omega
    · exact Nat.zero_le _
  · rw [partiteLower_sub, partiteUpper_sub, constructIntervalMatching,
      Graph.edgeIncCard_union_of_disjoint hdisjU, edgeIncCard_liftOrig_sub, zero_add,
      edgeIncCard_biUnion_of_pairwiseDisjoint hdisjG, Finset.sum_eq_single ⟨H, hH⟩
        (fun H' _ hne ↦ (ch H').edgeIncCard_gadEdges_sub_ne H'.2 hH
          (Subtype.coe_ne_coe.mpr hne).symm hc)
        (fun hnot ↦ absurd (Finset.mem_attach Hcal ⟨H, hH⟩) hnot),
      (ch ⟨H, hH⟩).edgeIncCard_gadEdges_sub_self hH hc]
    exact ⟨le_rfl, le_rfl⟩
  · rw [partiteLower_glob, partiteUpper_glob, constructIntervalMatching,
      Graph.edgeIncCard_union_of_disjoint hdisjU, edgeIncCard_liftOrig_glob, zero_add,
      edgeIncCard_biUnion_of_pairwiseDisjoint hdisjG]
    simp_rw [CrossEdgeChoice.edgeIncCard_gadEdges_glob]
    rw [Finset.sum_eq_single ⟨H, hH⟩
      (fun H' _ hne ↦ by simp [(Subtype.coe_ne_coe.mpr hne).symm])
      (fun hnot ↦ absurd (Finset.mem_attach Hcal ⟨H, hH⟩) hnot)]
    simp

private lemma constructIntervalMatching_edgeWeightSum {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts)
    {w : Sym2 V → ℝ} {pot : G.EquipartiteSubgraph p q → V → ℝ}
    (hr : ∀ H ∈ Hcal, H.IsPotential w (pot H))
    {Mbar : Finset (Sym2 V)} (hMbar_sub : Mbar ⊆ G.edgeFinset)
    (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1)
    (hchM : ∀ H : {H // H ∈ Hcal}, s((ch H).a, (ch H).b) ∈ Mbar) :
    (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot)
      (constructIntervalMatching Mbar hMbar_sub ch) = SimpleGraph.edgeSetWeight w Mbar := by
  set Ech := Hcal.attach.image fun H ↦ s((ch H).a, (ch H).b)
  have hEch_sub : Ech ⊆ Mbar := Finset.image_subset_iff.mpr fun H _ ↦ hchM H
  rw [constructIntervalMatching, Graph.edgeWeightSum_union_of_disjoint _
      (disjoint_liftOrig_gadEdges (S := Mbar \ Ech) (Finset.sdiff_subset.trans hMbar_sub) ch),
    edgeWeightSum_liftOrig, edgeWeightSum_biUnion_of_pairwiseDisjoint _
      (pairwiseDisjoint_gadEdges ch)]
  have hg : ∑ H ∈ Hcal.attach, (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot)
      ((ch H).gadEdges H.2) = SimpleGraph.edgeSetWeight w Ech := by
    calc ∑ H ∈ Hcal.attach, (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot)
          ((ch H).gadEdges H.2)
        = ∑ H ∈ Hcal.attach, w s((ch H).a, (ch H).b) :=
          Finset.sum_congr rfl fun H _ ↦ (ch H).edgeWeightSum_gadEdges H.2 (hr H.1 H.2)
      _ = ∑ e ∈ Ech, w e := (Finset.sum_image (injOn_chosenEdge hdisj ch)).symm
      _ = SimpleGraph.edgeSetWeight w Ech := (SimpleGraph.edgeSetWeight_def w Ech).symm
  rw [hg, SimpleGraph.edgeSetWeight_def w (Mbar \ Ech), SimpleGraph.edgeSetWeight_def w Ech,
    Finset.sum_sdiff hEch_sub, ← SimpleGraph.edgeSetWeight_def]

private lemma sum_card_gadEdges {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1) :
    ∑ H ∈ Hcal.attach, ((ch H).gadEdges H.2).card = p * Hcal.card := by
  calc ∑ H ∈ Hcal.attach, ((ch H).gadEdges H.2).card
      = ∑ _ ∈ Hcal.attach, p := Finset.sum_congr rfl fun H _ ↦ (ch H).card_gadEdges H.2
    _ = p * Hcal.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]

private lemma constructIntervalMatching_card {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (Mbar : Finset (Sym2 V)) (hMbar_sub : Mbar ⊆ G.edgeFinset)
    (ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1) :
    (constructIntervalMatching Mbar hMbar_sub ch).card =
      (Mbar \ Hcal.attach.image (fun H ↦ s((ch H).a, (ch H).b))).card + p * Hcal.card := by
  set Ech := Hcal.attach.image fun H ↦ s((ch H).a, (ch H).b)
  rw [constructIntervalMatching, Finset.card_union_of_disjoint
      (disjoint_liftOrig_gadEdges (S := Mbar \ Ech) (Finset.sdiff_subset.trans hMbar_sub) ch),
    card_liftOrig, Finset.card_biUnion (pairwiseDisjoint_gadEdges ch), sum_card_gadEdges]

/-- Given a pairwise vertex-disjoint family `Hcal` of `K^p_q` subgraphs with vertex potentials
`pot` and any co-`((p - 1) * q)`-matching `Mbar` covering every `H ∈ Hcal`, there exists an
`(l, b)`-matching `M'` of `partiteAuxGraph G p q Hcal` whose gadget weight equals
`SimpleGraph.edgeSetWeight w Mbar`. -/
theorem partite_opt_to_matching_of_disjoint {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} {w : Sym2 V → ℝ} {pot : G.EquipartiteSubgraph p q → V → ℝ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts)
    (hr : ∀ H ∈ Hcal, H.IsPotential w (pot H))
    {Mbar : Finset (Sym2 V)} (hMbar : G.IsCoTMatching ((p - 1) * q) Mbar)
    (hcov : ∀ H ∈ Hcal, (H.edges ∩ Mbar).Nonempty) :
    ∃ M' : Finset E(partiteAuxGraph G p q Hcal),
      (partiteAuxGraph G p q Hcal).IsIntervalMatching
        (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M' ∧
      (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot) M' =
        SimpleGraph.edgeSetWeight w Mbar := by
  let pick : ∀ H : {H // H ∈ Hcal},
      {ch : CrossEdgeChoice H.1 // s(ch.a, ch.b) = (hcov H.1 H.2).choose} :=
    fun H ↦ CrossEdgeChoice.ofMemEdges (Finset.mem_inter.mp (hcov H.1 H.2).choose_spec).1
  let ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1 := fun H ↦ (pick H).1
  have hchM : ∀ H : {H // H ∈ Hcal}, s((ch H).a, (ch H).b) ∈ Mbar := fun H ↦ by
    rw [(pick H).2]; exact (Finset.mem_inter.mp (hcov H.1 H.2).choose_spec).2
  have hMsub := ((SimpleGraph.isCoTMatching_iff _ _ _).mp hMbar).1
  exact ⟨constructIntervalMatching Mbar hMsub ch,
    constructIntervalMatching_isIntervalMatching hdisj hMbar ch hchM,
    constructIntervalMatching_edgeWeightSum hdisj hr hMsub ch hchM⟩

/-- Every `K^p_q`-covering co-`((p - 1) * q)`-matching `Mbar` of `G` induces an `(l, b)`-matching
`M'` of the problematic-`K^p_q` gadget graph with identical total weight. -/
theorem thm_partite_opt_to_matching {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} {w : Sym2 V → ℝ} (hw_ind : IsPartiteVertexInduced G p q w)
    {Mbar : Finset (Sym2 V)} (hMbar : G.IsPartiteCoveringCoTMatching p q ((p - 1) * q) Mbar) :
    ∃ M' : Finset E(partiteAuxGraph G p q (problematicPartiteFinset G p q w)),
      (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).IsIntervalMatching
        (partiteLower G p q (problematicPartiteFinset G p q w))
        (partiteUpper G p q (problematicPartiteFinset G p q w)) M' ∧
      (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).edgeWeightSum
        (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' =
        SimpleGraph.edgeSetWeight w Mbar :=
  let ⟨hMco, hMcov⟩ := (SimpleGraph.isPartiteCoveringCoTMatching_iff _ _ _ _ _).mp hMbar
  partite_opt_to_matching_of_disjoint (problematicPartiteFinset_pairwiseDisjoint G p q w)
    (fun H _ ↦ H.isPotential_extractPotential (hw_ind H))
    hMco (fun H _ ↦ let ⟨e, heH, heM⟩ := hMcov H; ⟨e, Finset.mem_inter.mpr ⟨heH, heM⟩⟩)

private lemma equipartite_edges_nonempty {G : SimpleGraph V} [DecidableEq V] {p q : ℕ}
    (H : G.EquipartiteSubgraph p q) : H.edges.Nonempty := by
  rw [← Finset.card_pos]; have h2 := H.two_mul_card_edges
  have hp : 1 ≤ p - 1 := by have := H.two_le; omega
  have : 1 ≤ (p - 1) * q := Nat.mul_le_mul hp H.one_le
  have : 2 ≤ p * q := by have := H.two_le; have := H.one_le; nlinarith
  nlinarith

/-- For any pairwise vertex-disjoint family `Hcal` of `K^p_q` subgraphs of `G`, the gadget graph
`partiteAuxGraph G p q Hcal` admits at least one `(l, b)`-matching. -/
theorem partiteAuxGraph_admits_intervalMatching {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts) :
    ∃ M' : Finset E(partiteAuxGraph G p q Hcal),
      (partiteAuxGraph G p q Hcal).IsIntervalMatching
        (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M' := by
  classical
  have hco : G.IsCoTMatching ((p - 1) * q) G.edgeFinset := by
    rw [SimpleGraph.isCoTMatching_iff, Finset.sdiff_self, SimpleGraph.isTMatching_iff]
    exact ⟨Finset.Subset.rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), fun v ↦ by simp⟩
  have hcov : ∀ H ∈ Hcal, (H.edges ∩ G.edgeFinset).Nonempty := fun H _ ↦ by
    rw [Finset.inter_eq_left.mpr H.edges_subset_edgeFinset]; exact equipartite_edges_nonempty H
  obtain ⟨M', hM', _⟩ := partite_opt_to_matching_of_disjoint (w := 0) (pot := 0) hdisj
    (fun H _ ↦ (H.isPotential_iff 0 0).mpr fun _ _ _ _ _ _ _ _ _ ↦ by simp) hco hcov
  exact ⟨M', hM'⟩

/-- In an `((p - 1) * q)`-bounded graph `G`, for any pairwise vertex-disjoint family `Hcal` of
`K^p_q` subgraphs, `partiteAuxGraph G p q Hcal` admits an `(l, b)`-matching of cardinality at most
`2 * Fintype.card V`. -/
theorem partite_exists_linear_card_intervalMatching {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {p q : ℕ} (hb : IsBoundedGraph G ((p - 1) * q))
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts) :
    ∃ M' : Finset E(partiteAuxGraph G p q Hcal),
      (partiteAuxGraph G p q Hcal).IsIntervalMatching
        (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M' ∧
      M'.card ≤ 2 * Fintype.card V := by
  classical
  let ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1 :=
    fun H ↦ (CrossEdgeChoice.ofMemEdges (equipartite_edges_nonempty H.1).choose_spec).1
  set Ech : Finset (Sym2 V) := Hcal.attach.image fun H ↦ s((ch H).a, (ch H).b)
  let Sdeg : Finset V := Finset.univ.filter fun v : V ↦ G.degree v = (p - 1) * q + 1
  have hSdeg_pos : ∀ v : {v // v ∈ Sdeg}, (G.neighborFinset v.1).Nonempty := fun v ↦ by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, (Finset.mem_filter.mp v.2).2]; omega
  let Edeg : Finset (Sym2 V) := Sdeg.attach.image fun v ↦ s(v.1, (hSdeg_pos v).choose)
  let Mbar : Finset (Sym2 V) := Ech ∪ Edeg
  have hMbar_sub : Mbar ⊆ G.edgeFinset := Finset.union_subset
    (Finset.image_subset_iff.mpr fun H _ ↦ H.1.edges_subset_edgeFinset (ch H).edge_mem_edges)
    (Finset.image_subset_iff.mpr fun v _ ↦ SimpleGraph.mem_edgeFinset.mpr
      ((G.mem_neighborFinset v.1 _).mp (hSdeg_pos v).choose_spec))
  have hco : G.IsCoTMatching ((p - 1) * q) Mbar := by
    rw [SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G _).mp hb)]
    refine ⟨hMbar_sub, fun v hv ↦ edgeDegree_pos_iff.mpr ?_⟩
    have hvS : v ∈ Sdeg := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    exact ⟨s(v, (hSdeg_pos ⟨v, hvS⟩).choose), Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_attach Sdeg ⟨v, hvS⟩)), Sym2.mem_mk_left _ _⟩
  have hchM : ∀ H : {H // H ∈ Hcal}, s((ch H).a, (ch H).b) ∈ Mbar :=
    fun H ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach Hcal H))
  refine ⟨constructIntervalMatching Mbar hMbar_sub ch,
    constructIntervalMatching_isIntervalMatching hdisj hco ch hchM, ?_⟩
  rw [constructIntervalMatching_card]; change (Mbar \ Ech).card + p * Hcal.card ≤ 2 * Fintype.card V
  have hsdiff : (Mbar \ Ech).card ≤ Fintype.card V :=
    (Finset.card_le_card fun e he ↦ (Finset.mem_union.mp (Finset.mem_sdiff.mp he).1).resolve_left
      (Finset.mem_sdiff.mp he).2).trans <| Finset.card_image_le.trans <| by
        rw [Finset.card_attach]
        exact (Finset.card_le_card (Finset.subset_univ Sdeg)).trans Finset.card_univ.le
  have hgad : p * Hcal.card ≤ Fintype.card V := by
    calc p * Hcal.card = ∑ _ ∈ Hcal, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ H ∈ Hcal, H.verts.card := Finset.sum_le_sum fun H _ ↦ by
          rw [H.card_verts]; exact Nat.le_mul_of_pos_right p H.one_le
      _ = (Hcal.biUnion EquipartiteSubgraph.verts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := (Finset.card_le_card (Finset.subset_univ _)).trans Finset.card_univ.le
  omega

end CoveringToMatching

/-! ### 4. From $(l, b)$-Matchings to Covering Co-$t$-Matchings and Unweighted Identity -/

section MatchingToCovering
variable {V : Type*}

private def projOrig {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (M' : Finset E(partiteAuxGraph G p q Hcal)) : Finset (Sym2 V) :=
  (G.edgeFinset.attach.filter fun e₀ ↦
    (⟨.orig e₀.1 e₀.2, Set.mem_univ _⟩ : E(partiteAuxGraph G p q Hcal)) ∈ M').map
    ⟨Subtype.val, Subtype.val_injective⟩

private lemma projOrig_subset {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (M' : Finset E(partiteAuxGraph G p q Hcal)) : projOrig M' ⊆ G.edgeFinset := fun _ he ↦ by
  obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp he; exact e₀.2

private def gadSlice {G : SimpleGraph V} [DecidableEq V] [Fintype G.edgeSet] {p q : ℕ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (M' : Finset E(partiteAuxGraph G p q Hcal)) (H : {H // H ∈ Hcal}) :
    Finset E(partiteAuxGraph G p q Hcal) :=
  M'.filter fun e ↦ edgeGadgetOwner e.1 = some H.1

private lemma eq_liftOrig_union_biUnion_gadSlice {G : SimpleGraph V} [DecidableEq V]
    [Fintype G.edgeSet] {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (M' : Finset E(partiteAuxGraph G p q Hcal)) :
    M' = liftOrig Hcal (projOrig M') (projOrig_subset M') ∪
      Hcal.attach.biUnion (gadSlice M') := by
  ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases x with ⟨⟨e₀, he₀⟩ | ⟨H, hH, _, _, _, _⟩ | ⟨H, hH, _, _⟩, _⟩
    · exact Or.inl (Finset.mem_map.mpr ⟨⟨e₀, Finset.mem_map.mpr ⟨⟨e₀, he₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩⟩, Finset.mem_attach _ _,
        Subtype.ext (PartiteEdge.orig_eq_orig_iff.mpr rfl)⟩)
    · exact Or.inr ⟨⟨H, hH⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    · exact Or.inr ⟨⟨H, hH⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · rintro (hx | ⟨_, hx⟩)
    · obtain ⟨⟨_, heP⟩, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, hfilt, rfl⟩ := Finset.mem_map.mp heP; exact (Finset.mem_filter.mp hfilt).2
    · exact (Finset.mem_filter.mp hx).1

private lemma exists_crossEdgeChoice_of_isIntervalMatching {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    {M' : Finset E(partiteAuxGraph G p q Hcal)}
    (hM' : (partiteAuxGraph G p q Hcal).IsIntervalMatching
      (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M') (H : {H // H ∈ Hcal}) :
    ∃ ch : CrossEdgeChoice H.1, gadSlice M' H = ch.gadEdges H.2 := by
  classical
  have hsub_deg : ∀ {c : Finset V} (hc : c ∈ H.1.classes),
      (partiteAuxGraph G p q Hcal).edgeIncCard M' ⟨.sub H.1 H.2 c hc, Set.mem_univ _⟩ = 1 :=
    fun {c} hc ↦ by
      have h := (Graph.isIntervalMatching_def _ _ _ _).mp hM' ⟨.sub H.1 H.2 c hc, Set.mem_univ _⟩
      rw [partiteLower_sub, partiteUpper_sub] at h; omega
  have hglob_deg :
      (partiteAuxGraph G p q Hcal).edgeIncCard M' ⟨.glob H.1 H.2, Set.mem_univ _⟩ = p - 2 := by
    have h := (Graph.isIntervalMatching_def _ _ _ _).mp hM' ⟨.glob H.1 H.2, Set.mem_univ _⟩
    rw [partiteLower_glob, partiteUpper_glob] at h; omega
  let Cconn : Finset (Finset V) := (H.1.classes.attach.filter fun c ↦
    (⟨.conn H.1 H.2 c.1 c.2, Set.mem_univ _⟩ : E(partiteAuxGraph G p q Hcal)) ∈ M').map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hCconn_sub : Cconn ⊆ H.1.classes := fun _ hc ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hc; exact c.2
  have hmem_Cconn : ∀ {c : Finset V} (hc : c ∈ H.1.classes), c ∈ Cconn ↔
      (⟨.conn H.1 H.2 c hc, Set.mem_univ _⟩ : E(partiteAuxGraph G p q Hcal)) ∈ M' :=
    fun {c} hc ↦ ⟨fun h ↦ by
      obtain ⟨_, hf, rfl⟩ := Finset.mem_map.mp h; exact (Finset.mem_filter.mp hf).2,
      fun h ↦ Finset.mem_map.mpr ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩⟩
  have hCconn_card : Cconn.card = p - 2 := by
    rw [← hglob_deg, Graph.edgeIncCard_def, Finset.card_map]
    refine Finset.card_bij
      (fun c _ ↦ (⟨.conn H.1 H.2 c.1 c.2, Set.mem_univ _⟩ : E(partiteAuxGraph G p q Hcal)))
      (fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2,
        (partiteAuxGraph_inc_conn_glob H.2 H.2 c.2).mpr rfl⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (PartiteEdge.conn_eq_conn_iff.mp (Subtype.mk.inj h)).2)
      (fun e he ↦ ?_)
    obtain ⟨heM, hinc⟩ := Finset.mem_filter.mp he
    rcases e with ⟨⟨e₀, he₀⟩ | ⟨_, hH', _, hc, _, hv⟩ | ⟨H', hH', c, hc⟩, _⟩
    · exact absurd hinc (partiteAuxGraph_not_inc_orig_glob he₀ H.2)
    · exact absurd hinc (partiteAuxGraph_not_inc_half_glob hH' H.2 hc hv)
    · have hHeq := (partiteAuxGraph_inc_conn_glob hH' H.2 hc).mp hinc; subst hHeq
      exact ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heM⟩,
        Subtype.ext (PartiteEdge.conn_eq_conn_iff.mpr ⟨rfl, rfl⟩)⟩
  obtain ⟨c₁, c₂, hne, hsdiff_eq⟩ := Finset.card_eq_two.mp (by
    rw [Finset.card_sdiff_of_subset hCconn_sub, H.1.card_classes, hCconn_card]
    have := H.1.two_le; omega : (H.1.classes \ Cconn).card = 2)
  have hc₁_sd : c₁ ∈ H.1.classes \ Cconn := hsdiff_eq ▸ Finset.mem_insert_self _ _
  have hc₂_sd : c₂ ∈ H.1.classes \ Cconn :=
    hsdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hhalf_ex : ∀ {c : Finset V} (hc : c ∈ H.1.classes), c ∉ Cconn → ∃ (v : V) (hv : v ∈ c),
      (⟨.half H.1 H.2 c hc v hv, Set.mem_univ _⟩ : E(partiteAuxGraph G p q Hcal)) ∈ M' :=
    fun {c} hc hnot ↦ by
      have hsub1 := hsub_deg hc; rw [Graph.edgeIncCard_def] at hsub1
      obtain ⟨e, he⟩ := Finset.card_pos.mp (hsub1.symm ▸ Nat.zero_lt_one)
      obtain ⟨heM, hinc⟩ := Finset.mem_filter.mp he
      rcases e with ⟨⟨e₀, he₀⟩ | ⟨H', hH', c', hc', v, hv⟩ | ⟨H', hH', c', hc'⟩, _⟩
      · exact absurd hinc (partiteAuxGraph_not_inc_orig_sub he₀ H.2 hc)
      · obtain ⟨hHeq, hceq⟩ := (partiteAuxGraph_inc_half_sub hH' H.2 hc' hc hv).mp hinc
        subst hHeq; subst hceq; exact ⟨v, hv, heM⟩
      · obtain ⟨hHeq, hceq⟩ := (partiteAuxGraph_inc_conn_sub hH' H.2 hc' hc).mp hinc
        subst hHeq; subst hceq; exact absurd ((hmem_Cconn hc).mpr heM) hnot
  obtain ⟨a, ha, haM⟩ := hhalf_ex (Finset.mem_sdiff.mp hc₁_sd).1 (Finset.mem_sdiff.mp hc₁_sd).2
  obtain ⟨b, hb, hbM⟩ := hhalf_ex (Finset.mem_sdiff.mp hc₂_sd).1 (Finset.mem_sdiff.mp hc₂_sd).2
  let ch : CrossEdgeChoice H.1 :=
    ⟨c₁, (Finset.mem_sdiff.mp hc₁_sd).1, c₂, (Finset.mem_sdiff.mp hc₂_sd).1, hne, a, ha, b, hb⟩
  have hsub_gad : ch.gadEdges H.2 ⊆ gadSlice M' H := fun e he ↦ by
    rw [CrossEdgeChoice.gadEdges, Finset.mem_insert, Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · exact Finset.mem_filter.mpr ⟨haM, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hbM, rfl⟩
    · rw [CrossEdgeChoice.connSet, Finset.mem_map] at he; obtain ⟨⟨c, hc_er⟩, _, rfl⟩ := he
      have hc2 : c ≠ c₂ := (Finset.mem_erase.mp hc_er).1
      have hc1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1
      have hc : c ∈ H.1.classes := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
      have hc_in : c ∈ Cconn := by_contra fun hnot ↦ by
        have h12 : c ∈ ({c₁, c₂} : Finset (Finset V)) := hsdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hc, hnot⟩
        simp [hc1, hc2] at h12
      exact Finset.mem_filter.mpr ⟨(hmem_Cconn hc).mp hc_in, rfl⟩
  have hcard_le : (gadSlice M' H).card ≤ p := by
    let subInc (c : {c // c ∈ H.1.classes}) : Finset E(partiteAuxGraph G p q Hcal) :=
      M'.filter fun e ↦ (partiteAuxGraph G p q Hcal).Inc e.1 (.sub H.1 H.2 c.1 c.2)
    have hcov_sub : gadSlice M' H ⊆ H.1.classes.attach.biUnion subInc := fun e he ↦ by
      obtain ⟨heM, hown⟩ := Finset.mem_filter.mp he
      rcases e with ⟨⟨_, _⟩ | ⟨H', hH', c, hc, v, hv⟩ | ⟨H', hH', c, hc⟩, _⟩
      · cases hown
      · cases Option.some.inj hown; exact Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨heM, (partiteAuxGraph_inc_half_sub hH' H.2 hc hc hv).mpr
            ⟨rfl, rfl⟩⟩⟩
      · cases Option.some.inj hown; exact Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨heM, (partiteAuxGraph_inc_conn_sub hH' H.2 hc hc).mpr ⟨rfl, rfl⟩⟩⟩
    calc (gadSlice M' H).card
        ≤ (H.1.classes.attach.biUnion subInc).card := Finset.card_le_card hcov_sub
      _ ≤ ∑ c ∈ H.1.classes.attach, (subInc c).card := Finset.card_biUnion_le
      _ = ∑ c ∈ H.1.classes.attach, 1 := Finset.sum_congr rfl fun c _ ↦ by
          dsimp only [subInc]; exact (Graph.edgeIncCard_def _ _ _).symm.trans (hsub_deg c.2)
      _ = p := by rw [Finset.sum_const, Finset.card_attach, H.1.card_classes, smul_eq_mul, mul_one]
  exact ⟨ch, (Finset.eq_of_subset_of_card_le hsub_gad
    (by rw [ch.card_gadEdges H.2]; exact hcard_le)).symm⟩

private lemma exists_decomp_of_isIntervalMatching {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} {Hcal : Finset (G.EquipartiteSubgraph p q)}
    {M' : Finset E(partiteAuxGraph G p q Hcal)}
    (hM' : (partiteAuxGraph G p q Hcal).IsIntervalMatching
      (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M') :
    ∃ ch : ∀ H : {H // H ∈ Hcal}, CrossEdgeChoice H.1,
      M'.card = (projOrig M').card + p * Hcal.card ∧
      (∀ {w : Sym2 V → ℝ} {pot : G.EquipartiteSubgraph p q → V → ℝ},
        (∀ H ∈ Hcal, H.IsPotential w (pot H)) →
        (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot) M' =
          SimpleGraph.edgeSetWeight w (projOrig M') +
            ∑ H ∈ Hcal.attach, w s((ch H).a, (ch H).b)) ∧
      (∀ v : V, (partiteAuxGraph G p q Hcal).edgeIncCard M' ⟨.orig v, Set.mem_univ _⟩ =
        SimpleGraph.edgeDegree (projOrig M') v +
          ∑ H ∈ Hcal.attach, if v ∈ s((ch H).a, (ch H).b) then 1 else 0) := by
  choose ch hch using exists_crossEdgeChoice_of_isIntervalMatching hM'
  have hMeq : M' = liftOrig Hcal (projOrig M') (projOrig_subset M') ∪
      Hcal.attach.biUnion fun H ↦ (ch H).gadEdges H.2 := by
    rw [← Finset.biUnion_congr rfl fun H _ ↦ hch H, ← eq_liftOrig_union_biUnion_gadSlice]
  have hdisjU := disjoint_liftOrig_gadEdges (projOrig_subset M') ch
  have hdisjG := pairwiseDisjoint_gadEdges (G := G) ch
  refine ⟨ch, ?_, ?_, ?_⟩
  · conv_lhs => rw [hMeq]
    rw [Finset.card_union_of_disjoint hdisjU, card_liftOrig, Finset.card_biUnion hdisjG,
      sum_card_gadEdges]
  · intro w pot hr; conv_lhs => rw [hMeq]
    rw [Graph.edgeWeightSum_union_of_disjoint _ hdisjU, edgeWeightSum_liftOrig,
      edgeWeightSum_biUnion_of_pairwiseDisjoint _ hdisjG]
    exact congrArg _ (Finset.sum_congr rfl fun H _ ↦ (ch H).edgeWeightSum_gadEdges H.2 (hr H.1 H.2))
  · intro v; conv_lhs => rw [hMeq]
    rw [Graph.edgeIncCard_union_of_disjoint hdisjU, edgeIncCard_liftOrig_orig,
      edgeIncCard_biUnion_of_pairwiseDisjoint hdisjG]
    exact congrArg _ (Finset.sum_congr rfl fun H _ ↦ (ch H).edgeIncCard_gadEdges_orig H.2 v)

/-- Under unit edge weights `w e = 1` on `G.edgeSet` and valid `K^p_q` potentials `pot`, every
`(l, b)`-matching `M'` of `partiteAuxGraph G p q Hcal` satisfies
`(M'.card : ℝ) - edgeWeightSum ... M' = ((p - 1) * Hcal.card : ℕ)`. -/
theorem partite_unweighted_card_sub_weight {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {p q : ℕ} {w : Sym2 V → ℝ} {pot : G.EquipartiteSubgraph p q → V → ℝ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)} (hw1 : ∀ e ∈ G.edgeSet, w e = 1)
    (hr : ∀ H ∈ Hcal, H.IsPotential w (pot H)) {M' : Finset E(partiteAuxGraph G p q Hcal)}
    (hM' : (partiteAuxGraph G p q Hcal).IsIntervalMatching
      (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M') :
    (M'.card : ℝ) - (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot) M' =
      (((p - 1) * Hcal.card : ℕ) : ℝ) := by
  classical
  obtain ⟨ch, hcard, hwt, _⟩ := exists_decomp_of_isIntervalMatching hM'
  have hwS : SimpleGraph.edgeSetWeight w (projOrig M') = ((projOrig M').card : ℝ) := by
    rw [SimpleGraph.edgeSetWeight_def]
    calc ∑ e ∈ projOrig M', w e = ∑ _ ∈ projOrig M', (1 : ℝ) := Finset.sum_congr rfl fun e he ↦
            hw1 e (SimpleGraph.mem_edgeFinset.mp (projOrig_subset M' he))
      _ = ((projOrig M').card : ℝ) := by simp
  have hwG : ∑ H ∈ Hcal.attach, w s((ch H).a, (ch H).b) = (Hcal.card : ℝ) := by
    refine (Finset.sum_congr rfl fun H _ ↦ hw1 _ (SimpleGraph.mem_edgeFinset.mp
      (H.1.edges_subset_edgeFinset (ch H).edge_mem_edges))).trans ?_
    simp
  rw [hcard, hwt hr, hwS, hwG]
  by_cases hHcal : Hcal = ∅
  · subst hHcal; simp
  · obtain ⟨H₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hHcal
    have hp1 : 1 ≤ p := by have := H₀.two_le; omega
    push_cast [hp1]; ring

/-- Under unit edge weights `w e = 1` on `G.edgeSet` and valid `K^p_q` potentials `pot`, an
`(l, b)`-matching of `partiteAuxGraph G p q Hcal` minimizes gadget weight if and only if it
minimizes cardinality among all `(l, b)`-matchings. -/
theorem partite_isMinWeightIntervalMatching_iff_minCard {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {p q : ℕ} {w : Sym2 V → ℝ} {pot : G.EquipartiteSubgraph p q → V → ℝ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)} (hw1 : ∀ e ∈ G.edgeSet, w e = 1)
    (hr : ∀ H ∈ Hcal, H.IsPotential w (pot H)) {M' : Finset E(partiteAuxGraph G p q Hcal)} :
    IsMinWeightIntervalMatching (partiteAuxGraph G p q Hcal)
      (partiteLower G p q Hcal) (partiteUpper G p q Hcal) (partiteWeight w pot) M' ↔
    (partiteAuxGraph G p q Hcal).IsIntervalMatching
      (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M' ∧
    ∀ N' : Finset E(partiteAuxGraph G p q Hcal),
      (partiteAuxGraph G p q Hcal).IsIntervalMatching
        (partiteLower G p q Hcal) (partiteUpper G p q Hcal) N' → M'.card ≤ N'.card := by
  refine ⟨fun ⟨hM', hmin⟩ ↦ ⟨hM', fun N' hN' ↦ ?_⟩, fun ⟨hM', hmin⟩ ↦ ⟨hM', fun N' hN' ↦ ?_⟩⟩
  · have h1 := partite_unweighted_card_sub_weight hw1 hr hM'
    have h2 := partite_unweighted_card_sub_weight hw1 hr hN'
    have hle := hmin N' hN'; exact Nat.cast_le (α := ℝ).mp (by linarith)
  · have h1 := partite_unweighted_card_sub_weight hw1 hr hM'
    have h2 := partite_unweighted_card_sub_weight hw1 hr hN'
    have hle : (M'.card : ℝ) ≤ (N'.card : ℝ) := Nat.cast_le.mpr (hmin N' hN'); linarith

/-- Given an `((p - 1) * q)`-bounded graph `G`, nonnegative weights `w`, a pairwise vertex-disjoint
family `Hcal` of `K^p_q` subgraphs with potentials `pot`, and any `(l, b)`-matching `M'` of
`partiteAuxGraph G p q Hcal`, there exists a co-`((p - 1) * q)`-matching `Mbar₀` of `G` covering
every `H ∈ Hcal` of weight at most `edgeWeightSum (partiteWeight w pot) M'`. -/
theorem partite_matching_to_coTMatching_of_disjoint {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p q : ℕ} (hb : IsBoundedGraph G ((p - 1) * q))
    {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w) {pot : G.EquipartiteSubgraph p q → V → ℝ}
    {Hcal : Finset (G.EquipartiteSubgraph p q)}
    (hdisj : (Hcal : Set (G.EquipartiteSubgraph p q)).PairwiseDisjoint EquipartiteSubgraph.verts)
    (hr : ∀ H ∈ Hcal, H.IsPotential w (pot H)) {M' : Finset E(partiteAuxGraph G p q Hcal)}
    (hM' : (partiteAuxGraph G p q Hcal).IsIntervalMatching
      (partiteLower G p q Hcal) (partiteUpper G p q Hcal) M') :
    ∃ Mbar₀ : Finset (Sym2 V), G.IsCoTMatching ((p - 1) * q) Mbar₀ ∧
      (∀ H ∈ Hcal, (H.edges ∩ Mbar₀).Nonempty) ∧ SimpleGraph.edgeSetWeight w Mbar₀ ≤
        (partiteAuxGraph G p q Hcal).edgeWeightSum (partiteWeight w pot) M' := by
  obtain ⟨ch, _, hwt, hdeg⟩ := exists_decomp_of_isIntervalMatching hM'
  set S := projOrig M'; set Ech := Hcal.attach.image fun H ↦ s((ch H).a, (ch H).b)
  have hEch_sub : Ech ⊆ G.edgeFinset :=
    Finset.image_subset_iff.mpr fun H _ ↦ H.1.edges_subset_edgeFinset (ch H).edge_mem_edges
  have hco : G.IsCoTMatching ((p - 1) * q) (S ∪ Ech) := by
    rw [SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G _).mp hb)]
    refine ⟨Finset.union_subset (projOrig_subset M') hEch_sub, fun v hv ↦ ?_⟩
    have hlow := ((Graph.isIntervalMatching_def _ _ _ _).mp hM' ⟨.orig v, Set.mem_univ _⟩).1
    rw [partiteLower_orig, origLower_def, hdeg v] at hlow; simp only [hv, ↓reduceIte] at hlow
    by_cases hSpos : 0 < SimpleGraph.edgeDegree S v
    · exact Nat.succ_le_of_lt (hSpos.trans_le (edgeDegree_mono Finset.subset_union_left v))
    · obtain ⟨H, hHa, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by omega : (∑ H ∈ Hcal.attach, if v ∈ s((ch H).a, (ch H).b) then 1 else 0) ≠ 0)
      have hvE : v ∈ s((ch H).a, (ch H).b) := by by_contra hn; simp [hn] at hne0
      exact edgeDegree_pos_iff.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hHa),
        hvE⟩
  refine ⟨S ∪ Ech, hco, fun H hH ↦ ⟨s((ch ⟨H, hH⟩).a, (ch ⟨H, hH⟩).b),
    Finset.mem_inter.mpr ⟨(ch ⟨H, hH⟩).edge_mem_edges,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach Hcal ⟨H, hH⟩))⟩⟩, ?_⟩
  rw [hwt hr, ← Finset.sum_image (injOn_chosenEdge hdisj ch), SimpleGraph.edgeSetWeight_def,
    ← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff,
    ← SimpleGraph.edgeSetWeight_def]
  have hsdiff_le : ∑ e ∈ Ech \ S, w e ≤ ∑ e ∈ Ech, w e :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun e he _ ↦
      (isNonnegWeight_iff G w).mp hw e (SimpleGraph.mem_edgeFinset.mp (hEch_sub he))
  linarith

/-- For `3 ≤ p` and `3 ≤ q`, every `(l, b)`-matching `M'` of the problematic-`K^p_q` gadget graph
induces a `K^p_q`-covering co-`((p - 1) * q)`-matching `Mbar` of `G` whose weight does not exceed
the gadget weight of `M'`. -/
theorem thm_partite_matching_to_opt {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hb : IsBoundedGraph G ((p - 1) * q)) {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w)
    (hw_ind : IsPartiteVertexInduced G p q w)
    {M' : Finset E(partiteAuxGraph G p q (problematicPartiteFinset G p q w))}
    (hM' : (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).IsIntervalMatching
      (partiteLower G p q (problematicPartiteFinset G p q w))
      (partiteUpper G p q (problematicPartiteFinset G p q w)) M') :
    ∃ Mbar : Finset (Sym2 V), G.IsPartiteCoveringCoTMatching p q ((p - 1) * q) Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar ≤
        (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).edgeWeightSum
          (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' := by
  obtain ⟨Mbar₀, hco₀, hcov₀, hwt₀⟩ := partite_matching_to_coTMatching_of_disjoint hb hw
    (problematicPartiteFinset_pairwiseDisjoint G p q w)
    (fun H _ ↦ H.isPotential_extractPotential (hw_ind H)) hM'
  obtain ⟨Mbar, hMcov, hwt₁⟩ := partite_extend_to_covering hp hq hb w hco₀
    (fun H hprob ↦ hcov₀ H (mem_problematicPartiteFinset.mpr hprob))
  exact ⟨Mbar, hMcov, hwt₁.trans hwt₀⟩

end MatchingToCovering

/-! ### 5. End-to-End Optimality for $p \ge 3$, $q \ge 3$ -/

section Optimality
variable {V : Type*}

/-- Any minimum-weight `(l, b)`-matching `M'` of the problematic-`K^p_q` gadget graph (`3 ≤ p`,
`3 ≤ q`) yields a minimum-weight `K^p_q`-covering co-`((p - 1) * q)`-matching `Mbar` of equal
weight and a maximum-weight `K^p_q`-free `((p - 1) * q)`-matching `G.edgeFinset \ Mbar` of
complementary weight. -/
theorem partite_minWeight_matching_to_maxWeight_partiteFree {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hb : IsBoundedGraph G ((p - 1) * q)) {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w)
    (hw_ind : IsPartiteVertexInduced G p q w)
    {M' : Finset E(partiteAuxGraph G p q (problematicPartiteFinset G p q w))}
    (hM' : IsMinWeightIntervalMatching (partiteAuxGraph G p q (problematicPartiteFinset G p q w))
      (partiteLower G p q (problematicPartiteFinset G p q w))
      (partiteUpper G p q (problematicPartiteFinset G p q w))
      (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M') :
    ∃ Mbar : Finset (Sym2 V),
      IsMinWeightPartiteCoveringCoTMatching G p q ((p - 1) * q) w Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar =
        (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).edgeWeightSum
          (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' ∧
      IsMaxWeightPartiteFreeTMatching G p q ((p - 1) * q) w (G.edgeFinset \ Mbar) ∧
      SimpleGraph.edgeSetWeight w (G.edgeFinset \ Mbar) =
        SimpleGraph.edgeSetWeight w G.edgeFinset -
          (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).edgeWeightSum
            (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' := by
  obtain ⟨Mbar, hMcov, hwt_le⟩ := thm_partite_matching_to_opt hp hq hb hw hw_ind hM'.1
  have hlb : ∀ N : Finset (Sym2 V), G.IsPartiteCoveringCoTMatching p q ((p - 1) * q) N →
      (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).edgeWeightSum
        (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' ≤
      SimpleGraph.edgeSetWeight w N := fun N hN ↦ by
    obtain ⟨N', hN', hN'wt⟩ := thm_partite_opt_to_matching hw_ind hN
    exact (hM'.2 N' hN').trans hN'wt.le
  have hwt_eq := le_antisymm hwt_le (hlb Mbar hMcov)
  have hmin : IsMinWeightPartiteCoveringCoTMatching G p q ((p - 1) * q) w Mbar :=
    ⟨hMcov, fun N hN ↦ hwt_le.trans (hlb N hN)⟩
  have hMsub : Mbar ⊆ G.edgeFinset :=
    ((SimpleGraph.isCoTMatching_iff _ _ _).mp
      ((SimpleGraph.isPartiteCoveringCoTMatching_iff _ _ _ _ _).mp hMcov).1).1
  have hmax : IsMaxWeightPartiteFreeTMatching G p q ((p - 1) * q) w (G.edgeFinset \ Mbar) := by
    rw [isMaxWeightPartiteFreeTMatching_iff_compl p q ((p - 1) * q) w Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hMsub]; exact hmin
  exact ⟨Mbar, hmin, hwt_eq, hmax, by rw [SimpleGraph.edgeSetWeight_sdiff G w hMsub, hwt_eq]⟩

/-- End-to-end existence and exact-duality theorem for the gadget reduction when `3 ≤ p` and
`3 ≤ q`: the problematic-`K^p_q` gadget graph admits a minimum-weight `(l, b)`-matching `M'` whose
weight equals the minimum weight of a `K^p_q`-covering co-`((p - 1) * q)`-matching `Mbar` of `G`,
and `G.edgeFinset \ Mbar` is a maximum-weight `K^p_q`-free `((p - 1) * q)`-matching of `G`. -/
theorem exists_maxWeight_partiteFreeTMatching {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hb : IsBoundedGraph G ((p - 1) * q)) {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w)
    (hw_ind : IsPartiteVertexInduced G p q w) :
    ∃ (M' : Finset E(partiteAuxGraph G p q (problematicPartiteFinset G p q w)))
      (Mbar : Finset (Sym2 V)),
      IsMinWeightIntervalMatching (partiteAuxGraph G p q (problematicPartiteFinset G p q w))
        (partiteLower G p q (problematicPartiteFinset G p q w))
        (partiteUpper G p q (problematicPartiteFinset G p q w))
        (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' ∧
      IsMinWeightPartiteCoveringCoTMatching G p q ((p - 1) * q) w Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar =
        (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).edgeWeightSum
          (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' ∧
      IsMaxWeightPartiteFreeTMatching G p q ((p - 1) * q) w (G.edgeFinset \ Mbar) ∧
      SimpleGraph.edgeSetWeight w (G.edgeFinset \ Mbar) =
        SimpleGraph.edgeSetWeight w G.edgeFinset -
          (partiteAuxGraph G p q (problematicPartiteFinset G p q w)).edgeWeightSum
            (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w)) M' := by
  obtain ⟨M', hM'1, hM'2⟩ := Graph.exists_minWeight_isIntervalMatching
    (partiteLower G p q (problematicPartiteFinset G p q w))
    (partiteUpper G p q (problematicPartiteFinset G p q w))
    (partiteCanonicalWeight G p q w (problematicPartiteFinset G p q w))
    (partiteAuxGraph_admits_intervalMatching (problematicPartiteFinset_pairwiseDisjoint G p q w))
  obtain ⟨Mbar, hmin, heq, hmax, hcompl⟩ :=
    partite_minWeight_matching_to_maxWeight_partiteFree hp hq hb hw hw_ind ⟨hM'1, hM'2⟩
  exact ⟨M', Mbar, ⟨hM'1, hM'2⟩, hmin, heq, hmax, hcompl⟩

end Optimality
end Papers.arxiv_2405_00429
