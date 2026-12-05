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

public import Papers.arxiv_2405_00429.CliquesOverlap

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Gadget Multigraph and Optimality for Restricted $t$-Matchings

This module constructs the gadget graph $G' = (V', E')$, degree-capacity intervals $[l, b]$, and
potential-induced half-edge weights $w'$ for the weighted bounded restricted $t$-matching problem
from Paluch and Wasylkiewicz (`arXiv:2405.00429v1`), and proves:

1. Exact weight-preserving and weight-nonincreasing correspondences between covering
   co-$t$-matchings of $G$ and $(l, b)$-matchings of $G'$ for any pairwise vertex-disjoint family
   of forbidden subgraphs, specialized to all forbidden subgraphs when pairwise disjoint.
2. Full optimality of the problematic-subgraph gadget reduction for $t \ge 3$, combining the
   gadget matching correspondence with the iterative unproblematic-subgraph covering procedure.
3. Linear vertex and edge size bounds $|V'| \le 2|V|$ and $|E'| \le 3|E|$, the unweighted
   cardinality-minus-weight identity $|M'| - w'(M') = k_{t+1} + k_{t,t}$, and existence of an
   initial $(l, b)$-matching of $G'$ of size at most $2|V|$.

## Main declarations

- `Papers.arxiv_2405_00429.problematicRestrictedFinset`,
  `Papers.arxiv_2405_00429.problematicRestrictedFinset_pairwiseDisjoint`.
- `Papers.arxiv_2405_00429.CliquesVert`, `Papers.arxiv_2405_00429.CliquesEdge`,
  `Papers.arxiv_2405_00429.cliquesAuxGraph`,
  `Papers.arxiv_2405_00429.cliquesLower`, `Papers.arxiv_2405_00429.cliquesUpper`,
  `Papers.arxiv_2405_00429.cliquesWeight`, `Papers.arxiv_2405_00429.cliquesCanonicalWeight`.
- `Papers.arxiv_2405_00429.cliques_opt_to_matching_of_disjoint`,
  `Papers.arxiv_2405_00429.cliques_matching_to_opt_of_disjoint`,
  `Papers.arxiv_2405_00429.thm_cliques_opt_to_matching`,
  `Papers.arxiv_2405_00429.thm_cliques_matching_to_opt`.
- `Papers.arxiv_2405_00429.cliquesAuxGraph_admits_intervalMatching`,
  `Papers.arxiv_2405_00429.cliques_matching_to_covering_coTMatching`,
  `Papers.arxiv_2405_00429.cliques_minWeight_matching_to_maxWeight_restricted`,
  `Papers.arxiv_2405_00429.exists_maxWeight_restrictedTMatching`.
- `Papers.arxiv_2405_00429.cliquesAuxGraph_card_verts_le`,
  `Papers.arxiv_2405_00429.cliquesAuxGraph_card_edges_le`,
  `Papers.arxiv_2405_00429.cliques_unweighted_card_sub_weight`,
  `Papers.arxiv_2405_00429.cliques_exists_linear_card_intervalMatching`.

## Source correspondence

`cliques.tex` (`arXiv:2405.00429v1`), Section 4 (`lines 208-285`,
`362-364`), `outline.tex` (`lines 8-22`), and `running.tex` (`lines 4`, `56-63`, `89`):
- `thm:cliques-opt-to-matching` (`cliques.tex:260-271`),
- `thm:cliques-matching-to-opt` (`cliques.tex:274-282`),
- Algorithm 1 optimality for restricted $t$-matchings (`outline.tex:8-22`, `cliques.tex:362-364`),
- Auxiliary graph size, unweighted reduction, and initial matching (`running.tex:4, 56-63, 89`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset
open scoped Graph

section ProblematicFinset

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

namespace ForbiddenRestricted

/-- Predicate holding when a forbidden restricted subgraph is a `(t + 1)`-clique `.kt H`. -/
@[expose] def isKt : ForbiddenRestricted G t → Prop
  | .kt _ => True
  | .ktt _ => False

/-- Predicate holding when a forbidden restricted subgraph is a biclique `.ktt H`. -/
@[expose] def isKtt : ForbiddenRestricted G t → Prop
  | .kt _ => False
  | .ktt _ => True

/-- Decidability of `ForbiddenRestricted.isKt`. -/
instance instDecidablePredIsKt : DecidablePred (isKt (G := G) (t := t))
  | .kt _ => isTrue trivial
  | .ktt _ => isFalse False.elim

/-- Decidability of `ForbiddenRestricted.isKtt`. -/
instance instDecidablePredIsKtt : DecidablePred (isKtt (G := G) (t := t))
  | .kt _ => isFalse False.elim
  | .ktt _ => isTrue trivial

/-- `isKt` holds on `.kt H`. -/
@[simp] theorem isKt_kt (H : G.EquipartiteSubgraph (t + 1) 1) : (kt H).isKt := trivial
/-- `isKt` is false on `.ktt H`. -/
@[simp] theorem not_isKt_ktt (H : G.EquipartiteSubgraph 2 t) : ¬ (ktt H).isKt := id
/-- `isKtt` is false on `.kt H`. -/
@[simp] theorem not_isKtt_kt (H : G.EquipartiteSubgraph (t + 1) 1) : ¬ (kt H).isKtt := id
/-- `isKtt` holds on `.ktt H`. -/
@[simp] theorem isKtt_ktt (H : G.EquipartiteSubgraph 2 t) : (ktt H).isKtt := trivial

/-- Every forbidden restricted subgraph is `isKtt` iff it is not `isKt`. -/
theorem isKtt_iff_not_isKt (F : ForbiddenRestricted G t) : F.isKtt ↔ ¬ F.isKt := by
  cases F <;> simp

end ForbiddenRestricted

/-- The finset of all problematic forbidden subgraphs of `G` with respect to edge weights `w`. -/
noncomputable def problematicRestrictedFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (t : ℕ) (w : Sym2 V → ℝ) : Finset (ForbiddenRestricted G t) :=
  have := Classical.decPred (IsProblematicRestricted G t w)
  Finset.univ.filter (IsProblematicRestricted G t w)

/-- Membership in `problematicRestrictedFinset G t w` characterizes problematic subgraphs. -/
@[simp] theorem mem_problematicRestrictedFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (t : ℕ) (w : Sym2 V → ℝ) (F : ForbiddenRestricted G t) :
    F ∈ problematicRestrictedFinset G t w ↔ IsProblematicRestricted G t w F := by
  simp [problematicRestrictedFinset]

/-- All problematic forbidden subgraphs in `problematicRestrictedFinset G t w` are pairwise
vertex-disjoint. -/
theorem problematicRestrictedFinset_pairwiseDisjoint (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (t : ℕ) (w : Sym2 V → ℝ) :
    (problematicRestrictedFinset G t w : Set (ForbiddenRestricted G t)).PairwiseDisjoint
      ForbiddenRestricted.verts := fun F₁ h₁ F₂ h₂ hne ↦
  cliques_disjoint_problematic hne
    ((mem_problematicRestrictedFinset G t w F₁).mp h₁)
    ((mem_problematicRestrictedFinset G t w F₂).mp h₂)

end ProblematicFinset

section GadgetGraph

variable {V : Type*}

/-- Vertex type of the gadget multigraph `G'` associated with a family `Fcal` of forbidden
restricted subgraphs of `G`: original vertices `orig v`, one subdivision vertex `subKt H hH` for
each `K_{t+1}` in `Fcal`, and two subdivision vertices `subKtt H hH c hc` (indexed by color classes
`c ∈ H.classes`) for each `K_{t,t}` in `Fcal`. -/
inductive CliquesVert (G : SimpleGraph V) (t : ℕ)
    (Fcal : Finset (ForbiddenRestricted G t)) : Type _ where
  /-- An original vertex `v` of `G`. -/
  | orig (v : V)
  /-- Subdivision vertex `u_H` of the gadget for a `K_{t+1}` subgraph `H` in `Fcal`. -/
  | subKt (H : G.EquipartiteSubgraph (t + 1) 1) (hH : .kt H ∈ Fcal)
  /-- Subdivision vertex `u_H^c` of the gadget for a `K_{t,t}` subgraph `H` in `Fcal` associated
  with color class `c ∈ H.classes`. -/
  | subKtt (H : G.EquipartiteSubgraph 2 t) (hH : .ktt H ∈ Fcal)
      (c : Finset V) (hc : c ∈ H.classes)

/-- Decidable equality on `CliquesVert G t Fcal`. -/
instance instDecidableEqCliquesVert {G : SimpleGraph V} {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} [DecidableEq V] :
    DecidableEq (CliquesVert G t Fcal) := fun x y ↦
  match x, y with
  | .orig u, .orig v =>
    if h : u = v then isTrue (h ▸ rfl) else isFalse fun heq ↦ by cases heq; exact h rfl
  | .subKt H₁ _, .subKt H₂ _ =>
    if h : H₁ = H₂ then isTrue (by subst h; rfl) else isFalse fun heq ↦ by cases heq; exact h rfl
  | .subKtt H₁ _ c₁ _, .subKtt H₂ _ c₂ _ =>
    if h : H₁ = H₂ ∧ c₁ = c₂ then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse fun heq ↦ by cases heq; exact h ⟨rfl, rfl⟩
  | .orig _, .subKt _ _ | .orig _, .subKtt _ _ _ _
  | .subKt _ _, .orig _ | .subKt _ _, .subKtt _ _ _ _
  | .subKtt _ _ _ _, .orig _ | .subKtt _ _ _ _, .subKt _ _ => isFalse fun h ↦ by cases h

/-- Finiteness of `CliquesVert G t Fcal` when `V` is finite. -/
noncomputable instance instFintypeCliquesVert {G : SimpleGraph V} {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} [Fintype V] : Fintype (CliquesVert G t Fcal) :=
  have := Classical.decEq V
  { elems := (Finset.univ : Finset V).image .orig ∪ Fcal.attach.biUnion fun f ↦
      match f with
      | ⟨.kt H, hH⟩ => {.subKt H hH}
      | ⟨.ktt H, hH⟩ => H.classes.attach.image fun c ↦ .subKtt H hH c.1 c.2
    complete := fun
      | .orig v => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      | .subKt H hH => Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨.kt H, hH⟩, Finset.mem_attach _ _, Finset.mem_singleton_self _⟩)
      | .subKtt H hH c hc => Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨.ktt H, hH⟩, Finset.mem_attach _ _,
            Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨c, hc⟩)⟩) }

/-- Edge type of the gadget multigraph `G'` associated with a family `Fcal` of forbidden restricted
subgraphs of `G`: original edges `orig e he` (`e ∈ G.edgeFinset`), half-edges `halfKt H hH v hv`
linking `orig v` to `subKt H hH`, and half-edges `halfKtt H hH c hc v hv` linking `orig v` to
`subKtt H hH c hc`. -/
inductive CliquesEdge (G : SimpleGraph V) [Fintype G.edgeSet] (t : ℕ)
    (Fcal : Finset (ForbiddenRestricted G t)) : Type _ where
  /-- An original edge `e ∈ G.edgeFinset` of `G`. -/
  | orig (e : Sym2 V) (he : e ∈ G.edgeFinset)
  /-- Half-edge `(v, u_H)` of the gadget for `H = K_{t+1}` in `Fcal` at vertex `v ∈ H.verts`. -/
  | halfKt (H : G.EquipartiteSubgraph (t + 1) 1) (hH : .kt H ∈ Fcal)
      (v : V) (hv : v ∈ H.verts)
  /-- Half-edge `(v, u_H^c)` of the gadget for `H = K_{t,t}` in `Fcal`, color class
  `c ∈ H.classes`, and vertex `v ∈ c`. -/
  | halfKtt (H : G.EquipartiteSubgraph 2 t) (hH : .ktt H ∈ Fcal)
      (c : Finset V) (hc : c ∈ H.classes) (v : V) (hv : v ∈ c)

/-- Decidable equality on `CliquesEdge G t Fcal`. -/
instance instDecidableEqCliquesEdge {G : SimpleGraph V} [Fintype G.edgeSet] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} [DecidableEq V] :
    DecidableEq (CliquesEdge G t Fcal) := fun e₁ e₂ ↦
  match e₁, e₂ with
  | .orig a _, .orig b _ =>
    if h : a = b then isTrue (by subst h; rfl) else isFalse fun heq ↦ by cases heq; exact h rfl
  | .halfKt H₁ _ v₁ _, .halfKt H₂ _ v₂ _ =>
    if h : H₁ = H₂ ∧ v₁ = v₂ then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse fun heq ↦ by cases heq; exact h ⟨rfl, rfl⟩
  | .halfKtt H₁ _ c₁ _ v₁ _, .halfKtt H₂ _ c₂ _ v₂ _ =>
    if h : H₁ = H₂ ∧ c₁ = c₂ ∧ v₁ = v₂ then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse fun heq ↦ by cases heq; exact h ⟨rfl, rfl, rfl⟩
  | .orig _ _, .halfKt _ _ _ _ | .orig _ _, .halfKtt _ _ _ _ _ _
  | .halfKt _ _ _ _, .orig _ _ | .halfKt _ _ _ _, .halfKtt _ _ _ _ _ _
  | .halfKtt _ _ _ _ _ _, .orig _ _ | .halfKtt _ _ _ _ _ _, .halfKt _ _ _ _ =>
    isFalse fun h ↦ by cases h

/-- Finiteness of `CliquesEdge G t Fcal`. -/
noncomputable instance instFintypeCliquesEdge {G : SimpleGraph V} [Fintype G.edgeSet] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} : Fintype (CliquesEdge G t Fcal) :=
  have := Classical.decEq V
  { elems := (G.edgeFinset.attach.image fun e ↦ .orig e.1 e.2) ∪ Fcal.attach.biUnion fun f ↦
      match f with
      | ⟨.kt H, hH⟩ => H.verts.attach.image fun v ↦ .halfKt H hH v.1 v.2
      | ⟨.ktt H, hH⟩ => H.classes.attach.biUnion fun c ↦
          c.1.attach.image fun v ↦ .halfKtt H hH c.1 c.2 v.1 v.2
    complete := fun
      | .orig e he => Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩))
      | .halfKt H hH v hv => Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨.kt H, hH⟩, Finset.mem_attach _ _,
            Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩)⟩)
      | .halfKtt H hH c hc v hv => Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨.ktt H, hH⟩, Finset.mem_attach _ _,
            Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _,
              Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩)⟩⟩) }

/-- The auxiliary gadget graph `G'` constructed from `G` by adjoining a `K_{t+1}` or `K_{t,t}`
gadget to every forbidden subgraph in `Fcal`. -/
@[expose] def cliquesAuxGraph (G : SimpleGraph V) [Fintype G.edgeSet] (t : ℕ)
    (Fcal : Finset (ForbiddenRestricted G t)) :
    Graph (CliquesVert G t Fcal) (CliquesEdge G t Fcal) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | .orig e₀ _ => ∃ u v : V, e₀ = s(u, v) ∧ x = .orig u ∧ y = .orig v
    | .halfKt H hH v _ => (x = .orig v ∧ y = .subKt H hH) ∨ (x = .subKt H hH ∧ y = .orig v)
    | .halfKtt H hH c hc v _ =>
        (x = .orig v ∧ y = .subKtt H hH c hc) ∨ (x = .subKtt H hH c hc ∧ y = .orig v)
  isLink_symm e _ := ⟨fun x y h ↦ by
    cases e with
    | orig _ _ => obtain ⟨u, v, rfl, rfl, rfl⟩ := h; exact ⟨v, u, Sym2.eq_swap, rfl, rfl⟩
    | halfKt _ _ _ _ | halfKtt _ _ _ _ _ _ =>
      exact h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h1 h2 := by
    cases e with
    | orig _ _ =>
      obtain ⟨_, _, he₁, rfl, rfl⟩ := h1; obtain ⟨_, _, he₂, rfl, rfl⟩ := h2
      exact (Sym2.eq_iff.mp (he₁.symm.trans he₂)).elim
        (fun ⟨h, _⟩ ↦ Or.inl (congrArg CliquesVert.orig h))
        (fun ⟨h, _⟩ ↦ Or.inr (congrArg CliquesVert.orig h))
    | halfKt _ _ _ _ | halfKtt _ _ _ _ _ _ =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    cases e with
    | orig e₀ _ =>
      induction e₀ using Sym2.ind with | _ u v => exact ⟨.orig u, .orig v, u, v, rfl, rfl, rfl⟩
    | halfKt H hH v _ => exact ⟨.orig v, .subKt H hH, Or.inl ⟨rfl, rfl⟩⟩
    | halfKtt H hH c hc v _ => exact ⟨.orig v, .subKtt H hH c hc, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

section GraphAPI

variable {G : SimpleGraph V} [Fintype G.edgeSet] {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}

/-- The vertex set of `cliquesAuxGraph G t Fcal` is `Set.univ`. -/
@[simp] theorem vertexSet_cliquesAuxGraph : V(cliquesAuxGraph G t Fcal) = Set.univ := rfl
/-- The edge set of `cliquesAuxGraph G t Fcal` is `Set.univ`. -/
@[simp] theorem edgeSet_cliquesAuxGraph : E(cliquesAuxGraph G t Fcal) = Set.univ := rfl

/-- Finiteness of `V(cliquesAuxGraph G t Fcal)`. -/
noncomputable instance instFintypeCliquesAuxGraphVert [Fintype V] :
    Fintype V(cliquesAuxGraph G t Fcal) :=
  Fintype.ofEquiv (CliquesVert G t Fcal) (Equiv.Set.univ _).symm

/-- Finiteness of `E(cliquesAuxGraph G t Fcal)`. -/
noncomputable instance instFintypeCliquesAuxGraphEdge : Fintype E(cliquesAuxGraph G t Fcal) :=
  Fintype.ofEquiv (CliquesEdge G t Fcal) (Equiv.Set.univ _).symm

/-- `cliquesAuxGraph G t Fcal` has no self-loops. -/
instance instLooplessCliquesAuxGraph : (cliquesAuxGraph G t Fcal).Loopless where
  not_isLoopAt e _ h := by
    cases e with
    | orig e₀ he₀ =>
      obtain ⟨u, _, rfl, rfl, heq⟩ := h; cases heq
      exact G.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp he₀)
    | halfKt _ _ _ _ | halfKtt _ _ _ _ _ _ =>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2

/-- `cliquesAuxGraph G t Fcal` is simple (loopless with no parallel edges). -/
instance instSimpleCliquesAuxGraph : (cliquesAuxGraph G t Fcal).Simple where
  eq_of_isLink e₁ e₂ _ _ h1 h2 := by
    cases e₁ <;> cases e₂
    · obtain ⟨_, _, rfl, rfl, rfl⟩ := h1; obtain ⟨_, _, rfl, hu, hv⟩ := h2
      cases hu; cases hv; rfl
    · obtain ⟨_, _, _, rfl, rfl⟩ := h1; rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · obtain ⟨_, _, _, rfl, rfl⟩ := h1; rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · obtain ⟨_, _, _, rfl, rfl⟩ := h2; rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
    · obtain ⟨_, _, _, rfl, rfl⟩ := h2; rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all

/-- Incidence of an original edge `.orig e he` in `cliquesAuxGraph G t Fcal`. -/
@[simp] theorem cliquesAuxGraph_inc_orig (e : Sym2 V) (he : e ∈ G.edgeFinset)
    (x : CliquesVert G t Fcal) :
    (cliquesAuxGraph G t Fcal).Inc (.orig e he) x ↔ ∃ u : V, x = .orig u ∧ u ∈ e := by
  constructor
  · rintro ⟨_, u, v, rfl, rfl, rfl⟩; exact ⟨u, rfl, Sym2.mem_mk_left u v⟩
  · rintro ⟨u, rfl, hue⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain rfl | rfl := Sym2.mem_iff.mp hue
      · exact ⟨.orig b, u, b, rfl, rfl, rfl⟩
      · exact ⟨.orig a, u, a, Sym2.eq_swap, rfl, rfl⟩

/-- Incidence of a `K_{t+1}` half-edge `.halfKt H hH v hv` in `cliquesAuxGraph G t Fcal`. -/
@[simp] theorem cliquesAuxGraph_inc_halfKt (H : G.EquipartiteSubgraph (t + 1) 1) (hH : .kt H ∈ Fcal)
    (v : V) (hv : v ∈ H.verts) (x : CliquesVert G t Fcal) :
    (cliquesAuxGraph G t Fcal).Inc (.halfKt H hH v hv) x ↔ x = .orig v ∨ x = .subKt H hH :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ Or.inl h1) (fun ⟨h1, _⟩ ↦ Or.inr h1),
   fun h ↦ h.elim (fun hx ↦ ⟨.subKt H hH, Or.inl ⟨hx, rfl⟩⟩)
     (fun hx ↦ ⟨.orig v, Or.inr ⟨hx, rfl⟩⟩)⟩

/-- Incidence of a `K_{t,t}` half-edge `.halfKtt H hH c hc v hv` in `cliquesAuxGraph G t Fcal`. -/
@[simp] theorem cliquesAuxGraph_inc_halfKtt (H : G.EquipartiteSubgraph 2 t) (hH : .ktt H ∈ Fcal)
    (c : Finset V) (hc : c ∈ H.classes) (v : V) (hv : v ∈ c) (x : CliquesVert G t Fcal) :
    (cliquesAuxGraph G t Fcal).Inc (.halfKtt H hH c hc v hv) x ↔
      x = .orig v ∨ x = .subKtt H hH c hc :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ Or.inl h1) (fun ⟨h1, _⟩ ↦ Or.inr h1),
   fun h ↦ h.elim (fun hx ↦ ⟨.subKtt H hH c hc, Or.inl ⟨hx, rfl⟩⟩)
     (fun hx ↦ ⟨.orig v, Or.inr ⟨hx, rfl⟩⟩)⟩

/-- Decidability of edge-vertex incidence in `cliquesAuxGraph G t Fcal`. -/
instance instDecidableCliquesAuxGraphInc [DecidableEq V]
    (e : CliquesEdge G t Fcal) (x : CliquesVert G t Fcal) :
    Decidable ((cliquesAuxGraph G t Fcal).Inc e x) :=
  match e, x with
  | .orig e₀ he₀, .orig u => decidable_of_iff (u ∈ e₀) (by simp [cliquesAuxGraph_inc_orig])
  | .orig e₀ he₀, .subKt _ _ => isFalse (by simp [cliquesAuxGraph_inc_orig])
  | .orig e₀ he₀, .subKtt _ _ _ _ => isFalse (by simp [cliquesAuxGraph_inc_orig])
  | .halfKt H hH v hv, x =>
    decidable_of_iff (x = .orig v ∨ x = .subKt H hH) (cliquesAuxGraph_inc_halfKt H hH v hv x).symm
  | .halfKtt H hH c hc v hv, x =>
    decidable_of_iff (x = .orig v ∨ x = .subKtt H hH c hc)
      (cliquesAuxGraph_inc_halfKtt H hH c hc v hv x).symm

end GraphAPI

/-- Lower degree capacity `l` on `V(cliquesAuxGraph G t Fcal)`: `origLower G t v` on original
vertices `orig v`, `2` on `K_{t+1}` subdivision vertices, and `1` on `K_{t,t}` subdivision
vertices. -/
@[expose] def cliquesLower (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Fintype G.edgeSet]
    (t : ℕ) (Fcal : Finset (ForbiddenRestricted G t)) (x : V(cliquesAuxGraph G t Fcal)) : ℕ :=
  match x.1 with | .orig v => origLower G t v | .subKt _ _ => 2 | .subKtt _ _ _ _ => 1

/-- Upper degree capacity `b` on `V(cliquesAuxGraph G t Fcal)`: `origUpper G v` (`G.degree v`) on
original vertices `orig v`, `2` on `K_{t+1}` subdivision vertices, and `1` on `K_{t,t}` subdivision
vertices. -/
@[expose] def cliquesUpper (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Fintype G.edgeSet]
    (t : ℕ) (Fcal : Finset (ForbiddenRestricted G t)) (x : V(cliquesAuxGraph G t Fcal)) : ℕ :=
  match x.1 with | .orig v => origUpper G v | .subKt _ _ => 2 | .subKtt _ _ _ _ => 1

section CapacitySimp

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [Fintype G.edgeSet]
  (t : ℕ) (Fcal : Finset (ForbiddenRestricted G t))

/-- Evaluation of `cliquesLower` on an original vertex. -/
@[simp] theorem cliquesLower_orig (v : V) :
    cliquesLower G t Fcal ⟨.orig v, Set.mem_univ _⟩ = origLower G t v := rfl
/-- Evaluation of `cliquesLower` on a `K_{t+1}` subdivision vertex. -/
@[simp] theorem cliquesLower_subKt (H : G.EquipartiteSubgraph (t + 1) 1) (hH : .kt H ∈ Fcal) :
    cliquesLower G t Fcal ⟨.subKt H hH, Set.mem_univ _⟩ = 2 := rfl
/-- Evaluation of `cliquesLower` on a `K_{t,t}` subdivision vertex. -/
@[simp] theorem cliquesLower_subKtt (H : G.EquipartiteSubgraph 2 t) (hH : .ktt H ∈ Fcal)
    (c : Finset V) (hc : c ∈ H.classes) :
    cliquesLower G t Fcal ⟨.subKtt H hH c hc, Set.mem_univ _⟩ = 1 := rfl
/-- Evaluation of `cliquesUpper` on an original vertex. -/
@[simp] theorem cliquesUpper_orig (v : V) :
    cliquesUpper G t Fcal ⟨.orig v, Set.mem_univ _⟩ = origUpper G v := rfl
/-- Evaluation of `cliquesUpper` on a `K_{t+1}` subdivision vertex. -/
@[simp] theorem cliquesUpper_subKt (H : G.EquipartiteSubgraph (t + 1) 1) (hH : .kt H ∈ Fcal) :
    cliquesUpper G t Fcal ⟨.subKt H hH, Set.mem_univ _⟩ = 2 := rfl
/-- Evaluation of `cliquesUpper` on a `K_{t,t}` subdivision vertex. -/
@[simp] theorem cliquesUpper_subKtt (H : G.EquipartiteSubgraph 2 t) (hH : .ktt H ∈ Fcal)
    (c : Finset V) (hc : c ∈ H.classes) :
    cliquesUpper G t Fcal ⟨.subKtt H hH c hc, Set.mem_univ _⟩ = 1 := rfl

end CapacitySimp

/-- Edge weight function `w'` on `E(cliquesAuxGraph G t Fcal)` induced by edge weights `w` on `G`
and vertex potential families `potKt` and `potKtt` on `K_{t+1}` and `K_{t,t}` subgraphs. -/
@[expose] def cliquesWeight {G : SimpleGraph V} [Fintype G.edgeSet] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} (w : Sym2 V → ℝ)
    (potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ)
    (potKtt : G.EquipartiteSubgraph 2 t → V → ℝ) (e : E(cliquesAuxGraph G t Fcal)) : ℝ :=
  match e.1 with
  | .orig e₀ _ => w e₀
  | .halfKt H _ v _ => potKt H v
  | .halfKtt H _ _ _ v _ => potKtt H v

section WeightSimp

variable {G : SimpleGraph V} [Fintype G.edgeSet] {t : ℕ}
  {Fcal : Finset (ForbiddenRestricted G t)} (w : Sym2 V → ℝ)
  (potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ)
  (potKtt : G.EquipartiteSubgraph 2 t → V → ℝ)

/-- Evaluation of `cliquesWeight` on an original edge. -/
@[simp] theorem cliquesWeight_orig (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    cliquesWeight (Fcal := Fcal) w potKt potKtt ⟨.orig e he, Set.mem_univ _⟩ = w e := rfl
/-- Evaluation of `cliquesWeight` on a `K_{t+1}` half-edge. -/
@[simp] theorem cliquesWeight_halfKt (H : G.EquipartiteSubgraph (t + 1) 1) (hH : .kt H ∈ Fcal)
    (v : V) (hv : v ∈ H.verts) :
    cliquesWeight w potKt potKtt ⟨.halfKt H hH v hv, Set.mem_univ _⟩ = potKt H v := rfl
/-- Evaluation of `cliquesWeight` on a `K_{t,t}` half-edge. -/
@[simp] theorem cliquesWeight_halfKtt (H : G.EquipartiteSubgraph 2 t) (hH : .ktt H ∈ Fcal)
    (c : Finset V) (hc : c ∈ H.classes) (v : V) (hv : v ∈ c) :
    cliquesWeight w potKt potKtt ⟨.halfKtt H hH c hc v hv, Set.mem_univ _⟩ = potKtt H v := rfl

end WeightSimp

/-- Canonical edge weight function `w'` on `E(cliquesAuxGraph G t Fcal)` obtained by assigning
`H.extractPotential w` to every `K_{t+1}` and `K_{t,t}` gadget. -/
@[expose] noncomputable def cliquesCanonicalWeight (G : SimpleGraph V) [Fintype G.edgeSet] (t : ℕ)
    (w : Sym2 V → ℝ) (Fcal : Finset (ForbiddenRestricted G t)) :
    E(cliquesAuxGraph G t Fcal) → ℝ :=
  cliquesWeight w (fun H ↦ H.extractPotential w) (fun H ↦ H.extractPotential w)

/-- Definitional unfolding of `cliquesCanonicalWeight`. -/
theorem cliquesCanonicalWeight_def (G : SimpleGraph V) [Fintype G.edgeSet] (t : ℕ)
    (w : Sym2 V → ℝ) (Fcal : Finset (ForbiddenRestricted G t)) :
    cliquesCanonicalWeight G t w Fcal =
      cliquesWeight w (fun H ↦ H.extractPotential w) (fun H ↦ H.extractPotential w) := rfl

end GadgetGraph

section StructuralHelpers

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

private lemma forbiddenRestricted_two_le_verts (F : ForbiddenRestricted G t) :
    2 ≤ F.verts.card := by
  cases F with
  | kt H => have := H.two_le; rw [ForbiddenRestricted.verts_kt, H.card_verts]; omega
  | ktt H => have := H.one_le; rw [ForbiddenRestricted.verts_ktt, H.card_verts]; omega

private lemma forbiddenRestricted_edges_nonempty [DecidableEq V] (F : ForbiddenRestricted G t) :
    F.edges.Nonempty := by
  rw [← Finset.card_pos]
  cases F with
  | kt H =>
    have h1 := H.two_mul_card_edges; have ht : 1 ≤ t := by have := H.two_le; omega
    simp only [Nat.add_sub_cancel, mul_one] at h1; rw [ForbiddenRestricted.edges_kt]; nlinarith
  | ktt H =>
    have h1 := H.two_mul_card_edges; have ht := H.one_le
    simp only [Nat.reduceSub, one_mul] at h1; rw [ForbiddenRestricted.edges_ktt]; nlinarith

private lemma forbiddenRestricted_verts_le_two_mul_edges [DecidableEq V]
    (F : ForbiddenRestricted G t) : F.verts.card ≤ 2 * F.edges.card := by
  cases F with
  | kt H =>
    have h1 := H.two_mul_card_edges; have ht : 1 ≤ t := by have := H.two_le; omega
    simp only [Nat.add_sub_cancel, mul_one] at h1
    rw [ForbiddenRestricted.verts_kt, ForbiddenRestricted.edges_kt, H.card_verts]; nlinarith
  | ktt H =>
    have h1 := H.two_mul_card_edges; have ht := H.one_le
    simp only [Nat.reduceSub, one_mul] at h1
    rw [ForbiddenRestricted.verts_ktt, ForbiddenRestricted.edges_ktt, H.card_verts]; nlinarith

private lemma pairwiseDisjoint_edges_of_verts [DecidableEq V]
    {Fcal : Finset (ForbiddenRestricted G t)}
    (hdisj : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts) :
    (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.edges :=
  fun F₁ h₁ F₂ h₂ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have hm : ∀ {F : ForbiddenRestricted G t}, s(u, v) ∈ F.edges → u ∈ F.verts := fun {F} he ↦ by
        cases F <;> exact EquipartiteSubgraph.mem_verts_of_mem_edges he (Sym2.mem_mk_left u v)
      exact Finset.disjoint_left.mp (hdisj h₁ h₂ hne) (hm he₁) (hm he₂)

private lemma kt_mem_edges_iff_verts [DecidableEq V] (H : G.EquipartiteSubgraph (t + 1) 1)
    {u v : V} : s(u, v) ∈ H.edges ↔ u ∈ H.verts ∧ v ∈ H.verts ∧ u ≠ v := by
  have ht : 1 ≤ t := by have := H.two_le; omega
  simpa [EquipartiteSubgraph.cliqueEquiv_apply_coe] using H.mem_edges_cliqueEquiv_iff ht u v

private lemma isPotential_zero_zero {p q : ℕ} (H : G.EquipartiteSubgraph p q) :
    H.IsPotential (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [H.isPotential_iff]; intros; ring

private def edgeTag [Fintype G.edgeSet] {Fcal : Finset (ForbiddenRestricted G t)} :
    CliquesEdge G t Fcal → Option (ForbiddenRestricted G t)
  | .orig _ _ => none
  | .halfKt H _ _ _ => some (.kt H)
  | .halfKtt H _ _ _ _ _ => some (.ktt H)

private lemma edgeTag_some_mem [Fintype G.edgeSet] {Fcal : Finset (ForbiddenRestricted G t)}
    (e : CliquesEdge G t Fcal) {F : ForbiddenRestricted G t} (h : edgeTag e = some F) :
    F ∈ Fcal := by
  cases e with
  | orig _ _ => cases h
  | halfKt _ hH _ _ | halfKtt _ hH _ _ _ _ => cases h; exact hH

private def origEdgeEmb [Fintype G.edgeSet] (Fcal : Finset (ForbiddenRestricted G t)) :
    {e : Sym2 V // e ∈ G.edgeFinset} ↪ E(cliquesAuxGraph G t Fcal) :=
  ⟨fun e ↦ ⟨.orig e.1 e.2, Set.mem_univ _⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases Subtype.mk.inj h; rfl⟩

end StructuralHelpers

section DisjointCorrespondence

variable {V : Type*} {G : SimpleGraph V}

private lemma gadget_half_pair_of_mem_edges [Fintype G.edgeSet] [DecidableEq V] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} {w : Sym2 V → ℝ}
    {potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ}
    {potKtt : G.EquipartiteSubgraph 2 t → V → ℝ}
    (hrKt : ∀ H, .kt H ∈ Fcal → H.IsPotential w (potKt H))
    (hrKtt : ∀ H, .ktt H ∈ Fcal → H.IsPotential w (potKtt H))
    {F : ForbiddenRestricted G t} (hF : F ∈ Fcal) {e₀ : Sym2 V} (he₀ : e₀ ∈ F.edges) :
    ∃ h₁ h₂ : E(cliquesAuxGraph G t Fcal),
      h₁ ≠ h₂ ∧ edgeTag h₁.1 = some F ∧ edgeTag h₂.1 = some F ∧
      cliquesWeight w potKt potKtt h₁ + cliquesWeight w potKt potKtt h₂ = w e₀ ∧
      (∀ v : V,
        (if (cliquesAuxGraph G t Fcal).Inc h₁.1 (.orig v) then 1 else 0) +
          (if (cliquesAuxGraph G t Fcal).Inc h₂.1 (.orig v) then 1 else 0) =
          (if v ∈ e₀ then 1 else 0)) ∧
      (∀ H (hH : .kt H ∈ Fcal),
        (if (cliquesAuxGraph G t Fcal).Inc h₁.1 (.subKt H hH) then 1 else 0) +
          (if (cliquesAuxGraph G t Fcal).Inc h₂.1 (.subKt H hH) then 1 else 0) =
          (if .kt H = F then 2 else 0)) ∧
      (∀ H (hH : .ktt H ∈ Fcal) (c : Finset V) (hc : c ∈ H.classes),
        (if (cliquesAuxGraph G t Fcal).Inc h₁.1 (.subKtt H hH c hc) then 1 else 0) +
          (if (cliquesAuxGraph G t Fcal).Inc h₂.1 (.subKtt H hH c hc) then 1 else 0) =
          (if .ktt H = F then 1 else 0)) := by
  cases F with
  | kt H =>
    induction e₀ using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := (kt_mem_edges_iff_verts H).mp he₀
      refine ⟨⟨.halfKt H hF a ha, Set.mem_univ _⟩, ⟨.halfKt H hF b hb, Set.mem_univ _⟩,
        fun h ↦ by cases Subtype.mk.inj h; exact hab rfl, rfl, rfl,
        ((H.isPotential_iff_mem_edges w (potKt H)).mp (hrKt H hF) a b he₀).symm, ?_, ?_, ?_⟩
      · intro v; simp only [cliquesAuxGraph_inc_halfKt, reduceCtorEq, or_false,
          CliquesVert.orig.injEq, Sym2.mem_iff]
        by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all
      · intro H' hH'; by_cases hHH : H' = H <;> [subst hHH; skip] <;> simp_all
      · intro H' hH' c hc; simp
  | ktt H =>
    obtain ⟨c₁, hc₁, c₂, hc₂, hcne, a, ha, b, hb, rfl⟩ := H.mem_edges.mp he₀
    have hab : a ≠ b := fun h ↦
      Finset.disjoint_left.mp (H.pairwiseDisjoint hc₁ hc₂ hcne) ha (h ▸ hb)
    have hclasses : H.classes = {c₁, c₂} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hc₁ (Finset.singleton_subset_iff.mpr hc₂))
        (by rw [H.card_classes, Finset.card_pair hcne])).symm
    refine ⟨⟨.halfKtt H hF c₁ hc₁ a ha, Set.mem_univ _⟩,
      ⟨.halfKtt H hF c₂ hc₂ b hb, Set.mem_univ _⟩,
      fun h ↦ by cases Subtype.mk.inj h; exact hcne rfl, rfl, rfl,
      ((H.isPotential_iff w (potKtt H)).mp (hrKtt H hF) c₁ hc₁ c₂ hc₂ hcne a ha b hb).symm,
      ?_, ?_, ?_⟩
    · intro v; simp only [cliquesAuxGraph_inc_halfKtt, reduceCtorEq, or_false,
        CliquesVert.orig.injEq, Sym2.mem_iff]
      by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all
    · intro H' hH'; simp
    · intro H' hH' c hc
      by_cases hHH : H' = H
      · subst hHH
        rcases (by simpa [hclasses] using hc : c = c₁ ∨ c = c₂) with rfl | rfl <;>
          simp [hcne, hcne.symm]
      · simp [hHH]

private lemma cliques_replace_core [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    (hdisj : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts)
    {w : Sym2 V → ℝ}
    {potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ}
    {potKtt : G.EquipartiteSubgraph 2 t → V → ℝ}
    (hrKt : ∀ H, .kt H ∈ Fcal → H.IsPotential w (potKt H))
    (hrKtt : ∀ H, .ktt H ∈ Fcal → H.IsPotential w (potKtt H))
    {Mbar : Finset (Sym2 V)} (hMbar_sub : Mbar ⊆ G.edgeFinset)
    (hMbar_deg : ∀ v : V, G.degree v = t + 1 → 1 ≤ SimpleGraph.edgeDegree Mbar v)
    (hcov : ∀ F ∈ Fcal, F.IsCoveredBy Mbar) :
    ∃ M' : Finset E(cliquesAuxGraph G t Fcal),
      (cliquesAuxGraph G t Fcal).IsIntervalMatching
        (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M' ∧
      (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) M' =
        SimpleGraph.edgeSetWeight w Mbar ∧
      (∀ v : V, (cliquesAuxGraph G t Fcal).edgeIncCard M' ⟨.orig v, Set.mem_univ _⟩ =
        SimpleGraph.edgeDegree Mbar v) ∧
      M'.card = Mbar.card + Fcal.card := by
  have hedgeDisj := pairwiseDisjoint_edges_of_verts hdisj
  have hind : ∀ S : Finset (ForbiddenRestricted G t), S ⊆ Fcal →
      ∃ M' : Finset E(cliquesAuxGraph G t Fcal),
        (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) M' =
          SimpleGraph.edgeSetWeight w Mbar ∧
        M'.card = Mbar.card + S.card ∧
        (∀ v : V, (cliquesAuxGraph G t Fcal).edgeIncCard M' ⟨.orig v, Set.mem_univ _⟩ =
          SimpleGraph.edgeDegree Mbar v) ∧
        (∀ H (hH : .kt H ∈ Fcal),
          (cliquesAuxGraph G t Fcal).edgeIncCard M' ⟨.subKt H hH, Set.mem_univ _⟩ =
            if .kt H ∈ S then 2 else 0) ∧
        (∀ H (hH : .ktt H ∈ Fcal) (c : Finset V) (hc : c ∈ H.classes),
          (cliquesAuxGraph G t Fcal).edgeIncCard M' ⟨.subKtt H hH c hc, Set.mem_univ _⟩ =
            if .ktt H ∈ S then 1 else 0) ∧
        (∀ e ∈ M', ∀ F, edgeTag e.1 = some F → F ∈ S) ∧
        (∀ F ∈ Fcal, F ∉ S → ∀ e ∈ F.edges, ∀ heM : e ∈ Mbar,
          origEdgeEmb Fcal ⟨e, hMbar_sub heM⟩ ∈ M') := by
    intro S; induction S using Finset.induction with
    | empty =>
      intro _
      let lift : {e : Sym2 V // e ∈ Mbar} ↪ E(cliquesAuxGraph G t Fcal) :=
        ⟨fun e ↦ ⟨.orig e.1 (hMbar_sub e.2), Set.mem_univ _⟩,
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases Subtype.mk.inj h; rfl⟩
      refine ⟨Mbar.attach.map lift, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Graph.edgeWeightSum_def, SimpleGraph.edgeSetWeight_def, Finset.sum_map]
        exact Finset.sum_attach Mbar w
      · rw [Finset.card_map, Finset.card_attach, Finset.card_empty, add_zero]
      · intro v
        rw [Graph.edgeIncCard_def, SimpleGraph.edgeDegree_def, Finset.filter_map, Finset.card_map]
        have hmap : (Mbar.attach.filter fun e ↦
            (cliquesAuxGraph G t Fcal).Inc (lift e).1 (.orig v)).map
              ⟨Subtype.val, Subtype.val_injective⟩ = Mbar.filter (fun e ↦ v ∈ e) := by
          ext e; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk, Subtype.exists]
          refine ⟨fun ⟨_, heM, hinc, rfl⟩ ↦ ⟨heM, ?_⟩, fun ⟨heM, hv⟩ ↦ ⟨e, heM, ?_, rfl⟩⟩
          · change (cliquesAuxGraph G t Fcal).Inc (.orig e (hMbar_sub heM)) (.orig v) at hinc
            simpa using hinc
          · change (cliquesAuxGraph G t Fcal).Inc (.orig e (hMbar_sub heM)) (.orig v)
            simpa using hv
        change (Mbar.attach.filter fun e ↦
          (cliquesAuxGraph G t Fcal).Inc (lift e).1 (.orig v)).card = _
        rw [← hmap, Finset.card_map]
      · intro H hH
        simp only [Finset.notMem_empty, ↓reduceIte, Graph.edgeIncCard_def, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro e he; obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
        change ¬ (cliquesAuxGraph G t Fcal).Inc (.orig x.1 (hMbar_sub x.2)) (.subKt H hH); simp
      · intro H hH c hc
        simp only [Finset.notMem_empty, ↓reduceIte, Graph.edgeIncCard_def, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro e he; obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
        change ¬ (cliquesAuxGraph G t Fcal).Inc (.orig x.1 (hMbar_sub x.2)) (.subKtt H hH c hc)
        simp
      · intro e he _ htag; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he; cases htag
      · intro _ _ _ e _ heM; exact Finset.mem_map.mpr ⟨⟨e, heM⟩, Finset.mem_attach _ _, rfl⟩
    | @insert F S hFS ih =>
      intro hsub
      have hF : F ∈ Fcal := hsub (Finset.mem_insert_self F S)
      obtain ⟨M', hwt, hcard, horig, hkt, hktt, htagS, frem⟩ :=
        ih ((Finset.subset_insert F S).trans hsub)
      obtain ⟨e₀, he₀F, he₀M⟩ := (ForbiddenRestricted.isCoveredBy_iff F Mbar).mp (hcov F hF)
      let o : E(cliquesAuxGraph G t Fcal) := origEdgeEmb Fcal ⟨e₀, hMbar_sub he₀M⟩
      have ho_mem : o ∈ M' := frem F hF hFS e₀ he₀F he₀M
      obtain ⟨h₁, h₂, hhne, htag₁, htag₂, hpot, hinc_orig, hinc_kt, hinc_ktt⟩ :=
        gadget_half_pair_of_mem_edges hrKt hrKtt hF he₀F
      have hh₂_not_er : h₂ ∉ M'.erase o := fun h ↦
        hFS (htagS h₂ (Finset.mem_of_mem_erase h) F htag₂)
      have hh₁_not_ins : h₁ ∉ insert h₂ (M'.erase o) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hhne, fun h ↦ hFS (htagS h₁ h.2 F htag₁)⟩
      have hinc_step : ∀ x : V(cliquesAuxGraph G t Fcal),
          (cliquesAuxGraph G t Fcal).edgeIncCard (insert h₁ (insert h₂ (M'.erase o))) x =
            (cliquesAuxGraph G t Fcal).edgeIncCard M' x -
              (if (cliquesAuxGraph G t Fcal).Inc o.1 x.1 then 1 else 0) +
              ((if (cliquesAuxGraph G t Fcal).Inc h₁.1 x.1 then 1 else 0) +
                (if (cliquesAuxGraph G t Fcal).Inc h₂.1 x.1 then 1 else 0)) := fun x ↦ by
        rw [Graph.edgeIncCard_insert_of_notMem hh₁_not_ins,
          Graph.edgeIncCard_insert_of_notMem hh₂_not_er, Graph.edgeIncCard_erase_of_mem ho_mem]
        omega
      refine ⟨insert h₁ (insert h₂ (M'.erase o)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Graph.edgeWeightSum_insert_of_notMem _ hh₁_not_ins,
          Graph.edgeWeightSum_insert_of_notMem _ hh₂_not_er,
          Graph.edgeWeightSum_erase_of_mem _ ho_mem]
        have ho_wt : cliquesWeight w potKt potKtt o = w e₀ := rfl
        linarith
      · have hpos : 1 ≤ M'.card := Finset.card_pos.mpr ⟨o, ho_mem⟩
        rw [Finset.card_insert_of_notMem hh₁_not_ins, Finset.card_insert_of_notMem hh₂_not_er,
          Finset.card_erase_of_mem ho_mem, Finset.card_insert_of_notMem hFS]; omega
      · intro v; rw [hinc_step, horig v, hinc_orig v]; dsimp only
        have ho_inc : (cliquesAuxGraph G t Fcal).Inc o.1 (.orig v) ↔ v ∈ e₀ := by
          change (cliquesAuxGraph G t Fcal).Inc (.orig e₀ (hMbar_sub he₀M)) (.orig v) ↔ v ∈ e₀; simp
        have hle : (if v ∈ e₀ then 1 else 0) ≤ SimpleGraph.edgeDegree Mbar v := by
          split_ifs with h
          · exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr ⟨e₀, he₀M, h⟩)
          · exact Nat.zero_le _
        simp only [ho_inc]; omega
      · intro H hH; rw [hinc_step, hkt H hH, hinc_kt H hH]; dsimp only
        have ho_inc : ¬ (cliquesAuxGraph G t Fcal).Inc o.1 (.subKt H hH) := by
          change ¬ (cliquesAuxGraph G t Fcal).Inc (.orig e₀ (hMbar_sub he₀M)) (.subKt H hH); simp
        simp only [ho_inc, ↓reduceIte, Nat.sub_zero]
        by_cases hHF : ForbiddenRestricted.kt H = F
        · subst hHF; simp [hFS]
        · simp [hHF]
      · intro H hH c hc; rw [hinc_step, hktt H hH c hc, hinc_ktt H hH c hc]; dsimp only
        have ho_inc : ¬ (cliquesAuxGraph G t Fcal).Inc o.1 (.subKtt H hH c hc) := by
          change ¬ (cliquesAuxGraph G t Fcal).Inc (.orig e₀ (hMbar_sub he₀M)) (.subKtt H hH c hc)
          simp
        simp only [ho_inc, ↓reduceIte, Nat.sub_zero]
        by_cases hHF : ForbiddenRestricted.ktt H = F
        · subst hHF; simp [hFS]
        · simp [hHF]
      · intro e he F' htag
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [htag₁] at htag; cases htag; exact Finset.mem_insert_self F S
        · rcases Finset.mem_insert.mp he with rfl | he
          · rw [htag₂] at htag; cases htag; exact Finset.mem_insert_self F S
          · exact Finset.mem_insert_of_mem (htagS e (Finset.mem_of_mem_erase he) F' htag)
      · intro F' hF' hF'ins e heF' heM
        have hF'ne : F' ≠ F := fun h ↦ hF'ins (h ▸ Finset.mem_insert_self F S)
        have ho_ne : origEdgeEmb Fcal ⟨e, hMbar_sub heM⟩ ≠ o := fun h ↦
          Finset.disjoint_left.mp (hedgeDisj hF' hF hF'ne) heF'
            (Subtype.mk.inj ((origEdgeEmb Fcal).injective h) ▸ he₀F)
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr
            ⟨ho_ne, frem F' hF' (fun h ↦ hF'ins (Finset.mem_insert_of_mem h)) e heF' heM⟩))
  obtain ⟨M', hwt, hcard, horig, hkt, hktt, _, _⟩ := hind Fcal Finset.Subset.rfl
  refine ⟨M', (Graph.isIntervalMatching_def _ _ _ _).mpr fun ⟨x, hx⟩ ↦ ?_, hwt, horig, hcard⟩
  have hx' : hx = Set.mem_univ x := Subsingleton.elim _ _; subst hx'
  cases x with
  | orig v =>
    rw [cliquesLower_orig, cliquesUpper_orig, horig v, origLower_def, origUpper_def]
    have hub : SimpleGraph.edgeDegree Mbar v ≤ G.degree v :=
      (edgeDegree_mono hMbar_sub v).trans G.edgeDegree_edgeFinset.le
    split_ifs with hdeg
    · exact ⟨hMbar_deg v hdeg, hub⟩
    · exact ⟨Nat.zero_le _, hub⟩
  | subKt H hH => rw [cliquesLower_subKt, cliquesUpper_subKt, hkt H hH]; simp [hH]
  | subKtt H hH c hc => rw [cliquesLower_subKtt, cliquesUpper_subKtt, hktt H hH c hc]; simp [hH]

/-- Any co-`t`-matching `Mbar` of `G` covering a pairwise vertex-disjoint family `Fcal` of
forbidden subgraphs corresponds to an `(l, b)`-matching `M'` of `cliquesAuxGraph G t Fcal` of equal
weight and equal original-vertex incidence degrees. -/
theorem cliques_opt_to_matching_of_disjoint [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    (hdisj : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts)
    {w : Sym2 V → ℝ}
    {potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ}
    {potKtt : G.EquipartiteSubgraph 2 t → V → ℝ}
    (hrKt : ∀ H, .kt H ∈ Fcal → H.IsPotential w (potKt H))
    (hrKtt : ∀ H, .ktt H ∈ Fcal → H.IsPotential w (potKtt H))
    {Mbar : Finset (Sym2 V)} (hMbar : G.IsCoTMatching t Mbar)
    (hcov : ∀ F ∈ Fcal, F.IsCoveredBy Mbar) :
    ∃ M' : Finset E(cliquesAuxGraph G t Fcal),
      (cliquesAuxGraph G t Fcal).IsIntervalMatching
        (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M' ∧
      (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) M' =
        SimpleGraph.edgeSetWeight w Mbar ∧
      ∀ v : V, (cliquesAuxGraph G t Fcal).edgeIncCard M' ⟨.orig v, Set.mem_univ _⟩ =
        SimpleGraph.edgeDegree Mbar v := by
  obtain ⟨hsub, htmatch⟩ := (SimpleGraph.isCoTMatching_iff G t Mbar).mp hMbar
  have hdeg : ∀ v : V, G.degree v = t + 1 → 1 ≤ SimpleGraph.edgeDegree Mbar v := fun v hv ↦ by
    have hle := ((SimpleGraph.isTMatching_iff G t (G.edgeFinset \ Mbar)).mp htmatch).2 v
    rw [SimpleGraph.edgeDegree_sdiff_of_subset hsub v, G.edgeDegree_edgeFinset, hv] at hle; omega
  obtain ⟨M', hM', hwt, horig, _⟩ := cliques_replace_core hdisj hrKt hrKtt hsub hdeg hcov
  exact ⟨M', hM', hwt, horig⟩

private def origPart [Fintype G.edgeSet] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)}
    (M' : Finset E(cliquesAuxGraph G t Fcal)) : Finset E(cliquesAuxGraph G t Fcal) :=
  M'.filter fun e ↦ edgeTag e.1 = none

private def gadgetPart [Fintype G.edgeSet] [DecidableEq V] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)}
    (F : ForbiddenRestricted G t) (M' : Finset E(cliquesAuxGraph G t Fcal)) :
    Finset E(cliquesAuxGraph G t Fcal) :=
  M'.filter fun e ↦ edgeTag e.1 = some F

private def origEdgesG [Fintype G.edgeSet] [DecidableEq V] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)}
    (M' : Finset E(cliquesAuxGraph G t Fcal)) : Finset (Sym2 V) :=
  (G.edgeFinset.attach.filter fun e ↦ origEdgeEmb Fcal e ∈ M').map
    ⟨Subtype.val, Subtype.val_injective⟩

private lemma origEdgesG_subset [Fintype G.edgeSet] [DecidableEq V] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} (M' : Finset E(cliquesAuxGraph G t Fcal)) :
    origEdgesG M' ⊆ G.edgeFinset := fun e he ↦ by
  obtain ⟨⟨_, he₀⟩, _, rfl⟩ := Finset.mem_map.mp he; exact he₀

private lemma origPart_card_and_weight [Fintype G.edgeSet] [DecidableEq V] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} (w : Sym2 V → ℝ)
    (potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ)
    (potKtt : G.EquipartiteSubgraph 2 t → V → ℝ)
    (M' : Finset E(cliquesAuxGraph G t Fcal)) :
    (origPart M').card = (origEdgesG M').card ∧
      (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) (origPart M') =
        SimpleGraph.edgeSetWeight w (origEdgesG M') := by
  have heq : origPart M' =
      (G.edgeFinset.attach.filter fun e ↦ origEdgeEmb Fcal e ∈ M').map (origEdgeEmb Fcal) := by
    ext ⟨e, _⟩
    simp only [origPart, Finset.mem_filter, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists]
    exact ⟨fun ⟨heM, hnone⟩ ↦ match e, hnone with | .orig e₀ he₀, _ => ⟨e₀, he₀, heM, rfl⟩,
      fun ⟨_, _, heM, h⟩ ↦ by cases h; exact ⟨heM, rfl⟩⟩
  rw [heq, origEdgesG, Finset.card_map, Finset.card_map]
  refine ⟨rfl, ?_⟩
  rw [Graph.edgeWeightSum_def, SimpleGraph.edgeSetWeight_def, Finset.sum_map, Finset.sum_map]; rfl

private lemma decomp_matching_edges [Fintype G.edgeSet] [DecidableEq V] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)}
    (M' : Finset E(cliquesAuxGraph G t Fcal)) (w' : E(cliquesAuxGraph G t Fcal) → ℝ) :
    M'.card = (origPart M').card + ∑ F ∈ Fcal, (gadgetPart F M').card ∧
      (cliquesAuxGraph G t Fcal).edgeWeightSum w' M' =
        (cliquesAuxGraph G t Fcal).edgeWeightSum w' (origPart M') +
          ∑ F ∈ Fcal, (cliquesAuxGraph G t Fcal).edgeWeightSum w' (gadgetPart F M') := by
  have hpair : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint
      (fun F ↦ gadgetPart F M') := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦
    hne (Option.some.inj (((Finset.mem_filter.mp he₁).2).symm.trans (Finset.mem_filter.mp he₂).2))
  have hdisj_og : Disjoint (origPart M') (Fcal.biUnion fun F ↦ gadgetPart F M') :=
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      obtain ⟨_, _, heF⟩ := Finset.mem_biUnion.mp he₂
      cases ((Finset.mem_filter.mp he₁).2).symm.trans (Finset.mem_filter.mp heF).2
  have hunion : M' = origPart M' ∪ Fcal.biUnion (fun F ↦ gadgetPart F M') := by
    ext e; simp only [origPart, gadgetPart, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun he ↦ match htag : edgeTag e.1 with
      | none => Or.inl ⟨he, rfl⟩
      | some F => Or.inr ⟨F, edgeTag_some_mem e.1 htag, he, rfl⟩,
      fun h ↦ h.elim And.left fun ⟨_, _, he, _⟩ ↦ he⟩
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj_og, Finset.card_biUnion hpair]
  · conv_lhs => rw [hunion]
    rw [Graph.edgeWeightSum_union_of_disjoint w' hdisj_og]
    congr 1; rw [Graph.edgeWeightSum_def, Finset.sum_biUnion hpair]
    simp_rw [Graph.edgeWeightSum_def]

private lemma gadgetPart_extract [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {t : ℕ}
    {Fcal : Finset (ForbiddenRestricted G t)} {M' : Finset E(cliquesAuxGraph G t Fcal)}
    (hM' : (cliquesAuxGraph G t Fcal).IsIntervalMatching
      (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M')
    {F : ForbiddenRestricted G t} (hF : F ∈ Fcal) :
    (gadgetPart F M').card = 2 ∧ ∃ e_F ∈ F.edges,
      (∀ {w : Sym2 V → ℝ} {potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ}
         {potKtt : G.EquipartiteSubgraph 2 t → V → ℝ},
         (∀ H, .kt H ∈ Fcal → H.IsPotential w (potKt H)) →
         (∀ H, .ktt H ∈ Fcal → H.IsPotential w (potKtt H)) →
         (cliquesAuxGraph G t Fcal).edgeWeightSum
           (cliquesWeight w potKt potKtt) (gadgetPart F M') = w e_F) ∧
      ∀ e ∈ gadgetPart F M', ∀ v : V,
        (cliquesAuxGraph G t Fcal).Inc e.1 (.orig v) → v ∈ e_F := by
  have hbounds := (Graph.isIntervalMatching_def _ _ _ _).mp hM'
  cases F with
  | kt H =>
    let emb : {v : V // v ∈ H.verts} ↪ E(cliquesAuxGraph G t Fcal) :=
      ⟨fun v ↦ ⟨.halfKt H hF v.1 v.2, Set.mem_univ _⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases Subtype.mk.inj h; rfl⟩
    let S := H.verts.attach.filter fun v ↦ emb v ∈ M'
    have hmap : gadgetPart (.kt H) M' = S.map emb := by
      ext ⟨e, _⟩; simp only [gadgetPart, S, emb, Finset.mem_filter, Finset.mem_map,
        Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨heM, htag⟩ ↦ match e, htag with
        | .halfKt _ _ v hv, htag => by
            simp only [edgeTag, Option.some.injEq, ForbiddenRestricted.kt.injEq] at htag
            subst htag; exact ⟨v, hv, heM, rfl⟩,
        fun ⟨_, _, heM, heq⟩ ↦ by cases heq; exact ⟨heM, rfl⟩⟩
    have hfilter_inc : gadgetPart (.kt H) M' =
        M'.filter (fun e ↦ (cliquesAuxGraph G t Fcal).Inc e.1 (.subKt H hF)) := by
      ext ⟨e, _⟩; simp only [gadgetPart, Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      cases e with
      | orig _ _ | halfKtt _ _ _ _ _ _ => simp [edgeTag]
      | halfKt _ _ _ _ =>
        simp only [edgeTag, Option.some.injEq, ForbiddenRestricted.kt.injEq,
          cliquesAuxGraph_inc_halfKt, reduceCtorEq, false_or]
        exact ⟨fun h ↦ by subst h; rfl, fun h ↦ by cases h; rfl⟩
    have hcard2 : (gadgetPart (.kt H) M').card = 2 := by
      have hb := hbounds ⟨.subKt H hF, Set.mem_univ _⟩
      rw [cliquesLower_subKt, cliquesUpper_subKt, Graph.edgeIncCard_def] at hb
      dsimp only at hb; rw [hfilter_inc]; exact le_antisymm hb.2 hb.1
    obtain ⟨a, b, hab, hS_eq⟩ := Finset.card_eq_two.mp
      (by rw [← Finset.card_map emb, ← hmap, hcard2])
    have he_edges : s(a.1, b.1) ∈ H.edges :=
      (kt_mem_edges_iff_verts H).mpr ⟨a.2, b.2, fun h ↦ hab (Subtype.ext h)⟩
    refine ⟨hcard2, s(a.1, b.1), he_edges, fun hrKt _ ↦ ?_, fun e he v hinc ↦ ?_⟩
    · rw [hmap, hS_eq, Graph.edgeWeightSum_def, Finset.sum_map, Finset.sum_pair hab]
      exact ((H.isPotential_iff_mem_edges _ _).mp (hrKt H hF) a.1 b.1 he_edges).symm
    · rw [hmap, hS_eq] at he; obtain ⟨x, hx_ab, rfl⟩ := Finset.mem_map.mp he
      rcases (cliquesAuxGraph_inc_halfKt H hF x.1 x.2 (.orig v)).mp hinc with hvx | hvx
      · cases hvx
        rcases Finset.mem_insert.mp hx_ab with rfl | hx_b
        · exact Sym2.mem_mk_left x.1 b.1
        · rw [Finset.mem_singleton.mp hx_b]; exact Sym2.mem_mk_right a.1 b.1
      · cases hvx
  | ktt H =>
    obtain ⟨c₁, c₂, hcne, hclasses⟩ := Finset.card_eq_two.mp H.card_classes
    have hc₁ : c₁ ∈ H.classes := hclasses ▸ Finset.mem_insert_self c₁ {c₂}
    have hc₂ : c₂ ∈ H.classes := hclasses ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
    have hex_class : ∀ (c : Finset V) (hc : c ∈ H.classes), ∃ v : {x : V // x ∈ c},
        M'.filter (fun e ↦ (cliquesAuxGraph G t Fcal).Inc e.1 (.subKtt H hF c hc)) =
          {⟨.halfKtt H hF c hc v.1 v.2, Set.mem_univ _⟩} := fun c hc ↦ by
      let emb : {x : V // x ∈ c} ↪ E(cliquesAuxGraph G t Fcal) :=
        ⟨fun x ↦ ⟨.halfKtt H hF c hc x.1 x.2, Set.mem_univ _⟩,
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases Subtype.mk.inj h; rfl⟩
      let Sc := c.attach.filter fun x ↦ emb x ∈ M'
      have hmap : M'.filter (fun e ↦ (cliquesAuxGraph G t Fcal).Inc e.1 (.subKtt H hF c hc)) =
          Sc.map emb := by
        ext ⟨e, _⟩; simp only [Sc, emb, Finset.mem_filter, Finset.mem_map, Finset.mem_attach,
          true_and, Subtype.exists]
        refine ⟨fun ⟨heM, hinc⟩ ↦ ?_, fun ⟨_, _, heM, heq⟩ ↦ by cases heq; exact ⟨heM, by simp⟩⟩
        cases e with
        | orig _ _ | halfKt _ _ _ _ => simp at hinc
        | halfKtt _ _ _ _ v hv =>
          simp only [cliquesAuxGraph_inc_halfKtt, reduceCtorEq, false_or] at hinc
          cases hinc; exact ⟨v, hv, heM, rfl⟩
      have hb := hbounds ⟨.subKtt H hF c hc, Set.mem_univ _⟩
      rw [cliquesLower_subKtt, cliquesUpper_subKtt, Graph.edgeIncCard_def] at hb; dsimp only at hb
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
        (by rw [← Finset.card_map emb, ← hmap]; exact le_antisymm hb.2 hb.1)
      exact ⟨v, by rw [hmap, hv, Finset.map_singleton]; rfl⟩
    obtain ⟨⟨a, ha⟩, ha_eq⟩ := hex_class c₁ hc₁
    obtain ⟨⟨b, hb⟩, hb_eq⟩ := hex_class c₂ hc₂
    let e₁ : E(cliquesAuxGraph G t Fcal) := ⟨.halfKtt H hF c₁ hc₁ a ha, Set.mem_univ _⟩
    let e₂ : E(cliquesAuxGraph G t Fcal) := ⟨.halfKtt H hF c₂ hc₂ b hb, Set.mem_univ _⟩
    have hene : e₁ ≠ e₂ := fun h ↦ by cases Subtype.mk.inj h; exact hcne rfl
    have hgad_eq : gadgetPart (.ktt H) M' = {e₁, e₂} := by
      have hunion : gadgetPart (.ktt H) M' =
          M'.filter (fun e ↦ (cliquesAuxGraph G t Fcal).Inc e.1 (.subKtt H hF c₁ hc₁)) ∪
            M'.filter (fun e ↦ (cliquesAuxGraph G t Fcal).Inc e.1 (.subKtt H hF c₂ hc₂)) := by
        ext ⟨e, _⟩; simp only [gadgetPart, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨heM, htag⟩ ↦ ?_, fun h ↦ ?_⟩
        · cases e with
          | orig _ _ | halfKt _ _ _ _ => cases htag
          | halfKtt _ _ c hc _ _ =>
            simp only [edgeTag, Option.some.injEq, ForbiddenRestricted.ktt.injEq] at htag
            subst htag
            rcases (by simpa [hclasses] using hc : c = c₁ ∨ c = c₂) with rfl | rfl
            · exact Or.inl ⟨heM, by simp⟩
            · exact Or.inr ⟨heM, by simp⟩
        · rcases h with ⟨heM, hinc⟩ | ⟨heM, hinc⟩ <;>
            (cases e with
              | orig _ _ | halfKt _ _ _ _ => simp at hinc
              | halfKtt _ _ _ _ _ _ =>
                simp only [cliquesAuxGraph_inc_halfKtt, reduceCtorEq, false_or] at hinc
                cases hinc; exact ⟨heM, rfl⟩)
      rw [hunion, ha_eq, hb_eq]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; rfl
    have he_edges : s(a, b) ∈ H.edges := H.mem_edges.mpr ⟨c₁, hc₁, c₂, hc₂, hcne, a, ha, b, hb, rfl⟩
    refine ⟨by rw [hgad_eq, Finset.card_pair hene], s(a, b), he_edges,
      fun _ hrKtt ↦ ?_, fun e he v hinc ↦ ?_⟩
    · rw [hgad_eq, Graph.edgeWeightSum_def, Finset.sum_pair hene]
      exact ((H.isPotential_iff _ _).mp (hrKtt H hF) c₁ hc₁ c₂ hc₂ hcne a ha b hb).symm
    · rw [hgad_eq] at he; rcases Finset.mem_insert.mp he with rfl | he'
      · simp only [e₁, cliquesAuxGraph_inc_halfKtt, CliquesVert.orig.injEq, reduceCtorEq,
          or_false] at hinc; subst v; exact Sym2.mem_mk_left a b
      · rw [Finset.mem_singleton.mp he'] at hinc
        simp only [e₂, cliquesAuxGraph_inc_halfKtt, CliquesVert.orig.injEq, reduceCtorEq,
          or_false] at hinc; subst v; exact Sym2.mem_mk_right a b

private lemma edgeSetWeight_union_image_le [Fintype G.edgeSet] [DecidableEq V] {ι : Type*}
    (s : Finset ι) (M₀ : Finset (Sym2 V)) (f : ι → Sym2 V) {w : Sym2 V → ℝ}
    (hw_nn : IsNonnegWeight G w) (hf : ∀ i ∈ s, f i ∈ G.edgeFinset) :
    SimpleGraph.edgeSetWeight w (M₀ ∪ s.image f) ≤
      SimpleGraph.edgeSetWeight w M₀ + ∑ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have hwa : 0 ≤ w (f a) := (isNonnegWeight_iff G w).mp hw_nn (f a)
      (SimpleGraph.mem_edgeFinset.mp (hf a (Finset.mem_insert_self a s)))
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert has]
    exact (edgeSetWeight_insert_le w hwa).trans
      (by linarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)])

/-- Any `(l, b)`-matching `M'` of `cliquesAuxGraph G t Fcal` on a `t`-bounded graph `G` with
nonnegative edge weights `w` and potentials `potKt`, `potKtt` induces a co-`t`-matching `Mbar` of
`G` covering all `F ∈ Fcal` of weight at most `edgeWeightSum (cliquesWeight w potKt potKtt) M'`. -/
theorem cliques_matching_to_opt_of_disjoint [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)} (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w)
    {potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ}
    {potKtt : G.EquipartiteSubgraph 2 t → V → ℝ}
    (hrKt : ∀ H, .kt H ∈ Fcal → H.IsPotential w (potKt H))
    (hrKtt : ∀ H, .ktt H ∈ Fcal → H.IsPotential w (potKtt H))
    {M' : Finset E(cliquesAuxGraph G t Fcal)}
    (hM' : (cliquesAuxGraph G t Fcal).IsIntervalMatching
      (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M') :
    ∃ Mbar : Finset (Sym2 V), G.IsCoTMatching t Mbar ∧ (∀ F ∈ Fcal, F.IsCoveredBy Mbar) ∧
      SimpleGraph.edgeSetWeight w Mbar ≤
        (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) M' := by
  have hex : ∀ f : {F // F ∈ Fcal}, ∃ e_F ∈ f.1.edges,
      (cliquesAuxGraph G t Fcal).edgeWeightSum
        (cliquesWeight w potKt potKtt) (gadgetPart f.1 M') = w e_F ∧
      ∀ e ∈ gadgetPart f.1 M', ∀ v : V,
        (cliquesAuxGraph G t Fcal).Inc e.1 (.orig v) → v ∈ e_F := fun f ↦ by
    obtain ⟨_, e_F, he_F, hwt, hinc⟩ := gadgetPart_extract hM' f.2
    exact ⟨e_F, he_F, hwt hrKt hrKtt, hinc⟩
  choose ch hch_edges hch_wt hch_inc using hex
  let Mbar : Finset (Sym2 V) := origEdgesG M' ∪ Fcal.attach.image ch
  have hsub : Mbar ⊆ G.edgeFinset := Finset.union_subset (origEdgesG_subset M') fun e he ↦ by
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he; exact f.1.edges_subset_edgeFinset (hch_edges f)
  have hco : G.IsCoTMatching t Mbar := by
    rw [SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G t).mp hb)]
    refine ⟨hsub, fun v hv ↦ ?_⟩
    have hlow := ((Graph.isIntervalMatching_def _ _ _ _).mp hM' ⟨.orig v, Set.mem_univ _⟩).1
    rw [cliquesLower_orig, origLower_def, Graph.edgeIncCard_def] at hlow
    simp only [hv, ↓reduceIte, Nat.succ_le_iff, Finset.card_pos] at hlow
    obtain ⟨e, he_filt⟩ := hlow; obtain ⟨heM', hinc⟩ := Finset.mem_filter.mp he_filt
    rw [Nat.succ_le_iff, edgeDegree_pos_iff]
    cases htag : edgeTag e.1 with
    | none =>
      cases he1 : e.1 with
      | orig e₀ he₀ =>
        have he' : origEdgeEmb Fcal ⟨e₀, he₀⟩ ∈ M' := by rcases e with ⟨_, _⟩; cases he1; exact heM'
        rw [he1, cliquesAuxGraph_inc_orig] at hinc; obtain ⟨_, hu, hue⟩ := hinc; cases hu
        exact ⟨e₀, Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨⟨e₀, he₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he'⟩, rfl⟩),
          hue⟩
      | halfKt _ _ _ _ | halfKtt _ _ _ _ _ _ => rw [he1] at htag; cases htag
    | some F =>
      have hF : F ∈ Fcal := edgeTag_some_mem e.1 htag
      exact ⟨ch ⟨F, hF⟩,
        Finset.mem_union_right _ (Finset.mem_image_of_mem ch (Finset.mem_attach Fcal ⟨F, hF⟩)),
        hch_inc ⟨F, hF⟩ e (Finset.mem_filter.mpr ⟨heM', htag⟩) v hinc⟩
  have hcov : ∀ F ∈ Fcal, F.IsCoveredBy Mbar := fun F hF ↦
    (ForbiddenRestricted.isCoveredBy_iff F Mbar).mpr ⟨ch ⟨F, hF⟩, hch_edges ⟨F, hF⟩,
      Finset.mem_union_right _ (Finset.mem_image_of_mem ch (Finset.mem_attach Fcal ⟨F, hF⟩))⟩
  have h1 := edgeSetWeight_union_image_le Fcal.attach (origEdgesG M') ch hw_nn
    (fun f _ ↦ f.1.edges_subset_edgeFinset (hch_edges f))
  have h2 := (origPart_card_and_weight w potKt potKtt M').2
  have h3 := (decomp_matching_edges M' (cliquesWeight w potKt potKtt)).2
  have hsum : ∑ f ∈ Fcal.attach, w (ch f) = ∑ F ∈ Fcal, (cliquesAuxGraph G t Fcal).edgeWeightSum
        (cliquesWeight w potKt potKtt) (gadgetPart F M') :=
    (Finset.sum_congr rfl fun f _ ↦ (hch_wt f).symm).trans
      (Finset.sum_attach Fcal fun F ↦
        (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) (gadgetPart F M'))
  exact ⟨Mbar, hco, hcov, by linarith⟩

/-- When all forbidden restricted subgraphs of `G` are pairwise vertex-disjoint and `w` is
restricted vertex-induced (`1 ≤ t`), every covering co-`t`-matching `Mbar` of `G` corresponds to an
`(l, b)`-matching `M'` of `cliquesAuxGraph G t Finset.univ` of equal weight. -/
theorem thm_cliques_opt_to_matching [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t)
    (hdisj : (Set.univ : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts)
    {w : Sym2 V → ℝ} (hw_ind : IsRestrictedVertexInduced G t w)
    {Mbar : Finset (Sym2 V)} (hMbar : G.IsCoveringCoTMatching t Mbar) :
    ∃ M' : Finset E(cliquesAuxGraph G t Finset.univ),
      (cliquesAuxGraph G t Finset.univ).IsIntervalMatching
        (cliquesLower G t Finset.univ) (cliquesUpper G t Finset.univ) M' ∧
      (cliquesAuxGraph G t Finset.univ).edgeWeightSum
        (cliquesCanonicalWeight G t w Finset.univ) M' =
        SimpleGraph.edgeSetWeight w Mbar := by
  obtain ⟨hco, hcov⟩ := (isCoveringCoTMatching_iff_forall_forbiddenRestricted ht Mbar).mp hMbar
  have hdisj' : ((Finset.univ : Finset (ForbiddenRestricted G t)) :
      Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts := by
    simpa using hdisj
  obtain ⟨M', hM', hwt, _⟩ := cliques_opt_to_matching_of_disjoint hdisj'
    (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.1 H))
    (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.2 H))
    hco (fun F _ ↦ hcov F)
  exact ⟨M', hM', hwt⟩

/-- On a `t`-bounded graph `G` (`1 ≤ t`) with nonnegative, restricted vertex-induced weights `w`,
every `(l, b)`-matching `M'` of `cliquesAuxGraph G t Finset.univ` yields a covering
co-`t`-matching `Mbar` of `G` of weight at most `edgeWeightSum ... M'`. -/
theorem thm_cliques_matching_to_opt [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w)
    {M' : Finset E(cliquesAuxGraph G t Finset.univ)}
    (hM' : (cliquesAuxGraph G t Finset.univ).IsIntervalMatching
      (cliquesLower G t Finset.univ) (cliquesUpper G t Finset.univ) M') :
    ∃ Mbar : Finset (Sym2 V),
      G.IsCoveringCoTMatching t Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar ≤
        (cliquesAuxGraph G t Finset.univ).edgeWeightSum
          (cliquesCanonicalWeight G t w Finset.univ) M' := by
  obtain ⟨Mbar, hco, hcov, hwt⟩ := cliques_matching_to_opt_of_disjoint hb hw_nn
    (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.1 H))
    (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.2 H)) hM'
  exact ⟨Mbar, (isCoveringCoTMatching_iff_forall_forbiddenRestricted ht Mbar).mpr
    ⟨hco, fun F ↦ hcov F (Finset.mem_univ F)⟩, hwt⟩

end DisjointCorrespondence

section ProblematicReduction

variable {V : Type*} {G : SimpleGraph V}

/-- For any pairwise vertex-disjoint family `Fcal` of forbidden subgraphs,
`cliquesAuxGraph G t Fcal` admits at least one `(l, b)`-matching (induced by `G.edgeFinset`). -/
theorem cliquesAuxGraph_admits_intervalMatching_of_disjoint [Fintype V] [DecidableRel G.Adj]
    {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    (hdisj : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts) :
    ∃ M' : Finset E(cliquesAuxGraph G t Fcal),
      (cliquesAuxGraph G t Fcal).IsIntervalMatching
        (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M' := by
  classical
  have hdeg : ∀ v : V, G.degree v = t + 1 → 1 ≤ SimpleGraph.edgeDegree G.edgeFinset v :=
    fun v hv ↦ by rw [G.edgeDegree_edgeFinset, hv]; omega
  have hcov : ∀ F ∈ Fcal, F.IsCoveredBy G.edgeFinset := fun F _ ↦ by
    obtain ⟨e, he⟩ := forbiddenRestricted_edges_nonempty F
    exact (ForbiddenRestricted.isCoveredBy_iff F G.edgeFinset).mpr
      ⟨e, he, F.edges_subset_edgeFinset he⟩
  obtain ⟨M', hM', _, _, _⟩ := cliques_replace_core hdisj
    (fun H _ ↦ isPotential_zero_zero H) (fun H _ ↦ isPotential_zero_zero H)
    Finset.Subset.rfl hdeg hcov
  exact ⟨M', hM'⟩

/-- The problematic-subgraph gadget graph `cliquesAuxGraph G t (problematicRestrictedFinset G t w)`
always admits an `(l, b)`-matching. -/
theorem cliquesAuxGraph_admits_intervalMatching [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (t : ℕ) (w : Sym2 V → ℝ) :
    ∃ M' : Finset E(cliquesAuxGraph G t (problematicRestrictedFinset G t w)),
      (cliquesAuxGraph G t (problematicRestrictedFinset G t w)).IsIntervalMatching
        (cliquesLower G t (problematicRestrictedFinset G t w))
        (cliquesUpper G t (problematicRestrictedFinset G t w)) M' :=
  cliquesAuxGraph_admits_intervalMatching_of_disjoint
    (problematicRestrictedFinset_pairwiseDisjoint G t w)

/-- Every `(l, b)`-matching `M'` of `cliquesAuxGraph G t (problematicRestrictedFinset G t w)` on a
`t`-bounded graph (`3 ≤ t`) with nonnegative, restricted vertex-induced weights `w` yields a full
covering co-`t`-matching `Mbar` of `G` with `edgeSetWeight w Mbar ≤ edgeWeightSum ... M'`. -/
theorem cliques_matching_to_covering_coTMatching [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w)
    {M' : Finset E(cliquesAuxGraph G t (problematicRestrictedFinset G t w))}
    (hM' : (cliquesAuxGraph G t (problematicRestrictedFinset G t w)).IsIntervalMatching
      (cliquesLower G t (problematicRestrictedFinset G t w))
      (cliquesUpper G t (problematicRestrictedFinset G t w)) M') :
    ∃ Mbar : Finset (Sym2 V), G.IsCoveringCoTMatching t Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar ≤
        (cliquesAuxGraph G t (problematicRestrictedFinset G t w)).edgeWeightSum
          (cliquesCanonicalWeight G t w (problematicRestrictedFinset G t w)) M' := by
  obtain ⟨M₁, hco₁, hcov₁, hwt₁⟩ := cliques_matching_to_opt_of_disjoint hb hw_nn
    (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.1 H))
    (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.2 H)) hM'
  obtain ⟨Mbar, hMcov, hwt₂⟩ := cliques_cover_all_of_cover_problematic ht hb hw_nn hw_ind hco₁
    (fun F hF ↦ hcov₁ F ((mem_problematicRestrictedFinset G t w F).mpr hF))
  exact ⟨Mbar, hMcov, hwt₂.trans hwt₁⟩

/-- Any minimum-weight `(l, b)`-matching `M'` of
`cliquesAuxGraph G t (problematicRestrictedFinset G t w)` on a `t`-bounded graph (`3 ≤ t`) with
nonnegative, restricted vertex-induced weights `w` yields a minimum-weight covering
co-`t`-matching `Mbar` of equal weight `edgeSetWeight w Mbar = edgeWeightSum ... M'`, whose
complement `G.edgeFinset \ Mbar` is a maximum-weight restricted `t`-matching of `G`. -/
theorem cliques_minWeight_matching_to_maxWeight_restricted [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w)
    {M' : Finset E(cliquesAuxGraph G t (problematicRestrictedFinset G t w))}
    (hM' : IsMinWeightIntervalMatching (cliquesAuxGraph G t (problematicRestrictedFinset G t w))
      (cliquesLower G t (problematicRestrictedFinset G t w))
      (cliquesUpper G t (problematicRestrictedFinset G t w))
      (cliquesCanonicalWeight G t w (problematicRestrictedFinset G t w)) M') :
    ∃ Mbar : Finset (Sym2 V), IsMinWeightCoveringCoTMatching G t w Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar =
        (cliquesAuxGraph G t (problematicRestrictedFinset G t w)).edgeWeightSum
          (cliquesCanonicalWeight G t w (problematicRestrictedFinset G t w)) M' ∧
      IsMaxWeightRestrictedTMatching G t w (G.edgeFinset \ Mbar) := by
  obtain ⟨Mbar, hMcov, hle⟩ := cliques_matching_to_covering_coTMatching ht hb hw_nn hw_ind hM'.1
  have hlower : ∀ Nbar : Finset (Sym2 V), G.IsCoveringCoTMatching t Nbar →
      (cliquesAuxGraph G t (problematicRestrictedFinset G t w)).edgeWeightSum
        (cliquesCanonicalWeight G t w (problematicRestrictedFinset G t w)) M' ≤
        SimpleGraph.edgeSetWeight w Nbar := fun Nbar hNcov ↦ by
    obtain ⟨hNco, hNall⟩ :=
      (isCoveringCoTMatching_iff_forall_forbiddenRestricted (by omega) Nbar).mp hNcov
    obtain ⟨N', hN', hNwt, _⟩ := cliques_opt_to_matching_of_disjoint
      (problematicRestrictedFinset_pairwiseDisjoint G t w)
      (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.1 H))
      (fun H _ ↦ EquipartiteSubgraph.isPotential_extractPotential (hw_ind.2 H))
      hNco (fun F _ ↦ hNall F)
    exact (hM'.2 N' hN').trans hNwt.le
  have hweq := le_antisymm hle (hlower Mbar hMcov)
  have hmin : IsMinWeightCoveringCoTMatching G t w Mbar :=
    ⟨hMcov, fun Nbar hNcov ↦ hweq.le.trans (hlower Nbar hNcov)⟩
  refine ⟨Mbar, hmin, hweq, ?_⟩
  have hMsub : Mbar ⊆ G.edgeFinset :=
    ((SimpleGraph.isCoTMatching_iff G t Mbar).mp
      ((SimpleGraph.isCoveringCoTMatching_iff G t Mbar).mp hMcov).1).1
  rwa [isMaxWeightRestrictedTMatching_iff_compl t w Finset.sdiff_subset,
    Finset.sdiff_sdiff_eq_self hMsub]

/-- Under the bounded restricted `t`-matching hypotheses (`3 ≤ t`), there exist a minimum-weight
`(l, b)`-matching `M'` of `cliquesAuxGraph G t (problematicRestrictedFinset G t w)` and a
minimum-weight covering co-`t`-matching `Mbar` of `G` of equal weight whose complement
`G.edgeFinset \ Mbar` is a maximum-weight restricted `t`-matching of `G`. -/
theorem exists_maxWeight_restrictedTMatching [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {w : Sym2 V → ℝ} (hw_nn : IsNonnegWeight G w) (hw_ind : IsRestrictedVertexInduced G t w) :
    ∃ (M' : Finset E(cliquesAuxGraph G t (problematicRestrictedFinset G t w)))
      (Mbar : Finset (Sym2 V)),
      IsMinWeightIntervalMatching (cliquesAuxGraph G t (problematicRestrictedFinset G t w))
        (cliquesLower G t (problematicRestrictedFinset G t w))
        (cliquesUpper G t (problematicRestrictedFinset G t w))
        (cliquesCanonicalWeight G t w (problematicRestrictedFinset G t w)) M' ∧
      IsMinWeightCoveringCoTMatching G t w Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar =
        (cliquesAuxGraph G t (problematicRestrictedFinset G t w)).edgeWeightSum
          (cliquesCanonicalWeight G t w (problematicRestrictedFinset G t w)) M' ∧
      IsMaxWeightRestrictedTMatching G t w (G.edgeFinset \ Mbar) := by
  let Fprob := problematicRestrictedFinset G t w
  obtain ⟨M', hM', hM'min⟩ := Graph.exists_minWeight_isIntervalMatching
    (cliquesLower G t Fprob) (cliquesUpper G t Fprob) (cliquesCanonicalWeight G t w Fprob)
    (cliquesAuxGraph_admits_intervalMatching t w)
  obtain ⟨Mbar, hMbar_min, hweq, hmax⟩ :=
    cliques_minWeight_matching_to_maxWeight_restricted ht hb hw_nn hw_ind ⟨hM', hM'min⟩
  exact ⟨M', Mbar, ⟨hM', hM'min⟩, hMbar_min, hweq, hmax⟩

end ProblematicReduction

section SizeUnweightedInitial

variable {V : Type*}

/-- When `Fcal` is a pairwise vertex-disjoint family of forbidden restricted subgraphs of `G`, the
gadget graph `cliquesAuxGraph G t Fcal` has at most `2 * Fintype.card V` vertices. -/
theorem cliquesAuxGraph_card_verts_le (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    (hdisj : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts) :
    Fintype.card V(cliquesAuxGraph G t Fcal) ≤ 2 * Fintype.card V := by
  classical
  let gVert : {F // F ∈ Fcal} → Finset (CliquesVert G t Fcal)
    | ⟨.kt H, hH⟩ => {.subKt H hH}
    | ⟨.ktt H, hH⟩ => H.classes.attach.image fun c ↦ .subKtt H hH c.1 c.2
  have hcov : (Finset.univ : Finset (CliquesVert G t Fcal)) ⊆
      (Finset.univ : Finset V).image .orig ∪ Fcal.attach.biUnion gVert := fun x _ ↦
    match x with
    | .orig v => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    | .subKt H hH => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨.kt H, hH⟩, Finset.mem_attach _ _, Finset.mem_singleton_self _⟩)
    | .subKtt H hH c hc => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨.ktt H, hH⟩, Finset.mem_attach _ _,
          Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨c, hc⟩)⟩)
  have hg_le : ∀ f : {F // F ∈ Fcal}, (gVert f).card ≤ f.1.verts.card := by
    rintro ⟨F, hF⟩; cases F with
    | kt H => simpa [gVert] using Nat.one_le_of_lt (forbiddenRestricted_two_le_verts (.kt H))
    | ktt H =>
      exact Finset.card_image_le.trans
        (by rw [Finset.card_attach, H.card_classes]; exact forbiddenRestricted_two_le_verts _)
  have hsum_le : ∑ f ∈ Fcal.attach, (gVert f).card ≤ Fintype.card V :=
    calc ∑ f ∈ Fcal.attach, (gVert f).card
        ≤ ∑ f ∈ Fcal.attach, f.1.verts.card := Finset.sum_le_sum fun f _ ↦ hg_le f
      _ = ∑ F ∈ Fcal, F.verts.card := Finset.sum_attach Fcal fun F ↦ F.verts.card
      _ = (Fcal.biUnion ForbiddenRestricted.verts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  have hcard_eq : Fintype.card V(cliquesAuxGraph G t Fcal) =
      (Finset.univ : Finset (CliquesVert G t Fcal)).card :=
    (Fintype.card_congr (Equiv.Set.univ _)).trans Finset.card_univ.symm
  have hub : (Finset.univ : Finset (CliquesVert G t Fcal)).card ≤
      Fintype.card V + ∑ f ∈ Fcal.attach, (gVert f).card :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ) Finset.card_biUnion_le))
  omega

/-- When `Fcal` is a pairwise vertex-disjoint family of forbidden restricted subgraphs of `G`, the
gadget graph `cliquesAuxGraph G t Fcal` has at most `3 * G.edgeFinset.card` edges. -/
theorem cliquesAuxGraph_card_edges_le (G : SimpleGraph V) [Fintype G.edgeSet]
    {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    (hdisj : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts) :
    Fintype.card E(cliquesAuxGraph G t Fcal) ≤ 3 * G.edgeFinset.card := by
  classical
  let gEdge : {F // F ∈ Fcal} → Finset (CliquesEdge G t Fcal)
    | ⟨.kt H, hH⟩ => H.verts.attach.image fun v ↦ .halfKt H hH v.1 v.2
    | ⟨.ktt H, hH⟩ => H.classes.attach.biUnion fun c ↦
        c.1.attach.image fun v ↦ .halfKtt H hH c.1 c.2 v.1 v.2
  have hcov : (Finset.univ : Finset (CliquesEdge G t Fcal)) ⊆
      (G.edgeFinset.attach.image fun e ↦ .orig e.1 e.2) ∪ Fcal.attach.biUnion gEdge := fun e _ ↦
    match e with
    | .orig e₀ he₀ => Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e₀, he₀⟩))
    | .halfKt H hH v hv => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨.kt H, hH⟩, Finset.mem_attach _ _,
          Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩)⟩)
    | .halfKtt H hH c hc v hv => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨.ktt H, hH⟩, Finset.mem_attach _ _,
          Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _,
            Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨v, hv⟩)⟩⟩)
  have hg_le : ∀ f : {F // F ∈ Fcal}, (gEdge f).card ≤ f.1.verts.card := by
    rintro ⟨F, hF⟩; cases F with
    | kt H => exact Finset.card_image_le.trans_eq Finset.card_attach
    | ktt H =>
      calc (gEdge ⟨.ktt H, hF⟩).card
          ≤ ∑ c ∈ H.classes.attach, (c.1.attach.image fun v ↦
              CliquesEdge.halfKtt H hF c.1 c.2 v.1 v.2).card := Finset.card_biUnion_le
        _ ≤ ∑ c ∈ H.classes.attach, c.1.card :=
            Finset.sum_le_sum fun c _ ↦ Finset.card_image_le.trans_eq Finset.card_attach
        _ = ∑ c ∈ H.classes, c.card := Finset.sum_attach H.classes Finset.card
        _ = H.verts.card := by rw [H.verts_eq_biUnion, Finset.card_biUnion H.pairwiseDisjoint]; rfl
  have hedgeDisj := pairwiseDisjoint_edges_of_verts hdisj
  have hbi_sub : Fcal.biUnion ForbiddenRestricted.edges ⊆ G.edgeFinset :=
    Finset.biUnion_subset.mpr fun F _ ↦ F.edges_subset_edgeFinset
  have hsum_le : ∑ f ∈ Fcal.attach, (gEdge f).card ≤ 2 * G.edgeFinset.card :=
    calc ∑ f ∈ Fcal.attach, (gEdge f).card
        ≤ ∑ f ∈ Fcal.attach, f.1.verts.card := Finset.sum_le_sum fun f _ ↦ hg_le f
      _ = ∑ F ∈ Fcal, F.verts.card := Finset.sum_attach Fcal fun F ↦ F.verts.card
      _ ≤ ∑ F ∈ Fcal, 2 * F.edges.card :=
          Finset.sum_le_sum fun F _ ↦ forbiddenRestricted_verts_le_two_mul_edges F
      _ = 2 * (Fcal.biUnion ForbiddenRestricted.edges).card := by
          rw [← Finset.mul_sum, Finset.card_biUnion hedgeDisj]
      _ ≤ 2 * G.edgeFinset.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hbi_sub)
  have hcard_eq : Fintype.card E(cliquesAuxGraph G t Fcal) =
      (Finset.univ : Finset (CliquesEdge G t Fcal)).card :=
    (Fintype.card_congr (Equiv.Set.univ _)).trans Finset.card_univ.symm
  have hub : (Finset.univ : Finset (CliquesEdge G t Fcal)).card ≤
      G.edgeFinset.card + ∑ f ∈ Fcal.attach, (gEdge f).card :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_attach) Finset.card_biUnion_le))
  omega

/-- In the unweighted case (`∀ e ∈ G.edgeSet, w e = 1`), for any potentials `potKt` and `potKtt` of
`w`, every `(l, b)`-matching `M'` of `cliquesAuxGraph G t Fcal` satisfies
`M'.card - edgeWeightSum ... M' = (Fcal.filter isKt).card + (Fcal.filter isKtt).card`. -/
theorem cliques_unweighted_card_sub_weight {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    {w : Sym2 V → ℝ} (hw1 : ∀ e ∈ G.edgeSet, w e = 1)
    {potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ}
    {potKtt : G.EquipartiteSubgraph 2 t → V → ℝ}
    (hrKt : ∀ H, .kt H ∈ Fcal → H.IsPotential w (potKt H))
    (hrKtt : ∀ H, .ktt H ∈ Fcal → H.IsPotential w (potKtt H))
    {M' : Finset E(cliquesAuxGraph G t Fcal)}
    (hM' : (cliquesAuxGraph G t Fcal).IsIntervalMatching
      (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M') :
    (M'.card : ℝ) -
        (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) M' =
      ((Fcal.filter ForbiddenRestricted.isKt).card : ℝ) +
        ((Fcal.filter ForbiddenRestricted.isKtt).card : ℝ) := by
  classical
  obtain ⟨hcard_d, hwt_d⟩ := decomp_matching_edges M' (cliquesWeight w potKt potKtt)
  obtain ⟨horig_c, horig_w⟩ := origPart_card_and_weight w potKt potKtt M'
  have horig_eq : ((origPart M').card : ℝ) =
      (cliquesAuxGraph G t Fcal).edgeWeightSum (cliquesWeight w potKt potKtt) (origPart M') := by
    rw [horig_c, horig_w, SimpleGraph.edgeSetWeight_def,
      Finset.sum_congr rfl fun e he ↦
        hw1 e (SimpleGraph.mem_edgeFinset.mp (origEdgesG_subset M' he)),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hgad_card : ∑ F ∈ Fcal, (gadgetPart F M').card = 2 * Fcal.card := by
    rw [Finset.sum_congr rfl fun F hF ↦ (gadgetPart_extract hM' hF).1,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hgad_wt : ∑ F ∈ Fcal, (cliquesAuxGraph G t Fcal).edgeWeightSum
        (cliquesWeight w potKt potKtt) (gadgetPart F M') = (Fcal.card : ℝ) := by
    have h1 : ∀ F ∈ Fcal, (cliquesAuxGraph G t Fcal).edgeWeightSum
        (cliquesWeight w potKt potKtt) (gadgetPart F M') = 1 := fun F hF ↦ by
      obtain ⟨_, e_F, he_F, hwt, _⟩ := gadgetPart_extract hM' hF
      rw [hwt hrKt hrKtt]
      exact hw1 e_F (SimpleGraph.mem_edgeFinset.mp (F.edges_subset_edgeFinset he_F))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : (Fcal.filter ForbiddenRestricted.isKt).card +
      (Fcal.filter ForbiddenRestricted.isKtt).card = Fcal.card := by
    have hc : Fcal.filter ForbiddenRestricted.isKtt = Fcal.filter (fun F ↦ ¬ F.isKt) :=
      Finset.filter_congr fun F _ ↦ F.isKtt_iff_not_isKt
    rw [hc, Finset.card_filter_add_card_filter_not]
  have hpartR : ((Fcal.filter ForbiddenRestricted.isKt).card : ℝ) +
      ((Fcal.filter ForbiddenRestricted.isKtt).card : ℝ) = (Fcal.card : ℝ) := by
    exact_mod_cast hpart
  rw [hpartR, hcard_d, hwt_d, hgad_card, hgad_wt]; push_cast; linarith

/-- In the unweighted case (`∀ e ∈ G.edgeSet, w e = 1`), an `(l, b)`-matching `M'` of
`cliquesAuxGraph G t Fcal` minimizes `cliquesWeight w potKt potKtt` if and only if it has minimum
cardinality among all `(l, b)`-matchings of `cliquesAuxGraph G t Fcal`. -/
theorem cliques_unweighted_isMinWeightIntervalMatching_iff {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    {w : Sym2 V → ℝ} (hw1 : ∀ e ∈ G.edgeSet, w e = 1)
    {potKt : G.EquipartiteSubgraph (t + 1) 1 → V → ℝ}
    {potKtt : G.EquipartiteSubgraph 2 t → V → ℝ}
    (hrKt : ∀ H, .kt H ∈ Fcal → H.IsPotential w (potKt H))
    (hrKtt : ∀ H, .ktt H ∈ Fcal → H.IsPotential w (potKtt H))
    (M' : Finset E(cliquesAuxGraph G t Fcal)) :
    IsMinWeightIntervalMatching (cliquesAuxGraph G t Fcal)
        (cliquesLower G t Fcal) (cliquesUpper G t Fcal) (cliquesWeight w potKt potKtt) M' ↔
      (cliquesAuxGraph G t Fcal).IsIntervalMatching
          (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M' ∧
        ∀ N' : Finset E(cliquesAuxGraph G t Fcal),
          (cliquesAuxGraph G t Fcal).IsIntervalMatching
            (cliquesLower G t Fcal) (cliquesUpper G t Fcal) N' → M'.card ≤ N'.card := by
  refine and_congr_right fun hM' ↦ forall₂_congr fun N' hN' ↦ ?_
  have h1 := cliques_unweighted_card_sub_weight hw1 hrKt hrKtt hM'
  have h2 := cliques_unweighted_card_sub_weight hw1 hrKt hrKtt hN'
  refine ⟨fun hle ↦ by exact_mod_cast (by linarith : (M'.card : ℝ) ≤ (N'.card : ℝ)), fun hle ↦ ?_⟩
  have hle' : (M'.card : ℝ) ≤ (N'.card : ℝ) := by exact_mod_cast hle
  linarith

/-- For any pairwise vertex-disjoint family `Fcal` of forbidden restricted subgraphs of `G`, there
exists an `(l, b)`-matching `M'` of `cliquesAuxGraph G t Fcal` of cardinality at most
`2 * Fintype.card V`. -/
theorem cliques_exists_linear_card_intervalMatching {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {t : ℕ} {Fcal : Finset (ForbiddenRestricted G t)}
    (hdisj : (Fcal : Set (ForbiddenRestricted G t)).PairwiseDisjoint ForbiddenRestricted.verts) :
    ∃ M' : Finset E(cliquesAuxGraph G t Fcal),
      (cliquesAuxGraph G t Fcal).IsIntervalMatching
        (cliquesLower G t Fcal) (cliquesUpper G t Fcal) M' ∧
      M'.card ≤ 2 * Fintype.card V := by
  classical
  choose chF hchF using fun f : {F // F ∈ Fcal} ↦ forbiddenRestricted_edges_nonempty f.1
  let D : Finset V := Finset.univ.filter fun v ↦ G.degree v = t + 1
  choose chD hchD_mem hchD_inc using fun u : {v : V // v ∈ D} ↦
    edgeDegree_pos_iff.mp (by rw [G.edgeDegree_edgeFinset, (Finset.mem_filter.mp u.2).2]; omega)
  let Mbar : Finset (Sym2 V) := Fcal.attach.image chF ∪ D.attach.image chD
  have hsub : Mbar ⊆ G.edgeFinset := Finset.union_subset
    (fun e he ↦ by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he; exact f.1.edges_subset_edgeFinset (hchF f))
    (fun e he ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he; exact hchD_mem u)
  have hdeg : ∀ v : V, G.degree v = t + 1 → 1 ≤ SimpleGraph.edgeDegree Mbar v := fun v hv ↦ by
    let u : {x : V // x ∈ D} := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr
      ⟨chD u, Finset.mem_union_right _ (Finset.mem_image_of_mem chD (Finset.mem_attach D u)),
        hchD_inc u⟩)
  have hcov : ∀ F ∈ Fcal, F.IsCoveredBy Mbar := fun F hF ↦
    (ForbiddenRestricted.isCoveredBy_iff F Mbar).mpr ⟨chF ⟨F, hF⟩, hchF ⟨F, hF⟩,
      Finset.mem_union_left _ (Finset.mem_image_of_mem chF (Finset.mem_attach Fcal ⟨F, hF⟩))⟩
  obtain ⟨M', hM', _, _, hM'card⟩ := cliques_replace_core hdisj
    (fun H _ ↦ isPotential_zero_zero H) (fun H _ ↦ isPotential_zero_zero H) hsub hdeg hcov
  have hMbar_card : Mbar.card ≤ Fcal.card + Fintype.card V :=
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
        (by rw [Finset.card_attach, Finset.card_attach]
            exact Nat.add_le_add_left
              ((Finset.card_le_card (Finset.subset_univ D)).trans_eq Finset.card_univ) _))
  have h2Fcal : 2 * Fcal.card ≤ Fintype.card V :=
    calc 2 * Fcal.card
        = ∑ _ ∈ Fcal, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ F ∈ Fcal, F.verts.card :=
          Finset.sum_le_sum fun F _ ↦ forbiddenRestricted_two_le_verts F
      _ = (Fcal.biUnion ForbiddenRestricted.verts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  exact ⟨M', hM', by omega⟩

end SizeUnweightedInitial

end Papers.arxiv_2405_00429
