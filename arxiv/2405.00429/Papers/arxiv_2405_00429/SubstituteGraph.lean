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

public import Papers.arxiv_2405_00429.AddedPathReduction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-Splitting Substitute Graph $\hat{G}$, Berge Correspondence, and $M_0$

This module constructs the vertex-splitting substitute multigraph
$\hat{H} = \mathrm{substituteGraph}(H, b^*)$ with edge weights $\hat{w}$ (`substituteWeight`),
establishes the Berge correspondence between $(b^*, b^*)$-matchings of $H$ and perfect matchings
of $\hat{H}$, develops extreme matchings (`IsExtremeMatching`) and phase-by-phase augmentation
(`exists_extremeMatching_phase_seq`), and constructs the standard initial extreme matching $M_0$
on $\hat{G} = \mathrm{substituteGraph}(G^*, b^*)$ from Subsection 6.1 of Paluch and Wasylkiewicz
(`arXiv:2405.00429v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_00429.SubstituteVert`, `Papers.arxiv_2405_00429.SubstituteVert.equivSum`,
  `Papers.arxiv_2405_00429.SubstituteEdge`, `Papers.arxiv_2405_00429.SubstituteEdge.equivSum`,
  `Papers.arxiv_2405_00429.substituteGraph`, `Papers.arxiv_2405_00429.subVertMk`,
  `Papers.arxiv_2405_00429.subEdgeMk`, `Papers.arxiv_2405_00429.substituteGraph_card_verts`.
- `Papers.arxiv_2405_00429.IsProperExternal`,
  `Papers.arxiv_2405_00429.IsImproperExternal`,
  `Papers.arxiv_2405_00429.substituteWeight`, `Papers.arxiv_2405_00429.substituteProj`.
- `Papers.arxiv_2405_00429.substituteProj_matching_and_weight`,
  `Papers.arxiv_2405_00429.exists_substituteLift_of_isIntervalMatching`,
  `Papers.arxiv_2405_00429.substitute_maxWeight_perfect_iff`.
- `Papers.arxiv_2405_00429.unmatchedVerts`, `Papers.arxiv_2405_00429.unmatchedCount`,
  `Papers.arxiv_2405_00429.two_mul_card_add_unmatchedCount`,
  `Papers.arxiv_2405_00429.IsExtremeMatching`,
  `Papers.arxiv_2405_00429.exists_extremeMatching_phase_seq`,
  `Papers.arxiv_2405_00429.exists_initial_extreme_matching`.

## Source correspondence

`preliminaries.tex` (`lines 24-28`) and
`running.tex` (`lines 22-25`, Subsection 6.1) (`arXiv:2405.00429v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph Graph Finset
open scoped Graph

/-! ### Vertex-Splitting Substitute Graph $\hat{G}$, Berge Correspondence, and $M_0$ -/

section SubstituteGraph

variable {γ δ : Type*}

/-- Every edge `e` in `H.incidentEdges {x}` is incident to `x`. -/
theorem inc_of_mem_incidentEdges {H : Graph γ δ} [Fintype H.edgeSet] {e : E(H)} {x : V(H)}
    (he : e ∈ H.incidentEdges {x}) : H.Inc e.1 x.1 := by
  simpa [Graph.mem_incidentEdges] using he

/-- Vertex type of the vertex-splitting substitute multigraph `\hat{H}`: external incidences
`external x e hinc` and `H.incidenceCount x.1 - bStar x` internal vertices `internal x k`. -/
inductive SubstituteVert (H : Graph γ δ) (bStar : V(H) → ℕ) : Type _ where
  /-- External vertex of the substitute of `x : V(H)` associated with incident edge `e : E(H)`. -/
  | external (x : V(H)) (e : E(H)) (hinc : H.Inc e.1 x.1)
  /-- The `k`-th internal vertex of the substitute of `x : V(H)`. -/
  | internal (x : V(H)) (k : Fin (H.incidenceCount x.1 - bStar x))

/-- Canonical equivalence decomposing `SubstituteVert H bStar` into external and internal
vertices. -/
def SubstituteVert.equivSum (H : Graph γ δ) (bStar : V(H) → ℕ) :
    SubstituteVert H bStar ≃ (Σ x : V(H), {e : E(H) // H.Inc e.1 x.1}) ⊕
      (Σ x : V(H), Fin (H.incidenceCount x.1 - bStar x)) where
  toFun | .external x e hinc => .inl ⟨x, ⟨e, hinc⟩⟩ | .internal x k => .inr ⟨x, k⟩
  invFun | .inl ⟨x, ⟨e, hinc⟩⟩ => .external x e hinc | .inr ⟨x, k⟩ => .internal x k
  left_inv z := by cases z <;> rfl
  right_inv y := by rcases y with ⟨_, ⟨_, _⟩⟩ | ⟨_, _⟩ <;> rfl

/-- Evaluation of `SubstituteVert.equivSum` on `.external x e hinc`. -/
@[simp] theorem SubstituteVert.equivSum_external (H : Graph γ δ) (bStar : V(H) → ℕ)
    (x : V(H)) (e : E(H)) (hinc : H.Inc e.1 x.1) :
    SubstituteVert.equivSum H bStar (.external x e hinc) = .inl ⟨x, ⟨e, hinc⟩⟩ := by
  unfold SubstituteVert.equivSum; rfl

/-- Evaluation of `SubstituteVert.equivSum` on `.internal x k`. -/
@[simp] theorem SubstituteVert.equivSum_internal (H : Graph γ δ) (bStar : V(H) → ℕ)
    (x : V(H)) (k : Fin (H.incidenceCount x.1 - bStar x)) :
    SubstituteVert.equivSum H bStar (.internal x k) = .inr ⟨x, k⟩ := by
  unfold SubstituteVert.equivSum; rfl

/-- Inverse evaluation of `SubstituteVert.equivSum` on `.inl p`. -/
@[simp] theorem SubstituteVert.equivSum_symm_inl (H : Graph γ δ) (bStar : V(H) → ℕ)
    (p : Σ x : V(H), {e : E(H) // H.Inc e.1 x.1}) :
    (SubstituteVert.equivSum H bStar).symm (.inl p) = .external p.1 p.2.1 p.2.2 := by
  unfold SubstituteVert.equivSum; rfl

/-- Inverse evaluation of `SubstituteVert.equivSum` on `.inr p`. -/
@[simp] theorem SubstituteVert.equivSum_symm_inr (H : Graph γ δ) (bStar : V(H) → ℕ)
    (p : Σ x : V(H), Fin (H.incidenceCount x.1 - bStar x)) :
    (SubstituteVert.equivSum H bStar).symm (.inr p) = .internal p.1 p.2 := by
  unfold SubstituteVert.equivSum; rfl

/-- Decidable equality on `SubstituteVert H bStar`. -/
noncomputable instance instDecidableEqSubstituteVert {H : Graph γ δ} {bStar : V(H) → ℕ} :
    DecidableEq (SubstituteVert H bStar) := Classical.typeDecidableEq _

/-- Finiteness of `SubstituteVert H bStar` when `V(H)` and `E(H)` are finite. -/
noncomputable instance instFintypeSubstituteVert {H : Graph γ δ} {bStar : V(H) → ℕ}
    [Fintype V(H)] [Fintype H.edgeSet] : Fintype (SubstituteVert H bStar) := by
  classical exact Fintype.ofEquiv _ (SubstituteVert.equivSum H bStar).symm

/-- Edge type of the vertex-splitting substitute multigraph `\hat{H}`: `origEdge e` per `e : E(H)`
and complete bipartite substitute edges `subEdge x e hinc k`. -/
inductive SubstituteEdge (H : Graph γ δ) (bStar : V(H) → ℕ) : Type _ where
  /-- Edge corresponding to `e : E(H)` linking its two endpoint external vertices. -/
  | origEdge (e : E(H))
  /-- Substitute edge joining `external x e hinc` and `internal x k` in the substitute of `x`. -/
  | subEdge (x : V(H)) (e : E(H)) (hinc : H.Inc e.1 x.1)
      (k : Fin (H.incidenceCount x.1 - bStar x))

/-- Canonical equivalence decomposing `SubstituteEdge H bStar` into original and substitute
edges. -/
def SubstituteEdge.equivSum (H : Graph γ δ) (bStar : V(H) → ℕ) :
    SubstituteEdge H bStar ≃ E(H) ⊕
      (Σ x : V(H), {e : E(H) // H.Inc e.1 x.1} × Fin (H.incidenceCount x.1 - bStar x)) where
  toFun | .origEdge e => .inl e | .subEdge x e hinc k => .inr ⟨x, ⟨e, hinc⟩, k⟩
  invFun | .inl e => .origEdge e | .inr ⟨x, ⟨e, hinc⟩, k⟩ => .subEdge x e hinc k
  left_inv f := by cases f <;> rfl
  right_inv y := by rcases y with _ | ⟨_, ⟨_, _⟩, _⟩ <;> rfl

/-- Evaluation of `SubstituteEdge.equivSum` on `.origEdge e`. -/
@[simp] theorem SubstituteEdge.equivSum_origEdge (H : Graph γ δ) (bStar : V(H) → ℕ)
    (e : E(H)) :
    SubstituteEdge.equivSum H bStar (.origEdge e) = .inl e := by
  unfold SubstituteEdge.equivSum; rfl

/-- Evaluation of `SubstituteEdge.equivSum` on `.subEdge x e hinc k`. -/
@[simp] theorem SubstituteEdge.equivSum_subEdge (H : Graph γ δ) (bStar : V(H) → ℕ)
    (x : V(H)) (e : E(H)) (hinc : H.Inc e.1 x.1) (k : Fin (H.incidenceCount x.1 - bStar x)) :
    SubstituteEdge.equivSum H bStar (.subEdge x e hinc k) = .inr ⟨x, ⟨e, hinc⟩, k⟩ := by
  unfold SubstituteEdge.equivSum; rfl

/-- Inverse evaluation of `SubstituteEdge.equivSum` on `.inl e`. -/
@[simp] theorem SubstituteEdge.equivSum_symm_inl (H : Graph γ δ) (bStar : V(H) → ℕ)
    (e : E(H)) :
    (SubstituteEdge.equivSum H bStar).symm (.inl e) = .origEdge e := by
  unfold SubstituteEdge.equivSum; rfl

/-- Inverse evaluation of `SubstituteEdge.equivSum` on `.inr p`. -/
@[simp] theorem SubstituteEdge.equivSum_symm_inr (H : Graph γ δ) (bStar : V(H) → ℕ)
    (p : Σ x : V(H), {e : E(H) // H.Inc e.1 x.1} × Fin (H.incidenceCount x.1 - bStar x)) :
    (SubstituteEdge.equivSum H bStar).symm (.inr p) = .subEdge p.1 p.2.1.1 p.2.1.2 p.2.2 := by
  unfold SubstituteEdge.equivSum; rfl

/-- Decidable equality on `SubstituteEdge H bStar`. -/
noncomputable instance instDecidableEqSubstituteEdge {H : Graph γ δ} {bStar : V(H) → ℕ} :
    DecidableEq (SubstituteEdge H bStar) := Classical.typeDecidableEq _

/-- Finiteness of `SubstituteEdge H bStar` when `V(H)` and `E(H)` are finite. -/
noncomputable instance instFintypeSubstituteEdge {H : Graph γ δ} {bStar : V(H) → ℕ}
    [Fintype V(H)] [Fintype H.edgeSet] : Fintype (SubstituteEdge H bStar) := by
  classical exact Fintype.ofEquiv _ (SubstituteEdge.equivSum H bStar).symm

/-- The vertex-splitting substitute multigraph `\hat{H}` splitting every `x : V(H)` into a
complete bipartite substitute between its external incidences and its `d(x) - bStar x` internal
vertices. -/
@[expose] def substituteGraph (H : Graph γ δ) (bStar : V(H) → ℕ) :
    Graph (SubstituteVert H bStar) (SubstituteEdge H bStar) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink f z₁ z₂ := match f with
    | .origEdge e =>
        ∃ (x y : V(H)) (hl : H.IsLink e.1 x.1 y.1),
          z₁ = .external x e hl.inc_left ∧ z₂ = .external y e hl.inc_right
    | .subEdge x e hinc k =>
        (z₁ = .external x e hinc ∧ z₂ = .internal x k) ∨
          (z₁ = .internal x k ∧ z₂ = .external x e hinc)
  isLink_symm f _ := ⟨fun _ _ h ↦ by
    cases f with
    | origEdge _ => obtain ⟨x, y, hl, rfl, rfl⟩ := h; exact ⟨y, x, hl.symm, rfl, rfl⟩
    | subEdge _ _ _ _ =>
      exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink f _ _ _ _ h1 h2 := by
    cases f with
    | origEdge _ =>
      obtain ⟨x₁, _, hl₁, rfl, rfl⟩ := h1; obtain ⟨x₂, y₂, hl₂, rfl, rfl⟩ := h2
      refine (hl₁.left_eq_or_eq hl₂).elim (fun h ↦ Or.inl ?_) (fun h ↦ Or.inr ?_)
      · have hx : x₁ = x₂ := Subtype.ext h; subst hx; rfl
      · have hx : x₁ = y₂ := Subtype.ext h; subst hx; rfl
    | subEdge _ _ _ _ =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink f := ⟨fun _ ↦ by
    cases f with
    | origEdge e =>
      obtain ⟨u, w, hl⟩ := H.exists_isLink_of_mem_edgeSet e.2
      exact ⟨_, _, ⟨u, hl.left_mem⟩, ⟨w, hl.right_mem⟩, hl, rfl, rfl⟩
    | subEdge x e hinc k => exact ⟨.external x e hinc, .internal x k, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ f⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Vertex subtype constructor for `substituteGraph H bStar`. -/
abbrev subVertMk {H : Graph γ δ} {bStar : V(H) → ℕ} (z : SubstituteVert H bStar) :
    V(substituteGraph H bStar) := ⟨z, Set.mem_univ z⟩

/-- Edge subtype constructor for `substituteGraph H bStar`. -/
abbrev subEdgeMk {H : Graph γ δ} {bStar : V(H) → ℕ} (f : SubstituteEdge H bStar) :
    E(substituteGraph H bStar) := ⟨f, Set.mem_univ f⟩

section SubstituteAPI

variable {H : Graph γ δ} {bStar : V(H) → ℕ}

/-- Vertex set of `substituteGraph H bStar`. -/
@[simp] theorem vertexSet_substituteGraph : V(substituteGraph H bStar) = Set.univ := rfl
/-- Edge set of `substituteGraph H bStar`. -/
@[simp] theorem edgeSet_substituteGraph : E(substituteGraph H bStar) = Set.univ := rfl

/-- Finiteness of `V(substituteGraph H bStar)` when `V(H)` and `E(H)` are finite. -/
noncomputable instance instFintypeSubstituteGraphVert [Fintype V(H)] [Fintype H.edgeSet] :
    Fintype V(substituteGraph H bStar) :=
  Fintype.ofEquiv (SubstituteVert H bStar) (Equiv.Set.univ _).symm

/-- Finiteness of `E(substituteGraph H bStar)` when `V(H)` and `E(H)` are finite. -/
noncomputable instance instFintypeSubstituteGraphEdge [Fintype V(H)] [Fintype H.edgeSet] :
    Fintype E(substituteGraph H bStar) :=
  Fintype.ofEquiv (SubstituteEdge H bStar) (Equiv.Set.univ _).symm

/-- `substituteGraph H bStar` is loopless whenever `H` is loopless. -/
instance instLooplessSubstituteGraph [H.Loopless] : (substituteGraph H bStar).Loopless where
  not_isLoopAt f _ h := by
    cases f with
    | origEdge _ => obtain ⟨_, _, hl, rfl, heq⟩ := h; cases heq; exact hl.ne rfl
    | subEdge _ _ _ _ => rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.symm.trans h2

/-- Link characterization for `origEdge e` in `substituteGraph H bStar`. -/
@[simp] theorem substituteGraph_isLink_origEdge (e : E(H)) (z₁ z₂ : SubstituteVert H bStar) :
    (substituteGraph H bStar).IsLink (.origEdge e) z₁ z₂ ↔
      ∃ (x y : V(H)) (hl : H.IsLink e.1 x.1 y.1),
        z₁ = .external x e hl.inc_left ∧ z₂ = .external y e hl.inc_right := Iff.rfl

/-- Link characterization for `subEdge x e hinc k` in `substituteGraph H bStar`. -/
@[simp] theorem substituteGraph_isLink_subEdge (x : V(H)) (e : E(H)) (hinc : H.Inc e.1 x.1)
    (k : Fin (H.incidenceCount x.1 - bStar x)) (z₁ z₂ : SubstituteVert H bStar) :
    (substituteGraph H bStar).IsLink (.subEdge x e hinc k) z₁ z₂ ↔
      (z₁ = .external x e hinc ∧ z₂ = .internal x k) ∨
        (z₁ = .internal x k ∧ z₂ = .external x e hinc) := Iff.rfl

/-- Incidence of `origEdge e` on `external x e' hinc`. -/
@[simp] theorem substituteGraph_inc_origEdge_external (e e' : E(H)) (x : V(H))
    (hinc : H.Inc e'.1 x.1) :
    (substituteGraph H bStar).Inc (.origEdge e) (.external x e' hinc) ↔ e' = e := by
  refine ⟨fun ⟨_, _, _, _, h1, _⟩ ↦ by cases h1; rfl, fun he ↦ ?_⟩
  subst he; obtain ⟨w, hl⟩ := hinc
  exact ⟨.external ⟨w, hl.right_mem⟩ e' hl.inc_right, x, ⟨w, hl.right_mem⟩, hl, rfl, rfl⟩

/-- `origEdge e` is never incident to `internal x k`. -/
@[simp] theorem substituteGraph_not_inc_origEdge_internal (e : E(H)) (x : V(H))
    (k : Fin (H.incidenceCount x.1 - bStar x)) :
    ¬ (substituteGraph H bStar).Inc (.origEdge e) (.internal x k) :=
  fun ⟨_, _, _, _, h, _⟩ ↦ by cases h

/-- Incidence of `subEdge x e hinc k` on `external x' e' hinc'`. -/
@[simp] theorem substituteGraph_inc_subEdge_external (x x' : V(H)) (e e' : E(H))
    (hinc : H.Inc e.1 x.1) (hinc' : H.Inc e'.1 x'.1)
    (k : Fin (H.incidenceCount x.1 - bStar x)) :
    (substituteGraph H bStar).Inc (.subEdge x e hinc k) (.external x' e' hinc') ↔
      x' = x ∧ e' = e := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hx, he⟩ ↦ by subst hx; subst he; exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩⟩
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1; exact ⟨rfl, rfl⟩

/-- Incidence of `subEdge x e hinc k` on `internal x' k'`. -/
@[simp] theorem substituteGraph_inc_subEdge_internal (x x' : V(H)) (e : E(H))
    (hinc : H.Inc e.1 x.1) (k : Fin (H.incidenceCount x.1 - bStar x))
    (k' : Fin (H.incidenceCount x'.1 - bStar x')) :
    (substituteGraph H bStar).Inc (.subEdge x e hinc k) (.internal x' k') ↔
      ∃ hx : x' = x, hx ▸ k' = k := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hx, hk⟩ ↦ ?_⟩
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1; exact ⟨rfl, rfl⟩
  · obtain rfl := hx.symm; obtain rfl := hk.symm; exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩

/-- Exact vertex cardinality of `substituteGraph H bStar`. -/
theorem substituteGraph_card_verts [Fintype V(H)] [Fintype H.edgeSet] :
    Fintype.card V(substituteGraph H bStar) =
      ∑ x : V(H), H.incidenceCount x.1 + ∑ x : V(H), (H.incidenceCount x.1 - bStar x) := by
  classical
  let eqv : V(substituteGraph H bStar) ≃
      (Σ x : V(H), {e : E(H) // H.Inc e.1 x.1}) ⊕
        (Σ x : V(H), Fin (H.incidenceCount x.1 - bStar x)) :=
    (Equiv.Set.univ (SubstituteVert H bStar)).trans (SubstituteVert.equivSum H bStar)
  rw [Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    (Finset.sum_congr rfl fun _ _ ↦ Fintype.card_fin _)
  have heqv : {e : E(H) // H.Inc e.1 x.1} ≃ {e : E(H) // e ∈ H.incidentEdges {x}} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [Graph.mem_incidentEdges]
  rw [Fintype.card_congr heqv, Fintype.card_coe, H.card_incidentEdges_singleton]

end SubstituteAPI

/-- An external vertex of `substituteGraph (addedPathGraph G' l b) bStar` is proper if its
corresponding edge in `addedPathGraph G' l b` is not an outermost edge of an added path. -/
def IsProperExternal {α β : Type*} {G' : Graph α β} {l b : V(G') → ℕ}
    {bStar : V(addedPathGraph G' l b) → ℕ}
    (z : V(substituteGraph (addedPathGraph G' l b) bStar)) : Prop :=
  match z.1 with
  | .external _ ⟨.origCopy _ _, _⟩ _ | .external _ ⟨.middle _ _, _⟩ _ => True
  | .external _ ⟨.outer _ _ _, _⟩ _ | .internal _ _ => False

/-- Definitional unfolding of `IsProperExternal`. -/
theorem isProperExternal_def {α β : Type*} {G' : Graph α β} {l b : V(G') → ℕ}
    {bStar : V(addedPathGraph G' l b) → ℕ}
    (z : V(substituteGraph (addedPathGraph G' l b) bStar)) :
    IsProperExternal z =
      (match z.1 with
      | .external _ ⟨.origCopy _ _, _⟩ _ | .external _ ⟨.middle _ _, _⟩ _ => True
      | .external _ ⟨.outer _ _ _, _⟩ _ | .internal _ _ => False) := by
  unfold IsProperExternal; rfl

/-- An external vertex associated with an `origCopy` edge is proper. -/
@[simp] theorem isProperExternal_external_origCopy {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b)) (i : Bool) (e : E(G'))
    (he : AddedPathEdge.origCopy i e ∈ E(addedPathGraph G' l b))
    (hinc : (addedPathGraph G' l b).Inc (.origCopy i e) x.1)
    (hz : SubstituteVert.external x ⟨.origCopy i e, he⟩ hinc ∈
      V(substituteGraph (addedPathGraph G' l b) bStar)) :
    IsProperExternal (bStar := bStar) ⟨.external x ⟨.origCopy i e, he⟩ hinc, hz⟩ := by
  unfold IsProperExternal; trivial

/-- An external vertex associated with a `middle` edge is proper. -/
@[simp] theorem isProperExternal_external_middle {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b)) (v : V(G')) (j : Fin (b v - l v))
    (he : AddedPathEdge.middle v j ∈ E(addedPathGraph G' l b))
    (hinc : (addedPathGraph G' l b).Inc (.middle v j) x.1)
    (hz : SubstituteVert.external x ⟨.middle v j, he⟩ hinc ∈
      V(substituteGraph (addedPathGraph G' l b) bStar)) :
    IsProperExternal (bStar := bStar) ⟨.external x ⟨.middle v j, he⟩ hinc, hz⟩ := by
  unfold IsProperExternal; trivial

/-- An external vertex associated with an `outer` edge is not proper. -/
@[simp] theorem isProperExternal_external_outer {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b)) (i : Bool) (v : V(G')) (j : Fin (b v - l v))
    (he : AddedPathEdge.outer i v j ∈ E(addedPathGraph G' l b))
    (hinc : (addedPathGraph G' l b).Inc (.outer i v j) x.1)
    (hz : SubstituteVert.external x ⟨.outer i v j, he⟩ hinc ∈
      V(substituteGraph (addedPathGraph G' l b) bStar)) :
    ¬ IsProperExternal (bStar := bStar) ⟨.external x ⟨.outer i v j, he⟩ hinc, hz⟩ := by
  unfold IsProperExternal; exact id

/-- An internal vertex is not proper. -/
@[simp] theorem isProperExternal_internal {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b))
    (k : Fin ((addedPathGraph G' l b).incidenceCount x.1 - bStar x))
    (hz : SubstituteVert.internal x k ∈ V(substituteGraph (addedPathGraph G' l b) bStar)) :
    ¬ IsProperExternal (bStar := bStar) ⟨.internal x k, hz⟩ := by
  unfold IsProperExternal; exact id

/-- An external vertex of `substituteGraph (addedPathGraph G' l b) bStar` is improper if its
corresponding edge in `addedPathGraph G' l b` is an outermost edge of an added path. -/
def IsImproperExternal {α β : Type*} {G' : Graph α β} {l b : V(G') → ℕ}
    {bStar : V(addedPathGraph G' l b) → ℕ}
    (z : V(substituteGraph (addedPathGraph G' l b) bStar)) : Prop :=
  match z.1 with | .external _ ⟨.outer _ _ _, _⟩ _ => True | _ => False

/-- Definitional unfolding of `IsImproperExternal`. -/
theorem isImproperExternal_def {α β : Type*} {G' : Graph α β} {l b : V(G') → ℕ}
    {bStar : V(addedPathGraph G' l b) → ℕ}
    (z : V(substituteGraph (addedPathGraph G' l b) bStar)) :
    IsImproperExternal z =
      (match z.1 with | .external _ ⟨.outer _ _ _, _⟩ _ => True | _ => False) := by
  unfold IsImproperExternal; rfl

/-- An external vertex associated with an `outer` edge is improper. -/
@[simp] theorem isImproperExternal_external_outer {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b)) (i : Bool) (v : V(G')) (j : Fin (b v - l v))
    (he : AddedPathEdge.outer i v j ∈ E(addedPathGraph G' l b))
    (hinc : (addedPathGraph G' l b).Inc (.outer i v j) x.1)
    (hz : SubstituteVert.external x ⟨.outer i v j, he⟩ hinc ∈
      V(substituteGraph (addedPathGraph G' l b) bStar)) :
    IsImproperExternal (bStar := bStar) ⟨.external x ⟨.outer i v j, he⟩ hinc, hz⟩ := by
  unfold IsImproperExternal; trivial

/-- An external vertex associated with an `origCopy` edge is not improper. -/
@[simp] theorem isImproperExternal_external_origCopy {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b)) (i : Bool) (e : E(G'))
    (he : AddedPathEdge.origCopy i e ∈ E(addedPathGraph G' l b))
    (hinc : (addedPathGraph G' l b).Inc (.origCopy i e) x.1)
    (hz : SubstituteVert.external x ⟨.origCopy i e, he⟩ hinc ∈
      V(substituteGraph (addedPathGraph G' l b) bStar)) :
    ¬ IsImproperExternal (bStar := bStar) ⟨.external x ⟨.origCopy i e, he⟩ hinc, hz⟩ := by
  unfold IsImproperExternal; exact id

/-- An external vertex associated with a `middle` edge is not improper. -/
@[simp] theorem isImproperExternal_external_middle {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b)) (v : V(G')) (j : Fin (b v - l v))
    (he : AddedPathEdge.middle v j ∈ E(addedPathGraph G' l b))
    (hinc : (addedPathGraph G' l b).Inc (.middle v j) x.1)
    (hz : SubstituteVert.external x ⟨.middle v j, he⟩ hinc ∈
      V(substituteGraph (addedPathGraph G' l b) bStar)) :
    ¬ IsImproperExternal (bStar := bStar) ⟨.external x ⟨.middle v j, he⟩ hinc, hz⟩ := by
  unfold IsImproperExternal; exact id

/-- An internal vertex is not improper. -/
@[simp] theorem isImproperExternal_internal {α β : Type*} {G' : Graph α β}
    {l b : V(G') → ℕ} {bStar : V(addedPathGraph G' l b) → ℕ}
    (x : V(addedPathGraph G' l b))
    (k : Fin ((addedPathGraph G' l b).incidenceCount x.1 - bStar x))
    (hz : SubstituteVert.internal x k ∈ V(substituteGraph (addedPathGraph G' l b) bStar)) :
    ¬ IsImproperExternal (bStar := bStar) ⟨.internal x k, hz⟩ := by
  unfold IsImproperExternal; exact id

/-- Edge weight function `\hat{w}` on `substituteGraph H bStar`: `wStar e` on `.origEdge e` and
`2 * W` on every substitute edge `.subEdge`. -/
def substituteWeight (H : Graph γ δ) (bStar : V(H) → ℕ) (wStar : E(H) → ℝ) (W : ℝ)
    (f : E(substituteGraph H bStar)) : ℝ :=
  match f.1 with | .origEdge e => wStar e | .subEdge _ _ _ _ => 2 * W

/-- Definitional unfolding of `substituteWeight`. -/
theorem substituteWeight_def (H : Graph γ δ) (bStar : V(H) → ℕ) (wStar : E(H) → ℝ) (W : ℝ)
    (f : E(substituteGraph H bStar)) :
    substituteWeight H bStar wStar W f =
      (match f.1 with | .origEdge e => wStar e | .subEdge _ _ _ _ => 2 * W) := by
  unfold substituteWeight; rfl

/-- Evaluation of `substituteWeight` on `.origEdge e`. -/
@[simp] theorem substituteWeight_origEdge {H : Graph γ δ} (bStar : V(H) → ℕ)
    (wStar : E(H) → ℝ) (W : ℝ) (e : E(H)) :
    substituteWeight H bStar wStar W (subEdgeMk (.origEdge e)) = wStar e := by
  unfold substituteWeight; rfl

/-- Evaluation of `substituteWeight` on `.subEdge x e hinc k`. -/
@[simp] theorem substituteWeight_subEdge {H : Graph γ δ} (bStar : V(H) → ℕ)
    (wStar : E(H) → ℝ) (W : ℝ) (x : V(H)) (e : E(H)) (hinc : H.Inc e.1 x.1)
    (k : Fin (H.incidenceCount x.1 - bStar x)) :
    substituteWeight H bStar wStar W (subEdgeMk (.subEdge x e hinc k)) = 2 * W := by
  unfold substituteWeight; rfl

/-- Projection extracting `{e : E(H) | origEdge e ∈ M}` from
`M : Finset E(substituteGraph H bStar)`. -/
noncomputable def substituteProj (H : Graph γ δ) (bStar : V(H) → ℕ)
    (M : Finset E(substituteGraph H bStar)) : Finset E(H) := by
  classical
  exact M.biUnion fun f ↦ match f.1 with | .origEdge e => {e} | .subEdge _ _ _ _ => ∅

/-- Membership characterization for `substituteProj`. -/
@[simp] theorem mem_substituteProj {H : Graph γ δ} {bStar : V(H) → ℕ}
    {M : Finset E(substituteGraph H bStar)} {e : E(H)} :
    e ∈ substituteProj H bStar M ↔ subEdgeMk (.origEdge e) ∈ M := by
  classical
  rw [substituteProj]; simp only [Finset.mem_biUnion]
  refine ⟨fun ⟨⟨f, _⟩, hfM, hm⟩ ↦ ?_,
    fun hm ↦ ⟨subEdgeMk (.origEdge e), hm, Finset.mem_singleton_self e⟩⟩
  cases f with
  | origEdge _ => obtain rfl := Finset.mem_singleton.mp hm; exact hfM
  | subEdge _ _ _ _ => simp at hm

/-- Representation of `substituteProj` as a filtered subset of `Finset.univ` when `E(H)` is
finite. -/
theorem substituteProj_eq_filter {H : Graph γ δ} [Fintype H.edgeSet] (bStar : V(H) → ℕ)
    (M : Finset E(substituteGraph H bStar))
    [DecidablePred fun e : E(H) ↦ subEdgeMk (.origEdge e) ∈ M] :
    substituteProj H bStar M = Finset.univ.filter fun e ↦ subEdgeMk (.origEdge e) ∈ M := by
  ext e; simp [mem_substituteProj]

private def subEdgeEdge {H : Graph γ δ} {bStar : V(H) → ℕ} : SubstituteEdge H bStar → Option E(H)
  | .origEdge _ => none | .subEdge _ e _ _ => some e

private def subEdgeIdx {H : Graph γ δ} {bStar : V(H) → ℕ} : SubstituteEdge H bStar → ℕ
  | .origEdge _ => 0 | .subEdge _ _ _ k => k.1

/-- Incident-edge count of `M` at an external vertex `.external x e hinc` in
`substituteGraph H bStar`. -/
theorem edgeIncCard_substitute_external {H : Graph γ δ} {bStar : V(H) → ℕ}
    (M : Finset E(substituteGraph H bStar)) (x : V(H)) (e : E(H)) (hinc : H.Inc e.1 x.1)
    [DecidablePred (· ∈ M)] :
    (substituteGraph H bStar).edgeIncCard M (subVertMk (.external x e hinc)) =
      (if subEdgeMk (.origEdge e) ∈ M then 1 else 0) +
        (∑ k : Fin (H.incidenceCount x.1 - bStar x),
          if subEdgeMk (.subEdge x e hinc k) ∈ M then 1 else 0) := by
  classical
  let g : Option (Fin (H.incidenceCount x.1 - bStar x)) ↪ E(substituteGraph H bStar) :=
    ⟨fun o ↦ match o with
      | none => subEdgeMk (.origEdge e) | some k => subEdgeMk (.subEdge x e hinc k),
      fun a b h ↦ by
        rcases a with _ | a <;> rcases b with _ | b <;> cases Subtype.mk.inj h <;> rfl⟩
  rw [edgeIncCard_eq_sum_ite M (subVertMk (.external x e hinc)) g Finset.univ (fun ⟨f, _⟩ ↦ by
    cases f with
    | origEdge e' =>
      change (substituteGraph H bStar).Inc (.origEdge e') (.external x e hinc) ↔ _
      rw [substituteGraph_inc_origEdge_external]
      exact ⟨fun he ↦ ⟨none, Finset.mem_univ _, by subst he; rfl⟩,
        fun ⟨o, _, h⟩ ↦ by cases o <;> cases Subtype.mk.inj h; rfl⟩
    | subEdge x' e' hinc' k' =>
      change (substituteGraph H bStar).Inc (.subEdge x' e' hinc' k') (.external x e hinc) ↔ _
      rw [substituteGraph_inc_subEdge_external]
      refine ⟨fun ⟨hx, he⟩ ↦ ?_, fun ⟨o, _, h⟩ ↦ ?_⟩
      · subst hx; subst he; exact ⟨some k', Finset.mem_univ _, rfl⟩
      · cases o <;> cases Subtype.mk.inj h; exact ⟨rfl, rfl⟩)]
  rw [Fintype.sum_option]; rfl

/-- Incident-edge count of `M` at an internal vertex `.internal x k` in
`substituteGraph H bStar`. -/
theorem edgeIncCard_substitute_internal {H : Graph γ δ} [Fintype H.edgeSet]
    {bStar : V(H) → ℕ} (M : Finset E(substituteGraph H bStar)) (x : V(H))
    (k : Fin (H.incidenceCount x.1 - bStar x)) [DecidablePred (· ∈ M)] :
    (substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) =
      ∑ e ∈ (H.incidentEdges {x}).attach,
        if subEdgeMk (.subEdge x e.1 (inc_of_mem_incidentEdges e.2) k) ∈ M then 1 else 0 := by
  classical
  let g : {e // e ∈ H.incidentEdges {x}} ↪ E(substituteGraph H bStar) :=
    ⟨fun e ↦ subEdgeMk (.subEdge x e.1 (inc_of_mem_incidentEdges e.2) k),
      fun _ _ h ↦ Subtype.ext (Option.some.inj
        (congrArg (fun f : E(substituteGraph H bStar) ↦ subEdgeEdge f.1) h))⟩
  rw [edgeIncCard_eq_sum_ite M (subVertMk (.internal x k)) g (H.incidentEdges {x}).attach
    (fun ⟨f, _⟩ ↦ by
      cases f with
      | origEdge _ =>
        exact ⟨fun hi ↦ absurd hi (substituteGraph_not_inc_origEdge_internal _ _ _),
          fun ⟨_, _, h⟩ ↦ by cases Subtype.mk.inj h⟩
      | subEdge x' e' hinc' k' =>
        change (substituteGraph H bStar).Inc (.subEdge x' e' hinc' k') (.internal x k) ↔ _
        rw [substituteGraph_inc_subEdge_internal]
        exact ⟨fun ⟨hx, hk⟩ ↦ by
          subst hx; cases hk
          exact ⟨⟨e', by simpa [Graph.mem_incidentEdges] using hinc'⟩, Finset.mem_attach _ _, rfl⟩,
          fun ⟨_, _, h⟩ ↦ by cases Subtype.mk.inj h; exact ⟨rfl, rfl⟩⟩)]
  rfl

/-- Sum of incident-edge counts of `M` over all external vertices of `x : V(H)` equals the
incident-edge count of `substituteProj H bStar M` at `x` plus the sum of incident-edge counts over
all internal vertices of `x`. -/
theorem sum_edgeIncCard_substitute_external {H : Graph γ δ} [Fintype H.edgeSet]
    {bStar : V(H) → ℕ} (M : Finset E(substituteGraph H bStar)) (x : V(H)) :
    (∑ e ∈ (H.incidentEdges {x}).attach,
      (substituteGraph H bStar).edgeIncCard M
        (subVertMk (.external x e.1 (inc_of_mem_incidentEdges e.2)))) =
      H.edgeIncCard (substituteProj H bStar M) x +
        ∑ k : Fin (H.incidenceCount x.1 - bStar x),
          (substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) := by
  classical
  simp_rw [edgeIncCard_substitute_external, Finset.sum_add_distrib,
    edgeIncCard_substitute_internal]
  rw [Finset.sum_comm]; refine congrArg (· + _) ?_
  have hp : (substituteProj H bStar M).filter (fun e ↦ H.Inc e.1 x.1) =
      (H.incidentEdges {x}).filter (fun e ↦ e ∈ substituteProj H bStar M) := by
    ext e; simp [Graph.mem_incidentEdges, and_comm]
  rw [Graph.edgeIncCard_def, hp, Finset.card_filter, ← Finset.sum_attach (H.incidentEdges {x})]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mem_substituteProj]

/-- Weight decomposition of any edge subset `M` of `substituteGraph H bStar` into the weight of
`substituteProj H bStar M` in `H` plus `2 * W` times the total internal-vertex degree. -/
theorem edgeWeightSum_substitute_decomp {H : Graph γ δ} [Fintype V(H)] [Finite H.edgeSet]
    {bStar : V(H) → ℕ} (wStar : E(H) → ℝ) (W : ℝ) (M : Finset E(substituteGraph H bStar)) :
    (substituteGraph H bStar).edgeWeightSum (substituteWeight H bStar wStar W) M =
      H.edgeWeightSum wStar (substituteProj H bStar M) +
        2 * W * ∑ x : V(H), ∑ k : Fin (H.incidenceCount x.1 - bStar x),
          ((substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) : ℝ) := by
  classical
  let _ := Fintype.ofFinite H.edgeSet
  let eqv : E(substituteGraph H bStar) ≃ E(H) ⊕
      (Σ x : V(H), {e : E(H) // H.Inc e.1 x.1} × Fin (H.incidenceCount x.1 - bStar x)) :=
    (Equiv.Set.univ (SubstituteEdge H bStar)).trans (SubstituteEdge.equivSum H bStar)
  have hsum : ∑ f ∈ M, substituteWeight H bStar wStar W f =
      ∑ f : E(substituteGraph H bStar),
        if f ∈ M then substituteWeight H bStar wStar W f else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have heqv : (∑ f : E(substituteGraph H bStar),
        if f ∈ M then substituteWeight H bStar wStar W f else 0) =
      ∑ y, if eqv.symm y ∈ M then substituteWeight H bStar wStar W (eqv.symm y) else 0 :=
    Fintype.sum_equiv eqv _ _ fun _ ↦ by rw [Equiv.symm_apply_apply]
  rw [Graph.edgeWeightSum_def, hsum, heqv]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  have horig : (∑ e : E(H), if eqv.symm (.inl e) ∈ M
      then substituteWeight H bStar wStar W (eqv.symm (.inl e)) else 0) =
      H.edgeWeightSum wStar (substituteProj H bStar M) := by
    have hp := substituteProj_eq_filter bStar M
    rw [Graph.edgeWeightSum_def, hp, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by
      have hsub : eqv.symm (.inl e) = subEdgeMk (.origEdge e) := by simp [eqv]; rfl
      rw [hsub, substituteWeight_origEdge]
  rw [horig]; refine congrArg (H.edgeWeightSum wStar (substituteProj H bStar M) + ·) ?_
  have hsub (x : V(H)) :
      (∑ e : {e : E(H) // H.Inc e.1 x.1}, ∑ k : Fin (H.incidenceCount x.1 - bStar x),
        if eqv.symm (.inr ⟨x, e, k⟩) ∈ M
          then substituteWeight H bStar wStar W (eqv.symm (.inr ⟨x, e, k⟩)) else 0) =
      2 * W * ∑ k : Fin (H.incidenceCount x.1 - bStar x),
        ((substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [edgeIncCard_substitute_internal, Nat.cast_sum, Finset.mul_sum, ← Finset.univ_eq_attach]
    let eqvX : {e : E(H) // H.Inc e.1 x.1} ≃ {e : E(H) // e ∈ H.incidentEdges {x}} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [Graph.mem_incidentEdges]
    refine Fintype.sum_equiv eqvX _ _ fun e ↦ ?_
    have hsubE : eqv.symm (.inr ⟨x, e, k⟩) = subEdgeMk (.subEdge x e.1 e.2 k) := by
      simp [eqv]; rfl
    have hsubX : subEdgeMk (.subEdge x (eqvX e).1 (inc_of_mem_incidentEdges (eqvX e).2) k) =
        subEdgeMk (.subEdge x e.1 e.2 k) := rfl
    rw [hsubE, hsubX, substituteWeight_subEdge]
    split_ifs <;> simp
  simp_rw [hsub, ← Finset.mul_sum]

private noncomputable def pairSubEdges (H : Graph γ δ) [Fintype H.edgeSet] (bStar : V(H) → ℕ)
    (x : V(H)) (B : Finset E(H)) (hB_sub : B ⊆ H.incidentEdges {x})
    (hB_card : B.card = H.incidenceCount x.1 - bStar x) :
    Finset E(substituteGraph H bStar) := by
  classical
  let g : Fin (H.incidenceCount x.1 - bStar x) ≃ B :=
    (finCongr ((Fintype.card_coe B).trans hB_card).symm).trans (Fintype.equivFin B).symm
  exact Finset.univ.map ⟨fun k ↦ subEdgeMk (.subEdge x (g k).1
    (inc_of_mem_incidentEdges (hB_sub (g k).2)) k),
    fun _ _ h ↦ Fin.ext (congrArg (fun f : E(substituteGraph H bStar) ↦ subEdgeIdx f.1) h)⟩

private lemma pairSubEdges_props {H : Graph γ δ} [Fintype H.edgeSet] {bStar : V(H) → ℕ}
    (x : V(H)) (B : Finset E(H)) (hB_sub : B ⊆ H.incidentEdges {x})
    (hB_card : B.card = H.incidenceCount x.1 - bStar x) :
    let P := pairSubEdges H bStar x B hB_sub hB_card
    P.card = H.incidenceCount x.1 - bStar x ∧
    (∀ f ∈ P, ∃ (e : E(H)) (hinc : H.Inc e.1 x.1) (k : Fin (H.incidenceCount x.1 - bStar x)),
      e ∈ B ∧ f = subEdgeMk (.subEdge x e hinc k)) ∧
    (∀ (k₀ : Fin (H.incidenceCount x.1 - bStar x)),
      (substituteGraph H bStar).edgeIncCard P (subVertMk (.internal x k₀)) = 1) ∧
    (∀ (y : V(H)) (k₀ : Fin (H.incidenceCount y.1 - bStar y)), y ≠ x →
      (substituteGraph H bStar).edgeIncCard P (subVertMk (.internal y k₀)) = 0) ∧
    (∀ (e₀ : E(H)) (hinc₀ : H.Inc e₀.1 x.1), e₀ ∈ B →
      (substituteGraph H bStar).edgeIncCard P (subVertMk (.external x e₀ hinc₀)) = 1) ∧
    (∀ (y : V(H)) (e₀ : E(H)) (hinc₀ : H.Inc e₀.1 y.1), ¬ (y = x ∧ e₀ ∈ B) →
      (substituteGraph H bStar).edgeIncCard P (subVertMk (.external y e₀ hinc₀)) = 0) := by
  classical
  dsimp only [pairSubEdges]
  set g : Fin (H.incidenceCount x.1 - bStar x) ≃ B :=
    (finCongr ((Fintype.card_coe B).trans hB_card).symm).trans (Fintype.equivFin B).symm
  refine ⟨by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin],
    fun f hf ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hf; exact ⟨(g k).1, _, k, (g k).2, rfl⟩,
    fun k₀ ↦ ?_, fun y k₀ hy ↦ ?_, fun e₀ hinc₀ heB ↦ ?_, fun y e₀ hinc₀ hye ↦ ?_⟩
  · rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map]
    refine Finset.card_eq_one.mpr ⟨k₀, ?_⟩
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change (substituteGraph H bStar).Inc (.subEdge x (g k).1 _ k) (.internal x k₀) ↔ k = k₀
    rw [substituteGraph_inc_subEdge_internal]; simp [eq_comm]
  · rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hi
    change (substituteGraph H bStar).Inc (.subEdge x (g k).1 _ k) (.internal y k₀) at hi
    rw [substituteGraph_inc_subEdge_internal] at hi; exact hy hi.1
  · rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map]
    refine Finset.card_eq_one.mpr ⟨g.symm ⟨e₀, heB⟩, ?_⟩
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change (substituteGraph H bStar).Inc (.subEdge x (g k).1 _ k) (.external x e₀ hinc₀) ↔ _
    rw [substituteGraph_inc_subEdge_external]
    refine ⟨fun ⟨_, he⟩ ↦ ?_, fun hk ↦ ⟨rfl, by rw [hk, g.apply_symm_apply]⟩⟩
    exact g.eq_symm_apply.mpr (Subtype.ext he.symm)
  · rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hi
    change (substituteGraph H bStar).Inc (.subEdge x (g k).1 _ k) (.external y e₀ hinc₀) at hi
    rw [substituteGraph_inc_subEdge_external] at hi; exact hye ⟨hi.1, hi.2 ▸ (g k).2⟩

/-- Berge projection: any matching `M` of `substituteGraph H bStar` covering every internal vertex
projects via `substituteProj` to a `(0, bStar)`-matching of `H` with exact weight shift
`2 * W * ∑ x, (H.incidenceCount x.1 - bStar x)`; moreover, `M` is a perfect matching iff the
projection is a `(bStar, bStar)`-matching. -/
theorem substituteProj_matching_and_weight {H : Graph γ δ} [Fintype V(H)] [Finite H.edgeSet]
    {bStar : V(H) → ℕ} (hbStar : ∀ x : V(H), bStar x ≤ H.incidenceCount x.1)
    {M : Finset E(substituteGraph H bStar)}
    (hM : (substituteGraph H bStar).IsIntervalMatching 0 1 M)
    (hint : ∀ (x : V(H)) (k : Fin (H.incidenceCount x.1 - bStar x)),
      (substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) = 1)
    (wStar : E(H) → ℝ) (W : ℝ) :
    H.IsIntervalMatching 0 bStar (substituteProj H bStar M) ∧
    (substituteGraph H bStar).edgeWeightSum (substituteWeight H bStar wStar W) M =
      H.edgeWeightSum wStar (substituteProj H bStar M) +
        2 * W * ∑ x : V(H), ((H.incidenceCount x.1 - bStar x : ℕ) : ℝ) ∧
    ((substituteGraph H bStar).IsIntervalMatching 1 1 M ↔
      H.IsIntervalMatching bStar bStar (substituteProj H bStar M)) := by
  classical
  let _ := Fintype.ofFinite H.edgeSet
  rw [Graph.isIntervalMatching_def] at hM
  have hext (x : V(H)) := sum_edgeIncCard_substitute_external M x
  have hint_sum (x : V(H)) : (∑ k : Fin (H.incidenceCount x.1 - bStar x),
      (substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k))) =
      H.incidenceCount x.1 - bStar x := by simp_rw [hint x]; simp
  have hub_sum (x : V(H)) : (∑ e ∈ (H.incidentEdges {x}).attach,
      (substituteGraph H bStar).edgeIncCard M
        (subVertMk (.external x e.1 (inc_of_mem_incidentEdges e.2)))) ≤
      H.incidenceCount x.1 := by
    calc _ ≤ ∑ _ ∈ (H.incidentEdges {x}).attach, 1 := Finset.sum_le_sum fun _ _ ↦ (hM _).2
      _ = H.incidenceCount x.1 := by simp [H.card_incidentEdges_singleton]
  have hub (x : V(H)) : H.edgeIncCard (substituteProj H bStar M) x ≤ bStar x := by
    have := hext x; have := hint_sum x; have := hub_sum x; have := hbStar x; omega
  refine ⟨(Graph.isIntervalMatching_def _ _ _ _).mpr fun x ↦ ⟨Nat.zero_le _, hub x⟩, ?_, ?_⟩
  · rw [edgeWeightSum_substitute_decomp]; simp_rw [hint]; simp
  · constructor
    · intro h11
      rw [Graph.isIntervalMatching_def] at h11 ⊢
      intro x
      have hall : (∑ e ∈ (H.incidentEdges {x}).attach,
          (substituteGraph H bStar).edgeIncCard M
            (subVertMk (.external x e.1 (inc_of_mem_incidentEdges e.2)))) =
          H.incidenceCount x.1 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ le_antisymm (h11 _).2 (h11 _).1]
        simp [H.card_incidentEdges_singleton]
      have := hext x; have := hint_sum x; have := hbStar x; omega
    · intro hbb
      rw [Graph.isIntervalMatching_def] at hbb ⊢
      rintro ⟨z, hz⟩
      cases z with
      | internal x k => rw [hint x k]; exact ⟨le_rfl, le_rfl⟩
      | external x e₀ hinc₀ =>
        refine ⟨?_, (hM _).2⟩; simp only [Pi.one_apply]; by_contra hlt
        let eSub : {e // e ∈ H.incidentEdges {x}} :=
          ⟨e₀, by simpa [Graph.mem_incidentEdges] using hinc₀⟩
        have hz0 : (substituteGraph H bStar).edgeIncCard M
            (subVertMk (.external x e₀ hinc₀)) = 0 := by
          have := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt); exact this
        have he0 : (substituteGraph H bStar).edgeIncCard M
            (subVertMk (.external x eSub.1 (inc_of_mem_incidentEdges eSub.2))) = 0 := hz0
        have hlt_sum : (∑ e ∈ (H.incidentEdges {x}).attach,
            (substituteGraph H bStar).edgeIncCard M
              (subVertMk (.external x e.1 (inc_of_mem_incidentEdges e.2)))) <
            H.incidenceCount x.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ eSub), he0, zero_add]
          calc _ ≤ ∑ _ ∈ (H.incidentEdges {x}).attach.erase eSub, 1 :=
                Finset.sum_le_sum fun _ _ ↦ (hM _).2
            _ = ((H.incidentEdges {x}).attach.erase eSub).card := by simp
            _ < H.incidenceCount x.1 := by
              simpa [H.card_incidentEdges_singleton] using
                Finset.card_erase_lt_of_mem (Finset.mem_attach _ eSub)
        have := hext x; have := hint_sum x; have := (hbb x).1; omega

/-- Berge lifting: every `(0, bStar)`-matching `N` of `H` lifts to a `(0, 1)`-matching `M` of
`substituteGraph H bStar` covering every internal vertex with `substituteProj H bStar M = N`,
and lifting a `(bStar, bStar)`-matching produces a perfect matching of `substituteGraph H bStar`. -/
theorem exists_substituteLift_of_isIntervalMatching {H : Graph γ δ} [Fintype V(H)]
    [Finite H.edgeSet] {bStar : V(H) → ℕ} (hbStar : ∀ x : V(H), bStar x ≤ H.incidenceCount x.1)
    {N : Finset E(H)} (hN : H.IsIntervalMatching 0 bStar N) :
    ∃ M : Finset E(substituteGraph H bStar),
      (substituteGraph H bStar).IsIntervalMatching 0 1 M ∧
      (∀ (x : V(H)) (k : Fin (H.incidenceCount x.1 - bStar x)),
        (substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) = 1) ∧
      substituteProj H bStar M = N ∧
      M.card = N.card + ∑ x : V(H), (H.incidenceCount x.1 - bStar x) ∧
      (H.IsIntervalMatching bStar bStar N →
        (substituteGraph H bStar).IsIntervalMatching 1 1 M) := by
  classical
  let _ := Fintype.ofFinite H.edgeSet
  have hexB (x : V(H)) : ∃ B ⊆ H.incidentEdges {x} \ (N.filter fun e ↦ H.Inc e.1 x.1),
      B.card = H.incidenceCount x.1 - bStar x := by
    have hsub : (N.filter fun e ↦ H.Inc e.1 x.1) ⊆ H.incidentEdges {x} := fun e he ↦ by
      simpa [Graph.mem_incidentEdges] using (Finset.mem_filter.mp he).2
    have hcard : H.incidenceCount x.1 - bStar x ≤
        (H.incidentEdges {x} \ (N.filter fun e ↦ H.Inc e.1 x.1)).card := by
      rw [Finset.card_sdiff_of_subset hsub, H.card_incidentEdges_singleton, ← Graph.edgeIncCard_def]
      exact Nat.sub_le_sub_left ((Graph.isIntervalMatching_def _ _ _ _).mp hN x).2 _
    exact Finset.exists_subset_card_eq hcard
  choose B hB_sub hB_card using hexB
  have hB_inc (x : V(H)) : B x ⊆ H.incidentEdges {x} := (hB_sub x).trans Finset.sdiff_subset
  let origEmb : E(H) ↪ E(substituteGraph H bStar) :=
    ⟨fun e ↦ subEdgeMk (.origEdge e), fun _ _ h ↦ by cases Subtype.mk.inj h; rfl⟩
  let origPart := N.map origEmb
  let subPart (x : V(H)) := pairSubEdges H bStar x (B x) (hB_inc x) (hB_card x)
  have hdisjS : ((Finset.univ : Finset V(H)) : Set V(H)).PairwiseDisjoint subPart :=
    fun x₁ _ x₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, _, _, rfl⟩ := (pairSubEdges_props x₁ (B x₁) (hB_inc x₁) (hB_card x₁)).2.1 _ h1
      obtain ⟨_, _, _, _, hf⟩ := (pairSubEdges_props x₂ (B x₂) (hB_inc x₂) (hB_card x₂)).2.1 _ h2
      cases Subtype.mk.inj hf; exact hne rfl
  have hdisjO : Disjoint origPart (Finset.univ.biUnion subPart) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨_, _, _, _, hf⟩ := (pairSubEdges_props x (B x) (hB_inc x) (hB_card x)).2.1 _ hx
      cases Subtype.mk.inj hf
  let M := origPart ∪ Finset.univ.biUnion subPart
  have hint : ∀ (x : V(H)) (k : Fin (H.incidenceCount x.1 - bStar x)),
      (substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) = 1 := fun x k ↦ by
    rw [Graph.edgeIncCard_union_of_disjoint hdisjO, edgeIncCard_biUnion_of_disjoint hdisjS]
    have ho : (substituteGraph H bStar).edgeIncCard origPart (subVertMk (.internal x k)) = 0 := by
      rw [Graph.edgeIncCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ hf; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hf
      exact substituteGraph_not_inc_origEdge_internal _ _ _
    rw [ho, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      (pairSubEdges_props x (B x) (hB_inc x) (hB_card x)).2.2.1 k,
      Finset.sum_eq_zero fun y hy ↦ (pairSubEdges_props y (B y) (hB_inc y) (hB_card y)).2.2.2.1
        x k (Finset.mem_erase.mp hy).1.symm,
      add_zero]
  have hM01 : (substituteGraph H bStar).IsIntervalMatching 0 1 M := by
    rw [Graph.isIntervalMatching_def]
    rintro ⟨z, _⟩; refine ⟨Nat.zero_le _, ?_⟩
    cases z with
    | internal x k => rw [hint x k]; rfl
    | external x e₀ hinc₀ =>
      simp only [Pi.one_apply]
      rw [Graph.edgeIncCard_union_of_disjoint hdisjO, edgeIncCard_biUnion_of_disjoint hdisjS]
      have ho : (substituteGraph H bStar).edgeIncCard origPart
          (subVertMk (.external x e₀ hinc₀)) = if e₀ ∈ N then 1 else 0 := by
        rw [Graph.edgeIncCard_def, Finset.filter_map, Finset.card_map]
        change (N.filter fun e ↦ (substituteGraph H bStar).Inc
          (.origEdge e) (.external x e₀ hinc₀)).card = _
        simp_rw [substituteGraph_inc_origEdge_external]; split_ifs with heN
        · refine Finset.card_eq_one.mpr ⟨e₀, ?_⟩
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, he⟩ ↦ he.symm, fun he ↦ he.symm ▸ ⟨heN, rfl⟩⟩
        · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he h ↦
            heN (h ▸ he))
      have hs : (∑ y : V(H), (substituteGraph H bStar).edgeIncCard (subPart y)
          (subVertMk (.external x e₀ hinc₀))) = if e₀ ∈ B x then 1 else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          Finset.sum_eq_zero fun y hy ↦
            (pairSubEdges_props y (B y) (hB_inc y) (hB_card y)).2.2.2.2.2 x e₀ hinc₀
              fun h ↦ (Finset.mem_erase.mp hy).1 h.1.symm,
          add_zero]
        by_cases heB : e₀ ∈ B x
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd heB h]
          exact (pairSubEdges_props x (B x) (hB_inc x) (hB_card x)).2.2.2.2.1 e₀ hinc₀ heB
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heB]
          exact (pairSubEdges_props x (B x) (hB_inc x) (hB_card x)).2.2.2.2.2 x e₀ hinc₀
            fun h ↦ heB h.2
      rw [ho, hs]
      by_cases heB : e₀ ∈ B x
      · have hnotN : e₀ ∉ N := fun heN ↦
          (Finset.mem_sdiff.mp (hB_sub x heB)).2 (Finset.mem_filter.mpr ⟨heN, hinc₀⟩)
        simp [heB, hnotN]
      · split_ifs <;> omega
  have hproj : substituteProj H bStar M = N := by
    ext e; rw [mem_substituteProj]
    simp only [M, origPart, origEmb, Finset.mem_union, Finset.mem_map, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim (fun ⟨_, heN, h⟩ ↦ by cases Subtype.mk.inj h; exact heN)
      (fun ⟨x, hx⟩ ↦ ?_), fun heN ↦ Or.inl ⟨e, heN, rfl⟩⟩
    obtain ⟨_, _, _, _, hf⟩ := (pairSubEdges_props x (B x) (hB_inc x) (hB_card x)).2.1 _ hx
    cases Subtype.mk.inj hf
  have hcardM : M.card = N.card + ∑ x : V(H), (H.incidenceCount x.1 - bStar x) := by
    rw [Finset.card_union_of_disjoint hdisjO, Finset.card_map, Finset.card_biUnion hdisjS]
    exact congrArg (N.card + ·)
      (Finset.sum_congr rfl fun x _ ↦ (pairSubEdges_props x (B x) (hB_inc x) (hB_card x)).1)
  refine ⟨M, hM01, hint, hproj, hcardM, fun hbb ↦ ?_⟩
  rw [(substituteProj_matching_and_weight hbStar hM01 hint (fun _ ↦ 0) 0).2.2, hproj]; exact hbb

/-- Bidirectional optimality equivalence between maximum-weight perfect matchings of
`substituteGraph H bStar` and maximum-weight `(bStar, bStar)`-matchings of `H`. -/
theorem substitute_maxWeight_perfect_iff {H : Graph γ δ} [Finite V(H)] [Finite H.edgeSet]
    {bStar : V(H) → ℕ} (hbStar : ∀ x : V(H), bStar x ≤ H.incidenceCount x.1)
    (wStar : E(H) → ℝ) (W : ℝ) (M : Finset E(substituteGraph H bStar)) :
    ((substituteGraph H bStar).IsIntervalMatching 1 1 M ∧
      ∀ N : Finset E(substituteGraph H bStar),
        (substituteGraph H bStar).IsIntervalMatching 1 1 N →
        (substituteGraph H bStar).edgeWeightSum (substituteWeight H bStar wStar W) N ≤
          (substituteGraph H bStar).edgeWeightSum (substituteWeight H bStar wStar W) M) ↔
    ((substituteGraph H bStar).IsIntervalMatching 1 1 M ∧
      H.IsIntervalMatching bStar bStar (substituteProj H bStar M) ∧
      ∀ NStar : Finset E(H), H.IsIntervalMatching bStar bStar NStar →
        H.edgeWeightSum wStar NStar ≤
          H.edgeWeightSum wStar (substituteProj H bStar M)) := by
  let _ := Fintype.ofFinite V(H); let _ := Fintype.ofFinite H.edgeSet
  refine and_congr_right fun hM ↦ ?_
  have hMd := (Graph.isIntervalMatching_def _ _ _ _).mp hM
  have hintM : ∀ x k, (substituteGraph H bStar).edgeIncCard M (subVertMk (.internal x k)) = 1 :=
    fun _ _ ↦ le_antisymm (hMd _).2 (hMd _).1
  obtain ⟨_, hwM, hiffM⟩ := substituteProj_matching_and_weight hbStar
    ((Graph.isIntervalMatching_def _ _ _ _).mpr fun z ↦ ⟨Nat.zero_le _, (hMd z).2⟩) hintM wStar W
  refine ⟨fun hmax ↦ ⟨hiffM.mp hM, fun NStar hNStar ↦ ?_⟩, fun ⟨_, hmax⟩ N hN ↦ ?_⟩
  · have hNStard := (Graph.isIntervalMatching_def _ _ _ _).mp hNStar
    obtain ⟨N, hN01, hintN, hprojN, _, hperfN⟩ := exists_substituteLift_of_isIntervalMatching
      hbStar ((Graph.isIntervalMatching_def _ _ _ _).mpr fun x ↦ ⟨Nat.zero_le _, (hNStard x).2⟩)
    obtain ⟨_, hwN, _⟩ := substituteProj_matching_and_weight hbStar hN01 hintN wStar W
    have hle := hmax N (hperfN hNStar); rw [hwM, hwN, hprojN] at hle; linarith
  · have hNd := (Graph.isIntervalMatching_def _ _ _ _).mp hN
    have hintN : ∀ x k, (substituteGraph H bStar).edgeIncCard N (subVertMk (.internal x k)) = 1 :=
      fun _ _ ↦ le_antisymm (hNd _).2 (hNd _).1
    obtain ⟨_, hwN, hiffN⟩ := substituteProj_matching_and_weight hbStar
      ((Graph.isIntervalMatching_def _ _ _ _).mpr fun z ↦ ⟨Nat.zero_le _, (hNd z).2⟩) hintN wStar W
    have hle := hmax _ (hiffN.mp hN); rw [hwM, hwN]; linarith

/-- Finset of vertices of `K` unmatched in `M` (`K.edgeIncCard M z = 0`). -/
noncomputable def unmatchedVerts (K : Graph γ δ) [Fintype V(K)] (M : Finset E(K)) :
    Finset V(K) := by classical exact Finset.univ.filter fun z ↦ K.edgeIncCard M z = 0

/-- Definitional unfolding of `unmatchedVerts`. -/
theorem unmatchedVerts_def (K : Graph γ δ) [Fintype V(K)] (M : Finset E(K))
    [DecidablePred fun z : V(K) ↦ K.edgeIncCard M z = 0] :
    unmatchedVerts K M = Finset.univ.filter fun z ↦ K.edgeIncCard M z = 0 := by
  classical
  rw [unmatchedVerts]
  exact Finset.filter_congr_decidable Finset.univ _ _

/-- Number of vertices of `K` unmatched in `M`. -/
noncomputable def unmatchedCount (K : Graph γ δ) [Fintype V(K)] (M : Finset E(K)) : ℕ :=
  (unmatchedVerts K M).card

/-- Definitional unfolding of `unmatchedCount`. -/
theorem unmatchedCount_def (K : Graph γ δ) [Fintype V(K)] (M : Finset E(K)) :
    unmatchedCount K M = (unmatchedVerts K M).card := by
  unfold unmatchedCount; rfl

/-- Membership characterization for `unmatchedVerts`. -/
@[simp] theorem mem_unmatchedVerts {K : Graph γ δ} [Fintype V(K)] {M : Finset E(K)} {z : V(K)} :
    z ∈ unmatchedVerts K M ↔ K.edgeIncCard M z = 0 := by
  classical rw [unmatchedVerts]; simp

/-- For every `(0, 1)`-matching `M` of a finite loopless multigraph `K`,
`2 * M.card + unmatchedCount K M = Fintype.card V(K)`. -/
theorem two_mul_card_add_unmatchedCount {K : Graph γ δ} [Fintype V(K)] [K.Loopless]
    {M : Finset E(K)} (hM : K.IsIntervalMatching 0 1 M) :
    2 * M.card + unmatchedCount K M = Fintype.card V(K) := by
  classical
  rw [Graph.isIntervalMatching_def] at hM
  rw [← K.sum_edgeIncCard_eq_two_mul_card M, unmatchedCount_def]
  have hpart : (Finset.univ : Finset V(K)).card =
      (Finset.univ.filter fun z : V(K) ↦ K.edgeIncCard M z ≠ 0).card +
        (unmatchedVerts K M).card := by
    rw [unmatchedVerts_def, add_comm, Finset.card_filter_add_card_filter_not]
  have hsum : ∑ z : V(K), K.edgeIncCard M z =
      (Finset.univ.filter fun z : V(K) ↦ K.edgeIncCard M z ≠ 0).card := by
    rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun z hz ↦ (by
      have hne := (Finset.mem_filter.mp hz).2; have hle := (hM z).2
      simp only [Pi.one_apply] at hle; omega : K.edgeIncCard M z = 1)]
    simp
  rw [Finset.card_univ] at hpart; omega

/-- Twice the cardinality of any perfect matching of a finite loopless multigraph `K` equals
`Fintype.card V(K)`. -/
theorem two_mul_card_eq_card_verts_of_perfect {K : Graph γ δ} [Fintype V(K)] [K.Loopless]
    {M : Finset E(K)} (hM : K.IsIntervalMatching 1 1 M) :
    2 * M.card = Fintype.card V(K) := by
  rw [Graph.isIntervalMatching_def] at hM
  rw [← K.sum_edgeIncCard_eq_two_mul_card M]
  simp [fun z ↦ le_antisymm (hM z).2 (hM z).1]

/-- A matching `M` of `K` (`K.IsIntervalMatching 0 1 M`) is extreme with respect to `wHat` if it
has maximum `wHat`-weight among all matchings of `K` of cardinality `M.card`. -/
def IsExtremeMatching (K : Graph γ δ) (wHat : E(K) → ℝ) (M : Finset E(K)) : Prop :=
  K.IsIntervalMatching 0 1 M ∧
    ∀ N : Finset E(K), K.IsIntervalMatching 0 1 N → N.card = M.card →
      K.edgeWeightSum wHat N ≤ K.edgeWeightSum wHat M

/-- Definitional unfolding of `IsExtremeMatching`. -/
theorem isExtremeMatching_def (K : Graph γ δ) (wHat : E(K) → ℝ) (M : Finset E(K)) :
    IsExtremeMatching K wHat M =
      (K.IsIntervalMatching 0 1 M ∧
        ∀ N : Finset E(K), K.IsIntervalMatching 0 1 N → N.card = M.card →
          K.edgeWeightSum wHat N ≤ K.edgeWeightSum wHat M) := by
  unfold IsExtremeMatching; rfl

/-- Characterization of `IsExtremeMatching`. -/
@[simp, grind =]
theorem isExtremeMatching_iff (K : Graph γ δ) (wHat : E(K) → ℝ) (M : Finset E(K)) :
    IsExtremeMatching K wHat M ↔
      K.IsIntervalMatching 0 1 M ∧
        ∀ N : Finset E(K), K.IsIntervalMatching 0 1 N → N.card = M.card →
          K.edgeWeightSum wHat N ≤ K.edgeWeightSum wHat M := by
  unfold IsExtremeMatching; rfl

/-- Every global maximum-weight `(0, 1)`-matching of `K` is an extreme matching. -/
theorem isExtremeMatching_of_maxWeight {K : Graph γ δ} {wHat : E(K) → ℝ} {M : Finset E(K)}
    (hM : K.IsIntervalMatching 0 1 M)
    (hmax : ∀ N : Finset E(K), K.IsIntervalMatching 0 1 N →
      K.edgeWeightSum wHat N ≤ K.edgeWeightSum wHat M) :
    IsExtremeMatching K wHat M :=
  (isExtremeMatching_iff K wHat M).mpr ⟨hM, fun N hN _ ↦ hmax N hN⟩

/-- An extreme matching `M` of a finite loopless multigraph `K` satisfying
`2 * M.card = Fintype.card V(K)` is a maximum-weight perfect matching of `K`. -/
theorem isExtremeMatching_maxWeight_perfect_of_card {K : Graph γ δ} [Fintype V(K)] [K.Loopless]
    {wHat : E(K) → ℝ} {M : Finset E(K)} (hextr : IsExtremeMatching K wHat M)
    (hcard : 2 * M.card = Fintype.card V(K)) :
    K.IsIntervalMatching 1 1 M ∧
      ∀ N : Finset E(K), K.IsIntervalMatching 1 1 N →
        K.edgeWeightSum wHat N ≤ K.edgeWeightSum wHat M := by
  obtain ⟨hM01, hMmax⟩ := (isExtremeMatching_iff K wHat M).mp hextr
  have hunm : unmatchedCount K M = 0 := by have := two_mul_card_add_unmatchedCount hM01; omega
  have hperf : K.IsIntervalMatching 1 1 M := (Graph.isIntervalMatching_def _ _ _ _).mpr fun z ↦ by
    have hne : K.edgeIncCard M z ≠ 0 := fun hz0 ↦ by
      have : 0 < unmatchedCount K M := Finset.card_pos.mpr ⟨z, mem_unmatchedVerts.mpr hz0⟩; omega
    have hle := ((Graph.isIntervalMatching_def _ _ _ _).mp hM01 z).2
    simp only [Pi.one_apply] at hle ⊢; omega
  refine ⟨hperf, fun N hN ↦ hMmax N ((Graph.isIntervalMatching_def _ _ _ _).mpr fun z ↦
    ⟨Nat.zero_le _, ((Graph.isIntervalMatching_def _ _ _ _).mp hN z).2⟩) ?_⟩
  have := two_mul_card_eq_card_verts_of_perfect hN; omega

/-- Phase-by-phase extreme-matching augmentation sequence: given any extreme matching `M_init` of a
finite loopless multigraph `K` admitting a perfect matching `M_perf`, there exists a sequence of
`M_perf.card - M_init.card + 1` extreme matchings starting at `M_init`, augmenting size by `1` per
phase, and terminating at a maximum-weight perfect matching of `K`. -/
theorem exists_extremeMatching_phase_seq {K : Graph γ δ} [Fintype V(K)] [Finite K.edgeSet]
    [K.Loopless] (wHat : E(K) → ℝ) {M_perf : Finset E(K)}
    (hperf : K.IsIntervalMatching 1 1 M_perf) {M_init : Finset E(K)}
    (hinit : IsExtremeMatching K wHat M_init) :
    M_init.card ≤ M_perf.card ∧
    2 * (M_perf.card - M_init.card) = unmatchedCount K M_init ∧
    ∃ seq : Fin (M_perf.card - M_init.card + 1) → Finset E(K),
      seq ⟨0, Nat.succ_pos _⟩ = M_init ∧
      (∀ t, (seq t).card = M_init.card + t.1) ∧
      (∀ t, IsExtremeMatching K wHat (seq t)) ∧
      K.IsIntervalMatching 1 1 (seq ⟨M_perf.card - M_init.card, Nat.lt_succ_self _⟩) ∧
      (∀ N : Finset E(K), K.IsIntervalMatching 1 1 N →
        K.edgeWeightSum wHat N ≤
          K.edgeWeightSum wHat (seq ⟨M_perf.card - M_init.card, Nat.lt_succ_self _⟩)) := by
  classical
  let _ := Fintype.ofFinite K.edgeSet
  have h2S := two_mul_card_eq_card_verts_of_perfect hperf
  have hinit01 := ((isExtremeMatching_iff K wHat M_init).mp hinit).1
  have h2init := two_mul_card_add_unmatchedCount hinit01
  have hle : M_init.card ≤ M_perf.card := by omega
  have hex_k (k : ℕ) (hk : k ≤ M_perf.card) :
      ∃ M : Finset E(K), M.card = k ∧ IsExtremeMatching K wHat M := by
    obtain ⟨N₀, hN₀_sub, hN₀_card⟩ := Finset.exists_subset_card_eq hk
    let fam := (Finset.univ : Finset (Finset E(K))).filter
      fun N ↦ K.IsIntervalMatching 0 1 N ∧ N.card = k
    obtain ⟨M, hMfam, hMmax⟩ := Finset.exists_max_image fam (K.edgeWeightSum wHat)
      ⟨N₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Graph.isIntervalMatching_def _ _ _ _).mpr fun z ↦
          ⟨Nat.zero_le _, (K.edgeIncCard_mono hN₀_sub z).trans
            ((Graph.isIntervalMatching_def _ _ _ _).mp hperf z).2⟩, hN₀_card⟩⟩
    obtain ⟨_, hM01, hMcard⟩ := Finset.mem_filter.mp hMfam
    exact ⟨M, hMcard, (isExtremeMatching_iff K wHat M).mpr ⟨hM01, fun N hN hNc ↦
      hMmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN, hNc.trans hMcard⟩)⟩⟩
  choose chM hch_card hch_extr using fun t : Fin (M_perf.card - M_init.card + 1) ↦
    hex_k (M_init.card + t.1) (by omega)
  let seq : Fin (M_perf.card - M_init.card + 1) → Finset E(K) :=
    fun t ↦ if t.1 = 0 then M_init else chM t
  have hseq_card (t) : (seq t).card = M_init.card + t.1 := by
    dsimp only [seq]; split_ifs with ht <;> [omega; exact hch_card t]
  have hseq_extr (t) : IsExtremeMatching K wHat (seq t) := by
    dsimp only [seq]; split_ifs with ht <;> [exact hinit; exact hch_extr t]
  let tLast : Fin (M_perf.card - M_init.card + 1) := ⟨M_perf.card - M_init.card, Nat.lt_succ_self _⟩
  have hlast_card : 2 * (seq tLast).card = Fintype.card V(K) := by
    have hc := hseq_card tLast; change (seq tLast).card = M_init.card + tLast.1 at hc
    change _ = M_init.card + (M_perf.card - M_init.card) at hc; omega
  have hlast_perf := isExtremeMatching_maxWeight_perfect_of_card (hseq_extr tLast) hlast_card
  exact ⟨hle, by omega, seq, by simp [seq], hseq_card, hseq_extr, hlast_perf.1, hlast_perf.2⟩

/-- Total capacity sum `∑ x, addedPathCap G' l b x` over `V(addedPathGraph G' l b)`. -/
theorem addedPathCap_sum {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    (l b : V(G') → ℕ) :
    ∑ x : V(addedPathGraph G' l b), addedPathCap G' l b x =
      2 * ∑ v : V(G'), b v + 2 * ∑ v : V(G'), (b v - l v) := by
  let eqv0 : V(addedPathGraph G' l b) ≃ AddedPathVert G' l b :=
    ⟨Subtype.val, apVertMk, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let eqv : V(addedPathGraph G' l b) ≃
      (Bool × V(G')) ⊕ (Bool × Σ v : V(G'), Fin (b v - l v)) :=
    eqv0.trans (AddedPathVert.equivSum G' l b)
  have heqv : (∑ x : V(addedPathGraph G' l b), addedPathCap G' l b x) =
      ∑ y, addedPathCap G' l b (eqv.symm y) :=
    Fintype.sum_equiv eqv _ _ fun _ ↦ by rw [Equiv.symm_apply_apply]
  rw [heqv]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sigma]
  have hcp (i : Bool) : (∑ v : V(G'), addedPathCap G' l b (eqv.symm (.inl (i, v)))) =
      ∑ v : V(G'), b v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsub : eqv.symm (.inl (i, v)) = apVertMk (.copy i v) := by
      dsimp only [eqv]; rw [Equiv.symm_trans_apply, AddedPathVert.equivSum_symm_inl]; rfl
    rw [hsub, addedPathCap_copy]
  have hct (i : Bool) : (∑ v : V(G'), ∑ j : Fin (b v - l v),
      addedPathCap G' l b (eqv.symm (.inr (i, ⟨v, j⟩)))) = ∑ v : V(G'), (b v - l v) :=
    Finset.sum_congr rfl fun v _ ↦ by
      have : ∀ j : Fin (b v - l v),
          addedPathCap G' l b (eqv.symm (.inr (i, ⟨v, j⟩))) = 1 := fun j ↦ by
        have hsub : eqv.symm (.inr (i, ⟨v, j⟩)) = apVertMk (.central i v j) := by
          dsimp only [eqv]; rw [Equiv.symm_trans_apply, AddedPathVert.equivSum_symm_inr]; rfl
        rw [hsub, addedPathCap_central]
      simp_rw [this]; simp
  rw [hcp true, hcp false, hct true, hct false]; omega

/-- Upper capacity `addedPathCap G' l b` never exceeds vertex incidence count in
`addedPathGraph G' l b` whenever `b u ≤ G'.incidenceCount u.1` for all `u`. -/
theorem addedPathCap_le_incidenceCount {α β : Type*} (G' : Graph α β) [Finite V(G')]
    [Finite G'.edgeSet] (l b : V(G') → ℕ) (hb : ∀ u : V(G'), b u ≤ G'.incidenceCount u.1) :
    ∀ x : V(addedPathGraph G' l b),
      addedPathCap G' l b x ≤ (addedPathGraph G' l b).incidenceCount x.1 := by
  rintro ⟨x, hx⟩; cases x with
  | copy i u =>
    have hmk : (⟨.copy i u, hx⟩ : V(addedPathGraph G' l b)) = apVertMk (.copy i u) := rfl
    rw [hmk, addedPathCap_copy, addedPathGraph_incidenceCount_copy]
    exact (hb u).trans (Nat.le_add_right _ _)
  | central i u j =>
    have hmk : (⟨.central i u j, hx⟩ : V(addedPathGraph G' l b)) =
        apVertMk (.central i u j) := rfl
    rw [hmk, addedPathCap_central, addedPathGraph_incidenceCount_central]; omega

/-- Standard initial extreme matching `M_0` on `substituteGraph (addedPathGraph G' l b) b*`:
matching each internal vertex via one substitute edge of weight `2 * W` yields an extreme matching
leaving `2 * ∑ v, b v + 2 * ∑ v, (b v - l v)` unmatched vertices (`≤ 2 * ∑ v, b v` phases). -/
theorem exists_initial_extreme_matching {α β : Type*} (G' : Graph α β) [Fintype V(G')]
    [Fintype G'.edgeSet] [G'.Loopless] (l b : V(G') → ℕ)
    (hcap : ∀ u : V(G'), l u ≤ b u ∧ b u ≤ G'.incidenceCount u.1) (w' : E(G') → ℝ) :
    let GStar := addedPathGraph G' l b
    let bStar := addedPathCap G' l b
    let wStar := addedPathWeight G' l b w'
    let W := maxAbsEdgeWeight G' w'
    let GHat := substituteGraph GStar bStar
    let wHat := substituteWeight GStar bStar wStar W
    ∃ M₀ : Finset E(GHat),
      IsExtremeMatching GHat wHat M₀ ∧
      (∀ (x : V(GStar)) (k : Fin (GStar.incidenceCount x.1 - bStar x)),
        GHat.edgeIncCard M₀ (subVertMk (.internal x k)) = 1) ∧
      unmatchedCount GHat M₀ = 2 * ∑ v : V(G'), b v + 2 * ∑ v : V(G'), (b v - l v) ∧
      (∀ M_perf : Finset E(GHat), GHat.IsIntervalMatching 1 1 M_perf →
        M_perf.card - M₀.card = ∑ v : V(G'), b v + ∑ v : V(G'), (b v - l v) ∧
        M_perf.card - M₀.card ≤ 2 * ∑ v : V(G'), b v) := by
  classical
  intro GStar bStar wStar W GHat wHat
  have hbStar := addedPathCap_le_incidenceCount G' l b fun u ↦ (hcap u).2
  obtain ⟨M₀, hM01, hint, hproj, hM₀_card, _⟩ := exists_substituteLift_of_isIntervalMatching hbStar
    (GStar.isIntervalMatching_zero_empty bStar)
  rw [Finset.card_empty, zero_add] at hM₀_card
  obtain ⟨_, hwM₀, _⟩ := substituteProj_matching_and_weight hbStar hM01 hint wStar W
  rw [hproj, GStar.edgeWeightSum_empty, zero_add] at hwM₀
  have h2M₀ := two_mul_card_add_unmatchedCount hM01
  have hw_le (f : E(GHat)) : wHat f ≤ 2 * W := by
    have hW := maxAbsEdgeWeight_nonneg G' w'
    rcases f with ⟨e | ⟨x, e, hinc, k⟩, hf⟩
    · rw [show wHat ⟨.origEdge e, hf⟩ = wHat (subEdgeMk (.origEdge e)) from rfl,
        show wHat (subEdgeMk (.origEdge e)) =
          substituteWeight GStar bStar wStar W (subEdgeMk (.origEdge e)) from rfl,
        substituteWeight_origEdge]
      rcases e with ⟨e₀, he₀⟩
      rcases e₀ with ⟨i, e₁⟩ | ⟨i, v, j⟩ | ⟨v, j⟩
      · have : wStar ⟨.origCopy i e₁, he₀⟩ = wStar (apEdgeMk (.origCopy i e₁)) := rfl
        rw [this, show wStar (apEdgeMk (.origCopy i e₁)) =
          addedPathWeight G' l b w' (apEdgeMk (.origCopy i e₁)) from rfl,
          addedPathWeight_origCopy]
        have := neg_le_maxAbsEdgeWeight w' e₁; change -w' e₁ ≤ 2 * W; linarith
      · have : wStar ⟨.outer i v j, he₀⟩ = wStar (apEdgeMk (.outer i v j)) := rfl
        rw [this, show wStar (apEdgeMk (.outer i v j)) =
          addedPathWeight G' l b w' (apEdgeMk (.outer i v j)) from rfl,
          addedPathWeight_outer]
        change W ≤ 2 * W; linarith
      · have : wStar ⟨.middle v j, he₀⟩ = wStar (apEdgeMk (.middle v j)) := rfl
        rw [this, show wStar (apEdgeMk (.middle v j)) =
          addedPathWeight G' l b w' (apEdgeMk (.middle v j)) from rfl,
          addedPathWeight_middle]
    · have : wHat ⟨.subEdge x e hinc k, hf⟩ = wHat (subEdgeMk (.subEdge x e hinc k)) := rfl
      rw [this, show wHat (subEdgeMk (.subEdge x e hinc k)) =
        substituteWeight GStar bStar wStar W (subEdgeMk (.subEdge x e hinc k)) from rfl,
        substituteWeight_subEdge]
  have hextr : IsExtremeMatching GHat wHat M₀ :=
    (isExtremeMatching_iff GHat wHat M₀).mpr ⟨hM01, fun N _ hNc ↦ by
      calc GHat.edgeWeightSum wHat N = ∑ f ∈ N, wHat f := Graph.edgeWeightSum_def GHat wHat N
        _ ≤ ∑ _ ∈ N, (2 * W) := Finset.sum_le_sum fun f _ ↦ hw_le f
        _ = 2 * W * (M₀.card : ℝ) := by rw [Finset.sum_const, hNc, nsmul_eq_mul, mul_comm]
        _ = GHat.edgeWeightSum wHat M₀ := by rw [hwM₀, hM₀_card]; push_cast; rfl⟩
  have hsum_split : ∑ x : V(GStar), GStar.incidenceCount x.1 =
      ∑ x : V(GStar), (GStar.incidenceCount x.1 - bStar x) + ∑ x : V(GStar), bStar x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (Nat.sub_add_cancel (hbStar x)).symm
  have hverts : Fintype.card V(GHat) =
      ∑ x : V(GStar), GStar.incidenceCount x.1 +
        ∑ x : V(GStar), (GStar.incidenceCount x.1 - bStar x) := substituteGraph_card_verts
  have hcap_sum : ∑ x : V(GStar), bStar x =
      2 * ∑ v : V(G'), b v + 2 * ∑ v : V(G'), (b v - l v) := addedPathCap_sum G' l b
  have hM0_card' : M₀.card = ∑ x : V(GStar), (GStar.incidenceCount x.1 - bStar x) := hM₀_card
  have h2M0' : 2 * M₀.card + unmatchedCount GHat M₀ = Fintype.card V(GHat) := h2M₀
  have hunm : unmatchedCount GHat M₀ = 2 * ∑ v : V(G'), b v + 2 * ∑ v : V(G'), (b v - l v) := by
    omega
  refine ⟨M₀, hextr, hint, hunm, fun M_perf hperf ↦ ?_⟩
  have h2perf : 2 * M_perf.card = Fintype.card V(GHat) :=
    two_mul_card_eq_card_verts_of_perfect hperf
  have hsub_le : ∑ v : V(G'), (b v - l v) ≤ ∑ v : V(G'), b v :=
    Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _
  omega

end SubstituteGraph

end Papers.arxiv_2405_00429
