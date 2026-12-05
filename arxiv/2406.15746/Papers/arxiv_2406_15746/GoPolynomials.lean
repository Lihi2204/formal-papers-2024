module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Farr, Kerri Morgan, "Graph
   polynomials: some questions on the edge", arXiv:2406.15746, https://arxiv.org/abs/2406.15746v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2406_15746.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Go Polynomials

This module formalizes Section 3.4 (`Go polynomials`) of Graham Farr and
Kerri Morgan, *Graph polynomials: some questions on the edge* (`arXiv:2406.15746v1`), under
standard Lean axioms: free chromons and legal Go positions (`IsFreeChromon`, `IsLegalPosition`),
the counting Go polynomial (`goCount`, `goCountPoly`, `goCount_eq_eval_goCountPoly`), the exact
$C_4$ benchmark $\mathrm{Go}^{\#}(C_4; X) = 1 + 14 X^2$ (`goCount_cycleGraph_four`,
`goCountPoly_cycleGraph_four`), and the probabilistic Go polynomials (`goBivarPoly`, `goProbBivar`,
`goProb`, `goProbPoly`) together with their legal-position sum and `PMF` interpretations.

## Source correspondence

Source file: `gph-polys-qns-on-edge-v3.1.tex`
(Section 3.4, lines 824–916).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15746

open Set Function _root_.SimpleGraph
open scoped Polynomial BigOperators Sym2

universe u v w

/-! ### 1. Free Chromons, Legal Positions, and Graph Isomorphism Invariance -/

section LegalPositions

variable {V : Type u} {W : Type w} {Λ : Type v}

/-- A chromon `K` of `(G, f)` is *free* if some vertex in `K.verts` has an uncoloured neighbour. -/
def IsFreeChromon (G : SimpleGraph V) (f : PartialAssignment V Λ)
    (K : SimpleGraph.Chromon G f) : Prop := ∃ u ∈ K.verts, ∃ w ∉ f.dom, G.Adj u w

/-- Unfolded characterization of `IsFreeChromon`. -/
theorem isFreeChromon_def (G : SimpleGraph V) (f : PartialAssignment V Λ)
    (K : SimpleGraph.Chromon G f) :
    IsFreeChromon G f K ↔ ∃ u ∈ K.verts, ∃ w ∉ f.dom, G.Adj u w := by rfl

/-- Simp characterization of `IsFreeChromon`. -/
@[simp, grind =] theorem isFreeChromon_iff {G : SimpleGraph V} {f : PartialAssignment V Λ}
    {K : SimpleGraph.Chromon G f} :
    IsFreeChromon G f K ↔ ∃ u ∈ K.verts, ∃ w ∉ f.dom, G.Adj u w := by rfl

/-- A partial $\Lambda$-assignment `f` is a *legal position* in `G` if every chromon is free. -/
def IsLegalPosition (G : SimpleGraph V) (f : PartialAssignment V Λ) : Prop :=
  ∀ K : SimpleGraph.Chromon G f, IsFreeChromon G f K

/-- Unfolded characterization of `IsLegalPosition`. -/
theorem isLegalPosition_def (G : SimpleGraph V) (f : PartialAssignment V Λ) :
    IsLegalPosition G f ↔ ∀ K : SimpleGraph.Chromon G f, IsFreeChromon G f K := by rfl

/-- Simp characterization of `IsLegalPosition`. -/
@[simp, grind =] theorem isLegalPosition_iff {G : SimpleGraph V} {f : PartialAssignment V Λ} :
    IsLegalPosition G f ↔ ∀ K : SimpleGraph.Chromon G f, IsFreeChromon G f K := by rfl

/-- Classical decidability of `IsLegalPosition G f`. -/
noncomputable instance instDecidableIsLegalPosition (G : SimpleGraph V)
    (f : PartialAssignment V Λ) : Decidable (IsLegalPosition G f) := Classical.propDecidable _

/-- Vertex-level monochromatic reachability criterion for `IsLegalPosition`. -/
theorem isLegalPosition_iff_forall_mem_dom {G : SimpleGraph V} {f : PartialAssignment V Λ} :
    IsLegalPosition G f ↔ ∀ (u : V) (hu : u ∈ f.dom),
      ∃ (y : V) (hy : y ∈ f.colorClass (f.assign ⟨u, hu⟩)),
        (G.induce (f.colorClass (f.assign ⟨u, hu⟩))).Reachable ⟨u, hu, rfl⟩ ⟨y, hy⟩ ∧
          ∃ z ∉ f.dom, G.Adj y z := by
  rw [isLegalPosition_def]
  refine ⟨fun hleg u hu ↦ ?_, fun h ⟨c, comp⟩ ↦ comp.ind fun ⟨u, huc⟩ ↦ ?_⟩
  · let K : SimpleGraph.Chromon G f :=
      ⟨f.assign ⟨u, hu⟩, (G.induce _).connectedComponentMk ⟨u, hu, rfl⟩⟩
    obtain ⟨y, hyK, z, hz, hadj⟩ := isFreeChromon_iff.mp (hleg K)
    obtain ⟨hyc, hsupp⟩ := (SimpleGraph.Chromon.mem_verts_iff K).mp hyK
    exact ⟨y, hyc, ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hsupp).symm,
      z, hz, hadj⟩
  · obtain ⟨hu, hcu⟩ := PartialAssignment.mem_colorClass_iff.mp huc
    obtain ⟨y, hyc, hr, z, hz, hadj⟩ := h u hu; subst hcu
    exact isFreeChromon_iff.mpr ⟨y, (SimpleGraph.Chromon.mem_verts_iff _).mpr
      ⟨hyc, (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound hr.symm)⟩,
      z, hz, hadj⟩

/-- The empty partial assignment is a legal position on every simple graph. -/
theorem isLegalPosition_empty (G : SimpleGraph V) :
    IsLegalPosition G (PartialAssignment.empty : PartialAssignment V Λ) := by
  rw [isLegalPosition_iff_forall_mem_dom]; intro u hu; simp at hu

/-- On a nonempty vertex type, a total partial assignment is never a legal position. -/
theorem not_isLegalPosition_of_isTotal [Nonempty V] (G : SimpleGraph V)
    {f : PartialAssignment V Λ} (hf : f.IsTotal) : ¬ IsLegalPosition G f := by
  rw [isLegalPosition_iff_forall_mem_dom]; intro hleg; obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨_, _, _, z, hz, _⟩ := hleg u (PartialAssignment.isTotal_iff.mp hf ▸ mem_univ u)
  exact hz (PartialAssignment.isTotal_iff.mp hf ▸ mem_univ z)

/-- If a coloured vertex `u ∈ f.dom` is isolated in `G`, then `f` is not a legal position. -/
theorem not_isLegalPosition_of_isolated_mem_dom {G : SimpleGraph V} {f : PartialAssignment V Λ}
    {u : V} (hu : u ∈ f.dom) (hiso : ∀ z : V, ¬ G.Adj u z) : ¬ IsLegalPosition G f := by
  rw [isLegalPosition_iff_forall_mem_dom]; intro hleg
  obtain ⟨_, _, ⟨p⟩, z, _, hadj⟩ := hleg u hu
  cases p with | nil => exact hiso z hadj | @cons _ b _ hstep _ => exact hiso b.1 hstep

/-- Pushforward of a partial $\Lambda$-assignment along a vertex equivalence `e : V ≃ W`. -/
def PartialAssignment.mapEquiv (e : V ≃ W) (f : PartialAssignment V Λ) : PartialAssignment W Λ :=
  ⟨e.symm ⁻¹' f.dom, fun x ↦ f.assign ⟨e.symm x.1, x.2⟩⟩

/-- Unfolded characterization of `PartialAssignment.mapEquiv`. -/
theorem PartialAssignment.mapEquiv_def (e : V ≃ W) (f : PartialAssignment V Λ) :
    f.mapEquiv e = ⟨e.symm ⁻¹' f.dom, fun x ↦ f.assign ⟨e.symm x.1, x.2⟩⟩ := by rfl

/-- Domain membership in `f.mapEquiv e`. -/
@[simp, grind =] theorem PartialAssignment.mem_dom_mapEquiv_iff {e : V ≃ W}
    {f : PartialAssignment V Λ} {x : W} : x ∈ (f.mapEquiv e).dom ↔ e.symm x ∈ f.dom := by rfl

/-- Assignment evaluation on `f.mapEquiv e`. -/
@[simp, grind =] theorem PartialAssignment.assign_mapEquiv (e : V ≃ W) (f : PartialAssignment V Λ)
    (x : (f.mapEquiv e).dom) : (f.mapEquiv e).assign x =
      f.assign ⟨e.symm x.1, PartialAssignment.mem_dom_mapEquiv_iff.mp x.2⟩ := by rfl

/-- Applying `mapEquiv` along `e` and then `e.symm` recovers `f`. -/
@[simp] theorem PartialAssignment.mapEquiv_symm_mapEquiv (e : V ≃ W) (f : PartialAssignment V Λ) :
    (f.mapEquiv e).mapEquiv e.symm = f :=
  PartialAssignment.ext_assign (by ext; simp) fun _ _ ↦ by simp

private theorem isLegalPosition_mapEquiv_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {f : PartialAssignment V Λ} (hf : IsLegalPosition G f) :
    IsLegalPosition H (f.mapEquiv φ.toEquiv) := by
  rw [isLegalPosition_iff_forall_mem_dom] at hf ⊢; intro x hx
  have hxG : φ.symm x ∈ f.dom := PartialAssignment.mem_dom_mapEquiv_iff.mp hx
  obtain ⟨y, hyc, ⟨p⟩, z, hz, hadj⟩ := hf (φ.symm x) hxG
  let c : Λ := (f.mapEquiv φ.toEquiv).assign ⟨x, hx⟩
  have hleft : ∀ u : V, φ.toEquiv.symm (φ u) = u := φ.toEquiv.left_inv
  have hmemH : ∀ {v : V}, v ∈ f.colorClass (f.assign ⟨φ.symm x, hxG⟩) →
      φ v ∈ (f.mapEquiv φ.toEquiv).colorClass c := fun {v} ⟨hv, hcv⟩ ↦
    ⟨by rwa [PartialAssignment.mem_dom_mapEquiv_iff, hleft], by
      rw [PartialAssignment.assign_mapEquiv,
        show (⟨φ.toEquiv.symm (φ v), _⟩ : f.dom) = ⟨v, hv⟩ from Subtype.ext (hleft v)]
      exact hcv⟩
  have hwalk : ∀ {a b : ↑(f.colorClass (f.assign ⟨φ.symm x, hxG⟩))},
      (G.induce (f.colorClass (f.assign ⟨φ.symm x, hxG⟩))).Walk a b →
        (H.induce ((f.mapEquiv φ.toEquiv).colorClass c)).Reachable
          ⟨φ a.1, hmemH a.2⟩ ⟨φ b.1, hmemH b.2⟩ := by
    intro a b q; induction q with
    | nil => exact Reachable.refl _
    | @cons a m _ hstep _ ih =>
      exact (show (H.induce ((f.mapEquiv φ.toEquiv).colorClass c)).Adj
        ⟨φ a.1, hmemH a.2⟩ ⟨φ m.1, hmemH m.2⟩ from φ.map_rel_iff.mpr hstep).reachable.trans ih
  have hrH := hwalk p
  rw [show (⟨φ (φ.symm x), hmemH ⟨hxG, rfl⟩⟩ : ↑((f.mapEquiv φ.toEquiv).colorClass c)) =
      ⟨x, hx, rfl⟩ from Subtype.ext (φ.apply_symm_apply x)] at hrH
  refine ⟨φ y, hmemH hyc, hrH, φ z, ?_, φ.map_rel_iff.mpr hadj⟩
  rw [PartialAssignment.mem_dom_mapEquiv_iff, hleft]; exact hz

/-- Graph isomorphisms preserve legal Go positions under `PartialAssignment.mapEquiv`. -/
theorem isLegalPosition_mapEquiv_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (f : PartialAssignment V Λ) :
    IsLegalPosition H (f.mapEquiv φ.toEquiv) ↔ IsLegalPosition G f :=
  ⟨fun h ↦ by
    have h' : IsLegalPosition G ((f.mapEquiv φ.toEquiv).mapEquiv φ.toEquiv.symm) :=
      isLegalPosition_mapEquiv_of_iso φ.symm h
    rwa [PartialAssignment.mapEquiv_symm_mapEquiv] at h', isLegalPosition_mapEquiv_of_iso φ⟩

end LegalPositions

/-! ### 2. Counting Go Polynomial and Chromatic-Polynomial Expansion -/

section CountingGoPolynomial

variable {V : Type u} {W : Type w} {Λ : Type v}

/-- Canonical `Fintype` structure on `PartialAssignment V Λ` when `V` and `Λ` are finite. -/
noncomputable instance instFintypePartialAssignmentGo [Fintype V] [Fintype Λ] :
    Fintype (PartialAssignment V Λ) := by
  classical exact Fintype.ofEquiv (V → Option Λ) (PartialAssignment.toOptionEquiv V Λ).symm

/-- Decomposition of `PartialAssignment V Λ` by coloured subset `C : Finset V` and `↑C → Λ`. -/
noncomputable def partialAssignmentSigmaEquiv [Fintype V] (Λ : Type v) :
    PartialAssignment V Λ ≃ Σ C : Finset V, (↑C → Λ) where
  toFun f := ⟨(Set.toFinite f.dom).toFinset,
    fun x ↦ f.assign ⟨x.1, (Set.toFinite f.dom).mem_toFinset.mp x.2⟩⟩
  invFun p := ⟨(p.1 : Set V), p.2⟩
  left_inv f := PartialAssignment.ext_assign (Set.Finite.coe_toFinset _) fun _ _ ↦ rfl
  right_inv := fun ⟨C, col⟩ ↦ by
    suffices ∀ (C' : Finset V) (_ : C' = C) (col' : ↑C' → Λ),
        (∀ (x : V) (hx' : x ∈ C') (hx : x ∈ C), col' ⟨x, hx'⟩ = col ⟨x, hx⟩) →
        (⟨C', col'⟩ : Σ D : Finset V, (↑D → Λ)) = ⟨C, col⟩ from
      this _ (by ext; simp) _ fun _ _ _ ↦ rfl
    rintro C' rfl col' hcol; congr; funext ⟨x, hx⟩; exact hcol x hx hx

/-- The counting Go function $\mathrm{Go}^{\#}(G; q)$, counting legal $q$-positions of `G`. -/
noncomputable def goCount (G : SimpleGraph V) (q : ℕ) : ℕ :=
  Nat.card {f : PartialColorAssignment V q // IsLegalPosition G f}

/-- Unfolded characterization of `goCount`. -/
theorem goCount_def (G : SimpleGraph V) (q : ℕ) :
    goCount G q = Nat.card {f : PartialColorAssignment V q // IsLegalPosition G f} := by rfl

/-- `Finset.filter` cardinality formula for `goCount G q`. -/
theorem goCount_eq_card_filter [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    goCount G q =
      ((Finset.univ : Finset (PartialColorAssignment V q)).filter (IsLegalPosition G)).card := by
  rw [goCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Isomorphic simple graphs have equal legal-position counts `goCount`. -/
theorem goCount_congr_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (q : ℕ) : goCount G q = goCount H q :=
  Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f.mapEquiv φ.toEquiv, (isLegalPosition_mapEquiv_iff φ f).mpr hf⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨g.mapEquiv φ.symm.toEquiv, (isLegalPosition_mapEquiv_iff φ.symm g).mpr hg⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (f.mapEquiv_symm_mapEquiv φ.toEquiv)
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (g.mapEquiv_symm_mapEquiv φ.symm.toEquiv) }

/-- `goCount · q` is a simple-graph invariant. -/
theorem isGraphInvariant_goCount (q : ℕ) :
    SimpleGraph.IsGraphInvariant (fun G : SimpleGraph V ↦ goCount G q) :=
  fun _ _ ⟨φ⟩ ↦ goCount_congr_iso φ q

/-- Subset-domain decomposition of `goCount G q` across `C : Finset V`. -/
theorem goCount_eq_sum_finset [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    goCount G q =
      ∑ C : Finset V, Nat.card {col : ↑C → Fin q // IsLegalPosition G ⟨(C : Set V), col⟩} := by
  classical
  rw [goCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_equiv (partialAssignmentSigmaEquiv (V := V) (Fin q))
      (fun f ↦ if IsLegalPosition G f then 1 else 0)
      (fun p ↦ if IsLegalPosition G ⟨(p.1 : Set V), p.2⟩ then 1 else 0) fun f ↦ by
        rw [show (⟨((partialAssignmentSigmaEquiv (Fin q) f).1 : Set V),
          (partialAssignmentSigmaEquiv (Fin q) f).2⟩ : PartialColorAssignment V q) = f from
          (partialAssignmentSigmaEquiv (Fin q)).left_inv f],
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter, Finset.card_eq_sum_ones]

/-- Spanning subgraph on `↑C` defined by a monochromatic edge subset `B : Set (Sym2 ↑C)`. -/
def chromonSpanningGraph (C : Finset V) (B : Set (Sym2 ↑C)) : SimpleGraph ↑C := fromEdgeSet B

/-- Induced-closedness of a monochromatic edge subset `B` on `C`. -/
def IsInducedClosedChromonSet (G : SimpleGraph V) (C : Finset V) (B : Set (Sym2 ↑C)) : Prop :=
  ∀ ⦃x y : ↑C⦄, G.Adj x.1 y.1 → (chromonSpanningGraph C B).Reachable x y → s(x, y) ∈ B

/-- Every connected component of `chromonSpanningGraph C B` has an uncoloured `G`-neighbour. -/
def AllChromonCompsFree (G : SimpleGraph V) (C : Finset V) (B : Set (Sym2 ↑C)) : Prop :=
  ∀ x : ↑C, ∃ y : ↑C, (chromonSpanningGraph C B).Reachable x y ∧ ∃ w : V, w ∉ C ∧ G.Adj y.1 w

/-- Quotient simple graph contracting each monochromatic component of `B` to a vertex. -/
def quotChromonGraph (G : SimpleGraph V) (C : Finset V) (B : Set (Sym2 ↑C)) :
    SimpleGraph (chromonSpanningGraph C B).ConnectedComponent where
  Adj K₁ K₂ := K₁ ≠ K₂ ∧ ∃ x y : ↑C,
    (chromonSpanningGraph C B).connectedComponentMk x = K₁ ∧
      (chromonSpanningGraph C B).connectedComponentMk y = K₂ ∧ G.Adj x.1 y.1
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hadj⟩ ↦ ⟨hne.symm, y, x, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Polynomial in `ℤ[X]` counting legal colourings on domain `C` via contracted chromon graphs. -/
noncomputable def legalDomPoly [Fintype V] (G : SimpleGraph V) (C : Finset V) : Polynomial ℤ :=
  ∑ B ∈ (Set.toFinite {B : Set (Sym2 ↑C) | B ⊆ (G.induce (C : Set V)).edgeSet ∧
      IsInducedClosedChromonSet G C B ∧ AllChromonCompsFree G C B}).toFinset,
    let _ : Finite (chromonSpanningGraph C B).ConnectedComponent :=
      Finite.of_surjective _ fun K ↦ K.ind fun x ↦ ⟨x, rfl⟩
    (quotChromonGraph G C B).chromaticPolynomial

/-- Unfolded characterization of `legalDomPoly`. -/
theorem legalDomPoly_def [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    legalDomPoly G C =
      ∑ B ∈ (Set.toFinite {B : Set (Sym2 ↑C) | B ⊆ (G.induce (C : Set V)).edgeSet ∧
          IsInducedClosedChromonSet G C B ∧ AllChromonCompsFree G C B}).toFinset,
        let _ : Finite (chromonSpanningGraph C B).ConnectedComponent :=
          Finite.of_surjective _ fun K ↦ K.ind fun x ↦ ⟨x, rfl⟩
        (quotChromonGraph G C B).chromaticPolynomial := by rfl

private def monoEdgeSet (G : SimpleGraph V) (C : Finset V) {q : ℕ}
    (col : ↑C → Fin q) : Set (Sym2 ↑C) :=
  {e ∈ (G.induce (C : Set V)).edgeSet | ∀ x y : ↑C, e = s(x, y) → col x = col y}

private theorem mem_monoEdgeSet_pair_iff {G : SimpleGraph V} {C : Finset V}
    {q : ℕ} {col : ↑C → Fin q} {x y : ↑C} :
    s(x, y) ∈ monoEdgeSet G C col ↔ G.Adj x.1 y.1 ∧ col x = col y := by
  change ((G.induce (C : Set V)).Adj x y ∧ ∀ x' y' : ↑C, s(x, y) = s(x', y') → col x' = col y') ↔ _
  rw [comap_adj]; refine and_congr_right fun _ ↦ ⟨fun h ↦ h x y rfl, fun hcol x' y' hs ↦ ?_⟩
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcol; exact hcol.symm]

private theorem chromonSpanningGraph_monoEdgeSet_adj {G : SimpleGraph V} {C : Finset V}
    {q : ℕ} {col : ↑C → Fin q} {x y : ↑C} :
    (chromonSpanningGraph C (monoEdgeSet G C col)).Adj x y ↔ G.Adj x.1 y.1 ∧ col x = col y := by
  rw [chromonSpanningGraph, fromEdgeSet_adj, mem_monoEdgeSet_pair_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hxy ↦ G.ne_of_adj h.1 (congrArg Subtype.val hxy)⟩⟩

private theorem col_eq_of_reachable_chromonSpanningGraph {C : Finset V} {B : Set (Sym2 ↑C)}
    {q : ℕ} {col : ↑C → Fin q} (hB : ∀ ⦃x y : ↑C⦄, s(x, y) ∈ B → col x = col y)
    {x y : ↑C} (hr : (chromonSpanningGraph C B).Reachable x y) : col x = col y := by
  obtain ⟨p⟩ := hr; induction p with
  | nil => rfl
  | @cons _ _ _ hstep _ ih => exact (hB hstep.1).trans ih

private theorem isLegalPosition_dom_iff_allChromonCompsFree {G : SimpleGraph V}
    {C : Finset V} {q : ℕ} {col : ↑C → Fin q} :
    IsLegalPosition G ⟨(C : Set V), col⟩ ↔ AllChromonCompsFree G C (monoEdgeSet G C col) := by
  let f : PartialColorAssignment V q := ⟨(C : Set V), col⟩
  rw [isLegalPosition_iff_forall_mem_dom]
  refine ⟨fun hleg x ↦ ?_, fun hfree u hu ↦ ?_⟩
  · obtain ⟨y, hyc, ⟨p⟩, w, hw, hadj⟩ := hleg x.1 x.2
    have hwalk : ∀ {a b : ↑(f.colorClass (col x))}, (G.induce (f.colorClass (col x))).Walk a b →
        (chromonSpanningGraph C (monoEdgeSet G C col)).Reachable ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := by
      intro a b r; induction r with
      | nil => exact Reachable.refl _
      | @cons a m _ hstep _ ih =>
        exact (chromonSpanningGraph_monoEdgeSet_adj.mpr
          ⟨hstep, a.2.2.trans m.2.2.symm⟩).reachable.trans ih
    exact ⟨⟨y, hyc.1⟩, hwalk p, w, hw, hadj⟩
  · let x : ↑C := ⟨u, hu⟩; obtain ⟨y, ⟨p⟩, w, hw, hadj⟩ := hfree x
    have hwalk : ∀ {a b : ↑C}, (chromonSpanningGraph C (monoEdgeSet G C col)).Walk a b →
        ∀ ha : a.1 ∈ f.colorClass (col x), ∃ hb : b.1 ∈ f.colorClass (col x),
          (G.induce (f.colorClass (col x))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b r ha; induction r with
      | nil => exact ⟨ha, Reachable.refl _⟩
      | @cons a m _ hstep _ ih =>
        obtain ⟨hadjAM, hcolAM⟩ := chromonSpanningGraph_monoEdgeSet_adj.mp hstep
        have hm : m.1 ∈ f.colorClass (col x) := ⟨m.2, hcolAM.symm.trans ha.2⟩
        obtain ⟨hb, hrMB⟩ := ih hm
        exact ⟨hb, (show (G.induce (f.colorClass (col x))).Adj ⟨a.1, ha⟩ ⟨m.1, hm⟩ from
          hadjAM).reachable.trans hrMB⟩
    obtain ⟨hyc, hr'⟩ := hwalk p ⟨hu, rfl⟩; exact ⟨y.1, hyc, hr', w, hw, hadj⟩

private noncomputable def monoEdgeFiberEquivColoring {G : SimpleGraph V} {C : Finset V}
    {B : Set (Sym2 ↑C)} (hBsub : B ⊆ (G.induce (C : Set V)).edgeSet)
    (hcl : IsInducedClosedChromonSet G C B) (q : ℕ) :
    {col : ↑C → Fin q // monoEdgeSet G C col = B} ≃
      (quotChromonGraph G C B).Coloring (Fin q) where
  toFun := fun ⟨col, hEq⟩ ↦ Coloring.mk
    (ConnectedComponent.lift col fun _ _ p _ ↦ col_eq_of_reachable_chromonSpanningGraph
      (fun _ _ h ↦ (mem_monoEdgeSet_pair_iff.mp (hEq ▸ h)).2) ⟨p⟩)
    fun ⟨hne, x, y, hx, hy, hadjG⟩ hcolEq ↦ by
      subst hx hy; simp only [ConnectedComponent.lift_mk] at hcolEq
      have hs : s(x, y) ∈ B := hEq ▸ mem_monoEdgeSet_pair_iff.mpr ⟨hadjG, hcolEq⟩
      exact hne (ConnectedComponent.eq.mpr
        (Adj.reachable ⟨hs, fun hxy ↦ G.ne_of_adj hadjG (congrArg Subtype.val hxy)⟩))
  invFun := fun g ↦ ⟨fun x ↦ g ((chromonSpanningGraph C B).connectedComponentMk x), by
    ext e; refine Sym2.ind (fun x y ↦ ?_) e; rw [mem_monoEdgeSet_pair_iff]
    refine ⟨fun ⟨hadjG, hcolEq⟩ ↦ ?_, fun hs ↦ ?_⟩
    · by_cases hmk : (chromonSpanningGraph C B).connectedComponentMk x =
          (chromonSpanningGraph C B).connectedComponentMk y
      · exact hcl hadjG (ConnectedComponent.exact hmk)
      · exact False.elim (g.valid ⟨hmk, x, y, rfl, rfl, hadjG⟩ hcolEq)
    · have hadjG : G.Adj x.1 y.1 := by simpa using hBsub hs
      exact ⟨hadjG, congrArg g (ConnectedComponent.eq.mpr
        (Adj.reachable ⟨hs, fun hxy ↦ G.ne_of_adj hadjG (congrArg Subtype.val hxy)⟩))⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
  right_inv := fun g ↦ DFunLike.ext _ _ (ConnectedComponent.ind fun _ ↦ rfl)

/-- Evaluating `legalDomPoly G C` at `(q : ℤ)` counts legal `q`-colourings on domain `C`. -/
theorem eval_natCast_legalDomPoly [Fintype V] (G : SimpleGraph V) (C : Finset V) (q : ℕ) :
    (legalDomPoly G C).eval (q : ℤ) =
      (Nat.card {col : ↑C → Fin q // IsLegalPosition G ⟨(C : Set V), col⟩} : ℤ) := by
  classical
  have _ : ∀ B : Set (Sym2 ↑C), Finite (chromonSpanningGraph C B).ConnectedComponent := fun B ↦
    Finite.of_surjective (chromonSpanningGraph C B).connectedComponentMk
      fun K ↦ K.ind fun x ↦ ⟨x, rfl⟩
  rw [legalDomPoly_def, ← Polynomial.coe_evalRingHom, map_sum, Nat.card_eq_fintype_card]
  let S := (Set.toFinite {B : Set (Sym2 ↑C) | B ⊆ (G.induce (C : Set V)).edgeSet ∧
    IsInducedClosedChromonSet G C B ∧ AllChromonCompsFree G C B}).toFinset
  rw [Finset.sum_congr rfl fun B hB ↦ by
    obtain ⟨hBsub, hcl, _⟩ := (Set.toFinite _).mem_toFinset.mp hB
    rw [Polynomial.coe_evalRingHom,
      (quotChromonGraph G C B).eval_chromaticPolynomial_natCast_eq_natCard q,
      ← Nat.card_congr (monoEdgeFiberEquivColoring hBsub hcl q), Nat.card_eq_fintype_card],
    ← Nat.cast_sum]
  refine congrArg Nat.cast ?_
  have hmaps : ∀ col : {col : ↑C → Fin q // IsLegalPosition G ⟨(C : Set V), col⟩},
      monoEdgeSet G C col.1 ∈ S := fun ⟨col, hleg⟩ ↦
    (Set.toFinite _).mem_toFinset.mpr ⟨fun _ h ↦ h.1, fun _ _ hadj hr ↦
      mem_monoEdgeSet_pair_iff.mpr ⟨hadj, col_eq_of_reachable_chromonSpanningGraph
        (fun _ _ h ↦ (mem_monoEdgeSet_pair_iff.mp h).2) hr⟩,
      isLegalPosition_dom_iff_allChromonCompsFree.mp hleg⟩
  let eSigma : (Σ B : ↑S, {col : ↑C → Fin q // monoEdgeSet G C col = B.1}) ≃
      {col : ↑C → Fin q // IsLegalPosition G ⟨(C : Set V), col⟩} :=
    { toFun := fun ⟨⟨B, hB⟩, col, hEq⟩ ↦ ⟨col, isLegalPosition_dom_iff_allChromonCompsFree.mpr
        (hEq.symm ▸ ((Set.toFinite _).mem_toFinset.mp hB).2.2)⟩
      invFun := fun ⟨col, hleg⟩ ↦ ⟨⟨monoEdgeSet G C col, hmaps ⟨col, hleg⟩⟩, col, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _, hEq⟩ ↦ by dsimp at hEq; subst hEq; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Finset.sum_coe_sort S, ← Fintype.card_sigma, Fintype.card_congr eSigma]

/-- The univariate counting Go polynomial $\mathrm{Go}^{\#}(G; X) \in \mathbb{Z}[X]$. -/
noncomputable def goCountPoly [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ C : Finset V, legalDomPoly G C

/-- Unfolded characterization of `goCountPoly`. -/
theorem goCountPoly_def [Fintype V] (G : SimpleGraph V) :
    goCountPoly G = ∑ C : Finset V, legalDomPoly G C := by rfl

/-- Evaluating `goCountPoly G` at `(q : ℤ)` recovers `(goCount G q : ℤ)` for all `q : ℕ`. -/
theorem goCount_eq_eval_goCountPoly [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    (goCount G q : ℤ) = (goCountPoly G).eval (q : ℤ) := by
  rw [goCountPoly_def, ← Polynomial.coe_evalRingHom, map_sum, goCount_eq_sum_finset, Nat.cast_sum]
  exact Finset.sum_congr rfl fun C _ ↦ (eval_natCast_legalDomPoly G C q).symm

private lemma eq_of_forall_eval_natCast_eq_go {p r : Polynomial ℤ}
    (h : ∀ q : ℕ, p.eval (q : ℤ) = r.eval (q : ℤ)) : p = r :=
  Polynomial.eq_of_infinite_eval_eq p r <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono <| by rintro _ ⟨q, rfl⟩; exact h q

/-- Isomorphic finite simple graphs have identical counting Go polynomials. -/
theorem goCountPoly_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : goCountPoly G = goCountPoly H :=
  eq_of_forall_eval_natCast_eq_go fun q ↦ by
    rw [← goCount_eq_eval_goCountPoly, ← goCount_eq_eval_goCountPoly, goCount_congr_iso φ q]

/-- `goCountPoly` is a simple-graph invariant. -/
theorem isGraphInvariant_goCountPoly [Fintype V] :
    SimpleGraph.IsGraphInvariant (goCountPoly (V := V)) := fun _ _ ⟨φ⟩ ↦ goCountPoly_congr_iso φ

end CountingGoPolynomial

/-! ### 3. Exact $C_4$ Benchmark: $\mathrm{Go}^{\#}(C_4; \lambda) = 1 + 14\lambda^2$ -/

section CycleGraphFourBenchmark

private lemma cycleGraph_four_legal_of_card_le_two {C : Finset (Fin 4)} (hC : C.card ≤ 2)
    {q : ℕ} (col : ↑C → Fin q) :
    IsLegalPosition (SimpleGraph.cycleGraph 4) ⟨(C : Set (Fin 4)), col⟩ := by
  rw [isLegalPosition_iff_forall_mem_dom]; intro u hu
  have hcard3 : ({u, u - 1, u + 1} : Finset (Fin 4)).card = 3 := by fin_cases u <;> decide
  have hadj : (SimpleGraph.cycleGraph 4).Adj u (u - 1) ∧
      (SimpleGraph.cycleGraph 4).Adj u (u + 1) := by fin_cases u <;> decide
  have hnot_both : ¬ (u - 1 ∈ C ∧ u + 1 ∈ C) := fun ⟨hm, hp⟩ ↦ by
    have hsub : ({u, u - 1, u + 1} : Finset (Fin 4)) ⊆ C := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hm
        · exact Finset.mem_singleton.mp hx'' ▸ hp
    have hle := Finset.card_le_card hsub; omega
  by_cases hm : u - 1 ∈ C
  · exact ⟨u, ⟨hu, rfl⟩, Reachable.refl _, u + 1, fun hp ↦ hnot_both ⟨hm, hp⟩, hadj.2⟩
  · exact ⟨u, ⟨hu, rfl⟩, Reachable.refl _, u - 1, hm, hadj.1⟩

private lemma cycleGraph_four_erase_mem (u : Fin 4) :
    u + 2 ∈ (Finset.univ : Finset (Fin 4)).erase u ∧
      u + 1 ∈ (Finset.univ : Finset (Fin 4)).erase u ∧
      u - 1 ∈ (Finset.univ : Finset (Fin 4)).erase u := by fin_cases u <;> decide

private lemma cycleGraph_four_erase_decomp (u x : Fin 4)
    (hx : x ∈ (Finset.univ : Finset (Fin 4)).erase u) : x = u + 2 ∨ x = u + 1 ∨ x = u - 1 :=
  (by decide : ∀ a b : Fin 4, b ∈ (Finset.univ : Finset (Fin 4)).erase a →
    b = a + 2 ∨ b = a + 1 ∨ b = a - 1) u x hx

private lemma cycleGraph_four_legal_erase_iff (u : Fin 4) {q : ℕ}
    (col : ↑((Finset.univ : Finset (Fin 4)).erase u) → Fin q) :
    let hmem := cycleGraph_four_erase_mem u
    IsLegalPosition (SimpleGraph.cycleGraph 4)
        ⟨(((Finset.univ : Finset (Fin 4)).erase u : Finset (Fin 4)) : Set (Fin 4)), col⟩ ↔
      col ⟨u + 2, hmem.1⟩ = col ⟨u + 1, hmem.2.1⟩ ∨
        col ⟨u + 2, hmem.1⟩ = col ⟨u - 1, hmem.2.2⟩ := by
  intro hmem; let C : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase u
  have hu_notMem : u ∉ (C : Set (Fin 4)) := by simp [C]
  have hadj : (SimpleGraph.cycleGraph 4).Adj (u + 1) u ∧ (SimpleGraph.cycleGraph 4).Adj (u - 1) u ∧
      (SimpleGraph.cycleGraph 4).Adj (u + 2) (u + 1) ∧
      (SimpleGraph.cycleGraph 4).Adj (u + 2) (u - 1) ∧
      ¬ (SimpleGraph.cycleGraph 4).Adj (u + 2) u := by fin_cases u <;> decide
  rw [isLegalPosition_iff_forall_mem_dom]; refine ⟨fun hleg ↦ ?_, fun hor x hx ↦ ?_⟩
  · by_contra! hne; obtain ⟨y, ⟨hyC, hcol_y⟩, _, w, hw, hadj_yw⟩ := hleg (u + 2) hmem.1
    have hw_eq : w = u := by
      by_contra hwu; exact hw (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
    rw [hw_eq] at hadj_yw; rcases cycleGraph_four_erase_decomp u y hyC with rfl | rfl | rfl
    · exact hadj.2.2.2.2 hadj_yw
    · exact hne.1 hcol_y.symm
    · exact hne.2 hcol_y.symm
  · rcases cycleGraph_four_erase_decomp u x hx with rfl | rfl | rfl
    · rcases hor with hva | hvb
      · exact ⟨u + 1, ⟨hmem.2.1, hva.symm⟩, Adj.reachable hadj.2.2.1, u, hu_notMem, hadj.1⟩
      · exact ⟨u - 1, ⟨hmem.2.2, hvb.symm⟩, Adj.reachable hadj.2.2.2.1, u, hu_notMem, hadj.2.1⟩
    · exact ⟨u + 1, ⟨hx, rfl⟩, Reachable.refl _, u, hu_notMem, hadj.1⟩
    · exact ⟨u - 1, ⟨hx, rfl⟩, Reachable.refl _, u, hu_notMem, hadj.2.1⟩

private lemma card_erase_three_legal_int (u : Fin 4) (q : ℕ) :
    (Nat.card {col : ↑((Finset.univ : Finset (Fin 4)).erase u) → Fin q //
        IsLegalPosition (SimpleGraph.cycleGraph 4)
          ⟨(((Finset.univ : Finset (Fin 4)).erase u : Finset (Fin 4)) : Set (Fin 4)), col⟩} : ℤ) =
      2 * (q : ℤ) ^ 2 - q := by
  classical
  let C : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase u
  have hmem := cycleGraph_four_erase_mem u
  let v₀ : ↑C := ⟨u + 2, hmem.1⟩; let a₀ : ↑C := ⟨u + 1, hmem.2.1⟩; let b₀ : ↑C := ⟨u - 1, hmem.2.2⟩
  have hne : u + 2 ≠ u + 1 ∧ u + 2 ≠ u - 1 ∧ u + 1 ≠ u - 1 := by fin_cases u <;> decide
  let e3 : (↑C → Fin q) ≃ Fin q × Fin q × Fin q :=
    { toFun := fun col ↦ (col v₀, col a₀, col b₀)
      invFun := fun ⟨cv, ca, cb⟩ x ↦ if x.1 = u + 2 then cv else if x.1 = u + 1 then ca else cb
      left_inv := fun col ↦ by
        funext ⟨x, hx⟩; rcases cycleGraph_four_erase_decomp u x hx with rfl | rfl | rfl <;>
          simp [v₀, a₀, b₀, hne.1.symm, hne.2.1.symm, hne.2.2.symm]
      right_inv := fun ⟨_, _, _⟩ ↦ by simp [v₀, a₀, b₀, hne.1.symm, hne.2.1.symm, hne.2.2.symm] }
  let P : Fin q × Fin q × Fin q → Prop := fun t ↦ t.1 = t.2.1 ∨ t.1 = t.2.2
  have hequivP : {col : ↑C → Fin q //
      IsLegalPosition (SimpleGraph.cycleGraph 4) ⟨(C : Set (Fin 4)), col⟩} ≃
      {t : Fin q × Fin q × Fin q // P t} :=
    { toFun := fun ⟨col, hleg⟩ ↦ ⟨e3 col, (cycleGraph_four_legal_erase_iff u col).mp hleg⟩
      invFun := fun ⟨t, ht⟩ ↦ ⟨e3.symm t, (cycleGraph_four_legal_erase_iff u (e3.symm t)).mpr <| by
        change P (e3 (e3.symm t)); rwa [e3.apply_symm_apply t]⟩
      left_inv := fun ⟨col, _⟩ ↦ Subtype.ext (e3.left_inv col)
      right_inv := fun ⟨t, _⟩ ↦ Subtype.ext (e3.right_inv t) }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr hequivP, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, P]; simp_rw [Fintype.sum_prod_type]
  have hinner (x y : Fin q) : (∑ z : Fin q, if x = y ∨ x = z then (1 : ℤ) else 0) =
      1 + if x = y then (q : ℤ) - 1 else 0 := by by_cases hxy : x = y <;> simp [hxy]
  simp_rw [hinner, Finset.sum_add_distrib]; simp; ring

/-- Exact counting Go formula $\mathrm{Go}^{\#}(C_4; q) = 1 + 14 q^2$ (Section 3.4, line 884). -/
theorem goCount_cycleGraph_four (q : ℕ) :
    goCount (SimpleGraph.cycleGraph 4) q = 1 + 14 * q ^ 2 := by
  suffices hZ : (goCount (SimpleGraph.cycleGraph 4) q : ℤ) = 1 + 14 * (q : ℤ) ^ 2 by
    exact_mod_cast hZ
  rw [goCount_eq_sum_finset, Nat.cast_sum]
  let f (C : Finset (Fin 4)) : ℤ := (Nat.card {col : ↑C → Fin q //
    IsLegalPosition (SimpleGraph.cycleGraph 4) ⟨(C : Set (Fin 4)), col⟩} : ℤ)
  have hpart : (Finset.univ : Finset (Finset (Fin 4))) =
      (Finset.range 5).biUnion (Finset.univ : Finset (Fin 4)).powersetCard := by decide
  change (∑ C ∈ (Finset.univ : Finset (Finset (Fin 4))), f C) = 1 + 14 * (q : ℤ) ^ 2
  rw [hpart, Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun C hCi hCj ↦ hij <| by
    rw [← (Finset.mem_powersetCard.mp hCi).2, ← (Finset.mem_powersetCard.mp hCj).2]]
  have hle2 : ∀ k ≤ 2, ∑ C ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, f C =
      (Nat.choose 4 k : ℤ) * (q : ℤ) ^ k := fun k hk ↦ by
    have hc : ∀ C ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, f C = (q : ℤ) ^ k :=
      fun C hC ↦ by
        have hcard := (Finset.mem_powersetCard.mp hC).2
        have hleg := fun col : ↑C → Fin q ↦ cycleGraph_four_legal_of_card_le_two (hcard ▸ hk) col
        dsimp only [f]; rw [Nat.card_congr (Equiv.subtypeUnivEquiv hleg), Nat.card_eq_fintype_card,
          Fintype.card_fun, Fintype.card_coe, hcard, Fintype.card_fin, Nat.cast_pow]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      nsmul_eq_mul]
  have hp3 : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      (Finset.univ : Finset (Fin 4)).image (fun u ↦ (Finset.univ : Finset (Fin 4)).erase u) := by
    decide
  have hk3 : ∑ C ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3, f C =
      4 * (2 * (q : ℤ) ^ 2 - q) := by
    have h3 : ∀ C ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3, f C = 2 * (q : ℤ) ^ 2 - q := by
      rw [hp3]; intro C hC; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
      exact card_erase_three_legal_int u q
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      nsmul_eq_mul, show Nat.choose 4 3 = 4 by decide]; norm_num
  have hp4 : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} := by decide
  have hk4 : ∑ C ∈ (Finset.univ : Finset (Fin 4)).powersetCard 4, f C = 0 := by
    rw [hp4, Finset.sum_singleton]; dsimp only [f]
    have hempty : IsEmpty {col : ↑(Finset.univ : Finset (Fin 4)) → Fin q //
        IsLegalPosition (SimpleGraph.cycleGraph 4) ⟨↑(Finset.univ : Finset (Fin 4)), col⟩} :=
      ⟨fun ⟨_, hleg⟩ ↦ not_isLegalPosition_of_isTotal (SimpleGraph.cycleGraph 4) (by simp) hleg⟩
    rw [@Nat.card_of_isEmpty _ hempty]; rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hle2 0 (by omega), hle2 1 (by omega),
    hle2 2 (by omega), hk3, hk4, show Nat.choose 4 0 = 1 by decide,
    show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 2 = 6 by decide]
  push_cast; ring

/-- Counting Go polynomial identity $\mathrm{Go}^{\#}(C_4; X) = 1 + 14 X^2$ in $\mathbb{Z}[X]$. -/
theorem goCountPoly_cycleGraph_four :
    goCountPoly (SimpleGraph.cycleGraph 4) = 1 + 14 * Polynomial.X ^ 2 := by
  refine eq_of_forall_eval_natCast_eq_go fun q ↦ ?_
  rw [← goCount_eq_eval_goCountPoly, goCount_cycleGraph_four]
  simp [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

end CycleGraphFourBenchmark

/-! ### 4. Probabilistic Go Polynomials and the Random Partial-Assignment Model -/

section ProbabilisticGoPolynomials

variable {V : Type u}

/-- Bivariate probabilistic Go polynomial $\mathrm{Go}(G; X_0, X_1) \in \mathbb{Z}[X_0, X_1]$. -/
noncomputable def goBivarPoly [Fintype V] (G : SimpleGraph V) : MvPolynomial (Fin 2) ℤ :=
  ∑ C : Finset V, MvPolynomial.X 0 ^ C.card *
    (1 - MvPolynomial.X 1 * MvPolynomial.X 0) ^ (Fintype.card V - C.card) *
    Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (legalDomPoly G C)

/-- Unfolded characterization of `goBivarPoly`. -/
theorem goBivarPoly_def [Fintype V] (G : SimpleGraph V) :
    goBivarPoly G = ∑ C : Finset V, MvPolynomial.X 0 ^ C.card *
      (1 - MvPolynomial.X 1 * MvPolynomial.X 0) ^ (Fintype.card V - C.card) *
      Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (legalDomPoly G C) := by rfl

/-- The bivariate probabilistic Go function $\mathrm{Go}(G; p, \lambda)$ for all `p lam : ℝ`. -/
noncomputable def goProbBivar [Fintype V] (G : SimpleGraph V) (p lam : ℝ) : ℝ :=
  ∑ C : Finset V, p ^ C.card * (1 - lam * p) ^ (Fintype.card V - C.card) *
    Polynomial.aeval lam (legalDomPoly G C)

/-- Unfolded characterization of `goProbBivar`. -/
theorem goProbBivar_def [Fintype V] (G : SimpleGraph V) (p lam : ℝ) :
    goProbBivar G p lam = ∑ C : Finset V, p ^ C.card * (1 - lam * p) ^ (Fintype.card V - C.card) *
      Polynomial.aeval lam (legalDomPoly G C) := by rfl

/-- The two-colour probabilistic Go function $\mathrm{Go}(G; p) = \mathrm{Go}(G; p, 2)$. -/
noncomputable def goProb [Fintype V] (G : SimpleGraph V) (p : ℝ) : ℝ := goProbBivar G p 2

/-- Unfolded characterization of `goProb`. -/
theorem goProb_def [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    goProb G p = goProbBivar G p 2 := by rfl

/-- Specialization identity $\mathrm{Go}(G; p) = \mathrm{Go}(G; p, 2)$. -/
@[simp, grind =] theorem goProb_eq_goProbBivar_two [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    goProb G p = goProbBivar G p 2 := by rfl

/-- Univariate integer polynomial $\mathrm{Go}(G; X) \in \mathbb{Z}[X]$ for $\lambda = 2$. -/
noncomputable def goProbPoly [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  MvPolynomial.aeval ![Polynomial.X, (2 : Polynomial ℤ)] (goBivarPoly G)

/-- Unfolded characterization of `goProbPoly`. -/
theorem goProbPoly_def [Fintype V] (G : SimpleGraph V) :
    goProbPoly G = MvPolynomial.aeval ![Polynomial.X, (2 : Polynomial ℤ)] (goBivarPoly G) := by rfl

/-- `goProbBivar G p lam` equals the evaluation of `goBivarPoly G` at `![p, lam]`. -/
theorem goProbBivar_eq_eval_goBivarPoly [Fintype V] (G : SimpleGraph V) (p lam : ℝ) :
    goProbBivar G p lam = MvPolynomial.aeval ![p, lam] (goBivarPoly G) := by
  rw [goProbBivar_def, goBivarPoly_def, map_sum]
  have hcomp : (MvPolynomial.aeval ![p, lam]).comp
      (Polynomial.aeval (R := ℤ) (MvPolynomial.X (1 : Fin 2))) = Polynomial.aeval (R := ℤ) lam :=
    Polynomial.algHom_ext (by simp)
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact congrArg _ (AlgHom.congr_fun hcomp (legalDomPoly G C)).symm

/-- Equivalent `MvPolynomial.eval` formulation after mapping integer coefficients into `ℝ`. -/
theorem goProbBivar_eq_eval_map_goBivarPoly [Fintype V] (G : SimpleGraph V) (p lam : ℝ) :
    goProbBivar G p lam =
      MvPolynomial.eval ![p, lam] (MvPolynomial.map (Int.castRingHom ℝ) (goBivarPoly G)) := by
  rw [goProbBivar_eq_eval_goBivarPoly, MvPolynomial.aeval_def, MvPolynomial.eval_map]; rfl

/-- `goProb G p` equals the evaluation of `goProbPoly G` at `p`. -/
theorem goProb_eq_aeval_goProbPoly [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    goProb G p = Polynomial.aeval p (goProbPoly G) := by
  rw [goProb_eq_goProbBivar_two, goProbBivar_eq_eval_goBivarPoly, goProbPoly_def]
  have hcomp : (Polynomial.aeval (R := ℤ) p).comp
      (MvPolynomial.aeval ![Polynomial.X, (2 : Polynomial ℤ)]) = MvPolynomial.aeval ![p, (2 : ℝ)] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [map_ofNat]
  exact (AlgHom.congr_fun hcomp (goBivarPoly G)).symm

/-- Weighted sum formula for `goProbBivar G p (q : ℝ)` over legal $q$-positions (`q : ℕ`). -/
theorem goProbBivar_natCast_eq_sum [Fintype V] (G : SimpleGraph V) (p : ℝ) (q : ℕ) :
    goProbBivar G p (q : ℝ) = ∑ f : PartialColorAssignment V q,
      if IsLegalPosition G f then p ^ f.dom.ncard * (1 - (q : ℝ) * p) ^ f.uncoloredVerts.ncard
      else 0 := by
  classical
  rw [goProbBivar_def]
  let f1 : Polynomial ℤ →+* ℝ := (Polynomial.aeval (q : ℝ)).toRingHom
  let f2 : Polynomial ℤ →+* ℝ := (Int.castRingHom ℝ).comp (Polynomial.evalRingHom (q : ℤ))
  have hf12 : f1 = f2 := Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [f1, f2])
  have hcast (P : Polynomial ℤ) : Polynomial.aeval (q : ℝ) P = (Int.castRingHom ℝ) (P.eval ↑q) :=
    RingHom.congr_fun hf12 P
  rw [Fintype.sum_equiv (partialAssignmentSigmaEquiv (V := V) (Fin q))
    (fun f ↦ if IsLegalPosition G f then
      p ^ f.dom.ncard * (1 - (q : ℝ) * p) ^ f.uncoloredVerts.ncard else 0)
    (fun x ↦ if IsLegalPosition G ⟨(x.1 : Set V), x.2⟩ then
      p ^ (⟨(x.1 : Set V), x.2⟩ : PartialColorAssignment V q).dom.ncard *
        (1 - (q : ℝ) * p) ^ (PartialAssignment.uncoloredVerts ⟨(x.1 : Set V), x.2⟩).ncard
      else 0) fun f ↦ by
      rw [show (⟨((partialAssignmentSigmaEquiv (Fin q) f).1 : Set V),
        (partialAssignmentSigmaEquiv (Fin q) f).2⟩ : PartialColorAssignment V q) = f from
        (partialAssignmentSigmaEquiv (Fin q)).left_inv f], Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hcard_sum : (Fintype.card {col : ↑C → Fin q //
        IsLegalPosition G ⟨(C : Set V), col⟩} : ℝ) =
      ∑ col : ↑C → Fin q, if IsLegalPosition G ⟨(C : Set V), col⟩ then (1 : ℝ) else 0 := by
    rw [Fintype.card_subtype]; simp [Finset.sum_boole]
  rw [hcast, eval_natCast_legalDomPoly, eq_intCast, Int.cast_natCast, Nat.card_eq_fintype_card,
    hcard_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ ↦ ?_
  have hdom : (C : Set V).ncard = C.card := Set.ncard_coe_finset C
  have huncol : (Set.univ \ (C : Set V)).ncard = Fintype.card V - C.card := by
    rw [Set.ncard_sdiff (subset_univ (C : Set V)), Set.ncard_univ, Nat.card_eq_fintype_card, hdom]
  dsimp only; split_ifs
  · rw [mul_one, PartialAssignment.uncoloredVerts_def, hdom, huncol]
  · rw [mul_zero]

/-- Two-colour specialization of `goProbBivar_natCast_eq_sum`. -/
theorem goProb_eq_sum [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    goProb G p = ∑ f : PartialColorAssignment V 2,
      if IsLegalPosition G f then p ^ f.dom.ncard * (1 - 2 * p) ^ f.uncoloredVerts.ncard
      else 0 := by simpa [goProb_def] using goProbBivar_natCast_eq_sum G p 2

/-- Weight $p^{|\mathrm{dom}\,f|} (1 - qp)^{|V \setminus \mathrm{dom}\,f|}$ of `f`. -/
noncomputable def partialAssignmentWeight (q : ℕ) (p : ℝ)
    (f : PartialColorAssignment V q) : ℝ :=
  p ^ f.dom.ncard * (1 - (q : ℝ) * p) ^ f.uncoloredVerts.ncard

/-- Unfolded characterization of `partialAssignmentWeight`. -/
theorem partialAssignmentWeight_def (q : ℕ) (p : ℝ) (f : PartialColorAssignment V q) :
    partialAssignmentWeight q p f =
      p ^ f.dom.ncard * (1 - (q : ℝ) * p) ^ f.uncoloredVerts.ncard := by rfl

/-- Product factorization of `partialAssignmentWeight` across independent vertex choices. -/
theorem partialAssignmentWeight_eq_prod [Fintype V] (q : ℕ) (p : ℝ)
    (f : PartialColorAssignment V q) :
    partialAssignmentWeight q p f = ∏ v : V,
      match PartialAssignment.toOptionEquiv V (Fin q) f v with
      | some _ => p | none => 1 - (q : ℝ) * p := by
  classical
  let S : Finset V := (Set.toFinite f.dom).toFinset
  have hS_card : S.card = f.dom.ncard := by
    rw [← Set.ncard_coe_finset S, Set.Finite.coe_toFinset]
  have hSc_card : (Finset.univ \ S).card = f.uncoloredVerts.ncard := by
    rw [← Set.ncard_coe_finset (Finset.univ \ S), show (↑(Finset.univ \ S) : Set V) =
      f.uncoloredVerts by ext v; simp [S, PartialAssignment.uncoloredVerts_def]]
  rw [← Finset.prod_sdiff (Finset.subset_univ S)]
  have hprodS : (∏ v ∈ S, match PartialAssignment.toOptionEquiv V (Fin q) f v with
      | some _ => p | none => 1 - (q : ℝ) * p) = p ^ f.dom.ncard := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ p) fun v hv ↦ by
      simp [(Set.toFinite f.dom).mem_toFinset.mp hv], Finset.prod_const, hS_card]
  have hprodSc : (∏ v ∈ Finset.univ \ S, match PartialAssignment.toOptionEquiv V (Fin q) f v with
      | some _ => p | none => 1 - (q : ℝ) * p) = (1 - (q : ℝ) * p) ^ f.uncoloredVerts.ncard := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ 1 - (q : ℝ) * p) fun v hv ↦ by
      have hnd : v ∉ f.dom := by simpa [S] using (Finset.mem_sdiff.mp hv).2
      simp [hnd], Finset.prod_const, hSc_card]
  rw [hprodS, hprodSc, partialAssignmentWeight_def, mul_comm]

/-- The weights `partialAssignmentWeight q p` sum to `1` over all partial $q$-assignments. -/
theorem sum_partialAssignmentWeight [Fintype V] (q : ℕ) (p : ℝ) :
    ∑ f : PartialColorAssignment V q, partialAssignmentWeight q p f = 1 := by
  classical
  let w : Option (Fin q) → ℝ | some _ => p | none => 1 - (q : ℝ) * p
  have hw_sum : ∑ o : Option (Fin q), w o = 1 := by rw [Fintype.sum_option]; simp [w]
  rw [Fintype.sum_equiv (PartialAssignment.toOptionEquiv V (Fin q))
    (partialAssignmentWeight q p) (fun φ ↦ ∏ v : V, w (φ v))
    (partialAssignmentWeight_eq_prod q p), ← Fintype.prod_sum]; simp [hw_sum]

/-- When `0 ≤ p` and `(q : ℝ) * p ≤ 1`, `partialAssignmentWeight q p` is a probability
distribution on `PartialColorAssignment V q`. -/
theorem isProbDist_partialAssignmentWeight [Fintype V] {q : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hqp : (q : ℝ) * p ≤ 1) :
    ProbabilityTheory.IsProbDist (partialAssignmentWeight (V := V) q p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun _ ↦ mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _),
    sum_partialAssignmentWeight q p⟩

/-- The `PMF` of the random partial $q$-assignment model when `0 ≤ p` and `(q : ℝ) * p ≤ 1`. -/
noncomputable def randomPartialAssignmentPMF [Fintype V] (q : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hqp : (q : ℝ) * p ≤ 1) : PMF (PartialColorAssignment V q) :=
  (isProbDist_partialAssignmentWeight (V := V) hp hqp).toPMF

/-- `goProbBivar G p (q : ℝ)` equals the `PMF` probability of sampling a legal position of `G`. -/
theorem goProbBivar_eq_prob_isLegalPosition [Fintype V] (G : SimpleGraph V) {q : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hqp : (q : ℝ) * p ≤ 1) :
    goProbBivar G p (q : ℝ) = ((randomPartialAssignmentPMF (V := V) q p hp hqp).toOuterMeasure
      {f | IsLegalPosition G f}).toReal := by
  let P := randomPartialAssignmentPMF (V := V) q p hp hqp
  let E : Set (PartialColorAssignment V q) := {f | IsLegalPosition G f}
  rw [PMF.toOuterMeasure_apply_fintype]
  have hne_top (f : PartialColorAssignment V q) : E.indicator P f ≠ ⊤ := by
    by_cases hf : f ∈ E <;> [simpa [hf] using P.apply_ne_top f; simp [hf]]
  rw [ENNReal.toReal_sum fun f _ ↦ hne_top f, goProbBivar_natCast_eq_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hval : (P f).toReal = partialAssignmentWeight q p f :=
    ProbabilityTheory.IsProbDist.toReal_toPMF_apply
      (isProbDist_partialAssignmentWeight (V := V) hp hqp) f
  split_ifs with hf
  · have hfE : f ∈ E := hf; rw [Set.indicator_of_mem hfE, hval, partialAssignmentWeight_def]
  · have hfE : f ∉ E := hf; simp [hfE]

/-- Two-colour probabilistic Go interpretation for `0 ≤ p` and `p ≤ 1 / 2`. -/
theorem goProb_eq_prob_isLegalPosition [Fintype V] (G : SimpleGraph V) {p : ℝ}
    (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) :
    goProb G p = ((randomPartialAssignmentPMF (V := V) 2 p hp
      (by push_cast; linarith)).toOuterMeasure {f | IsLegalPosition G f}).toReal := by
  rw [goProb_eq_goProbBivar_two]
  exact goProbBivar_eq_prob_isLegalPosition G hp (by push_cast; linarith)

end ProbabilisticGoPolynomials

end Papers.arxiv_2406_15746
