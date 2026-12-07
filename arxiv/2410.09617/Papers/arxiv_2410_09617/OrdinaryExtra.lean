module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.Supersaturation

import Mathlib.Tactic.Positivity

/-!
# Ordinary Extra Structures and Extra-Structure Supersaturation

Formalization of Section 2 (ordinary extra structures and Theorem 2.4) together with the
intended-domain `VertexOrder` witness and ordered-triangle edge-count supersaturation benchmark of
Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya, *On Turán-type problems and the abstract
chromatic number* (`main.tex`, lines 214–226), under standard Lean
axioms.

## Main declarations

- **Ordinary extra structures (Section 2, Theorem 2.4, `Papers.«arxiv-2410.09617»`)**:
  `LiteralInducedOrdinaryExtraStructure`, `LiteralInducedOrdinaryExtraStructure.eq_bot_of_inFamily`,
  `subFinsetMapEquiv`, `OrdinaryExtraStructure`, `OrdinaryExtraStructure.copyCount`,
  `OrdinaryExtraStructure.copyCount_def`, `OrdinaryExtraStructure.supersat_of_isESSSupersat`.
- **Vertex-ordered graph benchmark**: `VertexOrder`, `vertexOrderedFamily`,
  `isEmpty_literalInducedOrdinaryExtraStructure_vertexOrdered`, `vertexOrderedExtraStructure`,
  `forbidOrderedEdge`, `extraAbstractChromaticNumber_vertexOrdered_singleEdge`,
  `forbidOrderedTriangle`, `extraAbstractChromaticNumber_vertexOrdered_triangle`,
  `supersat_vertexOrdered_triangle_edgeCount`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 214–226 (`Theorem 2.4`): `LiteralInducedOrdinaryExtraStructure`,
  `LiteralInducedOrdinaryExtraStructure.eq_bot_of_inFamily`, `OrdinaryExtraStructure`,
  `OrdinaryExtraStructure.copyCount`, `OrdinaryExtraStructure.supersat_of_isESSSupersat`,
  `vertexOrderedFamily`, `vertexOrderedExtraStructure`, `forbidOrderedEdge`,
  `extraAbstractChromaticNumber_vertexOrdered_singleEdge`, `forbidOrderedTriangle`,
  `extraAbstractChromaticNumber_vertexOrdered_triangle`,
  `supersat_vertexOrdered_triangle_edgeCount`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics SimpleGraph Finset

section OrdinaryExtraStructures

/-- Literal induced-subgraph version of an ordinary extra-structure system, restricting only to
induced subgraphs `G.induce (U : Set V)` for vertex subsets `U : Finset V`. Combined with arbitrary
subgraph restriction in `ExtraStructureFamily`, this forces every finite graph in the family to be
edgeless (`LiteralInducedOrdinaryExtraStructure.eq_bot_of_inFamily`). -/
structure LiteralInducedOrdinaryExtraStructure {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) where
  /-- Equivalence relation set `(G, x) ≡ (G', x')` on graphs with extra structure. -/
  equivSet : Set (ExtraGraphObj X × ExtraGraphObj X)
  /-- Reflexivity of `equiv`. -/
  equiv_refl' : ∀ ⦃V : Type⦄ {G : SimpleGraph V} (x : X G), (⟨V, G, x⟩, ⟨V, G, x⟩) ∈ equivSet
  /-- Symmetry of `equiv`. -/
  equiv_symm' : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W} {x : X G} {y : X G'},
    (⟨V, G, x⟩, ⟨W, G', y⟩) ∈ equivSet → (⟨W, G', y⟩, ⟨V, G, x⟩) ∈ equivSet
  /-- Transitivity of `equiv`. -/
  equiv_trans' : ∀ ⦃U V W : Type⦄ {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {x : X F} {y : X G} {z : X H},
    (⟨U, F, x⟩, ⟨V, G, y⟩) ∈ equivSet → (⟨V, G, y⟩, ⟨W, H, z⟩) ∈ equivSet →
      (⟨U, F, x⟩, ⟨W, H, z⟩) ∈ equivSet
  /-- Equivalent pairs have isomorphic underlying graphs. -/
  iso_of_equiv' : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W} {x : X G} {x' : X G'},
    (⟨V, G, x⟩, ⟨W, G', x'⟩) ∈ equivSet → Nonempty (G ≃g G')
  /-- Restriction of an extra structure `x` on `G` to the induced subgraph `G|_U`. -/
  restrictSet : ∀ ⦃V : Type⦄ {G : SimpleGraph V},
    X G → ∀ U : Finset V, X (G.induce (U : Set V))
  /-- Restriction preserves membership in `Q`. -/
  restrictSet_inFamily : ∀ ⦃V : Type⦄ {G : SimpleGraph V} {x : X G},
    Q.inFamily G x → ∀ U : Finset V, Q.inFamily (G.induce (U : Set V)) (restrictSet x U)
  /-- Containment `(F, y) < (G, x)` holds iff `(F, y)` is equivalent to `(G|_U, restrictSet x U)`
  for some `U : Finset V`. -/
  lt_iff_exists_restrictSet' : ∀ {W V : Type} [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} {y : X F} {x : X G},
    Q.lt y x ↔ ∃ U : Finset V, (⟨W, F, y⟩, ⟨U, G.induce (U : Set V), restrictSet x U⟩) ∈ equivSet

/-- Equivalence relation `(G, x) ≡ (G', x')` for `LiteralInducedOrdinaryExtraStructure`. -/
def LiteralInducedOrdinaryExtraStructure.equiv
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (L : LiteralInducedOrdinaryExtraStructure Q)
    ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W} (x : X G) (y : X G') : Prop :=
  (⟨V, G, x⟩, ⟨W, G', y⟩) ∈ L.equivSet

lemma LiteralInducedOrdinaryExtraStructure.iso_of_equiv
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (L : LiteralInducedOrdinaryExtraStructure Q)
    ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W} {x : X G} {x' : X G'}
    (h : L.equiv x x') : Nonempty (G ≃g G') :=
  L.iso_of_equiv' h

lemma LiteralInducedOrdinaryExtraStructure.lt_iff_exists_restrictSet
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (L : LiteralInducedOrdinaryExtraStructure Q) {W V : Type} [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} {y : X F} {x : X G} :
    Q.lt y x ↔ ∃ U : Finset V, L.equiv y (L.restrictSet x U) :=
  L.lt_iff_exists_restrictSet'

/-- **Induced-restriction collapse**: if `Q` admits a `LiteralInducedOrdinaryExtraStructure`, then
every finite graph `(G, x)` in `Q` is edgeless (`G = ⊥`), because the spanning edgeless subgraph
`(⊥ : SimpleGraph V) ≤ G` restricts in `Q` to a pair isomorphic to an induced subgraph `G|_U` of
the same cardinality, forcing `U = Finset.univ` and `G = ⊥`. -/
theorem LiteralInducedOrdinaryExtraStructure.eq_bot_of_inFamily
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (L : LiteralInducedOrdinaryExtraStructure Q) {V : Type} [Finite V]
    {G : SimpleGraph V} {x : X G} (hx : Q.inFamily G x) : G = ⊥ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x₀, _, hx₀_lt⟩ := Q.exists_lt_of_isContained (G' := (⊥ : SimpleGraph V)) x hx
    (IsContained.of_le bot_le)
  obtain ⟨U, hU_eq⟩ := L.lt_iff_exists_restrictSet.mp hx₀_lt
  obtain ⟨e⟩ := L.iso_of_equiv hU_eq
  have hcard : U.card = Fintype.card V := by
    rw [← Fintype.card_coe U]; exact (Fintype.card_congr e.toEquiv).symm
  have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hcard
  ext u v
  simp only [bot_adj, iff_false]
  exact fun huv ↦ e.symm.map_rel_iff.mpr
    (show (G.induce (U : Set V)).Adj ⟨u, hU_univ ▸ Finset.mem_univ u⟩
      ⟨v, hU_univ ▸ Finset.mem_univ v⟩ from huv)

/-- Canonical equivalence between a subset `U₀ : Finset S` of `S : Finset V` and its image
`U₀.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V`. -/
@[expose] def subFinsetMapEquiv {V : Type*} (S : Finset V) (U₀ : Finset S) :
    U₀ ≃ (U₀.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) where
  toFun u := ⟨u.1.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ u.2)⟩
  invFun z := ⟨⟨z.1, by
    obtain ⟨y, _, hyz⟩ := Finset.mem_map.mp (Finset.mem_coe.mp z.2)
    exact (hyz : y.1 = z.1) ▸ y.2⟩, by
    obtain ⟨y, hy, hyz⟩ := Finset.mem_map.mp (Finset.mem_coe.mp z.2)
    have hy' : y = ⟨z.1, (hyz : y.1 = z.1) ▸ y.2⟩ := Subtype.ext hyz
    exact Finset.mem_coe.mpr (hy' ▸ hy)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An **ordinary extra-structure system** on an `ExtraStructureFamily X` equips pairs `(G, x)`
with an equivalence relation `equiv` lifting graph isomorphism and a coherent subgraph restriction
`restrictSubgraph x U H hH` along arbitrary subgraphs `H ≤ G.induce (U : Set V)` on `U : Finset V`
such that containment `(F, y) < (G, x)` holds if and only if `(F, y)` is equivalent to
`(H, restrictSubgraph x U H hH)` for some subgraph `(U, H)` of `G`. -/
structure OrdinaryExtraStructure {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    (Q : ExtraStructureFamily X) where
  /-- Equivalence relation set `(G, x) ≡ (G', x')` on graphs with extra structure. -/
  equivSet : Set (ExtraGraphObj X × ExtraGraphObj X)
  /-- Reflexivity of `equiv`. -/
  equiv_refl' : ∀ ⦃V : Type⦄ {G : SimpleGraph V} (x : X G), (⟨V, G, x⟩, ⟨V, G, x⟩) ∈ equivSet
  /-- Symmetry of `equiv`. -/
  equiv_symm' : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W} {x : X G} {y : X G'},
    (⟨V, G, x⟩, ⟨W, G', y⟩) ∈ equivSet → (⟨W, G', y⟩, ⟨V, G, x⟩) ∈ equivSet
  /-- Transitivity of `equiv`. -/
  equiv_trans' : ∀ ⦃U V W : Type⦄ {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    {x : X F} {y : X G} {z : X H},
    (⟨U, F, x⟩, ⟨V, G, y⟩) ∈ equivSet → (⟨V, G, y⟩, ⟨W, H, z⟩) ∈ equivSet →
      (⟨U, F, x⟩, ⟨W, H, z⟩) ∈ equivSet
  /-- Equivalent pairs have isomorphic underlying graphs. -/
  iso_of_equiv' : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W} {x : X G} {x' : X G'},
    (⟨V, G, x⟩, ⟨W, G', x'⟩) ∈ equivSet → Nonempty (G ≃g G')
  /-- Restriction of `x` on `G` to a subgraph `H ≤ G.induce (U : Set V)` on vertex set `U`. -/
  restrictSubgraph : ∀ ⦃V : Type⦄ {G : SimpleGraph V},
    X G → ∀ (U : Finset V) (H : SimpleGraph U), H ≤ G.induce (U : Set V) → X H
  /-- Subgraph restriction preserves membership in `Q`. -/
  restrictSubgraph_inFamily : ∀ ⦃V : Type⦄ {G : SimpleGraph V} {x : X G},
    Q.inFamily G x → ∀ (U : Finset V) (H : SimpleGraph U) (hH : H ≤ G.induce (U : Set V)),
      Q.inFamily H (restrictSubgraph x U H hH)
  /-- Iterated subgraph restriction agrees up to `equiv` with direct subgraph restriction. -/
  restrictSubgraph_trans' : ∀ ⦃V : Type⦄ {G : SimpleGraph V} (x : X G)
    (S : Finset V) (H : SimpleGraph S) (hH : H ≤ G.induce (S : Set V))
    (U₀ : Finset S) (H₀ : SimpleGraph U₀) (hH₀ : H₀ ≤ H.induce (U₀ : Set S)),
    (⟨U₀, H₀, restrictSubgraph (restrictSubgraph x S H hH) U₀ H₀ hH₀⟩,
     ⟨U₀.map ⟨Subtype.val, Subtype.val_injective⟩,
      H₀.comap (subFinsetMapEquiv S U₀).symm,
      restrictSubgraph x (U₀.map ⟨Subtype.val, Subtype.val_injective⟩)
        (H₀.comap (subFinsetMapEquiv S U₀).symm) fun _ _ hab ↦ hH (hH₀ hab)⟩) ∈ equivSet
  /-- Containment `(F, y) < (G, x)` holds iff `(F, y)` is equivalent to `(H, restrictSubgraph ...)`
  for some subgraph `(U, H)` of `G`. -/
  lt_iff_exists_restrictSubgraph' : ∀ {W V : Type} [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} {y : X F} {x : X G},
    Q.lt y x ↔ ∃ (U : Finset V) (H : SimpleGraph U) (hH : H ≤ G.induce (U : Set V)),
      (⟨W, F, y⟩, ⟨U, H, restrictSubgraph x U H hH⟩) ∈ equivSet

/-- Equivalence relation `(G, x) ≡ (G', x')` for `OrdinaryExtraStructure`. -/
def OrdinaryExtraStructure.equiv
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (O : OrdinaryExtraStructure Q)
    ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W} (x : X G) (y : X G') : Prop :=
  (⟨V, G, x⟩, ⟨W, G', y⟩) ∈ O.equivSet

lemma OrdinaryExtraStructure.equiv_refl
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (O : OrdinaryExtraStructure Q) ⦃V : Type⦄ {G : SimpleGraph V} (x : X G) : O.equiv x x :=
  O.equiv_refl' x

lemma OrdinaryExtraStructure.equiv_symm
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (O : OrdinaryExtraStructure Q) ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W}
    {x : X G} {y : X G'} (h : O.equiv x y) : O.equiv y x :=
  O.equiv_symm' h

lemma OrdinaryExtraStructure.equiv_trans
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (O : OrdinaryExtraStructure Q) ⦃U V W : Type⦄ {F : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} {x : X F} {y : X G} {z : X H}
    (h₁ : O.equiv x y) (h₂ : O.equiv y z) : O.equiv x z :=
  O.equiv_trans' h₁ h₂

lemma OrdinaryExtraStructure.iso_of_equiv
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (O : OrdinaryExtraStructure Q) ⦃V W : Type⦄ {G : SimpleGraph V} {G' : SimpleGraph W}
    {x : X G} {x' : X G'} (h : O.equiv x x') : Nonempty (G ≃g G') :=
  O.iso_of_equiv' h

lemma OrdinaryExtraStructure.restrictSubgraph_trans
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (O : OrdinaryExtraStructure Q) ⦃V : Type⦄ {G : SimpleGraph V} (x : X G)
    (S : Finset V) (H : SimpleGraph S) (hH : H ≤ G.induce (S : Set V))
    (U₀ : Finset S) (H₀ : SimpleGraph U₀) (hH₀ : H₀ ≤ H.induce (U₀ : Set S)) :
    O.equiv (O.restrictSubgraph (O.restrictSubgraph x S H hH) U₀ H₀ hH₀)
      (O.restrictSubgraph x (U₀.map ⟨Subtype.val, Subtype.val_injective⟩)
        (H₀.comap (subFinsetMapEquiv S U₀).symm) fun _ _ hab ↦ hH (hH₀ hab)) :=
  O.restrictSubgraph_trans' x S H hH U₀ H₀ hH₀

lemma OrdinaryExtraStructure.lt_iff_exists_restrictSubgraph
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type} {Q : ExtraStructureFamily X}
    (O : OrdinaryExtraStructure Q) {W V : Type} [Finite W] [Finite V]
    {F : SimpleGraph W} {G : SimpleGraph V} {y : X F} {x : X G} :
    Q.lt y x ↔ ∃ (U : Finset V) (H : SimpleGraph U) (hH : H ≤ G.induce (U : Set V)),
      O.equiv y (O.restrictSubgraph x U H hH) :=
  O.lt_iff_exists_restrictSubgraph'

/-- The number of copies of `(F, y)` in `(G, x)`: the cardinality of the set of subgraphs
`⟨U, ⟨H, hH⟩⟩` of `G` (`U : Finset V`, `H ≤ G.induce (U : Set V)`) whose restricted extra
structure is equivalent to `(F, y)`. -/
@[expose] noncomputable def OrdinaryExtraStructure.copyCount
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    {Q : ExtraStructureFamily X} (O : OrdinaryExtraStructure Q)
    {W V : Type} {F : SimpleGraph W} {G : SimpleGraph V}
    (y : X F) (x : X G) : ℕ :=
  {p : (U : Finset V) × {H : SimpleGraph U // H ≤ G.induce (U : Set V)} |
    O.equiv y (O.restrictSubgraph x p.1 p.2.1 p.2.2)}.ncard

theorem OrdinaryExtraStructure.copyCount_def {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    {Q : ExtraStructureFamily X} (O : OrdinaryExtraStructure Q)
    {W V : Type} {F : SimpleGraph W} {G : SimpleGraph V}
    (y : X F) (x : X G) :
    O.copyCount y x =
      {p : (U : Finset V) × {H : SimpleGraph U // H ≤ G.induce (U : Set V)} |
        O.equiv y (O.restrictSubgraph x p.1 p.2.1 p.2.2)}.ncard :=
  rfl

/-- **Ordinary extra-structure supersaturation**: let `h` be `k`-ESS-supersat and weakly `k`-ESS,
let `(Q, O)` be an ordinary extra-structure system, and let `(F, y) ∈ Q` be a nonempty finite
graph with extra structure whose corresponding partition `P` has abstract chromatic number `k`.
Then for every `ε > 0` there exists `δ > 0` such that eventually every `(G, x) ∈ Q` on `Fin n`
with `h G > (1 + ε) * partitionTuranFun h n P` contains at least `δ * n ^ |V(F)|` copies of
`(F, y)`. -/
theorem OrdinaryExtraStructure.supersat_of_isESSSupersat
    {X : ∀ ⦃V : Type⦄, SimpleGraph V → Type}
    {Q : ExtraStructureFamily X} (O : OrdinaryExtraStructure Q)
    {h : GraphParameter} {k : ℕ} (hESS : h.IsESSSupersat k) (hWeak : h.IsWeaklyESS k)
    {W : Type} [Fintype W] [Nonempty W] (F : SimpleGraph W) (y : X F) (hy : Q.inFamily F y)
    (hChi : (correspondingPartition Q (fun ⦃_⦄ _ z ↦ O.equiv y z)).abstractChromaticNumber =
      (k : ℕ∞)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ (G : SimpleGraph (Fin n)) (x : X G),
        Q.inFamily G x →
        (1 + ε) * partitionTuranFun h n (correspondingPartition Q (fun ⦃_⦄ _ z ↦ O.equiv y z)) <
          h G →
        δ * (n : ℝ) ^ Fintype.card W ≤ (O.copyCount y x : ℝ) := by
  classical
  let F₀ : ∀ ⦃U : Type⦄ (H : SimpleGraph U), X H → Prop := fun ⦃_⦄ _ z ↦ O.equiv y z
  let P : GraphPartition := correspondingPartition Q F₀
  have hHer : P.IsHereditary := (isMonotone_correspondingPartition Q F₀).isHereditary
  have hHasAllowed : P.HasAllowedGraph := by
    obtain ⟨z₀, hz₀_fam, _⟩ :=
      Q.exists_lt_of_isContained (G' := (⊥ : SimpleGraph (Fin 0))) y hy IsContained.of_isEmpty
    refine ⟨0, ⊥, (correspondingPartition_allowed Q F₀ _).mpr ⟨z₀, hz₀_fam,
      fun _ _ _ _ hw_eq hw_lt ↦ ?_⟩⟩
    obtain ⟨eFH⟩ := O.iso_of_equiv hw_eq
    obtain ⟨gH⟩ := Q.isContained_of_lt hw_lt
    exact IsEmpty.false (gH (eFH (Classical.arbitrary W)))
  have hSk : P.IsSuitableAt k :=
    ((hHer.isSuitable hHasAllowed).abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨T, hT_parts, hT_ess⟩ := exists_common_weakESS_witness hWeak
  have hT_all : ∀ᶠ n in atTop, P.allowed (T n) :=
    hT_parts.mono fun _ hTn ↦ hHer.allowed_completeMultipartite_of_isSuitableAt hSk hTn
  obtain ⟨m, _, hfree_m, hsup_m⟩ :=
    exists_turan_supersat_of_witness hESS hWeak.two_le hSk T hT_parts hT_all hT_ess
  let r : ℕ := Fintype.card W
  have hr_pos : 1 ≤ r := Fintype.card_pos
  intro ε hε
  obtain ⟨δ₁, hδ₁, hev_m⟩ := hsup_m ε hε
  let C : ℝ := (m.factorial : ℝ)
  have hC_pos : 0 < C := by dsimp [C]; exact_mod_cast Nat.factorial_pos m
  refine ⟨δ₁ / C, div_pos hδ₁ hC_pos, ?_⟩
  filter_upwards [hev_m, eventually_ge_atTop (max m r)] with n hn_m hn_ge G x hx_fam hG_gt
  let Q_sub : Finset (Fin n) → Prop := fun U ↦
    ∃ (H : SimpleGraph U) (hH : H ≤ G.induce (U : Set (Fin n))),
      O.equiv y (O.restrictSubgraph x U H hH)
  have hcover : ∀ g : (turanGraph m k).Copy G,
      ∃ U : Finset (Fin n), U.card = r ∧ U ⊆ Finset.univ.image g ∧ Q_sub U := fun g ↦ by
    let S : Finset (Fin n) := Finset.univ.image g
    let eg : Fin m ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨g i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
      ⟨fun i j h ↦ g.injective (Subtype.ext_iff.mp h), fun ⟨v, hv⟩ ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv); exact ⟨i, rfl⟩⟩
    let Hg : SimpleGraph S := (turanGraph m k).comap eg.symm
    have hHg : Hg ≤ G.induce (S : Set (Fin n)) := fun a b hab ↦ by
      have h1 : G.Adj (g (eg.symm a)) (g (eg.symm b)) := g.toHom.map_adj hab
      have ha : g (eg.symm a) = a.1 := congrArg Subtype.val (eg.apply_symm_apply a)
      have hb : g (eg.symm b) = b.1 := congrArg Subtype.val (eg.apply_symm_apply b)
      change G.Adj a.1 b.1
      rwa [ha, hb] at h1
    have hnot_all : ¬ P.allowed Hg := fun hall ↦
      hfree_m Hg hall ⟨Iso.toCopy { eg with map_rel_iff' := by simp [Hg] }⟩
    have hnot_free : ¬ IsExtraFree Q F₀ Hg (O.restrictSubgraph x S Hg hHg) := fun hfr ↦
      hnot_all ((correspondingPartition_allowed Q F₀ Hg).mpr
        ⟨O.restrictSubgraph x S Hg hHg, O.restrictSubgraph_inFamily hx_fam S Hg hHg, hfr⟩)
    rw [isExtraFree_def] at hnot_free
    push Not at hnot_free
    obtain ⟨W', F', y', _, hy'_eq, hy'_lt⟩ := hnot_free
    obtain ⟨eFF'⟩ := O.iso_of_equiv hy'_eq
    let _ : Fintype W' := Fintype.ofEquiv W eFF'.toEquiv
    obtain ⟨U₀, H₀, hH₀, hU₀⟩ := O.lt_iff_exists_restrictSubgraph.mp hy'_lt
    let U : Finset (Fin n) := U₀.map ⟨Subtype.val, Subtype.val_injective⟩
    let H' : SimpleGraph U := H₀.comap (subFinsetMapEquiv S U₀).symm
    have hH' : H' ≤ G.induce (U : Set (Fin n)) := fun _ _ hab ↦ hHg (hH₀ hab)
    have heqU : O.equiv y (O.restrictSubgraph x U H' hH') :=
      O.equiv_trans hy'_eq (O.equiv_trans hU₀ (O.restrictSubgraph_trans x S Hg hHg U₀ H₀ hH₀))
    obtain ⟨eFH'⟩ := O.iso_of_equiv heqU
    refine ⟨U, by simpa [r] using (Fintype.card_congr eFH'.toEquiv).symm, fun v hv ↦ ?_,
      H', hH', heqU⟩
    obtain ⟨⟨u, huS⟩, _, rfl⟩ := Finset.mem_map.mp hv; exact huS
  have hQ_le_copy : #(Finset.univ.filter Q_sub) ≤ O.copyCount y x := by
    let _ : ∀ U : Finset (Fin n), Finite (SimpleGraph U) := fun U ↦
      Finite.of_injective (fun H : SimpleGraph U ↦ H.Adj) fun _ _ h ↦ SimpleGraph.ext h
    let Scopy := {p : (U : Finset (Fin n)) × {H : SimpleGraph U // H ≤ G.induce (U : Set (Fin n))} |
      O.equiv y (O.restrictSubgraph x p.1 p.2.1 p.2.2)}
    let ψ : {U : Finset (Fin n) // Q_sub U} → Scopy := fun ⟨U, hU⟩ ↦
      ⟨⟨U, ⟨hU.choose, hU.choose_spec.choose⟩⟩, hU.choose_spec.choose_spec⟩
    have hψ : Function.Injective ψ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg Sigma.fst (Subtype.ext_iff.mp h))
    rw [OrdinaryExtraStructure.copyCount_def, Set.ncard_def, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective ψ hψ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := hr_pos.trans ((le_max_right m r).trans hn_ge)
    exact_mod_cast (by omega : 0 < n)
  have hcopy_pos : 0 < _root_.Papers.arxiv_2410_09617.copyCount (turanGraph m k) G := by
    have hlow : 0 < δ₁ * (n : ℝ) ^ m := by positivity
    exact Nat.cast_pos.mp (hlow.trans_le (hn_m G hG_gt))
  obtain ⟨g₀⟩ := (copyCount_pos_iff_isContained _ _).mp hcopy_pos
  obtain ⟨U₀, hU₀_card, hU₀_sub, _⟩ := hcover g₀
  have hrm : r ≤ m := by
    have h1 := (Finset.card_le_card hU₀_sub).trans
      ((Finset.card_image_le).trans_eq (Fintype.card_fin m))
    omega
  have hdbl : (_root_.Papers.arxiv_2410_09617.copyCount (turanGraph m k) G : ℝ) ≤
      (O.copyCount y x : ℝ) * ((n - r).choose (m - r) : ℝ) * C := by
    have hnat : _root_.Papers.arxiv_2410_09617.copyCount (turanGraph m k) G ≤
        O.copyCount y x * (n - r).choose (m - r) * m.factorial :=
      (copyCount_turan_le_mul_subsetCount Q_sub hcover).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ_le_copy))
    dsimp [C]; exact_mod_cast hnat
  have hchoose_le : ((n - r).choose (m - r) : ℝ) ≤ (n : ℝ) ^ (m - r) := by
    exact_mod_cast (Nat.choose_le_pow (n - r) (m - r)).trans
      (Nat.pow_le_pow_left (Nat.sub_le n r) _)
  have hpow_split : (n : ℝ) ^ m = (n : ℝ) ^ r * (n : ℝ) ^ (m - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrm]
  have hmain_mul : δ₁ * (n : ℝ) ^ r * (n : ℝ) ^ (m - r) ≤
      (O.copyCount y x : ℝ) * C * (n : ℝ) ^ (m - r) := by
    calc δ₁ * (n : ℝ) ^ r * (n : ℝ) ^ (m - r)
        = δ₁ * (n : ℝ) ^ m := by rw [mul_assoc, ← hpow_split]
      _ ≤ (_root_.Papers.arxiv_2410_09617.copyCount (turanGraph m k) G : ℝ) := hn_m G hG_gt
      _ ≤ (O.copyCount y x : ℝ) * ((n - r).choose (m - r) : ℝ) * C := hdbl
      _ ≤ (O.copyCount y x : ℝ) * (n : ℝ) ^ (m - r) * C := by gcongr
      _ = (O.copyCount y x : ℝ) * C * (n : ℝ) ^ (m - r) := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
  exact le_of_mul_le_mul_right hmain_mul (pow_pos hn_pos _)

/-- Vertex-ordering extra structure on a graph `G` over `V`, represented as a `LinearOrder V`. -/
abbrev VertexOrder : ∀ ⦃V : Type⦄, SimpleGraph V → Type := fun ⦃V⦄ _ ↦ LinearOrder V

/-- **Intended-domain witness**: the `ExtraStructureFamily` of vertex-ordered graphs, where
`(F, r₁) < (G, r₂)` iff there is a labeled subgraph copy `f : F.Copy G` preserving strict vertex
order `r₁.lt u v ↔ r₂.lt (f u) (f v)`. -/
def vertexOrderedFamily : ExtraStructureFamily VertexOrder where
  inFamilySet := Set.univ
  ltSet := {p | ∃ f : p.1.2.1.Copy p.2.2.1, ∀ u v, p.1.2.2.lt u v ↔ p.2.2.2.lt (f u) (f v)}
  lt_trans' := fun ⦃_ _ _⦄ {_ _ _} {_ _ _} ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦
    ⟨f₂.comp f₁, fun u v ↦ (hf₁ u v).trans (hf₂ (f₁ u) (f₁ v))⟩
  isContained_of_lt' := fun ⦃_ _⦄ {_ _} {_ _} ⟨f, _⟩ ↦ ⟨f⟩
  exists_lt_of_isContained' := fun ⦃_ _⦄ {_ _} r _ ⟨f⟩ ↦
    ⟨@LinearOrder.lift' _ _ r f f.injective, trivial, ⟨f, fun _ _ ↦ Iff.rfl⟩⟩

@[simp] theorem vertexOrderedFamily_inFamily {V : Type} (G : SimpleGraph V) (r : VertexOrder G) :
    vertexOrderedFamily.inFamily G r ↔ True := Iff.rfl

@[simp] theorem vertexOrderedFamily_lt_iff {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (r₁ : VertexOrder G) (r₂ : VertexOrder G') :
    vertexOrderedFamily.lt r₁ r₂ ↔ ∃ f : G.Copy G', ∀ u v, r₁.lt u v ↔ r₂.lt (f u) (f v) := Iff.rfl

/-- `vertexOrderedFamily` admits no `LiteralInducedOrdinaryExtraStructure`, witnessing the
inconsistency of restricting only to induced subgraphs. -/
theorem isEmpty_literalInducedOrdinaryExtraStructure_vertexOrdered :
    IsEmpty (LiteralInducedOrdinaryExtraStructure vertexOrderedFamily) :=
  ⟨fun L ↦ by
    have hbot := L.eq_bot_of_inFamily (G := (⊤ : SimpleGraph (Fin 2)))
      (x := (inferInstance : LinearOrder (Fin 2))) (by simp)
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj⟩

/-- `vertexOrderedFamily` is an `OrdinaryExtraStructure` via subgraph vertex-order restriction
`Subtype.instLinearOrder`. -/
def vertexOrderedExtraStructure : OrdinaryExtraStructure vertexOrderedFamily where
  equivSet := {p | ∃ e : p.1.2.1 ≃g p.2.2.1, ∀ u v, p.1.2.2.lt u v ↔ p.2.2.2.lt (e u) (e v)}
  equiv_refl' := fun ⦃_⦄ {_} _ ↦ ⟨SimpleGraph.Iso.refl, fun _ _ ↦ Iff.rfl⟩
  equiv_symm' := fun ⦃_ _⦄ {_ _} {_ _} ⟨e, he⟩ ↦
    ⟨e.symm, fun u v ↦ by simpa using (he (e.symm u) (e.symm v)).symm⟩
  equiv_trans' := fun ⦃_ _ _⦄ {_ _ _} {_ _ _} ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦
    ⟨e₁.trans e₂, fun u v ↦ (he₁ u v).trans (he₂ (e₁ u) (e₁ v))⟩
  iso_of_equiv' := fun ⦃_ _⦄ {_ _} {_ _} ⟨e, _⟩ ↦ ⟨e⟩
  restrictSubgraph := fun ⦃V⦄ {_} r U _ _ ↦ let _ : LinearOrder V := r; inferInstance
  restrictSubgraph_inFamily := fun ⦃_⦄ {_} {_} _ _ _ _ ↦ by simp
  restrictSubgraph_trans' := fun ⦃_⦄ {_} _ S _ _ U₀ _ _ ↦
    ⟨{ subFinsetMapEquiv S U₀ with map_rel_iff' := Iff.rfl }, fun _ _ ↦ Iff.rfl⟩
  lt_iff_exists_restrictSubgraph' := fun {W V} _ _ {F G} r₁ r₂ ↦ by
    classical
    have := Fintype.ofFinite W
    simp only [vertexOrderedFamily_lt_iff]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨U, H, hH, e, he⟩ ↦ ?_⟩
    · let U : Finset V := Finset.univ.image f
      let ef : W ≃ U := Equiv.ofBijective
        (fun w ↦ ⟨f w, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ w))⟩)
        ⟨fun w₁ w₂ h ↦ f.injective (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact ⟨w, rfl⟩⟩
      let H : SimpleGraph U := F.comap ef.symm
      have hH : H ≤ G.induce (U : Set V) := fun a b hab ↦ by
        have h1 : G.Adj (f (ef.symm a)) (f (ef.symm b)) := f.toHom.map_adj hab
        have ha : f (ef.symm a) = a.1 := congrArg Subtype.val (ef.apply_symm_apply a)
        have hb : f (ef.symm b) = b.1 := congrArg Subtype.val (ef.apply_symm_apply b)
        change G.Adj a.1 b.1
        rwa [ha, hb] at h1
      exact ⟨U, H, hH, { ef with map_rel_iff' := by simp [H] }, fun u v ↦ hf u v⟩
    · exact ⟨{ toHom := ⟨fun w ↦ (e w).1, fun hab ↦ hH (e.map_rel_iff.mpr hab)⟩
               injective' := fun a b h ↦ e.injective (Subtype.ext h) },
             fun u v ↦ he u v⟩

@[simp] theorem vertexOrderedExtraStructure_equiv_iff {V W : Type}
    {G : SimpleGraph V} {G' : SimpleGraph W} (r₁ : VertexOrder G) (r₂ : VertexOrder G') :
    vertexOrderedExtraStructure.equiv r₁ r₂ ↔
      ∃ e : G ≃g G', ∀ u v, r₁.lt u v ↔ r₂.lt (e u) (e v) := Iff.rfl

private lemma extraAbstractChromaticNumber_vertexOrdered_clique {k : ℕ} (hk : 2 ≤ k) :
    extraAbstractChromaticNumber vertexOrderedFamily
      (fun ⦃_⦄ G r ↦ vertexOrderedExtraStructure.equiv
        (G := (⊤ : SimpleGraph (Fin k))) (G' := G) (inferInstance : LinearOrder (Fin k)) r) =
      (k : ℕ∞) := by
  classical
  let Fk : ∀ ⦃V : Type⦄ (G : SimpleGraph V), VertexOrder G → Prop :=
    fun ⦃_⦄ G r ↦ vertexOrderedExtraStructure.equiv
      (G := (⊤ : SimpleGraph (Fin k))) (G' := G) (inferInstance : LinearOrder (Fin k)) r
  let P := correspondingPartition vertexOrderedFamily Fk
  have hSuitAt : P.IsSuitableAt k := by
    refine ⟨by omega, eventually_atTop.mpr ⟨0, fun _ _ W _ G hG ↦ ?_⟩,
      eventually_atTop.mpr ⟨k, fun n hn W _ G hG ⟨f⟩ ↦ ?_⟩⟩
    · obtain ⟨V, _, _, ⟨e⟩⟩ := hG
      have hcf : G.CliqueFree k :=
        (cliqueFree_completeMultipartiteGraph V (by simp; omega)).comap e.isContained
      let r : VertexOrder G :=
        LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
      rw [correspondingPartition_allowed]
      refine ⟨r, by simp, fun U H z _ hFk hlt ↦ ?_⟩
      obtain ⟨ekH, _⟩ := (vertexOrderedExtraStructure_equiv_iff _ _).mp hFk
      obtain ⟨gHG, _⟩ := (vertexOrderedFamily_lt_iff _ _).mp hlt
      exact (not_cliqueFree_iff_top_isContained k).mpr ⟨gHG.comp (Iso.toCopy ekH)⟩ hcf
    · rw [correspondingPartition_allowed] at hG
      obtain ⟨r, _, hfree⟩ := hG
      let _ : LinearOrder W := r
      let emb : Fin k → W := fun i ↦ f (Fin.castLE hn i)
      have hemb_inj : Function.Injective emb := fun i j hij ↦
        Fin.castLE_injective hn (f.injective hij)
      have hemb_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (emb i) (emb j) := fun {i j} hij ↦
        f.toHom.map_adj (by
          simp only [turanGraph_adj, Fin.val_castLE, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]
          exact Fin.val_ne_of_ne hij)
      let S : Finset W := Finset.univ.image emb
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
      let oe : Fin k ≃o S := S.orderIsoOfFin hScard
      let iso : (⊤ : SimpleGraph (Fin k)) ≃g G.induce (S : Set W) :=
        { oe.toEquiv with
          map_rel_iff' := fun {a b} ↦ by
            change G.Adj (oe a).1 (oe b).1 ↔ a ≠ b
            refine ⟨fun hab h ↦ G.ne_of_adj hab (congrArg (fun x ↦ (oe x).1) h), fun hab ↦ ?_⟩
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (oe a).2)
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (oe b).2)
            have hij : i ≠ j := fun h ↦
              oe.injective.ne hab (Subtype.ext (hi.symm.trans ((congrArg emb h).trans hj)))
            exact hi ▸ hj ▸ hemb_adj hij }
      exact hfree (G.induce (S : Set W)) (inferInstance : LinearOrder S) (by simp)
        ((vertexOrderedExtraStructure_equiv_iff _ _).mpr ⟨iso, fun a b ↦ (oe.lt_iff_lt).symm⟩)
        ((vertexOrderedFamily_lt_iff _ _).mpr ⟨Copy.induce G (S : Set W), fun _ _ ↦ Iff.rfl⟩)
  exact hSuitAt.abstractChromaticNumber_eq

/-- The forbidden family consisting of the single ascending edge `(K_2, 0 < 1)` in
`vertexOrderedFamily`. -/
def forbidOrderedEdge : ∀ ⦃V : Type⦄ (G : SimpleGraph V), VertexOrder G → Prop :=
  fun ⦃_⦄ G r ↦ vertexOrderedExtraStructure.equiv
    (G := (⊤ : SimpleGraph (Fin 2))) (G' := G) (inferInstance : LinearOrder (Fin 2)) r

@[simp] theorem forbidOrderedEdge_iff {V : Type} (G : SimpleGraph V) (r : VertexOrder G) :
    forbidOrderedEdge G r ↔ vertexOrderedExtraStructure.equiv
      (G := (⊤ : SimpleGraph (Fin 2))) (G' := G) (inferInstance : LinearOrder (Fin 2)) r :=
  Iff.rfl

/-- Forbidding the ascending edge `(K_2, 0 < 1)` in vertex-ordered graphs yields abstract
chromatic number `2`. -/
theorem extraAbstractChromaticNumber_vertexOrdered_singleEdge :
    extraAbstractChromaticNumber vertexOrderedFamily forbidOrderedEdge = 2 :=
  extraAbstractChromaticNumber_vertexOrdered_clique (by decide)

/-- The forbidden family consisting of the ascending triangle `(K_3, 0 < 1 < 2)` in
`vertexOrderedFamily`. -/
def forbidOrderedTriangle : ∀ ⦃V : Type⦄ (G : SimpleGraph V), VertexOrder G → Prop :=
  fun ⦃_⦄ G r ↦ vertexOrderedExtraStructure.equiv
    (G := (⊤ : SimpleGraph (Fin 3))) (G' := G) (inferInstance : LinearOrder (Fin 3)) r

@[simp] theorem forbidOrderedTriangle_iff {V : Type} (G : SimpleGraph V) (r : VertexOrder G) :
    forbidOrderedTriangle G r ↔ vertexOrderedExtraStructure.equiv
      (G := (⊤ : SimpleGraph (Fin 3))) (G' := G) (inferInstance : LinearOrder (Fin 3)) r :=
  Iff.rfl

/-- Forbidding the ascending triangle `(K_3, 0 < 1 < 2)` in vertex-ordered graphs yields abstract
chromatic number `3`. -/
theorem extraAbstractChromaticNumber_vertexOrdered_triangle :
    extraAbstractChromaticNumber vertexOrderedFamily forbidOrderedTriangle = 3 :=
  extraAbstractChromaticNumber_vertexOrdered_clique (by decide)

/-- **Concrete intended-domain supersaturation benchmark**: for every `ε > 0`, there exists
`δ > 0` such that eventually every vertex-ordered graph `(G, r)` on `Fin n` with more than
`(1 + ε)` times the extremal edge threshold for avoiding the ordered triangle `(K_3, 0 < 1 < 2)`
contains at least `δ * n ^ 3` copies of `(K_3, 0 < 1 < 2)`. -/
theorem supersat_vertexOrdered_triangle_edgeCount :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ (G : SimpleGraph (Fin n)) (r : VertexOrder G),
        (1 + ε) * partitionTuranFun edgeCountParameter n
            (correspondingPartition vertexOrderedFamily forbidOrderedTriangle) <
          edgeCountParameter G →
        δ * (n : ℝ) ^ 3 ≤
          (vertexOrderedExtraStructure.copyCount
            (F := (⊤ : SimpleGraph (Fin 3)))
            (inferInstance : LinearOrder (Fin 3)) r : ℝ) := by
  let F₃ : ∀ ⦃V : Type⦄ (G : SimpleGraph V), VertexOrder G → Prop :=
    fun ⦃_⦄ _ z ↦ vertexOrderedExtraStructure.equiv
      (G := (⊤ : SimpleGraph (Fin 3))) (inferInstance : LinearOrder (Fin 3)) z
  have hPeq : correspondingPartition vertexOrderedFamily forbidOrderedTriangle =
      correspondingPartition vertexOrderedFamily F₃ := rfl
  have hChi : (correspondingPartition vertexOrderedFamily F₃).abstractChromaticNumber =
      (3 : ℕ∞) := extraAbstractChromaticNumber_vertexOrdered_clique (by decide)
  intro ε hε
  obtain ⟨δ, hδ, hev⟩ := vertexOrderedExtraStructure.supersat_of_isESSSupersat
    (isESSSupersat_edgeCountParameter (k := 3) (by decide))
    (isStronglyESS_edgeCountParameter (k := 3) (by decide)).isWeaklyESS
    (⊤ : SimpleGraph (Fin 3)) (inferInstance : LinearOrder (Fin 3)) (by simp)
    hChi ε hε
  exact ⟨δ, hδ, hev.mono fun n hn G r hG ↦ by simpa [hPeq] using hn G r (by simp) (hPeq ▸ hG)⟩

end OrdinaryExtraStructures

end Papers.arxiv_2410_09617
