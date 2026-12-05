/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_17972.TargetSubgraphs
public import PaperLib.Combinatorics.SurfaceEmbedding.DualRotationMap
public import PaperLib.Combinatorics.SurfaceEmbedding.EmbeddingScheme
public import PaperLib.Combinatorics.SurfaceEmbedding.SubgraphRestriction
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.GraphMinor.PlanarAccessFace
import PaperLib.Combinatorics.GraphMinor.PlanarAccessPeriph
import PaperLib.Combinatorics.GraphMinor.PlanarAccessSubdiv
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

/-!
# Dual Twisted Subgraphs, Canonical Whitney Duality, and the Orientability Bridge

This module establishes the foundational dual re-embedding definitions and orientability
characterization on 3-connected finite planar graphs under standard Lean axioms:

1. **Planarity and Whitney dual canonicalization**: equivalence between spherical rotation maps
   and Wagner planarity (`isWagnerPlanar_of_isSpherical`,
   `exists_spherical_rotationMap_of_threeConnected`, `planarRotMap`, `planarDualGraph`), reversal
   isomorphism `dualGraphReverseIso`, planarity of the dual graph (`isWagnerPlanar_dualGraph`),
   and Euler's polyhedral formula (`spherical_euler_formula`).
2. **Twisted dual subgraphs and induced dual re-embeddings**: canonical dual dart/edge bijections
   (`dualDartBij`, `dualEdgeBij`, `dualRotMap`), dual twisted edge set and subgraph
   (`dualTwistedEdges`, `twistedSubgraph`, `twistedEdgesEquivSubgraph`), first-return restricted
   dual rotation system (`twistedSubgraphRotMap`), and all-twisted dual subgraph re-embedding
   (`dualSubgraphReembed`).
3. **Orientability bridge**: parity characterization of orientable re-embeddings via dual vertex
   degrees (`reembed_isOrientable_iff_even_degree`).

## Main declarations

* `Papers.«arxiv-2407.17972».isWagnerPlanar_of_isSpherical`,
  `Papers.«arxiv-2407.17972».exists_spherical_rotationMap_of_threeConnected`,
  `Papers.«arxiv-2407.17972».planarRotMap`, `Papers.«arxiv-2407.17972».planarDualGraph`,
  `Papers.«arxiv-2407.17972».dualGraphReverseIso`,
  `Papers.«arxiv-2407.17972».isWagnerPlanar_dualGraph`,
  `Papers.«arxiv-2407.17972».spherical_euler_formula`.
* `Papers.«arxiv-2407.17972».dualDartBij`, `Papers.«arxiv-2407.17972».dualEdgeBij`,
  `Papers.«arxiv-2407.17972».dualRotMap`, `Papers.«arxiv-2407.17972».dualTwistedEdges`,
  `Papers.«arxiv-2407.17972».twistedSubgraph`,
  `Papers.«arxiv-2407.17972».twistedEdgesEquivSubgraph`,
  `Papers.«arxiv-2407.17972».twistedSubgraphRotMap`,
  `Papers.«arxiv-2407.17972».dualSubgraphReembed`.
* `Papers.«arxiv-2407.17972».reembed_isOrientable_iff_even_degree`.

## Source correspondence

* `Strong_Graph_Embeddings.tex`: `\label{sec:reembedding}`,
  `\label{theorem:enami}`, `\label{def:dualcycles}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. Planarity and Whitney Dual Canonicalization -/

private lemma connected_and_nonempty_dart_of_threeConnected {V : Type*} [Finite V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) :
    G.Connected ∧ (∀ v : V, ∃ w : V, G.Adj v w) ∧ Nonempty G.Dart := by
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have hconn : G.Connected := (isVertexConnected_two_iff.mp h2).2.1
  have hcard : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨w₁, _, _, hadj, _⟩ := RotationMap.exists_two_neighbors_of_twoConnected h2 hcard v
    exact ⟨w₁, hadj⟩
  have hneV : Nonempty V := (Nat.card_pos_iff.mp (show 0 < Nat.card V by omega)).1
  obtain ⟨v₀⟩ := hneV
  obtain ⟨w₀, hadj₀⟩ := hnoiso v₀
  exact ⟨hconn, hnoiso, ⟨⟨(v₀, w₀), hadj₀⟩⟩⟩

/-- Every connected finite graph with at least one edge admitting a spherical rotation map is
Wagner-planar. -/
theorem isWagnerPlanar_of_isSpherical {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) [hne : Nonempty G.Dart] {M : RotationMap G} (hM : M.IsSpherical) :
    G.IsWagnerPlanar := by
  have hrev_sph : M.reverse.IsSpherical := hM.reverse
  have heuler_nat := (M.reverse.isSpherical_iff_of_connected hconn).mp hrev_sph
  have hdrev : dartRev G = paDartSymm G := by ext d <;> rfl
  have hfp_eq : M.reverse.facePerm = (paDartSymm G).permCongr (dartRev G * M.rot⁻¹) := by
    ext d : 1
    simp [RotationMap.facePerm_apply, RotationMap.reverse_rot, paDartSymm_apply, dartRev_apply]
  have hfp_orb : orbitCount (dartRev G * M.rot⁻¹) = orbitCount M.reverse.facePerm := by
    rw [hfp_eq, Equiv.orbitCount_permCongr]
  let P : PlanarRotation G :=
    { rot := M.rot⁻¹
      fst_rot := M.fst_rot_inv
      sameCycle_of_fst_eq := fun d₁ d₂ h ↦ by
        rw [← M.reverse_rot]; exact M.reverse.sameCycle_rot h
      euler_eq_two := by
        rw [hfp_orb, ← M.reverse_rot, hdrev]
        omega }
  exact P.isWagnerPlanar hconn hne

/-- Every finite 3-connected Wagner-planar graph admits a spherical rotation map. -/
theorem exists_spherical_rotationMap_of_threeConnected {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    ∃ M : RotationMap G, M.IsSpherical :=
  (IsSubdivThreeConn.base h3).exists_spherical_rotationMap hplan

/-- Canonical spherical rotation map associated to a finite 3-connected Wagner-planar graph. -/
noncomputable def planarRotMap {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) : RotationMap G :=
  (exists_spherical_rotationMap_of_threeConnected h3 hplan).choose

/-- `planarRotMap h3 hplan` is spherical. -/
theorem planarRotMap_isSpherical {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    (planarRotMap h3 hplan).IsSpherical :=
  (exists_spherical_rotationMap_of_threeConnected h3 hplan).choose_spec

/-- By Whitney's uniqueness theorem, every spherical rotation map on a finite 3-connected planar
graph equals `planarRotMap h3 hplan` or its reversal. -/
theorem eq_planarRotMap_or_reverse {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) {M : RotationMap G}
    (hM : M.IsSpherical) :
    M = planarRotMap h3 hplan ∨ M = (planarRotMap h3 hplan).reverse :=
  (planarRotMap_isSpherical h3 hplan).eq_or_eq_reverse_of_threeConnected h3 hM

/-- Canonical planar dual graph of a finite 3-connected Wagner-planar graph. -/
noncomputable def planarDualGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    SimpleGraph (planarRotMap h3 hplan).Face :=
  dualGraph (planarRotMap h3 hplan)

/-- Definitional unfolding of `planarDualGraph`. -/
theorem planarDualGraph_def {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    planarDualGraph h3 hplan = dualGraph (planarRotMap h3 hplan) := rfl

@[simp, grind =] theorem planarDualGraph_adj_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar)
    {f₁ f₂ : (planarRotMap h3 hplan).Face} :
    (planarDualGraph h3 hplan).Adj f₁ f₂ ↔ (dualGraph (planarRotMap h3 hplan)).Adj f₁ f₂ :=
  Iff.rfl

/-- Canonical graph isomorphism `dualGraph M.reverse ≃g dualGraph M` sending
`M.reverse.faceOf d` to `M.faceOf d.symm`. -/
noncomputable def dualGraphReverseIso {V : Type*} {G : SimpleGraph V} (M : RotationMap G) :
    dualGraph M.reverse ≃g dualGraph M :=
  { Quotient.congr (paDartSymm G) (fun _ _ ↦ M.sameCycle_facePerm_reverse_iff) with
    map_rel_iff' := fun {f₁ f₂} ↦ Quotient.inductionOn₂ f₁ f₂ fun d₁ d₂ ↦ by
      change (dualGraph M).Adj (M.faceOf d₁.symm) (M.faceOf d₂.symm) ↔
        (dualGraph M.reverse).Adj (M.reverse.faceOf d₁) (M.reverse.faceOf d₂)
      rw [dualGraph_adj_iff, dualGraph_adj_iff]
      have hne_iff : M.faceOf d₁.symm ≠ M.faceOf d₂.symm ↔
          M.reverse.faceOf d₁ ≠ M.reverse.faceOf d₂ :=
        not_congr ((M.faceOf_eq_iff).trans
          (M.sameCycle_facePerm_reverse_iff.symm.trans (M.reverse.faceOf_eq_iff).symm))
      refine and_congr hne_iff ⟨fun ⟨d, hd1, hd2⟩ ↦ ⟨d.symm, ?_, ?_⟩,
        fun ⟨d, hd1, hd2⟩ ↦ ⟨d.symm, ?_, ?_⟩⟩
      · rw [M.reverse.faceOf_eq_iff, M.sameCycle_facePerm_reverse_iff, Dart.symm_symm,
          ← M.faceOf_eq_iff, hd1]
      · rw [Dart.symm_symm, M.reverse.faceOf_eq_iff, M.sameCycle_facePerm_reverse_iff,
          ← M.faceOf_eq_iff, hd2]
      · rw [M.faceOf_eq_iff, ← M.sameCycle_facePerm_reverse_iff, ← M.reverse.faceOf_eq_iff, hd1]
      · rw [M.faceOf_eq_iff, ← M.sameCycle_facePerm_reverse_iff, ← M.reverse.faceOf_eq_iff, hd2] }

@[simp, grind =] theorem dualGraphReverseIso_apply_faceOf {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (d : G.Dart) :
    dualGraphReverseIso M (M.reverse.faceOf d) = M.faceOf d.symm := rfl

@[simp, grind =] theorem dualGraphReverseIso_symm_apply_faceOf {V : Type*} {G : SimpleGraph V}
    (M : RotationMap G) (d : G.Dart) :
    (dualGraphReverseIso M).symm (M.faceOf d) = M.reverse.faceOf d.symm := rfl

/-- The dual graph of any spherical rotation map on a finite 3-connected graph is Wagner-planar. -/
theorem isWagnerPlanar_dualGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    (dualGraph M).IsWagnerPlanar := by
  obtain ⟨hconn, _, hneD⟩ := connected_and_nonempty_dart_of_threeConnected h3
  have _ : Nonempty G.Dart := hneD
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have hconn_dual : (dualGraph M).Connected := dualGraph_connected M hconn
  have _ : Nonempty (dualGraph M).Dart :=
    hneD.map (M.dualDartEquiv (hM.faceOf_ne_faceOf_symm h3)
      (fun _ _ ↦ hM.edge_eq_of_faceOf_eq h3))
  exact isWagnerPlanar_of_isSpherical hconn_dual (hM.threeConnectedDualRotationMap_isSpherical h3)

/-- Euler's polyhedral formula `(Nat.card V : ℤ) - Nat.card G.edgeSet + Nat.card M.Face = 2` for a
spherical rotation map on a finite 3-connected graph. -/
theorem spherical_euler_formula {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (Nat.card M.Face : ℤ) = 2 := by
  obtain ⟨hconn, hnoiso, hneD⟩ := connected_and_nonempty_dart_of_threeConnected h3
  have _ : Nonempty G.Dart := hneD
  have hs := (M.isSpherical_iff_of_connected hconn).mp hM
  rw [M.orbitCount_rot_eq_card hnoiso, RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet G,
    TauCeti.orbitCount_def, ← RotationMap.two_mul_card_edgeSet_eq_card_dart G] at hs
  have hface : Nat.card (Quotient (Perm.SameCycle.setoid M.facePerm)) = Nat.card M.Face := rfl
  rw [hface] at hs
  omega

/-! ### 2. Dual Re-Embedding Setup and Twisted Subgraph Bijection -/

/-- Canonical dart bijection `G.Dart ≃ (dualGraph M).Dart` for a finite 3-connected spherical
rotation map. -/
noncomputable def dualDartBij {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    G.Dart ≃ (dualGraph M).Dart :=
  M.dualDartEquiv (hM.faceOf_ne_faceOf_symm h3) (fun _ _ ↦ hM.edge_eq_of_faceOf_eq h3)

theorem dualDartBij_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    dualDartBij hM h3 =
      M.dualDartEquiv (hM.faceOf_ne_faceOf_symm h3) (fun _ _ ↦ hM.edge_eq_of_faceOf_eq h3) := rfl

@[simp, grind =] theorem dualDartBij_fst {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (d : G.Dart) :
    (dualDartBij hM h3 d).fst = M.faceOf d := rfl

@[simp, grind =] theorem dualDartBij_snd {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (d : G.Dart) :
    (dualDartBij hM h3 d).snd = M.faceOf d.symm := rfl

@[simp, grind =] theorem dualDartBij_edge {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (d : G.Dart) :
    (dualDartBij hM h3 d).edge = s(M.faceOf d, M.faceOf d.symm) := rfl

@[simp, grind =] theorem dualDartBij_symm_dart {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (d : G.Dart) :
    dualDartBij hM h3 d.symm = (dualDartBij hM h3 d).symm :=
  M.dualDartEquiv_symm_dart _ _ d

@[simp, grind =] theorem dualDartBij_symm_faceOf {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (e : (dualGraph M).Dart) :
    M.faceOf ((dualDartBij hM h3).symm e) = e.fst :=
  M.dualDartEquiv_symm_faceOf _ _ e

@[simp, grind =] theorem dualDartBij_symm_faceOf_symm {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (e : (dualGraph M).Dart) :
    M.faceOf ((dualDartBij hM h3).symm e).symm = e.snd :=
  M.dualDartEquiv_symm_faceOf_symm _ _ e

@[simp, grind =] theorem dualDartBij_symm_symm_dart {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (e : (dualGraph M).Dart) :
    (dualDartBij hM h3).symm e.symm = ((dualDartBij hM h3).symm e).symm :=
  M.dualDartEquiv_symm_symm_dart _ _ e

/-- Canonical edge bijection `G.edgeSet ≃ (dualGraph M).edgeSet` for a finite 3-connected
spherical rotation map. -/
noncomputable def dualEdgeBij {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    G.edgeSet ≃ (dualGraph M).edgeSet :=
  dualEdgeEquiv M (hM.faceOf_ne_faceOf_symm h3) (fun _ _ ↦ hM.edge_eq_of_faceOf_eq h3)

theorem dualEdgeBij_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    dualEdgeBij hM h3 =
      dualEdgeEquiv M (hM.faceOf_ne_faceOf_symm h3) (fun _ _ ↦ hM.edge_eq_of_faceOf_eq h3) := rfl

@[simp, grind =] theorem dualEdgeBij_apply_dart {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (d : G.Dart)
    (hm : d.edge ∈ G.edgeSet) :
    (dualEdgeBij hM h3 ⟨d.edge, hm⟩).1 = s(M.faceOf d, M.faceOf d.symm) :=
  dualEdgeEquiv_apply_dart M _ _ d

/-- Canonical spherical dual rotation map on `dualGraph M`. -/
noncomputable def dualRotMap {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    RotationMap (dualGraph M) :=
  hM.threeConnectedDualRotationMap h3

theorem dualRotMap_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    dualRotMap hM h3 = hM.threeConnectedDualRotationMap h3 := rfl

theorem dualRotMap_isSpherical {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    (dualRotMap hM h3).IsSpherical :=
  hM.threeConnectedDualRotationMap_isSpherical h3

theorem dualRotMap_rot_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    (dualRotMap hM h3).rot = (dualDartBij hM h3).permCongr M.facePerm :=
  M.dualRotationMap_rot_def _ _

theorem dualRotMap_facePerm_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    (dualRotMap hM h3).facePerm = (dualDartBij hM h3).permCongr M.rot :=
  M.dualRotationMap_facePerm_eq _ _

@[simp, grind =] theorem dualRotMap_rot_apply_dualDartBij {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (d : G.Dart) :
    (dualRotMap hM h3).rot (dualDartBij hM h3 d) = dualDartBij hM h3 (M.facePerm d) := by
  rw [dualRotMap_rot_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem dualRotMap_rot_inv_apply_dualDartBij {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (d : G.Dart) :
    (dualRotMap hM h3).rot⁻¹ (dualDartBij hM h3 d) = dualDartBij hM h3 (M.facePerm⁻¹ d) := by
  apply (dualRotMap hM h3).rot.injective
  simp [Perm.inv_def]

@[simp, grind =] theorem dualRotMap_rot_iterate_dualDartBij {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (k : ℕ) (d : G.Dart) :
    ((dualRotMap hM h3).rot^[k]) (dualDartBij hM h3 d) =
      dualDartBij hM h3 ((M.facePerm^[k]) d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, dualRotMap_rot_apply_dualDartBij,
      (Function.iterate_succ_apply' M.facePerm k d).symm]

@[grind =] theorem dualRotMap_rot_inv_iterate_dualDartBij {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (k : ℕ) (d : G.Dart) :
    (((dualRotMap hM h3).rot⁻¹ : Perm (dualGraph M).Dart)^[k]) (dualDartBij hM h3 d) =
      dualDartBij hM h3 (((M.facePerm⁻¹ : Perm G.Dart)^[k]) d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, dualRotMap_rot_inv_apply_dualDartBij,
      (Function.iterate_succ_apply' (M.facePerm⁻¹ : Perm G.Dart) k d).symm]

/-- The set of dual edges $\mathcal{T}^\ast \subseteq E(G^\ast)$ dual to a set `T` of primal
edges. -/
def dualTwistedEdges {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) : Set (Sym2 M.Face) :=
  {e | ∃ d : G.Dart, d.edge ∈ T ∧ (dualDartBij hM h3 d).edge = e}

theorem dualTwistedEdges_def {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    dualTwistedEdges hM h3 T =
      {e | ∃ d : G.Dart, d.edge ∈ T ∧ s(M.faceOf d, M.faceOf d.symm) = e} :=
  rfl

@[simp, grind =] theorem mem_dualTwistedEdges_dart_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (d : G.Dart) :
    s(M.faceOf d, M.faceOf d.symm) ∈ dualTwistedEdges hM h3 T ↔ d.edge ∈ T := by
  refine ⟨?_, fun hd ↦ ⟨d, hd, rfl⟩⟩
  rintro ⟨d', hd', heq⟩
  rw [dualDartBij_edge, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← hM.edge_eq_of_faceOf_eq h3 h1 h2]
  · have h2' : M.faceOf d'.symm = M.faceOf d.symm.symm := by simpa using h2
    have hedge := hM.edge_eq_of_faceOf_eq h3 h1 h2'
    rw [Dart.edge_symm] at hedge
    rwa [← hedge]

theorem dualTwistedEdges_subset_edgeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    dualTwistedEdges hM h3 T ⊆ (dualGraph M).edgeSet := by
  rintro _ ⟨d, _, rfl⟩
  exact (dualDartBij hM h3 d).edge_mem

/-- The twisted subgraph $H_{\mathcal{T}} \subseteq G^\ast$ edge-induced by `dualTwistedEdges`. -/
def twistedSubgraph {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    (dualGraph M).Subgraph :=
  edgeSubgraph (dualGraph M) (dualTwistedEdges hM h3 T)

theorem twistedSubgraph_def {V : Type*} [Finite V] {G : SimpleGraph V} {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    twistedSubgraph hM h3 T = edgeSubgraph (dualGraph M) (dualTwistedEdges hM h3 T) := rfl

@[simp, grind =] theorem twistedSubgraph_edgeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    (twistedSubgraph hM h3 T).edgeSet = dualTwistedEdges hM h3 T :=
  (edgeSubgraph_edgeSet _ _).trans (Set.inter_eq_left.mpr (dualTwistedEdges_subset_edgeSet hM h3 T))

@[simp, grind =] theorem twistedSubgraph_adj_dart_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (d : G.Dart) :
    (twistedSubgraph hM h3 T).Adj (M.faceOf d) (M.faceOf d.symm) ↔ d.edge ∈ T := by
  rw [twistedSubgraph_def, edgeSubgraph_adj_iff, mem_dualTwistedEdges_dart_iff]
  exact and_iff_right (dualDartBij hM h3 d).adj

@[grind =] theorem twistedSubgraph_adj_dualDartBij_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : Set (Sym2 V)) (d : G.Dart) :
    (twistedSubgraph hM h3 T).Adj (dualDartBij hM h3 d).fst (dualDartBij hM h3 d).snd ↔
      d.edge ∈ T :=
  twistedSubgraph_adj_dart_iff hM h3 T d

@[simp, grind =] theorem mem_twistedSubgraph_verts_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    {f : M.Face} :
    f ∈ (twistedSubgraph hM h3 T).verts ↔ ∃ d : G.Dart, M.faceOf d = f ∧ d.edge ∈ T := by
  rw [twistedSubgraph_def, mem_edgeSubgraph_verts_iff]
  constructor
  · rintro ⟨g, _, d, hd, heq⟩
    rw [dualDartBij_edge, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact ⟨d, rfl, hd⟩
    · exact ⟨d.symm, rfl, by simpa using hd⟩
  · rintro ⟨d, rfl, hd⟩
    exact ⟨M.faceOf d.symm, (dualDartBij hM h3 d).adj, d, hd, rfl⟩

/-- `twistedSubgraph hM h3 T` has no isolated vertices. -/
theorem twistedSubgraph_no_isolated {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (v : (twistedSubgraph hM h3 T).verts) :
    ∃ w : (twistedSubgraph hM h3 T).verts, (twistedSubgraph hM h3 T).coe.Adj v w :=
  edgeSubgraph_no_isolated _ _ v

/-- Every twisted subgraph `twistedSubgraph hM h3 T` is Wagner-planar. -/
theorem twistedSubgraph_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    (twistedSubgraph hM h3 T).coe.IsWagnerPlanar :=
  (isWagnerPlanar_dualGraph hM h3).of_isMinor
    (IsMinor.of_injective_of_adj Subtype.val_injective
      fun _ _ h ↦ (twistedSubgraph hM h3 T).adj_sub h)

/-- Canonical bijection between twisted edge sets `T ⊆ G.edgeSet` and subgraphs of `dualGraph M`
without isolated vertices. -/
noncomputable def twistedEdgesEquivSubgraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) :
    {T : Set (Sym2 V) // T ⊆ G.edgeSet} ≃
      {H : (dualGraph M).Subgraph // ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w} where
  toFun T := ⟨twistedSubgraph hM h3 T.1, twistedSubgraph_no_isolated hM h3 T.1⟩
  invFun H :=
    ⟨{e | ∃ d : G.Dart, d.edge = e ∧ s(M.faceOf d, M.faceOf d.symm) ∈ H.1.edgeSet},
      by rintro _ ⟨d, rfl, _⟩; exact d.edge_mem⟩
  left_inv T := Subtype.ext <| by
    ext e
    constructor
    · rintro ⟨d, rfl, hmem⟩
      rw [Subgraph.mem_edgeSet, twistedSubgraph_adj_dart_iff] at hmem
      exact hmem
    · intro he
      have heG : e ∈ G.edgeSet := T.2 he
      induction e using Sym2.ind with | _ u v =>
      let d : G.Dart := ⟨(u, v), G.mem_edgeSet.mp heG⟩
      refine ⟨d, rfl, ?_⟩
      rw [Subgraph.mem_edgeSet, twistedSubgraph_adj_dart_iff]
      exact he
  right_inv H := Subtype.ext <| by
    let T_H : Set (Sym2 V) :=
      {e | ∃ d : G.Dart, d.edge = e ∧ s(M.faceOf d, M.faceOf d.symm) ∈ H.1.edgeSet}
    change twistedSubgraph hM h3 T_H = H.1
    rw [Subgraph.eq_edgeSubgraph_of_no_isolated H.1 H.2, twistedSubgraph_def]
    congr 1
    ext e'
    constructor
    · rintro ⟨d, ⟨d', hd', hmem⟩, rfl⟩
      rcases dart_eq_or_eq_symm_of_edge_eq hd' with rfl | rfl
      · exact hmem
      · simpa [Sym2.eq_swap] using hmem
    · intro he'
      have he'D : e' ∈ (dualGraph M).edgeSet := H.1.edgeSet_subset he'
      induction e' using Sym2.ind with | _ f₁ f₂ =>
      obtain ⟨_, d, rfl, rfl⟩ := (dualGraph_adj_iff M).mp ((dualGraph M).mem_edgeSet.mp he'D)
      exact ⟨d, ⟨d, rfl, he'⟩, rfl⟩

@[simp, grind =] theorem twistedEdgesEquivSubgraph_apply {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (T : {T : Set (Sym2 V) // T ⊆ G.edgeSet}) :
    (twistedEdgesEquivSubgraph hM h3 T).1 = twistedSubgraph hM h3 T.1 := rfl

theorem twistedEdgesEquivSubgraph_symm_apply {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (H : {H : (dualGraph M).Subgraph // ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w}) :
    ((twistedEdgesEquivSubgraph hM h3).symm H).1 =
      {e | ∃ d : G.Dart, d.edge = e ∧ s(M.faceOf d, M.faceOf d.symm) ∈ H.1.edgeSet} := rfl

@[simp, grind =] theorem mem_twistedEdgesEquivSubgraph_symm_dart_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (H : {H : (dualGraph M).Subgraph // ∀ v : H.verts, ∃ w : H.verts, H.coe.Adj v w})
    (d : G.Dart) :
    d.edge ∈ ((twistedEdgesEquivSubgraph hM h3).symm H).1 ↔
      H.1.Adj (M.faceOf d) (M.faceOf d.symm) := by
  rw [twistedEdgesEquivSubgraph_symm_apply]
  constructor
  · rintro ⟨d', hd', hmem⟩
    rcases dart_eq_or_eq_symm_of_edge_eq hd' with rfl | rfl
    · exact Subgraph.mem_edgeSet.mp hmem
    · exact (Subgraph.mem_edgeSet.mp hmem).symm
  · intro hadj
    exact ⟨d, rfl, Subgraph.mem_edgeSet.mpr hadj⟩

/-- First-return restricted spherical rotation map on `twistedSubgraph hM h3 T`. -/
noncomputable def twistedSubgraphRotMap {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    RotationMap (twistedSubgraph hM h3 T).coe :=
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  (dualRotMap hM h3).restrictSubgraph (twistedSubgraph hM h3 T)
    (twistedSubgraph_no_isolated hM h3 T)

theorem twistedSubgraphRotMap_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    twistedSubgraphRotMap hM h3 T =
      @RotationMap.restrictSubgraph M.Face (dualGraph M)
        (let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
         Quotient.finite _)
        (dualRotMap hM h3) (twistedSubgraph hM h3 T) (twistedSubgraph_no_isolated hM h3 T) := rfl

theorem twistedSubgraphRotMap_isSpherical {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    (twistedSubgraphRotMap hM h3 T).IsSpherical := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  exact (dualRotMap_isSpherical hM h3).restrictSubgraph _ _

/-- The all-twisted embedding scheme $\beta_{\mathcal{T}^\ast}(H_{\mathcal{T}})$ on the twisted
subgraph `twistedSubgraph hM h3 T`. -/
noncomputable def dualSubgraphReembed {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    EmbeddingScheme (twistedSubgraph hM h3 T).coe :=
  EmbeddingScheme.reembed (twistedSubgraphRotMap hM h3 T) Set.univ

theorem dualSubgraphReembed_def {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    dualSubgraphReembed hM h3 T =
      EmbeddingScheme.reembed (twistedSubgraphRotMap hM h3 T) Set.univ := rfl

@[simp, grind =] theorem dualSubgraphReembed_rotMap {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V)) :
    (dualSubgraphReembed hM h3 T).rotMap = twistedSubgraphRotMap hM h3 T := rfl

@[simp, grind =] theorem dualSubgraphReembed_sig {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    (d : (twistedSubgraph hM h3 T).coe.Dart) :
    (dualSubgraphReembed hM h3 T).sig d = false :=
  (EmbeddingScheme.reembed_sig_eq_false_iff _ Set.univ d).mpr (Set.mem_univ _)

/-! ### 3. Orientability Bridge -/

private lemma zmod2_natCast_eq_zero_iff_even (n : ℕ) : ((n : ZMod 2) = 0) ↔ Even n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ ?_⟩
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [show k + k = 2 * k by omega, Nat.cast_mul, h2, zero_mul]
  · refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ by omega⟩
    exfalso
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add] at h
    exact one_ne_zero h

private lemma walkSign_reembed_eq_true_iff_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (M : RotationMap G) (T : Set (Sym2 V))
    [DecidablePred (· ∈ T)] {a b : V} (p : G.Walk a b) :
    (EmbeddingScheme.reembed M T).walkSign p = true ↔
      ∑ e : G.edgeSet, walkEdgeParity p e.1 * (if e.1 ∈ T then (1 : ZMod 2) else 0) = 0 := by
  classical
  induction p with
  | nil =>
    simp [EmbeddingScheme.walkSign_nil, walkEdgeParity_nil]
  | @cons u v w huv q ih =>
    rw [EmbeddingScheme.walkSign_cons]
    have hsum : ∑ e : G.edgeSet,
        walkEdgeParity (Walk.cons huv q) e.1 * (if e.1 ∈ T then (1 : ZMod 2) else 0) =
        (if s(u, v) ∈ T then (1 : ZMod 2) else 0) +
          ∑ e : G.edgeSet, walkEdgeParity q e.1 * (if e.1 ∈ T then (1 : ZMod 2) else 0) := by
      have hcongr : ∀ e : G.edgeSet,
          walkEdgeParity (Walk.cons huv q) e.1 * (if e.1 ∈ T then (1 : ZMod 2) else 0) =
            (if e = ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ then
              (if s(u, v) ∈ T then (1 : ZMod 2) else 0) else 0) +
              walkEdgeParity q e.1 * (if e.1 ∈ T then (1 : ZMod 2) else 0) := fun e ↦ by
        rw [walkEdgeParity_cons, add_mul]
        congr 1
        by_cases he : e.1 = s(u, v)
        · have he' : e = ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := Subtype.ext he
          subst he'; simp
        · have he' : e ≠ ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ := fun h ↦ he (congrArg Subtype.val h)
          simp [he, he']
      simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
    set s := ∑ e : G.edgeSet, walkEdgeParity q e.1 * (if e.1 ∈ T then (1 : ZMod 2) else 0)
    by_cases hT : s(u, v) ∈ T
    · have hsig : (EmbeddingScheme.reembed M T).sig ⟨(u, v), huv⟩ = false :=
        (EmbeddingScheme.reembed_sig_eq_false_iff M T ⟨(u, v), huv⟩).mpr hT
      simp only [hsig, hT, ite_true]
      cases hws : (EmbeddingScheme.reembed M T).walkSign q
      · simp only [beq_self_eq_true, true_iff]
        have hs0 : s ≠ 0 := mt ih.mpr (by simp [hws])
        exact (by decide : ∀ x : ZMod 2, x ≠ 0 → 1 + x = 0) s hs0
      · rw [ih.mp hws]; decide
    · have hsig : (EmbeddingScheme.reembed M T).sig ⟨(u, v), huv⟩ = true :=
        (EmbeddingScheme.reembed_sig_eq_true_iff M T ⟨(u, v), huv⟩).mpr hT
      simp only [hsig, hT, ite_false, zero_add, Bool.true_beq, ih]

private lemma sum_faceBoundaryMap_single_mul_indicator {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G}
    (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    [DecidablePred (· ∈ T)] [DecidableEq M.Face]
    [DecidablePred (· ∈ (twistedSubgraph hM h3 T).verts)]
    [Fintype (twistedSubgraph hM h3 T).verts]
    [DecidableRel (twistedSubgraph hM h3 T).coe.Adj] (f : M.Face) :
    ∑ e : G.edgeSet,
        M.faceBoundaryMap (Pi.single f 1) e * (if e.1 ∈ T then (1 : ZMod 2) else 0) =
      if hf : f ∈ (twistedSubgraph hM h3 T).verts then
        (((twistedSubgraph hM h3 T).coe.degree ⟨f, hf⟩ : ℕ) : ZMod 2)
      else 0 := by
  classical
  let H := twistedSubgraph hM h3 T
  have hterm : ∀ e : G.edgeSet,
      M.faceBoundaryMap (Pi.single f 1) e * (if e.1 ∈ T then (1 : ZMod 2) else 0) =
        if f ∈ (dualEdgeBij hM h3 e).1 ∧ (dualEdgeBij hM h3 e).1 ∈ H.edgeSet then
          (1 : ZMod 2)
        else 0 := fun e ↦ by
    let d := chooseDart e
    have he : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext (chooseDart_edge e).symm
    rw [he, M.faceBoundaryMap_apply_dart, dualEdgeBij_apply_dart, twistedSubgraph_edgeSet,
      mem_dualTwistedEdges_dart_iff]
    simp only [Sym2.mem_iff]
    have hne : M.faceOf d ≠ M.faceOf d.symm := hM.faceOf_ne_faceOf_symm h3 d
    by_cases hT : d.edge ∈ T
    · simp only [hT, ite_true, mul_one, and_true]
      by_cases hf1 : f = M.faceOf d
      · subst hf1; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
      · by_cases hf2 : f = M.faceOf d.symm
        · subst hf2; simp [Pi.single_eq_of_ne hne, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (Ne.symm hf1), Pi.single_eq_of_ne (Ne.symm hf2)]
          simp [hf1, hf2]
    · simp [hT]
  simp_rw [hterm]
  have _ : Fintype (dualGraph M).edgeSet := Fintype.ofEquiv G.edgeSet (dualEdgeBij hM h3)
  rw [Equiv.sum_comp (dualEdgeBij hM h3)
    (fun e' : (dualGraph M).edgeSet ↦ if f ∈ e'.1 ∧ e'.1 ∈ H.edgeSet then (1 : ZMod 2) else 0)]
  split_ifs with hf
  · let S := Finset.univ.filter fun e' : (dualGraph M).edgeSet ↦ f ∈ e'.1 ∧ e'.1 ∈ H.edgeSet
    have hsum_card : (∑ e' : (dualGraph M).edgeSet,
        if f ∈ e'.1 ∧ e'.1 ∈ H.edgeSet then (1 : ZMod 2) else 0) = (S.card : ZMod 2) := by
      rw [← Finset.sum_filter]; simp [S]
    rw [hsum_card, ← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
    congr 1
    rw [← card_neighborSet_eq_degree]
    refine (Nat.card_congr <| Equiv.ofBijective (α := S) (β := H.coe.neighborSet ⟨f, hf⟩)
      (fun x ↦
        let hx := (Finset.mem_filter.mp x.2).2
        let g := Sym2.Mem.other hx.1
        have hfg : x.1.1 = s(f, g) := (Sym2.other_spec hx.1).symm
        have hadj : H.Adj f g := Subgraph.mem_edgeSet.mp (hfg ▸ hx.2)
        ⟨⟨g, H.edge_vert hadj.symm⟩, hadj⟩)
      ⟨fun x₁ x₂ h ↦ ?_, fun ⟨⟨g, hg⟩, hadj⟩ ↦ ?_⟩).trans
      (by convert Nat.card_eq_fintype_card (α := H.coe.neighborSet ⟨f, hf⟩))
    · have hx₁ := (Finset.mem_filter.mp x₁.2).2.1
      have hx₂ := (Finset.mem_filter.mp x₂.2).2.1
      have hg_eq : Sym2.Mem.other hx₁ = Sym2.Mem.other hx₂ :=
        congrArg (fun z : H.coe.neighborSet ⟨f, hf⟩ ↦ z.1.1) h
      apply Subtype.ext; apply Subtype.ext
      rw [← Sym2.other_spec hx₁, ← Sym2.other_spec hx₂, hg_eq]
    · have he_mem : s(f, g) ∈ (dualGraph M).edgeSet :=
        (dualGraph M).mem_edgeSet.mpr (H.adj_sub hadj)
      have hx_mem : (⟨s(f, g), he_mem⟩ : (dualGraph M).edgeSet) ∈ S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Sym2.mem_mk_left f g, Subgraph.mem_edgeSet.mpr hadj⟩
      refine ⟨⟨⟨s(f, g), he_mem⟩, hx_mem⟩, ?_⟩
      ext
      change Sym2.Mem.other (Sym2.mem_mk_left f g) = g
      have hspec : s(f, Sym2.Mem.other (Sym2.mem_mk_left f g)) = s(f, g) :=
        Sym2.other_spec (Sym2.mem_mk_left f g)
      rw [Sym2.eq_iff] at hspec
      rcases hspec with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (H.loopless.irrefl f (h1 ▸ hadj)).elim
  · refine Finset.sum_eq_zero fun e' _ ↦ ite_eq_right_iff.mpr fun ⟨hfe, heH⟩ ↦ False.elim ?_
    let g := Sym2.Mem.other hfe
    have hfg : e'.1 = s(f, g) := (Sym2.other_spec hfe).symm
    exact hf (H.edge_vert (Subgraph.mem_edgeSet.mp (hfg ▸ heH)))

/-- A re-embedding `EmbeddingScheme.reembed M T` of a finite 3-connected spherical graph is
orientable if and only if every vertex of the dual twisted subgraph `twistedSubgraph hM h3 T`
has even degree. -/
theorem reembed_isOrientable_iff_even_degree {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3) (T : Set (Sym2 V))
    [Fintype (twistedSubgraph hM h3 T).verts]
    [DecidableRel (twistedSubgraph hM h3 T).coe.Adj] :
    (EmbeddingScheme.reembed M T).IsOrientable ↔
      ∀ v : (twistedSubgraph hM h3 T).verts, Even ((twistedSubgraph hM h3 T).coe.degree v) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hconn, _, hneD⟩ := connected_and_nonempty_dart_of_threeConnected h3
  have _ : Nonempty G.Dart := hneD
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite _
  let H := twistedSubgraph hM h3 T
  rw [EmbeddingScheme.isOrientable_iff_forall_closed_walkSign]
  constructor
  · intro horient ⟨f, hf⟩
    obtain ⟨d₀, rfl, _⟩ := (mem_twistedSubgraph_verts_iff hM h3 T).mp hf
    have h2 := isVertexConnected_two_of_three h3
    have hcard3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
    have hc := hM.isCycle_faceCycle h2 hcard3 d₀
    have hws := (walkSign_reembed_eq_true_iff_sum M T (M.faceCycle d₀)).mp
      (horient d₀.fst (M.faceCycle d₀))
    have hpar_eq : ∀ e : G.edgeSet,
        walkEdgeParity (M.faceCycle d₀) e.1 = M.faceBoundaryMap (Pi.single (M.faceOf d₀) 1) e := by
      intro e
      let d := chooseDart e
      have he : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext (chooseDart_edge e).symm
      rw [he, walkEdgeParity_of_edges_nodup _ hc.edges_nodup, M.mem_faceCycle_edges_iff,
        M.faceBoundaryMap_apply_dart]
      have hne : M.faceOf d ≠ M.faceOf d.symm := hM.faceOf_ne_faceOf_symm h3 d
      have hedge_iff : M.edgeInFace (M.faceOf d₀) d.edge ↔
          M.faceOf d = M.faceOf d₀ ∨ M.faceOf d.symm = M.faceOf d₀ := by
        refine ⟨fun ⟨d', hd', heq⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨d, h1, rfl⟩)
          (fun h2 ↦ ⟨d.symm, h2, Dart.edge_symm d⟩)⟩
        rcases dart_eq_or_eq_symm_of_edge_eq heq with rfl | rfl
        · exact Or.inl hd'
        · exact Or.inr hd'
      by_cases h1 : M.faceOf d = M.faceOf d₀
      · have hmem : M.edgeInFace (M.faceOf d₀) d.edge := hedge_iff.mpr (Or.inl h1)
        simp only [hmem, ite_true]
        rw [← h1, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
        simp
      · by_cases h2' : M.faceOf d.symm = M.faceOf d₀
        · have hmem : M.edgeInFace (M.faceOf d₀) d.edge := hedge_iff.mpr (Or.inr h2')
          simp only [hmem, ite_true]
          rw [← h2', Pi.single_eq_of_ne hne, Pi.single_eq_same]
          simp
        · have hnmem : ¬ M.edgeInFace (M.faceOf d₀) d.edge := by
            rw [hedge_iff]; push Not; exact ⟨h1, h2'⟩
          simp only [hnmem, ite_false]
          rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2']
          simp
    simp_rw [hpar_eq] at hws
    rw [sum_faceBoundaryMap_single_mul_indicator hM h3 T (M.faceOf d₀),
      dite_eq_left_of_eq_true (eq_true hf)] at hws
    exact (zmod2_natCast_eq_zero_iff_even _).mp hws
  · intro heven u p
    rw [walkSign_reembed_eq_true_iff_sum]
    have hker : (fun e : G.edgeSet ↦ walkEdgeParity p e.1) ∈ LinearMap.ker (vertexBoundaryMap G) :=
      vertexBoundaryMap_walkEdgeParity p
    rw [← hM.range_faceBoundaryMap_eq_ker_vertexBoundaryMap hconn] at hker
    obtain ⟨U, hU⟩ := hker
    have hU_exp : M.faceBoundaryMap U =
        ∑ f : M.Face, U f • M.faceBoundaryMap (Pi.single f 1) := by
      have h1 : U = ∑ f : M.Face, U f • Pi.single f (1 : ZMod 2) := by
        ext g; simp [Pi.single_apply]
      conv_lhs => rw [h1]
      rw [map_sum]
      exact Finset.sum_congr rfl fun f _ ↦ LinearMap.map_smul _ _ _
    have hUe : ∀ e : G.edgeSet,
        walkEdgeParity p e.1 =
          ∑ f : M.Face, U f * M.faceBoundaryMap (Pi.single f 1) e := fun e ↦ by
      have h0 : walkEdgeParity p e.1 = M.faceBoundaryMap U e := (congrFun hU e).symm
      rw [h0, hU_exp, Finset.sum_apply]
      rfl
    simp_rw [hUe, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_faceBoundaryMap_single_mul_indicator hM h3 T f]
    split_ifs with hf
    · rw [(zmod2_natCast_eq_zero_iff_even _).mpr (heven ⟨f, hf⟩), mul_zero]
    · rw [mul_zero]

end Papers.arxiv_2407_17972
