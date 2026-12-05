module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Papers.arxiv_2406_06922.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Determinants and Sachs-Type Coefficients for $B_\alpha$-Matrices

This module formalizes elementary and modified elementary subgraphs, component statistics, the
principal-minor and full Harary-type determinant formulas for $B_\alpha(G)$, Harary's adjacency
determinant formula, the Sachs-type characteristic polynomial coefficient formula (with the
repaired $(2\alpha - 1)^{k - c_2(H)}$ exponent), and the determinant of the signless Laplacian
matrix from `arXiv:2406.06922v1`.

## Main declarations

- **Elementary and modified elementary subgraphs (`Papers.arxiv_2406_06922`)**:
  `IsElemSubgraph`, `isElemSubgraph_def`, `isElemSubgraph_iff`, `isElemSubgraph_iff_components`,
  `IsModElemSubgraph`, `isModElemSubgraph_def`, `isModElemSubgraph_iff`,
  `isElemSubgraph_iff_isModElemSubgraph`, `isElemSubgraph_isModElemSubgraph`,
  `isModElemSubgraph_iff_components`,
  `modElemIsoVerts`, `modElemIsoVerts_def`, `mem_modElemIsoVerts_iff`,
  `modElemVertCount`, `modElemVertCount_def`,
  `modElemEdgeCount`, `modElemEdgeCount_def`,
  `modElemCycleCount`, `modElemCycleCount_def`,
  `modElemCompCount`, `modElemCompCount_def`, `modElemCompCount_eq_sum`,
  `spanningModElemSubgraphs`, `spanningModElemSubgraphs_def`, `mem_spanningModElemSubgraphs_iff`,
  `kModElemSubgraphs`, `kModElemSubgraphs_def`, `mem_kModElemSubgraphs_iff`,
  `spanningElemSubgraphs`, `spanningElemSubgraphs_def`, `mem_spanningElemSubgraphs_iff`.
- **Determinants and Sachs-type coefficients (`Papers.arxiv_2406_06922`)**:
  `det_bAlphaMatrix_submatrix`, `det_bAlphaMatrix_eq`, `det_bAlphaMatrix_real_eq`,
  `det_adjMatrix_eq`, `coeff_bAlphaCharpoly_eq`, `det_signlessLapMatrix_eq`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`, Section 5:
- `\label{Prop5.1}` (`main.tex:946-955`): `IsElemSubgraph`, `isElemSubgraph_iff_components`,
  `spanningElemSubgraphs`, `det_adjMatrix_eq`.
- Definition of modified elementary subgraphs and component statistics (`main.tex:963-966`):
  `IsModElemSubgraph`, `isModElemSubgraph_iff_components`, `modElemIsoVerts`,
  `modElemVertCount`, `modElemEdgeCount`, `modElemCycleCount`, `modElemCompCount`,
  `modElemCompCount_eq_sum`, `spanningModElemSubgraphs`, `kModElemSubgraphs`.
- `\label{th3.1}` (`main.tex:968-1000`): `det_bAlphaMatrix_submatrix`, `det_bAlphaMatrix_eq`,
  `det_bAlphaMatrix_real_eq`.
- `\label{Cor5.1}` (`main.tex:1004-1015`): `coeff_bAlphaCharpoly_eq`.
- Determinant of $Q(G)$ (`main.tex:1033-1043`): `det_signlessLapMatrix_eq`.

## Formalization Notes

- In `\label{Cor5.1}` (`main.tex:1007`), the printed formula writes $(2\alpha - 1)^{n - c_2(H)}$
  for $k$-vertex modified elementary subgraphs $H$. Since each $k \times k$ principal minor of
  $B_\alpha(G)$ has order $k = |V(H)|$, the true exponent is $(2\alpha - 1)^{k - c_2(H)}$,
  formalized in `coeff_bAlphaCharpoly_eq`.
-/

public section

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Finset Matrix Polynomial

/-! ### 1. Elementary and Modified Elementary Subgraphs -/

section SubgraphDefs

variable {V : Type*}

/-- A subgraph `H` of `G` is a **modified elementary subgraph** if every vertex in `H.verts` has
degree at most `2` in `H` and adjacent vertices in `H` have equal `H`-degree (so on a finite vertex
set each connected component of `H` is an isolated vertex, an isolated edge, or a cycle). -/
def IsModElemSubgraph (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  (∀ v ∈ H.verts, (H.neighborSet v).ncard ≤ 2) ∧
    ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard

/-- Definitional expansion of `IsModElemSubgraph`. -/
theorem isModElemSubgraph_def (G : SimpleGraph V) (H : G.Subgraph) :
    IsModElemSubgraph G H =
      ((∀ v ∈ H.verts, (H.neighborSet v).ncard ≤ 2) ∧
        ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard) := by
  rfl

/-- Unfolding equivalence for `IsModElemSubgraph`. -/
@[simp, grind =]
theorem isModElemSubgraph_iff {G : SimpleGraph V} {H : G.Subgraph} :
    IsModElemSubgraph G H ↔
      (∀ v ∈ H.verts, (H.neighborSet v).ncard ≤ 2) ∧
        ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard := by
  exact Iff.rfl

/-- A subgraph `H` of `G` is an **elementary subgraph** if every vertex in `H.verts` has degree `1`
or `2` in `H` and adjacent vertices in `H` have equal `H`-degree (so on a finite vertex set each
connected component of `H` is an isolated edge or a cycle). -/
def IsElemSubgraph (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  (∀ v ∈ H.verts, (H.neighborSet v).ncard = 1 ∨ (H.neighborSet v).ncard = 2) ∧
    ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard

/-- Definitional expansion of `IsElemSubgraph`. -/
theorem isElemSubgraph_def (G : SimpleGraph V) (H : G.Subgraph) :
    IsElemSubgraph G H =
      ((∀ v ∈ H.verts, (H.neighborSet v).ncard = 1 ∨ (H.neighborSet v).ncard = 2) ∧
        ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard) := by
  rfl

/-- Unfolding equivalence for `IsElemSubgraph`. -/
@[simp, grind =]
theorem isElemSubgraph_iff {G : SimpleGraph V} {H : G.Subgraph} :
    IsElemSubgraph G H ↔
      (∀ v ∈ H.verts, (H.neighborSet v).ncard = 1 ∨ (H.neighborSet v).ncard = 2) ∧
        ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard := by
  exact Iff.rfl

/-- Every elementary subgraph is a modified elementary subgraph. -/
theorem isElemSubgraph_isModElemSubgraph {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsElemSubgraph G H) : IsModElemSubgraph G H :=
  ⟨fun v hv ↦ by rcases hH.1 v hv with h1 | h2 <;> omega, hH.2⟩

/-- On a finite vertex set, `H` is an elementary subgraph of `G` if and only if `H` is a modified
elementary subgraph with no isolated vertices in `H`. -/
theorem isElemSubgraph_iff_isModElemSubgraph [Finite V] {G : SimpleGraph V} {H : G.Subgraph} :
    IsElemSubgraph G H ↔ IsModElemSubgraph G H ∧ ∀ v ∈ H.verts, H.neighborSet v ≠ ∅ := by
  refine ⟨fun hH ↦ ⟨isElemSubgraph_isModElemSubgraph hH, fun v hv h0 ↦ ?_⟩,
    fun ⟨hmod, hne⟩ ↦ ⟨fun v hv ↦ ?_, hmod.2⟩⟩
  · have hnc : (H.neighborSet v).ncard = 0 := by simp [h0]
    rcases hH.1 v hv with h1 | h2 <;> omega
  · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr (hne v hv))
    have hle := hmod.1 v hv; omega

private lemma ncard_coe_toSimpleGraph_neighborSet {G : SimpleGraph V} {H : G.Subgraph}
    (C : H.coe.ConnectedComponent) (x : C.supp) :
    (C.toSimpleGraph.neighborSet x).ncard = (H.neighborSet x.1.1).ncard := by
  let f : C.supp → V := fun y ↦ y.1.1
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have heq : f '' C.toSimpleGraph.neighborSet x = H.neighborSet x.1.1 := by
    ext w; simp only [f, Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.mem_neighborSet]
    exact ⟨fun ⟨_, hadj, h⟩ ↦ h ▸ hadj, fun hxw ↦
      ⟨⟨⟨w, H.edge_vert hxw.symm⟩, C.mem_supp_of_adj_mem_supp x.2 hxw⟩, hxw, rfl⟩⟩
  rw [← heq, Set.ncard_image_of_injective _ hf]

private lemma ncard_neighborSet_eq_of_reachable {G : SimpleGraph V} {H : G.Subgraph}
    (hdeg : ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard)
    {u v : H.verts} (hr : H.coe.Reachable u v) :
    (H.neighborSet u.1).ncard = (H.neighborSet v.1).ncard := by
  obtain ⟨w⟩ := hr; induction w with
  | nil => rfl
  | @cons _ _ _ hab _ ih => exact (hdeg hab).trans ih

private lemma supp_eq_singleton_of_deg_zero [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    {C : H.coe.ConnectedComponent} {u₀ : H.verts} (hu₀ : u₀ ∈ C.supp)
    (hd0 : (H.neighborSet u₀.1).ncard = 0) : C.supp = {u₀} := by
  have hemp : H.neighborSet u₀.1 = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hd0
  ext u; simp only [Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hu₀⟩
  obtain ⟨w⟩ := C.reachable_of_mem_supp hu₀ hu
  cases w with
  | nil => rfl
  | @cons _ b _ hab _ =>
    have hb : b.1 ∈ H.neighborSet u₀.1 := hab
    rw [hemp] at hb; exact hb.elim

private lemma supp_eq_pair_of_deg_one {G : SimpleGraph V} {H : G.Subgraph}
    (hdeg : ∀ ⦃u v : V⦄, H.Adj u v → (H.neighborSet u).ncard = (H.neighborSet v).ncard)
    {C : H.coe.ConnectedComponent} {u₀ : H.verts} (hu₀ : u₀ ∈ C.supp)
    (hd1 : (H.neighborSet u₀.1).ncard = 1) :
    ∃ w' : H.verts, H.Adj u₀.1 w'.1 ∧ C.supp = {u₀, w'} := by
  obtain ⟨w, hwu₀⟩ := Set.ncard_eq_one.mp hd1
  have hadj : H.Adj u₀.1 w := by
    have hw : w ∈ H.neighborSet u₀.1 := by rw [hwu₀]; exact Set.mem_singleton w
    exact hw
  let w' : H.verts := ⟨w, H.edge_vert hadj.symm⟩
  have hw'C : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp hu₀ hadj
  have hnw : H.neighborSet w = {u₀.1} := by
    obtain ⟨z, hzw⟩ := Set.ncard_eq_one.mp ((hdeg hadj).symm.trans hd1)
    have hu₀w : u₀.1 ∈ H.neighborSet w := hadj.symm
    rw [hzw, Set.mem_singleton_iff] at hu₀w
    exact hu₀w ▸ hzw
  refine ⟨w', hadj, ?_⟩
  ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ h.elim (· ▸ hu₀) (· ▸ hw'C)⟩
  obtain ⟨p⟩ := C.reachable_of_mem_supp hu₀ hu
  have hwalk : ∀ {a b : H.verts} (q : H.coe.Walk a b),
      (a = u₀ ∨ a = w') → (b = u₀ ∨ b = w') := fun q ha ↦ by
    induction q with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      refine ih ?_
      have hy : y.1 ∈ H.neighborSet x.1 := hxy
      rcases ha with rfl | rfl
      · rw [hwu₀, Set.mem_singleton_iff] at hy; exact Or.inr (Subtype.ext hy)
      · rw [show w'.1 = w from rfl, hnw, Set.mem_singleton_iff] at hy
        exact Or.inl (Subtype.ext hy)
  exact hwalk p (Or.inl rfl)

/-- Component characterization of `IsModElemSubgraph` on a finite vertex type: `H` is a modified
elementary subgraph of `G` if and only if every connected component `C` of `H.coe` is either an
isolated vertex (`C.supp.ncard = 1`), an isolated edge (`C.supp.ncard = 2`), or a `2`-regular
connected component on at least `3` vertices (`3 ≤ C.supp.ncard`, i.e. a cycle). -/
theorem isModElemSubgraph_iff_components [Finite V] {G : SimpleGraph V} {H : G.Subgraph} :
    IsModElemSubgraph G H ↔
      ∀ C : H.coe.ConnectedComponent,
        C.supp.ncard = 1 ∨ C.supp.ncard = 2 ∨
          (3 ≤ C.supp.ncard ∧ ∀ x : C.supp, (C.toSimpleGraph.neighborSet x).ncard = 2) := by
  refine ⟨fun ⟨hle, hdeg⟩ C ↦ ?_, fun hcomp ↦ ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩⟩
  · obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
    set d := (H.neighborSet u₀.1).ncard with hd_def
    have hconst : ∀ u ∈ C.supp, (H.neighborSet u.1).ncard = d :=
      fun u hu ↦ ncard_neighborSet_eq_of_reachable hdeg (C.reachable_of_mem_supp hu hu₀)
    have hd : d ≤ 2 := hle u₀.1 u₀.2
    interval_cases d
    · exact Or.inl (by rw [supp_eq_singleton_of_deg_zero hu₀ hd_def.symm, Set.ncard_singleton])
    · obtain ⟨w', hadj, hsupp⟩ := supp_eq_pair_of_deg_one hdeg hu₀ hd_def.symm
      exact Or.inr (Or.inl (by
        rw [hsupp, Set.ncard_pair fun h ↦ hadj.ne (congrArg Subtype.val h)]))
    · refine Or.inr (Or.inr ⟨?_, fun x ↦
        (ncard_coe_toSimpleGraph_neighborSet C x).trans (hconst x.1 x.2)⟩)
      let S : Set H.verts := insert u₀ ((Subtype.val : H.verts → V) ⁻¹' H.neighborSet u₀.1)
      have hsub : S ⊆ C.supp := fun u hu ↦ (Set.mem_insert_iff.mp hu).elim (· ▸ hu₀)
        (C.mem_supp_of_adj_mem_supp hu₀)
      have himg : Subtype.val '' S = insert u₀.1 (H.neighborSet u₀.1) := by
        ext z; simp only [S, Set.mem_image, Set.mem_insert_iff, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨_, _, h, hEq⟩ ↦ hEq ▸ h.imp (congrArg Subtype.val) id,
          fun h ↦ h.elim (fun hEq ↦ ⟨u₀.1, u₀.2, Or.inl rfl, hEq.symm⟩)
            (fun hadj ↦ ⟨z, H.edge_vert hadj.symm, Or.inr hadj, rfl⟩)⟩
      have hc3 : (insert u₀.1 (H.neighborSet u₀.1)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (H.loopless.irrefl u₀.1) (Set.toFinite _), ← hd_def]
      rw [← hc3, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
  · let v' : H.verts := ⟨v, hv⟩
    let C := H.coe.connectedComponentMk v'
    let x : C.supp := ⟨v', ConnectedComponent.connectedComponentMk_mem⟩
    rw [← ncard_coe_toSimpleGraph_neighborSet C x]
    have hss : Subtype.val '' C.toSimpleGraph.neighborSet x ⊆ C.supp \ {x.1} := by
      rintro _ ⟨⟨w, hw⟩, hadj, rfl⟩
      exact ⟨hw, fun h ↦ C.toSimpleGraph.loopless.irrefl x (Subtype.ext h ▸ hadj)⟩
    have hle_pred : (C.toSimpleGraph.neighborSet x).ncard ≤ C.supp.ncard - 1 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard hss (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr x.2) (Set.toFinite _),
          Set.ncard_singleton])
    rcases hcomp C with h1 | h2 | ⟨_, hreg⟩
    · omega
    · omega
    · rw [hreg x]
  · let u' : H.verts := ⟨u, huv.fst_mem⟩
    let v' : H.verts := ⟨v, huv.snd_mem⟩
    let C := H.coe.connectedComponentMk u'
    have huC : u' ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
    have hvC : v' ∈ C.supp := C.mem_supp_of_adj_mem_supp huC huv
    have hne_uv : u' ≠ v' := fun h ↦ huv.ne (congrArg Subtype.val h)
    rcases hcomp C with h1 | h2 | ⟨_, hreg⟩
    · have := (Set.ncard_pair hne_uv).symm.trans_le
        (Set.ncard_le_ncard (Set.pair_subset huC hvC) (Set.toFinite _)); omega
    · have hpair : {u', v'} = C.supp := Set.eq_of_subset_of_ncard_le (Set.pair_subset huC hvC)
        (by rw [h2, Set.ncard_pair hne_uv]) (Set.toFinite _)
      have hnb : ∀ (a b : C.supp), a ≠ b → C.toSimpleGraph.Adj a b →
          (C.toSimpleGraph.neighborSet a).ncard = 1 := fun a b hne hab ↦ by
        have heq : C.toSimpleGraph.neighborSet a = {b} := by
          ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
          refine ⟨fun haw ↦ ?_, fun h ↦ h ▸ hab⟩
          by_cases hwa : w = a
          · exact (C.toSimpleGraph.loopless.irrefl a (hwa ▸ haw)).elim
          · have hw2 : w.1 ∈ ({u', v'} : Set H.verts) := hpair.symm ▸ w.2
            have ha2 : a.1 ∈ ({u', v'} : Set H.verts) := hpair.symm ▸ a.2
            have hb2 : b.1 ∈ ({u', v'} : Set H.verts) := hpair.symm ▸ b.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha2 hb2 hw2
            have hne_wa : w.1 ≠ a.1 := fun h ↦ hwa (Subtype.ext h)
            have hne_ab : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
            rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hw2 with hw | hw
            all_goals first
              | exact Subtype.ext (hw.trans hb.symm)
              | exact (hne_wa (hw.trans ha.symm)).elim
              | exact (hne_ab (ha.trans hb.symm)).elim
        rw [heq, Set.ncard_singleton]
      have hx_ne : (⟨u', huC⟩ : C.supp) ≠ ⟨v', hvC⟩ := fun h ↦ hne_uv (congrArg Subtype.val h)
      rw [← ncard_coe_toSimpleGraph_neighborSet C ⟨u', huC⟩,
        ← ncard_coe_toSimpleGraph_neighborSet C ⟨v', hvC⟩,
        hnb ⟨u', huC⟩ ⟨v', hvC⟩ hx_ne huv, hnb ⟨v', hvC⟩ ⟨u', huC⟩ hx_ne.symm huv.symm]
    · rw [← ncard_coe_toSimpleGraph_neighborSet C ⟨u', huC⟩,
        ← ncard_coe_toSimpleGraph_neighborSet C ⟨v', hvC⟩, hreg ⟨u', huC⟩, hreg ⟨v', hvC⟩]

/-- Component characterization of `IsElemSubgraph` on a finite vertex type: `H` is an elementary
subgraph of `G` if and only if every connected component `C` of `H.coe` is either an isolated edge
(`C.supp.ncard = 2`) or a `2`-regular connected component on at least `3` vertices
(`3 ≤ C.supp.ncard`, i.e. a cycle). -/
theorem isElemSubgraph_iff_components [Finite V] {G : SimpleGraph V} {H : G.Subgraph} :
    IsElemSubgraph G H ↔
      ∀ C : H.coe.ConnectedComponent,
        C.supp.ncard = 2 ∨
          (3 ≤ C.supp.ncard ∧ ∀ x : C.supp, (C.toSimpleGraph.neighborSet x).ncard = 2) := by
  rw [isElemSubgraph_iff_isModElemSubgraph, isModElemSubgraph_iff_components]
  refine ⟨fun ⟨hc, hne⟩ C ↦ (hc C).elim (fun h1 ↦ ?_) id,
    fun hc ↦ ⟨fun C ↦ Or.inr (hc C), fun v hv h0 ↦ ?_⟩⟩
  · obtain ⟨u₀, hsupp⟩ := Set.ncard_eq_one.mp h1
    have hu₀ : u₀ ∈ C.supp := hsupp ▸ Set.mem_singleton u₀
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr (hne u₀.1 u₀.2)
    have hwC : (⟨w, H.edge_vert hw.symm⟩ : H.verts) ∈ C.supp := C.mem_supp_of_adj_mem_supp hu₀ hw
    rw [hsupp, Set.mem_singleton_iff] at hwC
    exact (H.loopless.irrefl u₀.1 (congrArg Subtype.val hwC ▸ hw)).elim
  · let v' : H.verts := ⟨v, hv⟩
    let C := H.coe.connectedComponentMk v'
    have hvC : v' ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
    rcases hc C with h2 | ⟨_, hreg⟩
    · have hsub : C.supp ⊆ {v'} := by
        rw [supp_eq_singleton_of_deg_zero hvC
          (by rw [show v'.1 = v from rfl, h0, Set.ncard_empty])]
      have hle1 : C.supp.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      omega
    · have h0' : (C.toSimpleGraph.neighborSet ⟨v', hvC⟩).ncard = 0 := by
        rw [ncard_coe_toSimpleGraph_neighborSet, h0, Set.ncard_empty]
      have := hreg ⟨v', hvC⟩; omega

end SubgraphDefs

section ComponentStats

variable {V : Type*}

/-- The set $\mathcal{C}_2(H)$ of isolated vertices of a subgraph `H : G.Subgraph`. -/
def modElemIsoVerts {G : SimpleGraph V} (H : G.Subgraph) : Set V :=
  {v ∈ H.verts | H.neighborSet v = ∅}

/-- Definitional expansion of `modElemIsoVerts`. -/
theorem modElemIsoVerts_def {G : SimpleGraph V} (H : G.Subgraph) :
    modElemIsoVerts H = {v ∈ H.verts | H.neighborSet v = ∅} := by
  rfl

/-- Membership characterization for `modElemIsoVerts`. -/
@[simp, grind =]
theorem mem_modElemIsoVerts_iff {G : SimpleGraph V} {H : G.Subgraph} {v : V} :
    v ∈ modElemIsoVerts H ↔ v ∈ H.verts ∧ H.neighborSet v = ∅ := by
  exact Iff.rfl

/-- Number $c_2(H)$ of isolated vertices of `H : G.Subgraph`. -/
noncomputable def modElemVertCount {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  (modElemIsoVerts H).ncard

/-- Definitional expansion of `modElemVertCount`. -/
theorem modElemVertCount_def {G : SimpleGraph V} (H : G.Subgraph) :
    modElemVertCount H = (modElemIsoVerts H).ncard := by
  rfl

/-- Number $c_1(H)$ of isolated-edge components of `H : G.Subgraph`. -/
noncomputable def modElemEdgeCount {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  {e ∈ H.edgeSet | ∀ v ∈ e, (H.neighborSet v).ncard = 1}.ncard

/-- Definitional expansion of `modElemEdgeCount`. -/
theorem modElemEdgeCount_def {G : SimpleGraph V} (H : G.Subgraph) :
    modElemEdgeCount H = {e ∈ H.edgeSet | ∀ v ∈ e, (H.neighborSet v).ncard = 1}.ncard := by
  rfl

/-- Number $c(H)$ of cycle components (components containing a vertex of `H`-degree `2`) of
`H : G.Subgraph`. -/
noncomputable def modElemCycleCount {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  {C : H.coe.ConnectedComponent | ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 2}.ncard

/-- Definitional expansion of `modElemCycleCount`. -/
theorem modElemCycleCount_def {G : SimpleGraph V} (H : G.Subgraph) :
    modElemCycleCount H =
      {C : H.coe.ConnectedComponent | ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 2}.ncard := by
  rfl

/-- Total number $p(H)$ of connected components of `H.coe`. -/
noncomputable def modElemCompCount {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  Nat.card H.coe.ConnectedComponent

/-- Definitional expansion of `modElemCompCount`. -/
theorem modElemCompCount_def {G : SimpleGraph V} (H : G.Subgraph) :
    modElemCompCount H = Nat.card H.coe.ConnectedComponent := by
  rfl

private lemma ncard_isoComps_eq_isoVerts {G : SimpleGraph V} (H : G.Subgraph)
    (hfin : ∀ u : H.verts, (H.neighborSet u.1).Finite) :
    {C : H.coe.ConnectedComponent | ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 0}.ncard =
      (modElemIsoVerts H).ncard := by
  refine (Set.ncard_congr (fun v (hv : v ∈ modElemIsoVerts H) ↦
    H.coe.connectedComponentMk ⟨v, hv.1⟩) ?_ ?_ ?_).symm
  · exact fun v hv ↦ ⟨⟨v, hv.1⟩, ConnectedComponent.connectedComponentMk_mem, by simp [hv.2]⟩
  · intro u v hu hv hEq
    obtain ⟨w⟩ := ConnectedComponent.exact hEq
    cases w with
    | nil => rfl
    | @cons _ b _ hab _ =>
      have hb : b.1 ∈ H.neighborSet u := hab
      rw [hu.2] at hb; exact hb.elim
  · rintro C ⟨u, hu, h0⟩
    exact ⟨u.1, ⟨u.2, (Set.ncard_eq_zero (hs := hfin u)).mp h0⟩, hu⟩

/-- For any modified elementary subgraph `H` on a finite vertex set, the total number of connected
components satisfies $p(H) = c(H) + c_1(H) + c_2(H)$. -/
theorem modElemCompCount_eq_sum [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsModElemSubgraph G H) :
    modElemCompCount H = modElemCycleCount H + modElemEdgeCount H + modElemVertCount H := by
  let S (d : ℕ) := {C : H.coe.ConnectedComponent | ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = d}
  have hdisj21 : Disjoint (S 2) (S 1) := Set.disjoint_left.mpr fun C ⟨u, hu, h2⟩ ⟨v, hv, h1⟩ ↦ by
    have := ncard_neighborSet_eq_of_reachable hH.2 (C.reachable_of_mem_supp hu hv); omega
  have hdisj210 : Disjoint (S 2 ∪ S 1) (S 0) := Set.disjoint_left.mpr fun C h21 ⟨v, hv, h0⟩ ↦ by
    rcases h21 with ⟨u, hu, h⟩ | ⟨u, hu, h⟩ <;>
      { have := ncard_neighborSet_eq_of_reachable hH.2 (C.reachable_of_mem_supp hu hv); omega }
  have huniv : (Set.univ : Set H.coe.ConnectedComponent) = (S 2 ∪ S 1) ∪ S 0 := by
    ext C; simp only [Set.mem_univ, Set.mem_union, true_iff]
    obtain ⟨u, hu⟩ := C.nonempty_supp
    have hle := hH.1 u.1 u.2
    rcases (by omega : (H.neighborSet u.1).ncard = 0 ∨ (H.neighborSet u.1).ncard = 1 ∨
        (H.neighborSet u.1).ncard = 2) with h0 | h1 | h2
    · exact Or.inr ⟨u, hu, h0⟩
    · exact Or.inl (Or.inr ⟨u, hu, h1⟩)
    · exact Or.inl (Or.inl ⟨u, hu, h2⟩)
  have hp : modElemCompCount H = (S 2).ncard + (S 1).ncard + (S 0).ncard := by
    rw [modElemCompCount_def, ← Set.ncard_univ, huniv,
      Set.ncard_union_eq hdisj210 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj21 (Set.toFinite _) (Set.toFinite _)]
  have hc1 : (S 1).ncard = modElemEdgeCount H := by
    rw [modElemEdgeCount_def]
    let E₁ := {e ∈ H.edgeSet | ∀ v ∈ e, (H.neighborSet v).ncard = 1}
    have hf_maps : ∀ e ∈ E₁, ∃ C ∈ S 1, ∀ v ∈ e, ∃ hv : v ∈ H.verts,
        (⟨v, hv⟩ : H.verts) ∈ C.supp := fun e ⟨he, hdeg1⟩ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := he
        let C := H.coe.connectedComponentMk ⟨a, hab.fst_mem⟩
        refine ⟨C, ⟨⟨a, hab.fst_mem⟩, ConnectedComponent.connectedComponentMk_mem,
          hdeg1 a (by simp)⟩, fun v hv ↦ ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨hab.fst_mem, ConnectedComponent.connectedComponentMk_mem⟩
        · exact ⟨hab.snd_mem, C.mem_supp_of_adj_mem_supp
            ConnectedComponent.connectedComponentMk_mem hab⟩
    choose f hfS hfmem using fun (e : E₁) ↦ hf_maps e.1 e.2
    refine (Set.ncard_congr (fun e he ↦ f ⟨e, he⟩) (fun e he ↦ hfS ⟨e, he⟩) ?_ ?_).symm
    · intro e₁ e₂ he₁ he₂ hEq
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hab₁ : H.Adj a₁ b₁ := he₁.1
          have hab₂ : H.Adj a₂ b₂ := he₂.1
          obtain ⟨ha₁, ha₁C⟩ := hfmem ⟨s(a₁, b₁), he₁⟩ a₁ (by simp)
          obtain ⟨ha₂, ha₂C⟩ := hfmem ⟨s(a₂, b₂), he₂⟩ a₂ (by simp)
          obtain ⟨hb₂, hb₂C⟩ := hfmem ⟨s(a₂, b₂), he₂⟩ b₂ (by simp)
          rw [hEq] at ha₁C
          obtain ⟨w', hadj₁, hsupp₁⟩ :=
            supp_eq_pair_of_deg_one hH.2 ha₁C (he₁.2 a₁ (by simp))
          have hw'_eq : w'.1 = b₁ := by
            obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (he₁.2 a₁ (by simp))
            have h1 : w'.1 ∈ H.neighborSet a₁ := hadj₁
            have h2 : b₁ ∈ H.neighborSet a₁ := hab₁
            rw [hz, Set.mem_singleton_iff] at h1 h2; exact h1.trans h2.symm
          have ha₂_in : a₂ = a₁ ∨ a₂ = b₁ := by
            have : (⟨a₂, ha₂⟩ : H.verts) ∈ ({⟨a₁, ha₁⟩, w'} : Set H.verts) := hsupp₁ ▸ ha₂C
            rcases this with h | h
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr ((congrArg Subtype.val (Set.mem_singleton_iff.mp h)).trans hw'_eq)
          have hb₂_in : b₂ = a₁ ∨ b₂ = b₁ := by
            have : (⟨b₂, hb₂⟩ : H.verts) ∈ ({⟨a₁, ha₁⟩, w'} : Set H.verts) := hsupp₁ ▸ hb₂C
            rcases this with h | h
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr ((congrArg Subtype.val (Set.mem_singleton_iff.mp h)).trans hw'_eq)
          rcases ha₂_in with rfl | rfl <;> rcases hb₂_in with rfl | rfl
          · exact (hab₂.ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab₂.ne rfl).elim
    · rintro C ⟨u, hu, h1⟩
      obtain ⟨w', hadj, _⟩ := supp_eq_pair_of_deg_one hH.2 hu h1
      have heE : s(u.1, w'.1) ∈ E₁ := ⟨hadj, fun v hv ↦ by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact h1
        · exact (hH.2 hadj).symm.trans h1⟩
      obtain ⟨hu', hu'C⟩ := hfmem ⟨s(u.1, w'.1), heE⟩ u.1 (by simp)
      have heq_u : (⟨u.1, hu'⟩ : H.verts) = u := Subtype.ext rfl
      rw [heq_u] at hu'C
      exact ⟨s(u.1, w'.1), heE, ConnectedComponent.eq_of_common_vertex hu'C hu⟩
  rw [hp, modElemCycleCount_def, hc1, ncard_isoComps_eq_isoVerts H (fun _ ↦ Set.toFinite _),
    modElemVertCount_def]

section FinsetSubgraphs

variable [Fintype V]

/-- Finite set of all **spanning modified elementary subgraphs** of `G`. -/
noncomputable def spanningModElemSubgraphs (G : SimpleGraph V) : Finset G.Subgraph :=
  @Finset.filter G.Subgraph (fun H ↦ H.IsSpanning ∧ IsModElemSubgraph G H)
    (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _))

/-- Definitional expansion of `spanningModElemSubgraphs`. -/
theorem spanningModElemSubgraphs_def (G : SimpleGraph V) :
    spanningModElemSubgraphs G =
      @Finset.filter G.Subgraph (fun H ↦ H.IsSpanning ∧ IsModElemSubgraph G H)
        (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _)) := by
  rfl

/-- Membership characterization for `spanningModElemSubgraphs`. -/
@[simp, grind =]
theorem mem_spanningModElemSubgraphs_iff {G : SimpleGraph V} {H : G.Subgraph} :
    H ∈ spanningModElemSubgraphs G ↔ H.IsSpanning ∧ IsModElemSubgraph G H := by
  simp [spanningModElemSubgraphs]

/-- Finite set of all **`k`-vertex modified elementary subgraphs** of `G`. -/
noncomputable def kModElemSubgraphs (G : SimpleGraph V) (k : ℕ) : Finset G.Subgraph :=
  @Finset.filter G.Subgraph (fun H ↦ H.verts.ncard = k ∧ IsModElemSubgraph G H)
    (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _))

/-- Definitional expansion of `kModElemSubgraphs`. -/
theorem kModElemSubgraphs_def (G : SimpleGraph V) (k : ℕ) :
    kModElemSubgraphs G k =
      @Finset.filter G.Subgraph (fun H ↦ H.verts.ncard = k ∧ IsModElemSubgraph G H)
        (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _)) := by
  rfl

/-- Membership characterization for `kModElemSubgraphs`. -/
@[simp, grind =]
theorem mem_kModElemSubgraphs_iff {G : SimpleGraph V} {k : ℕ} {H : G.Subgraph} :
    H ∈ kModElemSubgraphs G k ↔ H.verts.ncard = k ∧ IsModElemSubgraph G H := by
  simp [kModElemSubgraphs]

/-- Finite set of all **spanning elementary subgraphs** of `G`. -/
noncomputable def spanningElemSubgraphs (G : SimpleGraph V) : Finset G.Subgraph :=
  @Finset.filter G.Subgraph (fun H ↦ H.IsSpanning ∧ IsElemSubgraph G H)
    (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _))

/-- Definitional expansion of `spanningElemSubgraphs`. -/
theorem spanningElemSubgraphs_def (G : SimpleGraph V) :
    spanningElemSubgraphs G =
      @Finset.filter G.Subgraph (fun H ↦ H.IsSpanning ∧ IsElemSubgraph G H)
        (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _)) := by
  rfl

/-- Membership characterization for `spanningElemSubgraphs`. -/
@[simp, grind =]
theorem mem_spanningElemSubgraphs_iff {G : SimpleGraph V} {H : G.Subgraph} :
    H ∈ spanningElemSubgraphs G ↔ H.IsSpanning ∧ IsElemSubgraph G H := by
  simp [spanningElemSubgraphs]

end FinsetSubgraphs

end ComponentStats

/-! ### 2. Permutation Fibers and Principal-Minor Harary Formula -/

section PermSubgraph

variable {V : Type*}

private def permSubgraph (G : SimpleGraph V) (s : Finset V) (σ : Equiv.Perm s)
    (hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1) : G.Subgraph where
  verts := (s : Set V)
  Adj u v := ∃ (hu : u ∈ s) (hv : v ∈ s), u ≠ v ∧
    (σ ⟨u, hu⟩ = ⟨v, hv⟩ ∨ σ ⟨v, hv⟩ = ⟨u, hu⟩)
  adj_sub := by
    rintro u v ⟨hu, hv, hne, h1 | h2⟩
    · have hux : σ ⟨u, hu⟩ ≠ ⟨u, hu⟩ := fun h ↦ hne (congrArg Subtype.val (h.symm.trans h1))
      simpa only [congrArg Subtype.val h1] using hadj ⟨u, hu⟩ hux
    · have hvx : σ ⟨v, hv⟩ ≠ ⟨v, hv⟩ := fun h ↦ hne (congrArg Subtype.val (h2.symm.trans h))
      exact (by simpa only [congrArg Subtype.val h2] using hadj ⟨v, hv⟩ hvx : G.Adj v u).symm
  edge_vert := fun ⟨hu, _, _, _⟩ ↦ hu
  symm := ⟨fun _ _ ⟨hu, hv, hne, hor⟩ ↦ ⟨hv, hu, hne.symm, hor.symm⟩⟩

private lemma neighborSet_permSubgraph {G : SimpleGraph V} {s : Finset V} [DecidableEq s]
    {σ : Equiv.Perm s} {hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1} (x : s) :
    (permSubgraph G s σ hadj).neighborSet x.1 =
      if σ x = x then ∅ else {(σ x).1, (σ⁻¹ x).1} := by
  by_cases hx : σ x = x
  · rw [ite_eq_left hx]; ext w
    simp only [Subgraph.mem_neighborSet, permSubgraph, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hne, h1 | h2⟩
    · exact hne (congrArg Subtype.val (hx.symm.trans h1))
    · exact hne (congrArg Subtype.val (σ.injective (h2.trans hx.symm))).symm
  · rw [ite_eq_right hx]; ext w
    simp only [Subgraph.mem_neighborSet, permSubgraph, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hw', _, h1 | h2⟩
      · exact Or.inl (congrArg Subtype.val h1.symm)
      · have hsub : σ ⟨w, hw'⟩ = x := h2.trans (Subtype.ext rfl)
        have hw_eq : (⟨w, hw'⟩ : s) = σ⁻¹ x := σ.injective (by simp [hsub])
        exact Or.inr (congrArg Subtype.val hw_eq)
    · rintro (rfl | rfl)
      · exact ⟨x.2, (σ x).2, fun h ↦ hx (Subtype.ext h.symm), Or.inl rfl⟩
      · have hinv : σ⁻¹ x ≠ x := fun h ↦ hx (by simpa using congrArg σ h.symm)
        exact ⟨x.2, (σ⁻¹ x).2, fun h ↦ hinv (Subtype.ext h.symm), Or.inr (by simp)⟩

private lemma ncard_neighborSet_permSubgraph {G : SimpleGraph V} {s : Finset V} [DecidableEq s]
    {σ : Equiv.Perm s} {hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1} (x : s) :
    ((permSubgraph G s σ hadj).neighborSet x.1).ncard =
      if σ x = x then 0 else if σ (σ x) = x then 1 else 2 := by
  rw [neighborSet_permSubgraph x]
  by_cases hx : σ x = x
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_right hx]
    by_cases h2 : σ (σ x) = x
    · have heq : (σ⁻¹ x).1 = (σ x).1 := congrArg Subtype.val (σ.injective (by simp [h2]))
      rw [ite_eq_left h2, heq, Set.pair_eq_singleton, Set.ncard_singleton]
    · rw [ite_eq_right h2, Set.ncard_pair fun h ↦ h2 (by simpa using congrArg σ (Subtype.ext h))]

private lemma isModElemSubgraph_permSubgraph {G : SimpleGraph V} {s : Finset V}
    {σ : Equiv.Perm s} (hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1) :
    IsModElemSubgraph G (permSubgraph G s σ hadj) := by
  classical
  refine ⟨fun v hv ↦ by rw [ncard_neighborSet_permSubgraph ⟨v, hv⟩]; split_ifs <;> omega, ?_⟩
  have hstep : ∀ (x y : s), σ x = y → x ≠ y →
      ((permSubgraph G s σ hadj).neighborSet x.1).ncard =
        ((permSubgraph G s σ hadj).neighborSet y.1).ncard := fun x y hxy hne ↦ by
    have hx : σ x ≠ x := hxy ▸ hne.symm
    have hy : σ y ≠ y := fun h ↦ hx (σ.injective (hxy.symm ▸ h))
    rw [ncard_neighborSet_permSubgraph x, ncard_neighborSet_permSubgraph y,
      ite_eq_right hx, ite_eq_right hy]
    have hiff : σ (σ x) = x ↔ σ (σ y) = y := by
      rw [← hxy]; exact ⟨congrArg σ, fun h ↦ σ.injective h⟩
    simp [hiff]
  rintro u v ⟨hu, hv, hne, h1 | h2⟩
  · exact hstep ⟨u, hu⟩ ⟨v, hv⟩ h1 fun h ↦ hne (congrArg Subtype.val h)
  · exact (hstep ⟨v, hv⟩ ⟨u, hu⟩ h2 fun h ↦ hne (congrArg Subtype.val h).symm).symm

private lemma modElemIsoVerts_permSubgraph {G : SimpleGraph V} {s : Finset V}
    {σ : Equiv.Perm s} (hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1) :
    modElemIsoVerts (permSubgraph G s σ hadj) =
      {v : V | ∃ hv : v ∈ s, σ ⟨v, hv⟩ = ⟨v, hv⟩} := by
  classical
  ext v; simp only [mem_modElemIsoVerts_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hv, hemp⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hfix⟩ ↦ ⟨hv, ?_⟩⟩
  · by_contra hne
    have hmem : (σ ⟨v, hv⟩).1 ∈ (permSubgraph G s σ hadj).neighborSet v := by
      rw [neighborSet_permSubgraph ⟨v, hv⟩, ite_eq_right hne]; simp
    rw [hemp] at hmem; exact hmem
  · rw [neighborSet_permSubgraph ⟨v, hv⟩, ite_eq_left hfix]

private lemma sameCycle_iff_reachable_permSubgraph {G : SimpleGraph V} {s : Finset V}
    {σ : Equiv.Perm s} (hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1) (x y : s) :
    σ.SameCycle x y ↔ (permSubgraph G s σ hadj).coe.Reachable ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ := by
  classical
  let H := permSubgraph G s σ hadj
  have hstep : ∀ z : s, H.coe.Reachable ⟨z.1, z.2⟩ ⟨(σ z).1, (σ z).2⟩ := fun z ↦ by
    by_cases hz : σ z = z
    · simp [hz]
    · exact SimpleGraph.Adj.reachable ⟨z.2, (σ z).2, fun h ↦ hz (Subtype.ext h.symm), Or.inl rfl⟩
  have hpow : ∀ (n : ℕ) (z : s), H.coe.Reachable ⟨z.1, z.2⟩ ⟨((σ ^ n) z).1, ((σ ^ n) z).2⟩ := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      have hmul : (σ ^ (n + 1)) z = (σ ^ n) (σ z) := by rw [pow_succ, Equiv.Perm.mul_apply]
      simpa only [hmul] using (hstep z).trans (ih (σ z))
  refine ⟨fun hsc ↦ let ⟨i, _, _, h⟩ := hsc.exists_pow_eq; h ▸ hpow i x, fun ⟨w⟩ ↦ ?_⟩
  have hwalk : ∀ {a b : H.verts} (p : H.coe.Walk a b), σ.SameCycle ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
    intro a b p; induction p with
    | nil => exact Equiv.Perm.SameCycle.rfl
    | @cons _ _ _ huv _ ih =>
      refine Equiv.Perm.SameCycle.trans ?_ ih
      obtain ⟨_, _, _, h1 | h2⟩ := huv
      · exact ⟨(1 : ℤ), by simpa using h1⟩
      · exact Equiv.Perm.SameCycle.symm ⟨(1 : ℤ), by simpa using h2⟩
  exact hwalk w

private lemma modElemCompCount_permSubgraph [DecidableEq V] {G : SimpleGraph V} {s : Finset V}
    {σ : Equiv.Perm s} (hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1) :
    modElemCompCount (permSubgraph G s σ hadj) = #σ.cycleFactorsFinset + (#s - #σ.support) := by
  let H := permSubgraph G s σ hadj
  have : Finite H.verts := s.finite_toSet
  have hmod := isModElemSubgraph_permSubgraph hadj
  let S_mov := {C : H.coe.ConnectedComponent | ∃ v ∈ C.supp, ¬ (H.neighborSet v.1).ncard = 0}
  let S_fix := {C : H.coe.ConnectedComponent | ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 0}
  have hdisj : Disjoint S_mov S_fix := Set.disjoint_left.mpr fun C ⟨u, hu, hnu⟩ ⟨v, hv, hv0⟩ ↦
    hnu ((ncard_neighborSet_eq_of_reachable hmod.2 (C.reachable_of_mem_supp hu hv)).trans hv0)
  have huniv : (Set.univ : Set H.coe.ConnectedComponent) = S_mov ∪ S_fix := by
    ext C; simp only [Set.mem_univ, Set.mem_union, true_iff]
    obtain ⟨u, hu⟩ := C.nonempty_supp
    by_cases h0 : (H.neighborSet u.1).ncard = 0
    · exact Or.inr ⟨u, hu, h0⟩
    · exact Or.inl ⟨u, hu, h0⟩
  have hp : modElemCompCount H = S_mov.ncard + S_fix.ncard := by
    rw [modElemCompCount_def, ← Set.ncard_univ, huniv,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hmov : S_mov.ncard = #σ.cycleFactorsFinset := by
    rw [← Set.ncard_coe_finset]
    choose pick hpick using fun (c : σ.cycleFactorsFinset) ↦
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support
    refine (Set.ncard_congr (fun c hc ↦ H.coe.connectedComponentMk
      ⟨(pick ⟨c, hc⟩).1, (pick ⟨c, hc⟩).2⟩) ?_ ?_ ?_).symm
    · intro c hc
      have hne := Equiv.Perm.mem_support.mp
        (Equiv.Perm.mem_cycleFactorsFinset_support_le hc (hpick ⟨c, hc⟩))
      refine ⟨⟨(pick ⟨c, hc⟩).1, (pick ⟨c, hc⟩).2⟩, ConnectedComponent.connectedComponentMk_mem, ?_⟩
      rw [ncard_neighborSet_permSubgraph (pick ⟨c, hc⟩), ite_eq_right hne]
      by_cases h2 : σ (σ (pick ⟨c, hc⟩)) = pick ⟨c, hc⟩ <;> simp [h2]
    · intro c₁ c₂ hc₁ hc₂ hEq
      have hsc := (sameCycle_iff_reachable_permSubgraph hadj _ _).mpr (ConnectedComponent.exact hEq)
      exact (Equiv.Perm.cycle_is_cycleOf (hpick ⟨c₁, hc₁⟩) hc₁).trans
        (hsc.cycleOf_eq.trans (Equiv.Perm.cycle_is_cycleOf (hpick ⟨c₂, hc₂⟩) hc₂).symm)
    · rintro C ⟨u, hu, hnu⟩
      let x : s := ⟨u.1, u.2⟩
      have hne : σ x ≠ x := fun hf ↦ hnu (by
        rw [show u.1 = x.1 from rfl, ncard_neighborSet_permSubgraph x, ite_eq_left hf])
      have hc : σ.cycleOf x ∈ (σ.cycleFactorsFinset : Set (Equiv.Perm s)) :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hne)
      have hsc := (Equiv.Perm.mem_support_cycleOf_iff' hne).mp (hpick ⟨σ.cycleOf x, hc⟩)
      exact ⟨σ.cycleOf x, hc, (ConnectedComponent.sound
        ((sameCycle_iff_reachable_permSubgraph hadj x _).mp hsc).symm).trans hu⟩
  have hfix : S_fix.ncard = #s - #σ.support := by
    rw [ncard_isoComps_eq_isoVerts H (fun u ↦ s.finite_toSet.subset fun _ hw ↦ H.edge_vert hw.symm),
      modElemIsoVerts_permSubgraph]
    have hcompl : {v : V | ∃ hv : v ∈ s, σ ⟨v, hv⟩ = ⟨v, hv⟩} =
        Subtype.val '' ((↑(σ.supportᶜ : Finset s)) : Set s) := by ext; simp [Equiv.Perm.mem_support]
    rw [hcompl, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      Finset.card_compl, Fintype.card_coe]
  rw [hp, hmov, hfix]

private lemma perm_sign_eq_neg_one_pow_sub_compCount [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} {σ : Equiv.Perm s} (hadj : ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (#s - modElemCompCount (permSubgraph G s σ hadj)) := by
  have hle_supp : #σ.support ≤ #s := by simpa [Fintype.card_coe] using Finset.card_le_univ σ.support
  have hle_cf : #σ.cycleFactorsFinset ≤ #σ.support := by
    have hsum : ∑ c ∈ σ.cycleFactorsFinset, #c.support = #σ.support := by
      simpa [Equiv.Perm.cycleType_def] using σ.sum_cycleType
    rw [← hsum]
    calc #σ.cycleFactorsFinset = ∑ _c ∈ σ.cycleFactorsFinset, 1 := by simp
      _ ≤ ∑ c ∈ σ.cycleFactorsFinset, #c.support := Finset.sum_le_sum fun c hc ↦
          le_trans (by decide : 1 ≤ 2)
            (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  have hsub : #s - modElemCompCount (permSubgraph G s σ hadj) =
      #σ.support - #σ.cycleFactorsFinset := by rw [modElemCompCount_permSubgraph hadj]; omega
  have heven : Even ((#σ.support + #σ.cycleFactorsFinset) -
      (#σ.support - #σ.cycleFactorsFinset)) := ⟨#σ.cycleFactorsFinset, by omega⟩
  have hval : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (#σ.support + #σ.cycleFactorsFinset) := by
    rw [Equiv.Perm.sign_of_cycleType σ, σ.sum_cycleType,
      show Multiset.card σ.cycleType = #σ.cycleFactorsFinset by simp [Equiv.Perm.cycleType_def],
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hsplit : #σ.support + #σ.cycleFactorsFinset = (#σ.support - #σ.cycleFactorsFinset) +
      ((#σ.support + #σ.cycleFactorsFinset) - (#σ.support - #σ.cycleFactorsFinset)) := by omega
  rw [hval, hsub, hsplit, pow_add, heven.neg_one_pow, mul_one]

private def ValidCompPerm {W : Type*} (K : SimpleGraph W) : Type _ :=
  {τ : Equiv.Perm W // ∀ x y : W, K.Adj x y ↔ x ≠ y ∧ (τ x = y ∨ τ y = x)}

private lemma validCompPerm_card_of_deg_zero [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    (C : H.coe.ConnectedComponent) (h0 : ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 0) :
    Nat.card (ValidCompPerm C.toSimpleGraph) = 1 := by
  obtain ⟨u₀, hu₀, hd0⟩ := h0
  have hsupp := supp_eq_singleton_of_deg_zero hu₀ hd0
  have hsub : Subsingleton C.supp := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <|
    (Set.mem_singleton_iff.mp (hsupp ▸ ha)).trans (Set.mem_singleton_iff.mp (hsupp ▸ hb)).symm⟩
  have huniq : Unique (ValidCompPerm C.toSimpleGraph) :=
    { default := ⟨1, fun x y ↦ by rw [Subsingleton.elim x y]; simp⟩
      uniq := fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ Subsingleton.elim _ _) }
  exact Nat.card_unique

private lemma validCompPerm_card_of_deg_one {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsModElemSubgraph G H) (C : H.coe.ConnectedComponent)
    (h1 : ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 1) :
    Nat.card (ValidCompPerm C.toSimpleGraph) = 1 := by
  classical
  obtain ⟨u₀, hu₀, hd1⟩ := h1
  obtain ⟨w', hadj, hsupp_set⟩ := supp_eq_pair_of_deg_one hH.2 hu₀ hd1
  let a : C.supp := ⟨u₀, hu₀⟩
  let b : C.supp := ⟨w', hsupp_set ▸ by simp⟩
  have hsupp : ∀ x : C.supp, x = a ∨ x = b := fun ⟨x, hx⟩ ↦ by
    rcases (hsupp_set ▸ hx : x ∈ ({u₀, w'} : Set H.verts)) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h))
  have hab_adj : C.toSimpleGraph.Adj a b := hadj
  have hab_ne : a ≠ b := hab_adj.ne
  let htau0 : ValidCompPerm C.toSimpleGraph := ⟨Equiv.swap a b, fun x y ↦ by
    rcases hsupp x with rfl | rfl <;> rcases hsupp y with rfl | rfl
    · simp
    · exact ⟨fun _ ↦ ⟨hab_ne, Or.inl (Equiv.swap_apply_left a b)⟩, fun _ ↦ hab_adj⟩
    · exact ⟨fun _ ↦ ⟨hab_ne.symm, Or.inl (Equiv.swap_apply_right a b)⟩, fun _ ↦ hab_adj.symm⟩
    · simp⟩
  have huniq : Unique (ValidCompPerm C.toSimpleGraph) :=
    { default := htau0
      uniq := fun ⟨τ, hτ⟩ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        have hta : τ a = b := (hsupp (τ a)).resolve_left fun h ↦
          ((hτ a b).mp hab_adj).2.elim (fun h1 ↦ hab_ne (h.symm.trans h1))
            (fun h2 ↦ hab_ne (τ.injective (h.trans h2.symm)))
        have htb : τ b = a := (hsupp (τ b)).resolve_right fun h ↦
          hab_ne (τ.injective (hta.trans h.symm))
        rcases hsupp x with rfl | rfl
        · exact hta.trans (Equiv.swap_apply_left a b).symm
        · exact htb.trans (Equiv.swap_apply_right a b).symm }
  exact Nat.card_unique

private lemma validCompPerm_card_of_deg_two [Finite V] {G : SimpleGraph V} {H : G.Subgraph}
    (hH : IsModElemSubgraph G H) (C : H.coe.ConnectedComponent)
    (h2 : ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 2) :
    Nat.card (ValidCompPerm C.toSimpleGraph) = 2 := by
  classical
  let K := C.toSimpleGraph
  have : Fintype C.supp := Fintype.ofFinite C.supp
  obtain ⟨u₀, hu₀, hd2⟩ := h2
  have hreg : ∀ x : C.supp, (K.neighborSet x).ncard = 2 := fun x ↦
    (ncard_coe_toSimpleGraph_neighborSet C x).trans
      ((ncard_neighborSet_eq_of_reachable hH.2 (C.reachable_of_mem_supp x.2 hu₀)).trans hd2)
  have hcycK : K.IsCycles := fun x _ ↦ hreg x
  let x₀ : C.supp := ⟨u₀, hu₀⟩
  let cTop : K.ConnectedComponent := K.connectedComponentMk x₀
  have hsupp_top : cTop.supp = Set.univ := Set.ext fun x ↦
    ⟨fun _ ↦ trivial,
      fun _ ↦ ConnectedComponent.eq.mpr (C.connected_toSimpleGraph.preconnected x x₀)⟩
  obtain ⟨p, hp, hp_verts⟩ := hcycK.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := cTop) ConnectedComponent.connectedComponentMk_mem
    (Set.nonempty_of_ncard_ne_zero (by rw [hreg x₀]; decide))
  rw [hsupp_top] at hp_verts
  let m := p.length
  have hm3 : 3 ≤ m := hp.three_le_length
  let L := p.support.tail
  have hnd : L.Nodup := hp.support_nodup
  have hL_len : L.length = m := by simp [L, m]
  have hmemL : ∀ x : C.supp, x ∈ L := fun x ↦ by
    have hx : x ∈ p.support := p.mem_verts_toSubgraph.mp (hp_verts.symm ▸ Set.mem_univ x)
    rw [← List.cons_head_tail p.support_ne_nil] at hx
    exact (List.mem_cons.mp hx).elim
      (fun h ↦ h ▸ p.head_support.symm ▸ p.end_mem_tail_support hp.not_nil) id
  have hgetL : ∀ i (hi : i < m), L[i]'(hL_len ▸ hi) = p.getVert (i + 1) := fun i hi ↦ by
    rw [p.getVert_eq_support_getElem (hi : i + 1 ≤ p.length)]; simp [L]
  let c₀ : Equiv.Perm C.supp := L.formPerm
  have hc₀_step : ∀ i < m, c₀ (p.getVert (i + 1)) = p.getVert ((i + 1) % m + 1) := fun i hi ↦ by
    have h1 := List.formPerm_apply_getElem L hnd i (hL_len ▸ hi)
    simp only [c₀, hgetL i hi, hL_len] at h1 ⊢
    rw [h1, hgetL ((i + 1) % m) (Nat.mod_lt _ (by omega))]
  have hc₀_vert : ∀ j < m, c₀ (p.getVert j) = p.getVert (j + 1) := fun j hj ↦ by
    rcases j with _ | i
    · have hstep := hc₀_step (m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega, Nat.mod_self, zero_add,
        show p.getVert m = p.getVert 0 by simp [m]] at hstep
    · simpa [Nat.mod_eq_of_lt (hj : i + 1 < m)] using hc₀_step i (by omega)
  have hc₀_adj : ∀ x : C.supp, K.Adj x (c₀ x) := fun x ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmemL x)
    have hi_m : i < m := hL_len ▸ hi
    rw [hgetL i hi_m]
    by_cases hlast : i + 1 = m
    · have h1 := hc₀_step i hi_m
      rw [hlast, Nat.mod_self, zero_add] at h1
      rw [hlast, h1, show p.getVert m = p.getVert 0 by simp [m]]
      exact p.adj_getVert_succ (by omega : 0 < p.length)
    · rw [hc₀_vert (i + 1) (by omega)]; exact p.adj_getVert_succ (by omega)
  have hc₀_valid : ∀ x y : C.supp, K.Adj x y ↔ x ≠ y ∧ (c₀ x = y ∨ c₀ y = x) := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, fun ⟨_, h⟩ ↦ h.elim (· ▸ hc₀_adj x) (· ▸ (hc₀_adj y).symm)⟩
    have hc₀_ne : c₀ x ≠ c₀⁻¹ x := fun hEq ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmemL x)
      have hsq : c₀ (c₀ (L[i]'hi)) = L[i]'hi := by simpa using congrArg c₀ hEq
      have h1 := List.formPerm_pow_apply_getElem L hnd 2 i hi
      simp only [sq, Equiv.Perm.mul_apply] at h1
      change c₀ (c₀ (L[i]'hi)) = L[(i + 2) % L.length]'(Nat.mod_lt _ (by omega)) at h1
      rw [hsq] at h1
      have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨(i + 2) % L.length, Nat.mod_lt _ (by omega)⟩ :=
        (List.nodup_iff_injective_get.mp hnd) h1
      have hmod_eq : i = (i + 2) % m := by simpa [hL_len] using congrArg Fin.val hfin
      by_cases hlt2 : i + 2 < m
      · rw [Nat.mod_eq_of_lt hlt2] at hmod_eq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : i + 2 - m < m)] at hmod_eq
        omega
    have hsub : ({c₀ x, c₀⁻¹ x} : Set C.supp) ⊆ K.neighborSet x := fun z hz ↦
      (Set.mem_insert_iff.mp hz).elim (· ▸ hc₀_adj x) fun hz' ↦ by
        rw [Set.mem_singleton_iff.mp hz']; simpa using (hc₀_adj (c₀⁻¹ x)).symm
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [hreg x, Set.ncard_pair hc₀_ne]) (Set.toFinite _)
    refine ⟨hxy.ne, ?_⟩
    rcases (heq.symm ▸ hxy : y ∈ ({c₀ x, c₀⁻¹ x} : Set C.supp)) with rfl | hy'
    · exact Or.inl rfl
    · rw [Set.mem_singleton_iff.mp hy']; exact Or.inr (by simp)
  have hc₀_inv_valid : ∀ x y : C.supp, K.Adj x y ↔ x ≠ y ∧ (c₀⁻¹ x = y ∨ c₀⁻¹ y = x) := fun x y ↦ by
    rw [hc₀_valid x y]; refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      exact h.elim (fun h1 ↦ Or.inr (by simp [← h1])) (fun h2 ↦ Or.inl (by simp [← h2]))
  have hc₀_ne_inv : c₀ ≠ c₀⁻¹ := fun hEq ↦ by
    have hsq : c₀ (c₀ (p.getVert 0)) = p.getVert 0 := by
      calc c₀ (c₀ (p.getVert 0)) = c₀ (c₀⁻¹ (p.getVert 0)) := by rw [← hEq]
        _ = p.getVert 0 := by simp
    rw [hc₀_vert 0 (by omega), hc₀_vert 1 (by omega)] at hsq
    have := hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega : 2 ∈ {i | i ≤ p.length - 1})
      (by simp : 0 ∈ {i | i ≤ p.length - 1}) hsq
    omega
  have honly : ∀ τ : ValidCompPerm K, τ.1 = c₀ ∨ τ.1 = c₀⁻¹ := fun ⟨τ, hτ⟩ ↦ by
    have hmov : ∀ x : C.supp, τ x ≠ x := fun x hfix ↦ by
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hreg x]; decide)
      obtain ⟨hne, h1 | h2⟩ := (hτ x y).mp hy
      · exact hne (hfix.symm.trans h1)
      · exact hne (τ.injective (h2.trans hfix.symm)).symm
    have hτ_eq_c : ∀ x : C.supp, τ x = c₀ x ∨ τ x = c₀⁻¹ x := fun x ↦ by
      rcases ((hc₀_valid x (τ x)).mp ((hτ x (τ x)).mpr ⟨(hmov x).symm, Or.inl rfl⟩)).2 with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr (c₀.injective (by simp [h2]))
    have hτ_no_inv : ∀ x : C.supp, τ (τ x) ≠ x := fun x hsq ↦ by
      have hsub : K.neighborSet x ⊆ {τ x} := fun y hy ↦ by
        obtain ⟨_, h1 | h2⟩ := (hτ x y).mp hy
        · exact Set.mem_singleton_iff.mpr h1.symm
        · exact Set.mem_singleton_iff.mpr (τ.injective (h2.trans hsq.symm))
      have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp : ({τ x} : Set _).ncard ≤ 1)
      have := hreg x; omega
    rcases hτ_eq_c (p.getVert 0) with hdir | hdir
    · left
      have hind : ∀ j ≤ m, τ (p.getVert j) = c₀ (p.getVert j) := fun j hj ↦ by
        induction j with
        | zero => exact hdir
        | succ j ih =>
          have ih' := ih (by omega)
          rw [← hc₀_vert j hj, ← ih']
          rcases hτ_eq_c (τ (p.getVert j)) with h1 | h2
          · rw [ih'] at h1 ⊢; exact h1
          · exact (hτ_no_inv (p.getVert j) (by simpa [ih', Equiv.Perm.inv_def] using h2)).elim
      refine Equiv.ext fun x ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmemL x)
      rw [hgetL i (hL_len ▸ hi)]; exact hind (i + 1) (hL_len ▸ hi)
    · right
      have hind : ∀ j ≤ m, τ (p.getVert (m - j)) = c₀⁻¹ (p.getVert (m - j)) := fun j hj ↦ by
        induction j with
        | zero => simpa [show p.getVert m = p.getVert 0 by simp [m]] using hdir
        | succ j ih =>
          have hstep_c : c₀ (p.getVert (m - (j + 1))) = p.getVert (m - j) := by
            simpa [show m - (j + 1) + 1 = m - j by omega] using hc₀_vert (m - (j + 1)) (by omega)
          have hv : p.getVert (m - (j + 1)) = c₀⁻¹ (p.getVert (m - j)) :=
            c₀.injective (by simp [hstep_c])
          have ih' := ih (by omega)
          rw [hv, ← ih']
          rcases hτ_eq_c (τ (p.getVert (m - j))) with h1 | h2
          · exact (hτ_no_inv (p.getVert (m - j))
              (by simpa [ih', Equiv.Perm.inv_def] using h1)).elim
          · rw [ih'] at h2 ⊢; exact h2
      refine Equiv.ext fun x ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmemL x)
      have hi_m : i < m := hL_len ▸ hi
      rw [hgetL i hi_m, show i + 1 = m - (m - (i + 1)) by omega]
      exact hind (m - (i + 1)) (by omega)
  let t0 : ValidCompPerm K := ⟨c₀, hc₀_valid⟩
  let t1 : ValidCompPerm K := ⟨c₀⁻¹, hc₀_inv_valid⟩
  have hne_t : t0 ≠ t1 := fun h ↦ hc₀_ne_inv (congrArg Subtype.val h)
  have huniv_eq : (Set.univ : Set (ValidCompPerm K)) = {t0, t1} := Set.ext fun τ ↦ by
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    exact (honly τ).imp Subtype.ext Subtype.ext
  rw [← Set.ncard_univ, huniv_eq, Set.ncard_pair hne_t]

private lemma card_permSubgraph_fiber [Finite V] {G : SimpleGraph V}
    {s : Finset V} {H : G.Subgraph} (hverts : H.verts = (s : Set V))
    (hH : IsModElemSubgraph G H) :
    (@Finset.filter (Equiv.Perm s)
      (fun σ ↦ ∃ hadj : (∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1), permSubgraph G s σ hadj = H)
      (Classical.decPred _)
      (@Finset.univ (Equiv.Perm s) (Fintype.ofFinite _))).card = 2 ^ modElemCycleCount H := by
  classical
  let Pσ : Equiv.Perm s → Prop :=
    fun σ ↦ ∃ hadj : (∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1), permSubgraph G s σ hadj = H
  let Fib := {σ : Equiv.Perm s // Pσ σ}
  have hcard_eq : (@Finset.filter (Equiv.Perm s) Pσ (Classical.decPred _)
      (@Finset.univ (Equiv.Perm s) (Fintype.ofFinite _))).card = Nat.card Fib := by
    let _ : Fintype (Equiv.Perm s) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext σ; simp
  change (@Finset.filter (Equiv.Perm s) Pσ (Classical.decPred _)
      (@Finset.univ (Equiv.Perm s) (Fintype.ofFinite _))).card = 2 ^ modElemCycleCount H
  rw [hcard_eq]
  let eTot : (Σ C : H.coe.ConnectedComponent, C.supp) ≃ s :=
    { toFun := fun ⟨_, x⟩ ↦ ⟨x.1.1, Finset.mem_coe.mp (hverts ▸ x.1.2)⟩
      invFun := fun v ↦
        let v' : H.verts := ⟨v.1, hverts.symm ▸ Finset.mem_coe.mpr v.2⟩
        ⟨H.coe.connectedComponentMk v', v', ConnectedComponent.connectedComponentMk_mem⟩
      left_inv := fun ⟨C, v, hv⟩ ↦ by
        have hC :=
          ConnectedComponent.eq_of_common_vertex ConnectedComponent.connectedComponentMk_mem hv
        cases hC; rfl
      right_inv := fun _ ↦ rfl }
  let assemble : (∀ C : H.coe.ConnectedComponent, ValidCompPerm C.toSimpleGraph) → Equiv.Perm s :=
    fun f ↦ eTot.symm.trans ((Equiv.Perm.sigmaCongrRight fun C ↦ (f C).1).trans eTot)
  have hassemble_apply : ∀ (f : ∀ C : H.coe.ConnectedComponent, ValidCompPerm C.toSimpleGraph)
      (C : H.coe.ConnectedComponent) (x : C.supp),
      assemble f (eTot ⟨C, x⟩) = eTot ⟨C, (f C).1 x⟩ := fun _ _ _ ↦ by simp [assemble]
  have hassemble_mem : ∀ f : ∀ C : H.coe.ConnectedComponent, ValidCompPerm C.toSimpleGraph,
      Pσ (assemble f) := fun f ↦ by
    have hadj : ∀ x : s, assemble f x ≠ x → G.Adj x.1 (assemble f x).1 := fun x hx ↦ by
      obtain ⟨⟨C, y⟩, rfl⟩ := eTot.surjective x
      rw [hassemble_apply] at hx ⊢
      exact H.adj_sub (((f C).2 y ((f C).1 y)).mpr ⟨fun h ↦ hx (by rw [h.symm]), Or.inl rfl⟩)
    refine ⟨hadj, Subgraph.ext hverts.symm (funext₂ fun u v ↦ propext ?_)⟩
    simp only [permSubgraph]
    have hdir : ∀ (a b : V) (ha : a ∈ s) (hb : b ∈ s),
        a ≠ b → assemble f ⟨a, ha⟩ = ⟨b, hb⟩ → H.Adj a b := fun a b ha hb hne hab ↦ by
      obtain ⟨⟨C, x⟩, hx_eq⟩ := eTot.surjective ⟨a, ha⟩
      have hy_eq : eTot ⟨C, (f C).1 x⟩ = ⟨b, hb⟩ := by rw [← hassemble_apply, hx_eq, hab]
      have hx_ne : x ≠ (f C).1 x := fun h ↦ hne <| congrArg Subtype.val
        (by rw [← hx_eq, ← hy_eq, ← h] : (⟨a, ha⟩ : s) = ⟨b, hb⟩)
      have hadjH : H.Adj x.1.1 ((f C).1 x).1.1 := ((f C).2 x ((f C).1 x)).mpr ⟨hx_ne, Or.inl rfl⟩
      have hu_val : x.1.1 = a := congrArg Subtype.val hx_eq
      have hv_val : ((f C).1 x).1.1 = b := congrArg Subtype.val hy_eq
      rwa [hu_val, hv_val] at hadjH
    refine ⟨?_, fun huv ↦ ?_⟩
    · rintro ⟨hu, hv, hne, h1 | h2⟩
      · exact hdir u v hu hv hne h1
      · exact (hdir v u hv hu hne.symm h2).symm
    · have hu : u ∈ s := Finset.mem_coe.mp (hverts ▸ huv.fst_mem)
      have hv : v ∈ s := Finset.mem_coe.mp (hverts ▸ huv.snd_mem)
      let C := H.coe.connectedComponentMk ⟨u, huv.fst_mem⟩
      have huC : (⟨u, huv.fst_mem⟩ : H.verts) ∈ C.supp :=
        ConnectedComponent.connectedComponentMk_mem
      have hvC : (⟨v, huv.snd_mem⟩ : H.verts) ∈ C.supp := C.mem_supp_of_adj_mem_supp huC huv
      obtain ⟨_, h1 | h2⟩ := ((f C).2 ⟨⟨u, huv.fst_mem⟩, huC⟩ ⟨⟨v, huv.snd_mem⟩, hvC⟩).mp huv
      · refine ⟨hu, hv, huv.ne, Or.inl ?_⟩
        have heu : eTot ⟨C, ⟨⟨u, huv.fst_mem⟩, huC⟩⟩ = ⟨u, hu⟩ := Subtype.ext rfl
        have hev : eTot ⟨C, ⟨⟨v, huv.snd_mem⟩, hvC⟩⟩ = ⟨v, hv⟩ := Subtype.ext rfl
        rw [← heu, hassemble_apply, h1, hev]
      · refine ⟨hu, hv, huv.ne, Or.inr ?_⟩
        have heu : eTot ⟨C, ⟨⟨u, huv.fst_mem⟩, huC⟩⟩ = ⟨u, hu⟩ := Subtype.ext rfl
        have hev : eTot ⟨C, ⟨⟨v, huv.snd_mem⟩, hvC⟩⟩ = ⟨v, hv⟩ := Subtype.ext rfl
        rw [← hev, hassemble_apply, h2, heu]
  have hbij : Function.Bijective
      (fun f : (∀ C : H.coe.ConnectedComponent, ValidCompPerm C.toSimpleGraph) ↦
        (⟨assemble f, hassemble_mem f⟩ : Fib)) := by
    refine ⟨fun f₁ f₂ hEq ↦ funext fun C ↦ Subtype.ext <| Equiv.ext fun x ↦ ?_,
      fun ⟨σ, hadj, hpermH⟩ ↦ ?_⟩
    · have h1 := congrFun (congrArg DFunLike.coe (congrArg Subtype.val hEq)) (eTot ⟨C, x⟩)
      simp only [hassemble_apply] at h1
      exact eq_of_heq (Sigma.mk.inj_iff.mp (eTot.injective h1)).2
    · have hpres : ∀ (τ : Equiv.Perm s),
          (∀ z : s, τ z ≠ z → H.Adj z.1 (τ z).1) →
          ∀ (C : H.coe.ConnectedComponent) (x : C.supp),
            ∃ y : C.supp, τ (eTot ⟨C, x⟩) = eTot ⟨C, y⟩ :=
        fun τ hτ_adj C x ↦ by
          by_cases hx : τ (eTot ⟨C, x⟩) = eTot ⟨C, x⟩
          · exact ⟨x, hx⟩
          · have hadjH := hτ_adj (eTot ⟨C, x⟩) hx
            exact ⟨⟨⟨(τ (eTot ⟨C, x⟩)).1, hadjH.snd_mem⟩, C.mem_supp_of_adj_mem_supp x.2 hadjH⟩,
              Subtype.ext rfl⟩
      have hσ_adj : ∀ z : s, σ z ≠ z → H.Adj z.1 (σ z).1 := fun z hz ↦
        hpermH ▸ ⟨z.2, (σ z).2, fun h ↦ hz (Subtype.ext h.symm), Or.inl rfl⟩
      have hsymm_adj : ∀ z : s, σ.symm z ≠ z → H.Adj z.1 (σ.symm z).1 := fun z hz ↦ by
        have hp : (permSubgraph G s σ hadj).Adj (σ.symm z).1 z.1 :=
          ⟨(σ.symm z).2, z.2, fun h ↦ hz (Subtype.ext h), Or.inl (σ.apply_symm_apply z)⟩
        exact (hpermH ▸ hp).symm
      choose fwd hfwd using hpres σ hσ_adj
      choose bwd hbwd using hpres σ.symm hsymm_adj
      let f : ∀ C : H.coe.ConnectedComponent, ValidCompPerm C.toSimpleGraph := fun C ↦
        ⟨{ toFun := fwd C, invFun := bwd C,
           left_inv := fun x ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eTot.injective
             (by rw [← hbwd C (fwd C x), ← hfwd C x, σ.symm_apply_apply]))).2,
           right_inv := fun x ↦ eq_of_heq (Sigma.mk.inj_iff.mp (eTot.injective
             (by rw [← hfwd C (bwd C x), ← hbwd C x, σ.apply_symm_apply]))).2 },
         fun x y ↦ by
           have hadj_iff : C.toSimpleGraph.Adj x y ↔
               (permSubgraph G s σ hadj).Adj (eTot ⟨C, x⟩).1 (eTot ⟨C, y⟩).1 := by rw [hpermH]; rfl
           rw [hadj_iff]; simp only [permSubgraph, Equiv.coe_fn_mk]
           refine ⟨?_, ?_⟩
           · rintro ⟨_, _, hne, h1 | h2⟩
             · exact ⟨fun h ↦ hne (congrArg (fun z : C.supp ↦ z.1.1) h), Or.inl <|
                 eq_of_heq (Sigma.mk.inj_iff.mp (eTot.injective ((hfwd C x).symm.trans h1))).2⟩
             · exact ⟨fun h ↦ hne (congrArg (fun z : C.supp ↦ z.1.1) h), Or.inr <|
                 eq_of_heq (Sigma.mk.inj_iff.mp (eTot.injective ((hfwd C y).symm.trans h2))).2⟩
           · rintro ⟨hne, rfl | rfl⟩
             · exact ⟨(eTot ⟨C, x⟩).2, (eTot ⟨C, fwd C x⟩).2, fun h ↦ hne <|
                 eq_of_heq (Sigma.mk.inj_iff.mp (eTot.injective (Subtype.ext h))).2,
                 Or.inl (hfwd C x)⟩
             · exact ⟨(eTot ⟨C, fwd C y⟩).2, (eTot ⟨C, y⟩).2, fun h ↦ hne <|
                 eq_of_heq (Sigma.mk.inj_iff.mp (eTot.injective (Subtype.ext h))).2,
                 Or.inr (hfwd C y)⟩⟩
      refine ⟨f, Subtype.ext <| Equiv.ext fun z ↦ ?_⟩
      obtain ⟨⟨C, x⟩, rfl⟩ := eTot.surjective z
      exact (hassemble_apply f C x).trans (hfwd C x).symm
  let _ : Fintype H.coe.ConnectedComponent := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_pi]
  let P : H.coe.ConnectedComponent → Prop := fun C ↦ ∃ v ∈ C.supp, (H.neighborSet v.1).ncard = 2
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
  have hprod2 : ∏ C ∈ Finset.univ.filter P, Nat.card (ValidCompPerm C.toSimpleGraph) =
      2 ^ modElemCycleCount H := by
    have hcardP : #(Finset.univ.filter P) = modElemCycleCount H := by
      rw [modElemCycleCount_def, ← Set.ncard_coe_finset]; congr 1; ext C; simp [P]
    rw [Finset.prod_congr rfl fun C hC ↦
      validCompPerm_card_of_deg_two hH C (Finset.mem_filter.mp hC).2, Finset.prod_const, hcardP]
  have hprod1 : ∏ C ∈ Finset.univ.filter (fun C ↦ ¬ P C),
      Nat.card (ValidCompPerm C.toSimpleGraph) = 1 :=
    Finset.prod_eq_one fun C hC ↦ by
      obtain ⟨u, hu⟩ := C.nonempty_supp
      have hle := hH.1 u.1 u.2
      have hne2 : (H.neighborSet u.1).ncard ≠ 2 := fun h2 ↦ (Finset.mem_filter.mp hC).2 ⟨u, hu, h2⟩
      rcases (by omega : (H.neighborSet u.1).ncard = 0 ∨ (H.neighborSet u.1).ncard = 1) with
        h0 | h1
      · exact validCompPerm_card_of_deg_zero C ⟨u, hu, h0⟩
      · exact validCompPerm_card_of_deg_one hH C ⟨u, hu, h1⟩
  rw [hprod2, hprod1, mul_one]

end PermSubgraph

/-! ### 3. Determinant Formulas and Sachs-Type Coefficients -/

section Determinants

private noncomputable def sModElemSubgraphs {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Finset V) : Finset G.Subgraph :=
  @Finset.filter G.Subgraph (fun H ↦ H.verts = (s : Set V) ∧ IsModElemSubgraph G H)
    (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _))

private lemma mem_sModElemSubgraphs_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Finset V}
    {H : G.Subgraph} :
    H ∈ sModElemSubgraphs G s ↔ H.verts = (s : Set V) ∧ IsModElemSubgraph G H := by
  simp [sModElemSubgraphs]

private lemma modElemCompCount_le_ncard_verts {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) : modElemCompCount H ≤ H.verts.ncard := by
  let _ : Fintype H.verts := Fintype.ofFinite _
  let _ : Fintype H.coe.ConnectedComponent := Fintype.ofFinite _
  rw [modElemCompCount_def, Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]
  exact Fintype.card_le_of_surjective H.coe.connectedComponentMk Quot.mk_surjective

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Principal-minor Harary-type formula for $B_\alpha(G)$: over any commutative ring `R`, for any
vertex subset `s : Finset V` and parameter `α : R`, the principal minor of `bAlphaMatrix G α` on
`s` expands over all modified elementary subgraphs `H` of `G` with `H.verts = s`. -/
theorem det_bAlphaMatrix_submatrix [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    (s : Finset V) :
    ((bAlphaMatrix G α).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ H ∈ @Finset.filter G.Subgraph (fun H ↦ H.verts = (s : Set V) ∧ IsModElemSubgraph G H)
          (Classical.decPred _) (@Finset.univ G.Subgraph (Fintype.ofFinite _)),
        (-1 : R) ^ (#s - modElemCompCount H) * (2 : R) ^ modElemCycleCount H *
          (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (#s - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) := by
  classical
  change ((bAlphaMatrix G α).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
    ∑ H ∈ sModElemSubgraphs G s,
      (-1 : R) ^ (#s - modElemCompCount H) * (2 : R) ^ modElemCycleCount H *
        (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (#s - modElemVertCount H) *
        ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R)
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  let A : Finset (Equiv.Perm s) :=
    Finset.univ.filter (fun σ ↦ ∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1)
  have hrestrict : ∑ σ : Equiv.Perm s, Equiv.Perm.sign σ • ∏ x : s, bAlphaMatrix G α x.1 (σ x).1 =
      ∑ σ ∈ A, (Equiv.Perm.sign σ : R) * ∏ x : s, bAlphaMatrix G α x.1 (σ x).1 := by
    rw [Finset.sum_subset (Finset.subset_univ A)]
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    · intro σ _ hnot
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨x, hx_ne, hna⟩ := hnot
      have hzero : bAlphaMatrix G α x.1 (σ x).1 = 0 :=
        bAlphaMatrix_apply_of_ne_not_adj (G := G) α (fun h ↦ hx_ne (Subtype.ext h.symm)) hna
      rw [Finset.prod_eq_zero (f := fun y : s ↦ bAlphaMatrix G α y.1 (σ y).1)
        (Finset.mem_univ x) hzero, mul_zero]
  rw [hrestrict]
  let toSub : ∀ σ ∈ A, G.Subgraph := fun σ hσ ↦ permSubgraph G s σ (Finset.mem_filter.mp hσ).2
  let toSubTot : Equiv.Perm s → G.Subgraph := fun σ ↦ if hσ : σ ∈ A then toSub σ hσ else ⊥
  have hmaps : ∀ σ ∈ A, toSubTot σ ∈ sModElemSubgraphs G s := fun σ hσ ↦ by
    simp only [toSubTot, hσ, ↓reduceDIte, toSub, mem_sModElemSubgraphs_iff]
    exact ⟨rfl, isModElemSubgraph_permSubgraph _⟩
  have hterm : ∀ σ (hσ : σ ∈ A),
      (Equiv.Perm.sign σ : R) * ∏ x : s, bAlphaMatrix G α x.1 (σ x).1 =
        (-1 : R) ^ (#s - modElemCompCount (toSub σ hσ)) *
          (1 - α) ^ modElemVertCount (toSub σ hσ) *
          (2 * α - 1) ^ (#s - modElemVertCount (toSub σ hσ)) *
          ∏ v ∈ (modElemIsoVerts (toSub σ hσ)).toFinite.toFinset, (G.degree v : R) := by
    intro σ hσ
    have hadj := (Finset.mem_filter.mp hσ).2
    let H := toSub σ hσ
    have hsign : (Equiv.Perm.sign σ : R) = (-1 : R) ^ (#s - modElemCompCount H) := by
      simpa [H, toSub] using
        congrArg (Int.castRingHom R) (perm_sign_eq_neg_one_pow_sub_compCount hadj)
    let Fix : Finset s := Finset.univ.filter (fun x ↦ σ x = x)
    let Mov : Finset s := Finset.univ.filter (fun x ↦ ¬ σ x = x)
    have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : s ↦ σ x = x)
      (fun x : s ↦ bAlphaMatrix G α x.1 (σ x).1)).symm
    have hiso_eq : (modElemIsoVerts H).toFinite.toFinset = Fix.image Subtype.val := by
      ext v; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Fix, Finset.mem_filter,
        Finset.mem_univ, true_and, H, toSub, modElemIsoVerts_permSubgraph, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hv, hf⟩ ↦ ⟨⟨v, hv⟩, hf, rfl⟩, fun ⟨⟨_, hu⟩, hf, hEq⟩ ↦ hEq ▸ ⟨hu, hf⟩⟩
    have hc2_eq : modElemVertCount H = #Fix := by
      rw [modElemVertCount_def, ← Set.Finite.coe_toFinset ((modElemIsoVerts H).toFinite),
        Set.ncard_coe_finset, hiso_eq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hmov_card : #Mov = #s - modElemVertCount H := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset s))
        (p := fun x : s ↦ σ x = x)
      simp only [Finset.card_univ, Fintype.card_coe] at htot
      change #Fix + #Mov = #s at htot; rw [hc2_eq]; omega
    have hprod_fix : ∏ x ∈ Fix, bAlphaMatrix G α x.1 (σ x).1 =
        (1 - α) ^ modElemVertCount H *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) := by
      rw [Finset.prod_congr rfl fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2, bAlphaMatrix_apply_self],
        Finset.prod_mul_distrib, Finset.prod_const, ← hc2_eq, hiso_eq,
        Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h]
    have hprod_mov : ∏ x ∈ Mov, bAlphaMatrix G α x.1 (σ x).1 =
        (2 * α - 1) ^ (#s - modElemVertCount H) := by
      rw [Finset.prod_congr rfl fun x hx ↦
        bAlphaMatrix_apply_of_adj α (hadj x (Finset.mem_filter.mp hx).2),
        Finset.prod_const, hmov_card]
    rw [hsign, hsplit, hprod_fix, hprod_mov]; ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  obtain ⟨hverts, hmod⟩ := mem_sModElemSubgraphs_iff.mp hH
  have hsum_eq : ∑ σ ∈ A.filter (fun σ ↦ toSubTot σ = H),
      (Equiv.Perm.sign σ : R) * ∏ x : s, bAlphaMatrix G α x.1 (σ x).1 =
      ∑ _σ ∈ A.filter (fun σ ↦ toSubTot σ = H),
        ((-1 : R) ^ (#s - modElemCompCount H) * (1 - α) ^ modElemVertCount H *
          (2 * α - 1) ^ (#s - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R)) :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      obtain ⟨hσA, hEq⟩ := Finset.mem_filter.mp hσ
      rw [hterm σ hσA, show toSub σ hσA = H by simpa [toSubTot, hσA] using hEq]
  have hfib_eq : A.filter (fun σ ↦ toSubTot σ = H) =
      @Finset.filter (Equiv.Perm s)
        (fun σ ↦ ∃ hadj : (∀ x : s, σ x ≠ x → G.Adj x.1 (σ x).1), permSubgraph G s σ hadj = H)
        (Classical.decPred _) (@Finset.univ (Equiv.Perm s) (Fintype.ofFinite _)) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
    refine ⟨fun ⟨hadj, hEq⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, hEq⟩ ↦ ⟨hadj, ?_⟩⟩
    · have hσA : σ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      simpa [toSubTot, hσA, toSub] using hEq
    · have hσA : σ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      simp [toSubTot, hσA, toSub, hEq]
  rw [hsum_eq, Finset.sum_const, hfib_eq, card_permSubgraph_fiber hverts hmod, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Harary-type determinant formula for $B_\alpha(G)$ over any commutative ring `R` and parameter
`α : R`, summing over all spanning modified elementary subgraphs of `G`. -/
theorem det_bAlphaMatrix_eq [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (bAlphaMatrix G α).det =
      ∑ H ∈ spanningModElemSubgraphs G,
        (-1 : R) ^ (Fintype.card V - modElemCompCount H) * (2 : R) ^ modElemCycleCount H *
          (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (Fintype.card V - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) := by
  classical
  let uFin : Finset V := Finset.univ
  let e : uFin ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hdet : ((bAlphaMatrix G α).submatrix (Subtype.val : uFin → V)
      (Subtype.val : uFin → V)).det = (bAlphaMatrix G α).det :=
    Matrix.det_submatrix_equiv_self e (bAlphaMatrix G α)
  rw [← hdet, det_bAlphaMatrix_submatrix G α uFin,
    show #uFin = Fintype.card V from Finset.card_univ]
  exact Finset.sum_congr (by ext H; simp [uFin, Subgraph.isSpanning_iff]) fun _ _ ↦ rfl

/-- Real specialization of the Harary-type determinant formula for $B_\alpha(G)$. -/
theorem det_bAlphaMatrix_real_eq (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (bAlphaMatrix G α).det =
      ∑ H ∈ spanningModElemSubgraphs G,
        (-1 : ℝ) ^ (Fintype.card V - modElemCompCount H) * (2 : ℝ) ^ modElemCycleCount H *
          (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (Fintype.card V - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℝ) :=
  det_bAlphaMatrix_eq G α

/-- Harary's formula for the determinant of the adjacency matrix $A(G)$ over any commutative ring
`R`, recovered by specializing `det_bAlphaMatrix_eq` at `α = 1`. -/
theorem det_adjMatrix_eq [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix R).det =
      ∑ H ∈ spanningElemSubgraphs G,
        (-1 : R) ^ (Fintype.card V - modElemCompCount H) * (2 : R) ^ modElemCycleCount H := by
  classical
  rw [← bAlphaMatrix_one G, det_bAlphaMatrix_eq G (1 : R), ← Finset.sum_subset
    (fun H hH ↦ let ⟨hs, he⟩ := mem_spanningElemSubgraphs_iff.mp hH
      mem_spanningModElemSubgraphs_iff.mpr ⟨hs, isElemSubgraph_isModElemSubgraph he⟩)]
  · refine Finset.sum_congr rfl fun H hH ↦ ?_
    obtain ⟨_, helem⟩ := mem_spanningElemSubgraphs_iff.mp hH
    have hempty : modElemIsoVerts H = ∅ := Set.ext fun v ↦ by
      simp only [mem_modElemIsoVerts_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact (isElemSubgraph_iff_isModElemSubgraph.mp helem).2 v
    have hc2 : modElemVertCount H = 0 := by simp [modElemVertCount_def, hempty]
    have hfin : (modElemIsoVerts H).toFinite.toFinset = ∅ := by simp [hempty]
    rw [hc2, hfin]; norm_num
  · intro H hH hnot
    obtain ⟨hspan, hmod⟩ := mem_spanningModElemSubgraphs_iff.mp hH
    have hc2_ne : modElemVertCount H ≠ 0 := fun hc2 ↦ hnot <|
      mem_spanningElemSubgraphs_iff.mpr ⟨hspan, isElemSubgraph_iff_isModElemSubgraph.mpr
        ⟨hmod, fun v hv h0 ↦ by
          have hemp := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hc2
          have hmem : v ∈ modElemIsoVerts H := ⟨hv, h0⟩
          rw [hemp] at hmem; exact hmem⟩⟩
    rw [sub_self, zero_pow hc2_ne]; ring

/-- Sachs-type formula for the coefficients of the characteristic polynomial
$\phi(B_\alpha(G); x) = \det(x I - B_\alpha(G))$ over any commutative ring `R`, with the repaired
exponent `(2 * α - 1) ^ (k - modElemVertCount H)` on `k`-vertex modified elementary subgraphs. -/
theorem coeff_bAlphaCharpoly_eq [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    (bAlphaCharpoly G α).coeff (Fintype.card V - k) =
      ∑ H ∈ kModElemSubgraphs G k,
        (-1 : R) ^ modElemCompCount H * (2 : R) ^ modElemCycleCount H *
          (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (k - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) := by
  classical
  rw [bAlphaCharpoly_def, Matrix.charpoly_coeff_eq_sum_minors _ k hk]
  have hminor : ∑ s ∈ Finset.univ.powersetCard k,
      ((bAlphaMatrix G α).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ s ∈ Finset.univ.powersetCard k, ∑ H ∈ sModElemSubgraphs G s,
        (-1 : R) ^ (k - modElemCompCount H) * (2 : R) ^ modElemCycleCount H *
          (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (k - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [det_bAlphaMatrix_submatrix G α s, (Finset.mem_powersetCard.mp hs).2]
      exact Finset.sum_congr (by ext H; simp [sModElemSubgraphs]) fun _ _ ↦ rfl
  rw [hminor, Finset.mul_sum]
  let toFin : G.Subgraph → Finset V := fun H ↦ H.verts.toFinite.toFinset
  have hmaps : ∀ H ∈ kModElemSubgraphs G k, toFin H ∈ Finset.univ.powersetCard k := fun H hH ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [← Set.ncard_coe_finset (toFin H), Set.Finite.coe_toFinset,
        (mem_kModElemSubgraphs_iff.mp hH).1]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mul_sum]
  have hset_eq : sModElemSubgraphs G s =
      (kModElemSubgraphs G k).filter (fun H ↦ toFin H = s) := by
    have hscard : #s = k := (Finset.mem_powersetCard.mp hs).2
    ext H
    simp only [mem_sModElemSubgraphs_iff, Finset.mem_filter, mem_kModElemSubgraphs_iff, toFin]
    exact ⟨fun ⟨hv, hm⟩ ↦ ⟨⟨by rw [hv, Set.ncard_coe_finset, hscard], hm⟩, by ext; simp [hv]⟩,
      fun ⟨⟨_, hm⟩, hf⟩ ↦ ⟨by rw [← hf, Set.Finite.coe_toFinset], hm⟩⟩
  rw [hset_eq]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hp_le : modElemCompCount H ≤ k :=
    (mem_kModElemSubgraphs_iff.mp (Finset.mem_filter.mp hH).1).1 ▸ modElemCompCount_le_ncard_verts H
  have hsign : (-1 : R) ^ k * (-1 : R) ^ (k - modElemCompCount H) =
      (-1 : R) ^ modElemCompCount H := by
    have heven : Even ((k + (k - modElemCompCount H)) - modElemCompCount H) :=
      ⟨k - modElemCompCount H, by omega⟩
    rw [← pow_add, show k + (k - modElemCompCount H) =
      modElemCompCount H + ((k + (k - modElemCompCount H)) - modElemCompCount H) by omega,
      pow_add, heven.neg_one_pow, mul_one]
  calc (-1 : R) ^ k * ((-1 : R) ^ (k - modElemCompCount H) * (2 : R) ^ modElemCycleCount H *
        (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (k - modElemVertCount H) *
        ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R))
      = ((-1 : R) ^ k * (-1 : R) ^ (k - modElemCompCount H)) * (2 : R) ^ modElemCycleCount H *
          (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (k - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) := by ring
    _ = (-1 : R) ^ modElemCompCount H * (2 : R) ^ modElemCycleCount H *
          (1 - α) ^ modElemVertCount H * (2 * α - 1) ^ (k - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) := by rw [hsign]

private lemma det_signlessLapMatrix_rat (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.signlessLapMatrix ℚ).det =
      ∑ H ∈ spanningModElemSubgraphs G,
        (-1 : ℚ) ^ (Fintype.card V - modElemCompCount H) * (2 : ℚ) ^ modElemCycleCount H *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℚ) := by
  have hsmul : (3 : ℚ) • bAlphaMatrix G (2 / 3 : ℚ) = G.signlessLapMatrix ℚ := by
    ext u v; by_cases h : u = v
    · subst h; simp only [Matrix.smul_apply, smul_eq_mul, bAlphaMatrix_apply_self,
        signlessLapMatrix_apply_eq]; ring
    · simp only [Matrix.smul_apply, smul_eq_mul, bAlphaMatrix_apply_ne G _ h,
        signlessLapMatrix_apply_ne G ℚ h]; split_ifs <;> norm_num
  rw [← hsmul, Matrix.det_smul, det_bAlphaMatrix_eq G (2 / 3 : ℚ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hc2_le : modElemVertCount H ≤ Fintype.card V := by
    rw [modElemVertCount_def, ← Finset.card_univ, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) (Set.toFinite _)
  have h1 : (1 - (2 / 3 : ℚ)) ^ modElemVertCount H *
      (2 * (2 / 3 : ℚ) - 1) ^ (Fintype.card V - modElemVertCount H) =
      (1 / 3 : ℚ) ^ Fintype.card V := by
    rw [show (1 - (2 / 3 : ℚ)) = 1 / 3 by norm_num,
      show (2 * (2 / 3 : ℚ) - 1) = 1 / 3 by norm_num, ← pow_add, Nat.add_sub_of_le hc2_le]
  have h3 : (3 : ℚ) ^ Fintype.card V * (1 / 3 : ℚ) ^ Fintype.card V = 1 := by
    rw [← mul_pow]; norm_num
  calc (3 : ℚ) ^ Fintype.card V *
        ((-1 : ℚ) ^ (Fintype.card V - modElemCompCount H) * (2 : ℚ) ^ modElemCycleCount H *
          (1 - 2 / 3) ^ modElemVertCount H *
          (2 * (2 / 3) - 1) ^ (Fintype.card V - modElemVertCount H) *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℚ))
      = ((3 : ℚ) ^ Fintype.card V *
          ((1 - (2 / 3 : ℚ)) ^ modElemVertCount H *
            (2 * (2 / 3 : ℚ) - 1) ^ (Fintype.card V - modElemVertCount H))) *
          ((-1 : ℚ) ^ (Fintype.card V - modElemCompCount H) * (2 : ℚ) ^ modElemCycleCount H *
            ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℚ)) := by ring
    _ = (-1 : ℚ) ^ (Fintype.card V - modElemCompCount H) * (2 : ℚ) ^ modElemCycleCount H *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℚ) := by
          rw [h1, h3, one_mul]

private lemma map_int_signlessLapMatrix {S : Type*} [CommRing S] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.signlessLapMatrix ℤ).map (Int.castRingHom S) = G.signlessLapMatrix S := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp only [Matrix.map_apply, signlessLapMatrix_apply_ne G _ h]; split_ifs <;> simp

/-- Determinant formula for the signless Laplacian matrix $Q(G)$ over any commutative ring `R`,
summing over all spanning modified elementary subgraphs of `G` (deduced via the $\alpha = 2 / 3$
specialization over `ℚ` and lifted from `ℤ`). -/
theorem det_signlessLapMatrix_eq [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.signlessLapMatrix R).det =
      ∑ H ∈ spanningModElemSubgraphs G,
        (-1 : R) ^ (Fintype.card V - modElemCompCount H) * (2 : R) ^ modElemCycleCount H *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : R) := by
  have hint : (G.signlessLapMatrix ℤ).det =
      ∑ H ∈ spanningModElemSubgraphs G,
        (-1 : ℤ) ^ (Fintype.card V - modElemCompCount H) * (2 : ℤ) ^ modElemCycleCount H *
          ∏ v ∈ (modElemIsoVerts H).toFinite.toFinset, (G.degree v : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    have hdetQ : ((G.signlessLapMatrix ℤ).det : ℚ) = (G.signlessLapMatrix ℚ).det := by
      have hm : (Int.castRingHom ℚ) (G.signlessLapMatrix ℤ).det =
          ((G.signlessLapMatrix ℤ).map (Int.castRingHom ℚ)).det :=
        RingHom.map_det (Int.castRingHom ℚ) (G.signlessLapMatrix ℤ)
      rwa [map_int_signlessLapMatrix G] at hm
    rw [hdetQ, det_signlessLapMatrix_rat G]; push_cast; rfl
  have hdetR : (G.signlessLapMatrix R).det = Int.castRingHom R (G.signlessLapMatrix ℤ).det := by
    have hm : (Int.castRingHom R) (G.signlessLapMatrix ℤ).det =
        ((G.signlessLapMatrix ℤ).map (Int.castRingHom R)).det :=
      RingHom.map_det (Int.castRingHom R) (G.signlessLapMatrix ℤ)
    rw [map_int_signlessLapMatrix G] at hm
    exact hm.symm
  rw [hdetR, hint]; simp [map_sum, map_mul, map_pow, map_prod]

end Determinants

end Papers.arxiv_2406_06922
