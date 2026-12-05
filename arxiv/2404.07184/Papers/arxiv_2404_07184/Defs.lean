/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoe Cooperband, Allan McRobie, Cameron Millar, and Bernd Schulze, "Homology of Moment Frames",
arXiv:2404.07184 (v1), https://arxiv.org/abs/2404.07184v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exterior Bivectors and Non-Degenerate Bar-Joint Frameworks

This module introduces the geometric definitions for Sections 2–3 of Cooperband, McRobie, Millar,
and Schulze, *Homology of Moment Frames* (`arXiv:2404.07184v1`):

1. **Exterior product space (`Bivector`, `wedge2`)**: models moments and force couples in
   `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin n))` of dimension `n.choose 2`, together with bilinearity,
   skew-symmetry, and explicit `ℝ^2` coordinate expansion.
2. **Non-degenerate bar-joint frameworks (`BarJointFramework`, `edgeDirection`,
   `edgeLineSubmodule`)**: a simple graph `G` with vertex placement
   `pos : V → EuclideanSpace ℝ (Fin n)` satisfying `pos u ≠ pos v` along every edge `{u, v}`,
   together with oriented edge direction vectors and `1`-dimensional bar line subspaces.

## Main declarations

* `Papers.arxiv_2404_07184.Bivector`, `Papers.arxiv_2404_07184.wedge2`: exterior bivector space
  `⋀^2 ℝ^n` and wedge product `x ∧ y`.
* `Papers.arxiv_2404_07184.BarJointFramework`: geometric realization `(G, p)` in `ℝ^n` with
  non-degenerate bar lengths.
* `Papers.arxiv_2404_07184.edgeDirection`, `Papers.arxiv_2404_07184.edgeLineSubmodule`:
  oriented bar direction vector `p(dst e) - p(src e)` and `1`-dimensional bar line subspace
  `e ⊂ ℝ^n`.

## Source correspondence

* `main2.tex` (`arXiv:2404.07184v1`):
  - Section 2 (`Cosheaves and Truss Statics`, Example 2): `BarJointFramework`, `edgeDirection`,
    `edgeLineSubmodule`.
  - Section 3 (`Frame Statics`, exterior product `⋀^2 ℝ^n`): `Bivector`, `wedge2`,
    `finrank_bivector`, `wedge2_fin_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

section EdgeOrientation

variable {V : Type*} {G : SimpleGraph V}

/-- An orientation of all edges of a simple graph `G`, assigning a source and destination vertex
to each undirected edge `e ∈ G.edgeSet`. -/
structure EdgeOrientation (G : SimpleGraph V) where
  /-- The source endpoint of an oriented edge. -/
  src : G.edgeSet → V
  /-- The destination endpoint of an oriented edge. -/
  dst : G.edgeSet → V
  /-- The unordered pair of endpoints equals the underlying edge. -/
  mk_eq : ∀ e : G.edgeSet, s(src e, dst e) = e.1

namespace EdgeOrientation

theorem adj_src_dst (orient : G.EdgeOrientation) (e : G.edgeSet) :
    G.Adj (orient.src e) (orient.dst e) := by
  have h : s(orient.src e, orient.dst e) ∈ G.edgeSet := by
    rw [orient.mk_eq e]
    exact e.2
  exact G.mem_edgeSet.mp h

theorem src_ne_dst (orient : G.EdgeOrientation) (e : G.edgeSet) :
    orient.src e ≠ orient.dst e :=
  (orient.adj_src_dst e).ne

theorem src_mem (orient : G.EdgeOrientation) (e : G.edgeSet) :
    orient.src e ∈ e.1 := by
  rw [← orient.mk_eq e]
  exact Sym2.mem_mk_left _ _

theorem dst_mem (orient : G.EdgeOrientation) (e : G.edgeSet) :
    orient.dst e ∈ e.1 := by
  rw [← orient.mk_eq e]
  exact Sym2.mem_mk_right _ _

theorem mem_iff (orient : G.EdgeOrientation) {e : G.edgeSet} {v : V} :
    v ∈ e.1 ↔ v = orient.src e ∨ v = orient.dst e := by
  rw [← orient.mk_eq e, Sym2.mem_iff]

theorem dst_eq_of_src_eq {o₁ o₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : o₁.src e = o₂.src e) : o₁.dst e = o₂.dst e := by
  have hmk : s(o₁.src e, o₁.dst e) = s(o₂.src e, o₂.dst e) :=
    (o₁.mk_eq e).trans (o₂.mk_eq e).symm
  rw [h] at hmk
  rcases Sym2.eq_iff.mp hmk with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 (o₂.src_ne_dst e)

theorem dst_eq_src_of_src_ne {o₁ o₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : o₁.src e ≠ o₂.src e) : o₁.dst e = o₂.src e := by
  have hmk : s(o₁.src e, o₁.dst e) = s(o₂.src e, o₂.dst e) :=
    (o₁.mk_eq e).trans (o₂.mk_eq e).symm
  rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1 h
  · exact h2

theorem src_eq_dst_of_src_ne {o₁ o₂ : G.EdgeOrientation} {e : G.edgeSet}
    (h : o₁.src e ≠ o₂.src e) : o₁.src e = o₂.dst e := by
  have hmk : s(o₁.src e, o₁.dst e) = s(o₂.src e, o₂.dst e) :=
    (o₁.mk_eq e).trans (o₂.mk_eq e).symm
  rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd h1 h
  · exact h1

end EdgeOrientation

/-- A canonical classical orientation of the edges of `G`. -/
noncomputable def defaultOrientation (G : SimpleGraph V) : G.EdgeOrientation where
  src e := e.1.out.1
  dst e := e.1.out.2
  mk_eq e := Quot.out_eq e.1

/-- An orientation of `G` directing every edge incident to `v` away from `v`. -/
noncomputable def orientAt (G : SimpleGraph V) (v : V) : G.EdgeOrientation where
  src e := by
    classical
    exact if v ∈ e.1 then v else G.defaultOrientation.src e
  dst e := by
    classical
    exact if h : v ∈ e.1 then Sym2.Mem.other h else G.defaultOrientation.dst e
  mk_eq e := by
    classical
    by_cases h : v ∈ e.1
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact Sym2.other_spec h
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact G.defaultOrientation.mk_eq e

theorem orientAt_src_of_mem {G : SimpleGraph V} {e : G.edgeSet} {v : V} (hv : v ∈ e.1) :
    (G.orientAt v).src e = v := by
  classical
  simp [orientAt, hv]

end EdgeOrientation

section CellularCosheafDefs

/-- A cellular cosheaf of `R`-modules over a simple graph `G`, assigning stalks to vertices and
edges together with linear extension maps along incidence relations `v ∈ e`. -/
structure CellularCosheaf {V : Type*} (G : SimpleGraph V) (R : Type*) [CommRing R] where
  /-- The module stalk attached to each vertex. -/
  vertexStalk : V → Type*
  /-- The module stalk attached to each edge. -/
  edgeStalk : G.edgeSet → Type*
  /-- Additive commutative group structure on each vertex stalk. -/
  vertexAddCommGroup : ∀ v, AddCommGroup (vertexStalk v) := by infer_instance
  /-- `R`-module structure on each vertex stalk. -/
  vertexModule : ∀ v, Module R (vertexStalk v) := by infer_instance
  /-- Additive commutative group structure on each edge stalk. -/
  edgeAddCommGroup : ∀ e, AddCommGroup (edgeStalk e) := by infer_instance
  /-- `R`-module structure on each edge stalk. -/
  edgeModule : ∀ e, Module R (edgeStalk e) := by infer_instance
  /-- Linear extension map from an edge stalk to an incident vertex stalk. -/
  extendMap : ∀ (e : G.edgeSet) (v : V), v ∈ e.1 → (edgeStalk e →ₗ[R] vertexStalk v)

attribute [instance] CellularCosheaf.vertexAddCommGroup CellularCosheaf.vertexModule
  CellularCosheaf.edgeAddCommGroup CellularCosheaf.edgeModule

namespace CellularCosheaf

variable {V : Type*} {G : SimpleGraph V} {R : Type*} [CommRing R]

/-- The `0`-chain module `C_0(K) = ∏ v, K(v)`. -/
abbrev Chain0 (K : G.CellularCosheaf R) : Type _ :=
  ∀ v : V, K.vertexStalk v

/-- The `1`-chain module `C_1(K) = ∏ e, K(e)`. -/
abbrev Chain1 (K : G.CellularCosheaf R) : Type _ :=
  ∀ e : G.edgeSet, K.edgeStalk e

/-- The signed contribution of a single edge stalk `K(e)` to the boundary `0`-chain under
orientation `orient`. -/
noncomputable def edgeContribution (K : G.CellularCosheaf R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) : K.edgeStalk e →ₗ[R] K.Chain0 where
  toFun x v := by
    classical
    exact if hdst : v = orient.dst e then
      K.extendMap e v (hdst ▸ orient.dst_mem e) x
    else if hsrc : v = orient.src e then
      -K.extendMap e v (hsrc ▸ orient.src_mem e) x
    else
      0
  map_add' x y := by
    classical
    funext v
    dsimp only [Pi.add_apply]
    split_ifs
    · exact map_add _ x y
    · rw [map_add, neg_add]
    · exact (add_zero 0).symm
  map_smul' r x := by
    classical
    funext v
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · exact map_smul _ r x
    · rw [map_smul, smul_neg]
    · exact (smul_zero r).symm

theorem edgeContribution_dst (K : G.CellularCosheaf R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) :
    K.edgeContribution orient e x (orient.dst e) =
      K.extendMap e (orient.dst e) (orient.dst_mem e) x := by
  classical
  simp [edgeContribution]

theorem edgeContribution_src (K : G.CellularCosheaf R) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (x : K.edgeStalk e) :
    K.edgeContribution orient e x (orient.src e) =
      -K.extendMap e (orient.src e) (orient.src_mem e) x := by
  classical
  have hne : orient.src e ≠ orient.dst e := orient.src_ne_dst e
  simp [edgeContribution, hne]

theorem edgeContribution_of_notMem (K : G.CellularCosheaf R) (orient : G.EdgeOrientation)
    {e : G.edgeSet} {v : V} (hv : v ∉ e.1) (x : K.edgeStalk e) :
    K.edgeContribution orient e x v = 0 := by
  classical
  have hdst : v ≠ orient.dst e := fun h ↦ hv (h ▸ orient.dst_mem e)
  have hsrc : v ≠ orient.src e := fun h ↦ hv (h ▸ orient.src_mem e)
  simp [edgeContribution, hdst, hsrc]

/-- The cellular boundary map `∂ : C_1(K) →ₗ[R] C_0(K)`. -/
noncomputable def boundary [Fintype G.edgeSet] (K : G.CellularCosheaf R)
    (orient : G.EdgeOrientation) : K.Chain1 →ₗ[R] K.Chain0 where
  toFun w v := ∑ e : G.edgeSet, K.edgeContribution orient e (w e) v
  map_add' w₁ w₂ := by
    funext v
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r w := by
    funext v
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]

theorem boundary_apply [Fintype G.edgeSet] (K : G.CellularCosheaf R)
    (orient : G.EdgeOrientation) (w : K.Chain1) (v : V) :
    K.boundary orient w v = ∑ e : G.edgeSet, K.edgeContribution orient e (w e) v := rfl

theorem boundary_single [Fintype G.edgeSet] [DecidableEq G.edgeSet] (K : G.CellularCosheaf R)
    (orient : G.EdgeOrientation) (e : G.edgeSet) (x : K.edgeStalk e) (v : V) :
    K.boundary orient (Pi.single e x) v = K.edgeContribution orient e x v := by
  rw [boundary_apply, Finset.sum_eq_single e]
  · rw [Pi.single_eq_same]
  · intro e' _ hne
    rw [Pi.single_eq_of_ne hne, map_zero, Pi.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- The first cellular cosheaf homology `H_1(K) = ker ∂`. -/
noncomputable def H1 [Fintype G.edgeSet] (K : G.CellularCosheaf R)
    (orient : G.EdgeOrientation) : Submodule R K.Chain1 :=
  LinearMap.ker (K.boundary orient)

theorem mem_h1_iff [Fintype G.edgeSet] (K : G.CellularCosheaf R)
    (orient : G.EdgeOrientation) (w : K.Chain1) :
    w ∈ K.H1 orient ↔ K.boundary orient w = 0 := Iff.rfl

/-- The zeroth cellular cosheaf homology `H_0(K) = C_0(K) ⧸ im ∂`. -/
abbrev H0 [Fintype G.edgeSet] (K : G.CellularCosheaf R) (orient : G.EdgeOrientation) : Type _ :=
  K.Chain0 ⧸ LinearMap.range (K.boundary orient)

theorem finrank_chain0 {k : Type*} [Field k] [Fintype V] (K : G.CellularCosheaf k)
    [∀ v, FiniteDimensional k (K.vertexStalk v)] :
    Module.finrank k K.Chain0 = ∑ v : V, Module.finrank k (K.vertexStalk v) :=
  Module.finrank_pi_fintype k

theorem finrank_chain1 {k : Type*} [Field k] [Fintype G.edgeSet] (K : G.CellularCosheaf k)
    [∀ e, FiniteDimensional k (K.edgeStalk e)] :
    Module.finrank k K.Chain1 = ∑ e : G.edgeSet, Module.finrank k (K.edgeStalk e) :=
  Module.finrank_pi_fintype k

theorem finrank_chain0_add_finrank_h1 {k : Type*} [Field k] [Finite V] [Fintype G.edgeSet]
    (K : G.CellularCosheaf k) [∀ v, FiniteDimensional k (K.vertexStalk v)]
    [∀ e, FiniteDimensional k (K.edgeStalk e)] (orient : G.EdgeOrientation) :
    Module.finrank k K.Chain0 + Module.finrank k (K.H1 orient) =
      Module.finrank k K.Chain1 + Module.finrank k (K.H0 orient) := by
  cases nonempty_fintype V
  have h1 : Module.finrank k (LinearMap.range (K.boundary orient)) +
      Module.finrank k (K.H1 orient) = Module.finrank k K.Chain1 :=
    LinearMap.finrank_range_add_finrank_ker (K.boundary orient)
  have h0 : Module.finrank k (K.H0 orient) +
      Module.finrank k (LinearMap.range (K.boundary orient)) = Module.finrank k K.Chain0 :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range (K.boundary orient))
  omega

theorem eulerChar_chain_eq_homology {k : Type*} [Field k] [Finite V] [Fintype G.edgeSet]
    (K : G.CellularCosheaf k) [∀ v, FiniteDimensional k (K.vertexStalk v)]
    [∀ e, FiniteDimensional k (K.edgeStalk e)] (orient : G.EdgeOrientation) :
    (Module.finrank k K.Chain0 : ℤ) - (Module.finrank k K.Chain1 : ℤ) =
      (Module.finrank k (K.H0 orient) : ℤ) - (Module.finrank k (K.H1 orient) : ℤ) := by
  have h := K.finrank_chain0_add_finrank_h1 orient
  omega

/-- A morphism of cellular cosheaves `K → L` over `G`. -/
structure Hom (K L : G.CellularCosheaf R) where
  /-- Linear map on each edge stalk. -/
  onEdge : ∀ e : G.edgeSet, K.edgeStalk e →ₗ[R] L.edgeStalk e
  /-- Linear map on each vertex stalk. -/
  onVertex : ∀ v : V, K.vertexStalk v →ₗ[R] L.vertexStalk v
  /-- Compatibility with all incidence extension maps. -/
  comm_extend : ∀ (e : G.edgeSet) (v : V) (hv : v ∈ e.1) (x : K.edgeStalk e),
    L.extendMap e v hv (onEdge e x) = onVertex v (K.extendMap e v hv x)

namespace Hom

variable {K L : G.CellularCosheaf R}

/-- Induced linear map `C_0(K) →ₗ[R] C_0(L)` on `0`-chains. -/
def chain0Map (φ : Hom K L) : K.Chain0 →ₗ[R] L.Chain0 where
  toFun f v := φ.onVertex v (f v)
  map_add' _ _ := by funext v; exact map_add _ _ _
  map_smul' _ _ := by funext v; exact map_smul _ _ _

@[simp]
theorem chain0Map_apply (φ : Hom K L) (f : K.Chain0) (v : V) :
    φ.chain0Map f v = φ.onVertex v (f v) := rfl

/-- Induced linear map `C_1(K) →ₗ[R] C_1(L)` on `1`-chains. -/
def chain1Map (φ : Hom K L) : K.Chain1 →ₗ[R] L.Chain1 where
  toFun w e := φ.onEdge e (w e)
  map_add' _ _ := by funext e; exact map_add _ _ _
  map_smul' _ _ := by funext e; exact map_smul _ _ _

@[simp]
theorem chain1Map_apply (φ : Hom K L) (w : K.Chain1) (e : G.edgeSet) :
    φ.chain1Map w e = φ.onEdge e (w e) := rfl

theorem boundary_comp_chain1Map [Fintype G.edgeSet] (φ : Hom K L) (orient : G.EdgeOrientation) :
    (L.boundary orient).comp φ.chain1Map = φ.chain0Map.comp (K.boundary orient) := by
  classical
  apply LinearMap.ext
  intro w
  funext v
  simp only [LinearMap.comp_apply, boundary_apply, chain0Map_apply, chain1Map_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [edgeContribution, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hdst hsrc
  · exact φ.comm_extend e v (hdst ▸ orient.dst_mem e) (w e)
  · rw [map_neg, φ.comm_extend e v (hsrc ▸ orient.src_mem e) (w e)]
  · exact (map_zero _).symm

/-- Induced linear map `H_0(K) →ₗ[R] H_0(L)`. -/
noncomputable def h0Map [Fintype G.edgeSet] (φ : Hom K L) (orient : G.EdgeOrientation) :
    K.H0 orient →ₗ[R] L.H0 orient :=
  Submodule.mapQ (LinearMap.range (K.boundary orient)) (LinearMap.range (L.boundary orient))
    φ.chain0Map <| by
      rintro _ ⟨w, rfl⟩
      refine ⟨φ.chain1Map w, ?_⟩
      exact LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w

@[simp]
theorem h0Map_mk [Fintype G.edgeSet] (φ : Hom K L) (orient : G.EdgeOrientation) (f : K.Chain0) :
    φ.h0Map orient (Submodule.Quotient.mk f) = Submodule.Quotient.mk (φ.chain0Map f) := rfl

/-- Induced linear map `H_1(K) →ₗ[R] H_1(L)`. -/
noncomputable def h1Map [Fintype G.edgeSet] (φ : Hom K L) (orient : G.EdgeOrientation) :
    K.H1 orient →ₗ[R] L.H1 orient :=
  φ.chain1Map.restrict fun w hw ↦ by
    rw [mem_h1_iff] at hw ⊢
    have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
    simp only [LinearMap.comp_apply, hw, map_zero] at hcomm
    exact hcomm

@[simp]
theorem h1Map_apply [Fintype G.edgeSet] (φ : Hom K L) (orient : G.EdgeOrientation)
    (w : K.H1 orient) :
    (φ.h1Map orient w : L.Chain1) = φ.chain1Map w.1 := rfl

end Hom

/-- An isomorphism of cellular cosheaves `K ≃ L` over `G`. -/
structure Iso (K L : G.CellularCosheaf R) where
  /-- Linear equivalence on each edge stalk. -/
  edgeEquiv : ∀ e : G.edgeSet, K.edgeStalk e ≃ₗ[R] L.edgeStalk e
  /-- Linear equivalence on each vertex stalk. -/
  vertexEquiv : ∀ v : V, K.vertexStalk v ≃ₗ[R] L.vertexStalk v
  /-- Compatibility with all incidence extension maps. -/
  comm_extend : ∀ (e : G.edgeSet) (v : V) (hv : v ∈ e.1) (x : K.edgeStalk e),
    L.extendMap e v hv (edgeEquiv e x) = vertexEquiv v (K.extendMap e v hv x)

namespace Iso

variable {K L : G.CellularCosheaf R}

/-- Underlying cosheaf morphism of a cosheaf isomorphism. -/
def toHom (ψ : Iso K L) : Hom K L where
  onEdge e := (ψ.edgeEquiv e).toLinearMap
  onVertex v := (ψ.vertexEquiv v).toLinearMap
  comm_extend := ψ.comm_extend

/-- Inverse cosheaf isomorphism. -/
def symm (ψ : Iso K L) : Iso L K where
  edgeEquiv e := (ψ.edgeEquiv e).symm
  vertexEquiv v := (ψ.vertexEquiv v).symm
  comm_extend e v hv y := by
    apply (ψ.vertexEquiv v).injective
    rw [LinearEquiv.apply_symm_apply, ← ψ.comm_extend e v hv, LinearEquiv.apply_symm_apply]

/-- Induced linear equivalence on `0`-chains. -/
def chain0Equiv (ψ : Iso K L) : K.Chain0 ≃ₗ[R] L.Chain0 where
  toFun := ψ.toHom.chain0Map
  invFun := ψ.symm.toHom.chain0Map
  left_inv f := by funext v; exact (ψ.vertexEquiv v).symm_apply_apply (f v)
  right_inv f := by funext v; exact (ψ.vertexEquiv v).apply_symm_apply (f v)
  map_add' := ψ.toHom.chain0Map.map_add'
  map_smul' := ψ.toHom.chain0Map.map_smul'

@[simp]
theorem chain0Equiv_apply (ψ : Iso K L) (f : K.Chain0) (v : V) :
    ψ.chain0Equiv f v = ψ.vertexEquiv v (f v) := rfl

/-- Induced linear equivalence on `1`-chains. -/
def chain1Equiv (ψ : Iso K L) : K.Chain1 ≃ₗ[R] L.Chain1 where
  toFun := ψ.toHom.chain1Map
  invFun := ψ.symm.toHom.chain1Map
  left_inv w := by funext e; exact (ψ.edgeEquiv e).symm_apply_apply (w e)
  right_inv w := by funext e; exact (ψ.edgeEquiv e).apply_symm_apply (w e)
  map_add' := ψ.toHom.chain1Map.map_add'
  map_smul' := ψ.toHom.chain1Map.map_smul'

/-- Induced linear equivalence `H_0(K) ≃ₗ[R] H_0(L)`. -/
noncomputable def h0Equiv [Fintype G.edgeSet] (ψ : Iso K L) (orient : G.EdgeOrientation) :
    K.H0 orient ≃ₗ[R] L.H0 orient :=
  LinearEquiv.ofLinearMap (ψ.toHom.h0Map orient) (ψ.symm.toHom.h0Map orient)
    (by
      apply LinearMap.ext
      intro u
      induction u using Submodule.Quotient.induction_on with
      | H f =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Hom.h0Map_mk]
        congr 1
        exact ψ.chain0Equiv.apply_symm_apply f)
    (by
      apply LinearMap.ext
      intro u
      induction u using Submodule.Quotient.induction_on with
      | H f =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Hom.h0Map_mk]
        congr 1
        exact ψ.chain0Equiv.symm_apply_apply f)

/-- Induced linear equivalence `H_1(K) ≃ₗ[R] H_1(L)`. -/
noncomputable def h1Equiv [Fintype G.edgeSet] (ψ : Iso K L) (orient : G.EdgeOrientation) :
    K.H1 orient ≃ₗ[R] L.H1 orient :=
  LinearEquiv.ofLinearMap (ψ.toHom.h1Map orient) (ψ.symm.toHom.h1Map orient)
    (by
      ext w e
      exact (ψ.edgeEquiv e).apply_symm_apply (w.1 e))
    (by
      ext w e
      exact (ψ.edgeEquiv e).symm_apply_apply (w.1 e))

end Iso

/-- Short exactness of a sequence `0 → K --φ--> L --π--> M → 0` of cellular cosheaves over `G`. -/
structure IsShortExact {K L M : G.CellularCosheaf R} (φ : Hom K L) (π : Hom L M) : Prop where
  /-- `φ` is injective on every edge stalk. -/
  onEdge_injective : ∀ e : G.edgeSet, Function.Injective (φ.onEdge e)
  /-- `π` is surjective on every edge stalk. -/
  onEdge_surjective : ∀ e : G.edgeSet, Function.Surjective (π.onEdge e)
  /-- `im φ_e = ker π_e` on every edge stalk. -/
  onEdge_exact : ∀ e : G.edgeSet, LinearMap.range (φ.onEdge e) = LinearMap.ker (π.onEdge e)
  /-- `φ` is injective on every vertex stalk. -/
  onVertex_injective : ∀ v : V, Function.Injective (φ.onVertex v)
  /-- `π` is surjective on every vertex stalk. -/
  onVertex_surjective : ∀ v : V, Function.Surjective (π.onVertex v)
  /-- `im φ_v = ker π_v` on every vertex stalk. -/
  onVertex_exact : ∀ v : V, LinearMap.range (φ.onVertex v) = LinearMap.ker (π.onVertex v)

namespace IsShortExact

variable {K L M : G.CellularCosheaf R} {φ : Hom K L} {π : Hom L M}

theorem chain0Map_injective (hse : IsShortExact φ π) : Function.Injective φ.chain0Map := by
  intro f₁ f₂ h
  funext v
  exact hse.onVertex_injective v (congr_fun h v)

theorem chain1Map_injective (hse : IsShortExact φ π) : Function.Injective φ.chain1Map := by
  intro w₁ w₂ h
  funext e
  exact hse.onEdge_injective e (congr_fun h e)

theorem chain1Map_surjective (hse : IsShortExact φ π) : Function.Surjective π.chain1Map := by
  intro z
  choose y hy using fun e ↦ hse.onEdge_surjective e (z e)
  exact ⟨y, funext hy⟩

theorem range_chain0Map_eq_ker (hse : IsShortExact φ π) :
    LinearMap.range φ.chain0Map = LinearMap.ker π.chain0Map := by
  apply Submodule.ext
  intro g
  constructor
  · rintro ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    funext v
    have hmem : φ.onVertex v (f v) ∈ LinearMap.ker (π.onVertex v) := by
      rw [← hse.onVertex_exact v]
      exact LinearMap.mem_range_self _ _
    exact hmem
  · intro hg
    rw [LinearMap.mem_ker] at hg
    have hex : ∀ v : V, ∃ x : K.vertexStalk v, φ.onVertex v x = g v := by
      intro v
      have hmem : g v ∈ LinearMap.range (φ.onVertex v) := by
        rw [hse.onVertex_exact v, LinearMap.mem_ker]
        exact congr_fun hg v
      exact hmem
    choose f hf using hex
    exact ⟨f, funext hf⟩

theorem range_chain1Map_eq_ker (hse : IsShortExact φ π) :
    LinearMap.range φ.chain1Map = LinearMap.ker π.chain1Map := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    funext e
    have hmem : φ.onEdge e (w e) ∈ LinearMap.ker (π.onEdge e) := by
      rw [← hse.onEdge_exact e]
      exact LinearMap.mem_range_self _ _
    exact hmem
  · intro hy
    rw [LinearMap.mem_ker] at hy
    have hex : ∀ e : G.edgeSet, ∃ x : K.edgeStalk e, φ.onEdge e x = y e := by
      intro e
      have hmem : y e ∈ LinearMap.range (φ.onEdge e) := by
        rw [hse.onEdge_exact e, LinearMap.mem_ker]
        exact congr_fun hy e
      exact hmem
    choose w hw using hex
    exact ⟨w, funext hw⟩

theorem exists_connecting_lift [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) (z : M.H1 orient) :
    ∃ (y : L.Chain1) (x : K.Chain0),
      π.chain1Map y = z.1 ∧ φ.chain0Map x = L.boundary orient y := by
  rcases hse.chain1Map_surjective z.1 with ⟨y, hy⟩
  have hker : L.boundary orient y ∈ LinearMap.ker π.chain0Map := by
    rw [LinearMap.mem_ker]
    have hcomm := LinearMap.congr_fun (π.boundary_comp_chain1Map orient) y
    simp only [LinearMap.comp_apply, hy] at hcomm
    rw [← hcomm]
    exact (mem_h1_iff M orient z.1).mp z.2
  rw [← hse.range_chain0Map_eq_ker] at hker
  rcases hker with ⟨x, hx⟩
  exact ⟨y, x, hy, hx⟩

private lemma connecting_mk_eq_of_lifts [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) {z : M.H1 orient} {y₁ y₂ : L.Chain1} {x₁ x₂ : K.Chain0}
    (hy₁ : π.chain1Map y₁ = z.1) (hx₁ : φ.chain0Map x₁ = L.boundary orient y₁)
    (hy₂ : π.chain1Map y₂ = z.1) (hx₂ : φ.chain0Map x₂ = L.boundary orient y₂) :
    (Submodule.Quotient.mk x₁ : K.H0 orient) = Submodule.Quotient.mk x₂ := by
  rw [Submodule.Quotient.eq]
  have hker : y₁ - y₂ ∈ LinearMap.ker π.chain1Map := by
    rw [LinearMap.mem_ker, map_sub, hy₁, hy₂, sub_self]
  rw [← hse.range_chain1Map_eq_ker] at hker
  rcases hker with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  apply hse.chain0Map_injective
  have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
  simp only [LinearMap.comp_apply, hw] at hcomm
  rw [← hcomm, map_sub, ← hx₁, ← hx₂, map_sub]

/-- The connecting homomorphism `δ : H_1(M) →ₗ[R] H_0(K)` of the homology long exact sequence. -/
noncomputable def connectingHom [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) : M.H1 orient →ₗ[R] K.H0 orient where
  toFun z := Submodule.Quotient.mk (hse.exists_connecting_lift orient z).choose_spec.choose
  map_add' z₁ z₂ := by
    let y₁ := (hse.exists_connecting_lift orient z₁).choose
    let x₁ := (hse.exists_connecting_lift orient z₁).choose_spec.choose
    have h₁ : π.chain1Map y₁ = z₁.1 ∧ φ.chain0Map x₁ = L.boundary orient y₁ :=
      (hse.exists_connecting_lift orient z₁).choose_spec.choose_spec
    let y₂ := (hse.exists_connecting_lift orient z₂).choose
    let x₂ := (hse.exists_connecting_lift orient z₂).choose_spec.choose
    have h₂ : π.chain1Map y₂ = z₂.1 ∧ φ.chain0Map x₂ = L.boundary orient y₂ :=
      (hse.exists_connecting_lift orient z₂).choose_spec.choose_spec
    let y₁₂ := (hse.exists_connecting_lift orient (z₁ + z₂)).choose
    let x₁₂ := (hse.exists_connecting_lift orient (z₁ + z₂)).choose_spec.choose
    have h₁₂ : π.chain1Map y₁₂ = (z₁ + z₂).1 ∧ φ.chain0Map x₁₂ = L.boundary orient y₁₂ :=
      (hse.exists_connecting_lift orient (z₁ + z₂)).choose_spec.choose_spec
    change (Submodule.Quotient.mk x₁₂ : K.H0 orient) = Submodule.Quotient.mk (x₁ + x₂)
    exact hse.connecting_mk_eq_of_lifts orient (y₁ := y₁₂) (y₂ := y₁ + y₂) h₁₂.1 h₁₂.2
      (by rw [map_add, h₁.1, h₂.1]; rfl)
      (by rw [map_add, h₁.2, h₂.2, map_add])
  map_smul' r z := by
    let y := (hse.exists_connecting_lift orient z).choose
    let x := (hse.exists_connecting_lift orient z).choose_spec.choose
    have h : π.chain1Map y = z.1 ∧ φ.chain0Map x = L.boundary orient y :=
      (hse.exists_connecting_lift orient z).choose_spec.choose_spec
    let yr := (hse.exists_connecting_lift orient (r • z)).choose
    let xr := (hse.exists_connecting_lift orient (r • z)).choose_spec.choose
    have hr : π.chain1Map yr = (r • z).1 ∧ φ.chain0Map xr = L.boundary orient yr :=
      (hse.exists_connecting_lift orient (r • z)).choose_spec.choose_spec
    change (Submodule.Quotient.mk xr : K.H0 orient) = Submodule.Quotient.mk (r • x)
    exact hse.connecting_mk_eq_of_lifts orient (y₁ := yr) (y₂ := r • y) hr.1 hr.2
      (by rw [map_smul, h.1]; rfl)
      (by rw [map_smul, h.2, map_smul])

theorem connectingHom_apply_of_lift [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) {z : M.H1 orient} {y : L.Chain1} {x : K.Chain0}
    (hy : π.chain1Map y = z.1) (hx : φ.chain0Map x = L.boundary orient y) :
    hse.connectingHom orient z = Submodule.Quotient.mk x := by
  have h := (hse.exists_connecting_lift orient z).choose_spec.choose_spec
  exact hse.connecting_mk_eq_of_lifts orient h.1 h.2 hy hx

theorem h1Map_injective [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) : Function.Injective (φ.h1Map orient) := by
  intro w₁ w₂ h
  apply Subtype.ext
  exact hse.chain1Map_injective (congr_arg Subtype.val h)

theorem range_h1Map_eq_ker [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) :
    LinearMap.range (φ.h1Map orient) = LinearMap.ker (π.h1Map orient) := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hmem : φ.chain1Map w.1 ∈ LinearMap.ker π.chain1Map := by
      rw [← hse.range_chain1Map_eq_ker]
      exact LinearMap.mem_range_self _ _
    exact hmem
  · intro hy
    rw [LinearMap.mem_ker] at hy
    have hmem : y.1 ∈ LinearMap.range φ.chain1Map := by
      rw [hse.range_chain1Map_eq_ker, LinearMap.mem_ker]
      exact congr_arg Subtype.val hy
    rcases hmem with ⟨w, hw⟩
    have hw_h1 : w ∈ K.H1 orient := by
      rw [mem_h1_iff]
      apply hse.chain0Map_injective
      have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
      simp only [LinearMap.comp_apply, hw] at hcomm
      rw [← hcomm, map_zero]
      exact (mem_h1_iff L orient y.1).mp y.2
    exact ⟨⟨w, hw_h1⟩, Subtype.ext hw⟩

theorem range_h1Map_pi_eq_ker_connectingHom [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) :
    LinearMap.range (π.h1Map orient) = LinearMap.ker (hse.connectingHom orient) := by
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have hy_bd : L.boundary orient y.1 = 0 := (mem_h1_iff L orient y.1).mp y.2
    have h0 := hse.connectingHom_apply_of_lift orient (z := π.h1Map orient y) (y := y.1)
      (x := 0) rfl (by rw [map_zero, hy_bd])
    simpa using h0
  · intro hz
    rw [LinearMap.mem_ker] at hz
    rcases hse.exists_connecting_lift orient z with ⟨y, x, hy, hx⟩
    rw [hse.connectingHom_apply_of_lift orient hy hx, Submodule.Quotient.mk_eq_zero] at hz
    rcases hz with ⟨w, hw⟩
    let y' : L.Chain1 := y - φ.chain1Map w
    have hy'_h1 : y' ∈ L.H1 orient := by
      rw [mem_h1_iff]
      dsimp only [y']
      rw [map_sub]
      have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
      simp only [LinearMap.comp_apply, hw] at hcomm
      rw [hcomm, hx, sub_self]
    refine ⟨⟨y', hy'_h1⟩, Subtype.ext ?_⟩
    change π.chain1Map (y - φ.chain1Map w) = z.1
    have hzero : π.chain1Map (φ.chain1Map w) = 0 := by
      have hmem : φ.chain1Map w ∈ LinearMap.ker π.chain1Map := by
        rw [← hse.range_chain1Map_eq_ker]
        exact LinearMap.mem_range_self _ _
      exact hmem
    rw [map_sub, hy, hzero, sub_zero]

theorem range_connectingHom_eq_ker_h0Map [Fintype G.edgeSet] (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) :
    LinearMap.range (hse.connectingHom orient) = LinearMap.ker (φ.h0Map orient) := by
  apply Submodule.ext
  intro u
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    constructor
    · rintro ⟨z, hz⟩
      rcases hse.exists_connecting_lift orient z with ⟨y, x', hy, hx'⟩
      rw [hse.connectingHom_apply_of_lift orient hy hx'] at hz
      rw [LinearMap.mem_ker, ← hz, Hom.h0Map_mk, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, hx'.symm⟩
    · intro hx
      rw [LinearMap.mem_ker, Hom.h0Map_mk, Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨y, hy⟩
      let z : M.Chain1 := π.chain1Map y
      have hz_h1 : z ∈ M.H1 orient := by
        rw [mem_h1_iff]
        have hcomm := LinearMap.congr_fun (π.boundary_comp_chain1Map orient) y
        simp only [LinearMap.comp_apply, hy] at hcomm
        change (M.boundary orient) (π.chain1Map y) = 0
        rw [hcomm]
        have hmem : φ.chain0Map x ∈ LinearMap.ker π.chain0Map := by
          rw [← hse.range_chain0Map_eq_ker]
          exact LinearMap.mem_range_self _ _
        exact hmem
      refine ⟨⟨z, hz_h1⟩, ?_⟩
      exact hse.connectingHom_apply_of_lift orient rfl hy.symm

end IsShortExact

end CellularCosheaf

end CellularCosheafDefs

section ConstantCosheaf

variable {V : Type*}

/-- The constant cellular cosheaf over `G` with stalk `M` at every vertex and edge and identity
extension maps. -/
@[reducible] def constantCosheaf (G : SimpleGraph V) (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : G.CellularCosheaf R where
  vertexStalk _ := M
  edgeStalk _ := M
  extendMap _ _ _ := LinearMap.id

/-- The cyclomatic number (first Betti number) `|E| - |V| + 1` of a connected finite graph `G`. -/
def cyclomaticNumber (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] : ℕ :=
  Fintype.card G.edgeSet + 1 - Fintype.card V

private lemma sum_edgeContribution_constantCosheaf {G : SimpleGraph V} {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Fintype V]
    (orient : G.EdgeOrientation) (e : G.edgeSet) (m : M) :
    ∑ v : V, (constantCosheaf G R M).edgeContribution orient e m v = 0 := by
  classical
  have hsupp : ∀ v ∈ (Finset.univ : Finset V),
      v ∉ ({orient.dst e, orient.src e} : Finset V) →
      (constantCosheaf G R M).edgeContribution orient e m v = 0 := by
    intro v _ hv
    have hv' : v ∉ e.1 := by
      rw [orient.mem_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      tauto
    exact CellularCosheaf.edgeContribution_of_notMem (constantCosheaf G R M) orient hv' m
  rw [← Finset.sum_subset (Finset.subset_univ {orient.dst e, orient.src e}) hsupp]
  rw [Finset.sum_pair (orient.src_ne_dst e).symm,
    CellularCosheaf.edgeContribution_dst, CellularCosheaf.edgeContribution_src]
  simp

private lemma single_sub_single_mem_range_constantCosheaf {G : SimpleGraph V} {R : Type*}
    [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [DecidableEq V] [Fintype G.edgeSet]
    (orient : G.EdgeOrientation) {u v : V} (p : G.Walk u v) (m : M) :
    (Pi.single (M := fun _ : V ↦ M) v m - Pi.single (M := fun _ : V ↦ M) u m) ∈
      LinearMap.range ((constantCosheaf G R M).boundary orient) := by
  classical
  induction p with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons a b c hadj _ ih =>
    have hstep : (Pi.single (M := fun _ : V ↦ M) b m - Pi.single (M := fun _ : V ↦ M) a m) ∈
        LinearMap.range ((constantCosheaf G R M).boundary orient) := by
      let e : G.edgeSet := ⟨s(a, b), hadj⟩
      have hcases : (orient.src e = a ∧ orient.dst e = b) ∨
          (orient.src e = b ∧ orient.dst e = a) := by
        have hmk := orient.mk_eq e
        change s(orient.src e, orient.dst e) = s(a, b) at hmk
        exact Sym2.eq_iff.mp hmk
      rcases hcases with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
      · refine ⟨Pi.single e m, ?_⟩
        funext z
        rw [CellularCosheaf.boundary_single]
        by_cases hzb : z = b
        · subst hzb
          rw [← hdst, CellularCosheaf.edgeContribution_dst]
          change m = (Pi.single (M := fun _ : V ↦ M) (orient.dst e) m -
            Pi.single (M := fun _ : V ↦ M) a m) (orient.dst e)
          rw [hdst]
          simp [Pi.single_eq_of_ne hadj.ne']
        · by_cases hza : z = a
          · subst hza
            rw [← hsrc, CellularCosheaf.edgeContribution_src]
            change -m = (Pi.single (M := fun _ : V ↦ M) b m -
              Pi.single (M := fun _ : V ↦ M) (orient.src e) m) (orient.src e)
            rw [hsrc]
            simp [Pi.single_eq_of_ne hadj.ne]
          · have hz : z ∉ e.1 := by
              rw [orient.mem_iff, hsrc, hdst]
              tauto
            rw [CellularCosheaf.edgeContribution_of_notMem _ _ hz]
            simp [hzb, hza]
      · refine ⟨Pi.single e (-m), ?_⟩
        funext z
        rw [CellularCosheaf.boundary_single]
        by_cases hzb : z = b
        · subst hzb
          rw [← hsrc, CellularCosheaf.edgeContribution_src]
          change -(-m) = (Pi.single (M := fun _ : V ↦ M) (orient.src e) m -
            Pi.single (M := fun _ : V ↦ M) a m) (orient.src e)
          rw [hsrc]
          simp [Pi.single_eq_of_ne hadj.ne']
        · by_cases hza : z = a
          · subst hza
            rw [← hdst, CellularCosheaf.edgeContribution_dst]
            change -m = (Pi.single (M := fun _ : V ↦ M) b m -
              Pi.single (M := fun _ : V ↦ M) (orient.dst e) m) (orient.dst e)
            rw [hdst]
            simp [Pi.single_eq_of_ne hadj.ne]
          · have hz : z ∉ e.1 := by
              rw [orient.mem_iff, hsrc, hdst]
              tauto
            rw [CellularCosheaf.edgeContribution_of_notMem _ _ hz]
            simp [hzb, hza]
    have hdecomp :
        Pi.single (M := fun _ : V ↦ M) c m - Pi.single (M := fun _ : V ↦ M) a m =
          (Pi.single (M := fun _ : V ↦ M) c m - Pi.single (M := fun _ : V ↦ M) b m) +
            (Pi.single (M := fun _ : V ↦ M) b m - Pi.single (M := fun _ : V ↦ M) a m) := by
      abel
    rw [hdecomp]
    exact Submodule.add_mem _ ih hstep

theorem mem_range_boundary_constantCosheaf_iff {G : SimpleGraph V} {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Fintype V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation)
    (f : (constantCosheaf G R M).Chain0) :
    f ∈ LinearMap.range ((constantCosheaf G R M).boundary orient) ↔ ∑ v : V, f v = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    simp only [CellularCosheaf.boundary_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    exact sum_edgeContribution_constantCosheaf orient e (w e)
  · intro hsum
    obtain ⟨v₀⟩ := hconn.nonempty
    have hf : f = ∑ v : V, (Pi.single (M := fun _ : V ↦ M) v (f v) -
        Pi.single (M := fun _ : V ↦ M) v₀ (f v)) := by
      funext z
      rw [Finset.sum_apply]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
      by_cases hz : z = v₀
      · subst hz
        simp [hsum]
      · simp [hz]
    rw [hf]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    exact single_sub_single_mem_range_constantCosheaf orient (hconn.preconnected v₀ v).some (f v)

theorem finrank_constantCosheafH0 {G : SimpleGraph V} {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M] [Finite V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank k ((constantCosheaf G k M).H0 orient) = Module.finrank k M := by
  classical
  cases nonempty_fintype V
  let aug : (constantCosheaf G k M).Chain0 →ₗ[k] M :=
    { toFun := fun f ↦ ∑ v : V, f v
      map_add' := fun f g ↦ Finset.sum_add_distrib
      map_smul' := fun r f ↦ by simp [Finset.smul_sum] }
  have hker : LinearMap.range ((constantCosheaf G k M).boundary orient) = LinearMap.ker aug := by
    apply Submodule.ext
    intro f
    exact mem_range_boundary_constantCosheaf_iff hconn orient f
  have hsurj : Function.Surjective aug := by
    obtain ⟨v₀⟩ := hconn.nonempty
    intro m
    refine ⟨Pi.single v₀ m, ?_⟩
    simp [aug]
  let e : (constantCosheaf G k M).H0 orient ≃ₗ[k] M :=
    (Submodule.quotEquivOfEq _ _ hker).trans (aug.quotKerEquivOfSurjective hsurj)
  exact e.finrank_eq

theorem finrank_constantCosheafH1_add {G : SimpleGraph V} {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [Fintype V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank k ((constantCosheaf G k M).H1 orient) +
        Module.finrank k M * Fintype.card V =
      Module.finrank k M * (Fintype.card G.edgeSet + 1) := by
  have heuler := (constantCosheaf G k M).finrank_chain0_add_finrank_h1 orient
  rw [CellularCosheaf.finrank_chain0, CellularCosheaf.finrank_chain1,
    finrank_constantCosheafH0 hconn orient] at heuler
  have hc0 : ∑ v : V, Module.finrank k ((constantCosheaf G k M).vertexStalk v) =
      Fintype.card V * Module.finrank k M := by
    change ∑ _ : V, Module.finrank k M = Fintype.card V * Module.finrank k M
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hc1 : ∑ e : G.edgeSet, Module.finrank k ((constantCosheaf G k M).edgeStalk e) =
      Fintype.card G.edgeSet * Module.finrank k M := by
    change ∑ _ : G.edgeSet, Module.finrank k M = Fintype.card G.edgeSet * Module.finrank k M
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hc0, hc1] at heuler
  nlinarith

theorem finrank_constantCosheafH1_eq_mul_cyclomaticNumber {G : SimpleGraph V} {k : Type*}
    [Field k] {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [Fintype V] [Fintype G.edgeSet]
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank k ((constantCosheaf G k M).H1 orient) =
      Module.finrank k M * G.cyclomaticNumber := by
  have hcard : Fintype.card V ≤ Fintype.card G.edgeSet + 1 := by
    have hk := finrank_constantCosheafH1_add (k := k) (M := k) hconn orient
    rw [Module.finrank_self, one_mul, one_mul] at hk
    omega
  have h := finrank_constantCosheafH1_add (k := k) (M := M) hconn orient
  rw [cyclomaticNumber, Nat.mul_sub]
  omega

end ConstantCosheaf

end SimpleGraph

namespace Papers.arxiv_2404_07184

open SimpleGraph

/-! ### Exterior Bivectors on `ℝ^n` -/

section ExteriorBivectors

/-- The exterior square `⋀^2 ℝ^n` modeling moments and force couples in `n`-dimensional Euclidean
space. -/
abbrev Bivector (n : ℕ) : Type :=
  ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin n))

/-- The exterior wedge product `x ∧ y ∈ ⋀^2 ℝ^n` of two vectors `x, y ∈ ℝ^n`. -/
noncomputable def wedge2 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Bivector n :=
  exteriorPower.ιMulti ℝ 2 ![x, y]

@[simp]
theorem wedge2_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : wedge2 x x = 0 :=
  (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

theorem wedge2_swap {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 x y = - wedge2 y x := by
  have h := (exteriorPower.ιMulti ℝ 2).map_swap ![y, x] (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (by decide)
  have hvec : ![y, x] ∘ Equiv.swap (0 : Fin 2) (1 : Fin 2) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec] at h
  exact h

theorem wedge2_add_left {n : ℕ} (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (x₁ + x₂) y = wedge2 x₁ y + wedge2 x₂ y := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_add ![x₁, y] 0 x₁ x₂
  have h0 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

theorem wedge2_add_right {n : ℕ} (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (y₁ + y₂) = wedge2 x y₁ + wedge2 x y₂ := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_add ![x, y₁] 1 y₁ y₂
  have h0 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

theorem wedge2_smul_left {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (c • x) y = c • wedge2 x y := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_smul ![x, y] 0 c x
  have h0 : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 0 x = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

theorem wedge2_smul_right {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (c • y) = c • wedge2 x y := by
  have h := (exteriorPower.ιMulti ℝ 2).map_update_smul ![x, y] 1 c y
  have h0 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 1 y = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

@[simp]
theorem wedge2_zero_left {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : wedge2 0 y = 0 := by
  simpa using wedge2_smul_left (0 : ℝ) 0 y

@[simp]
theorem wedge2_zero_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : wedge2 x 0 = 0 := by
  simpa using wedge2_smul_right (0 : ℝ) x 0

theorem wedge2_neg_left {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (-x) y = - wedge2 x y := by
  simpa using wedge2_smul_left (-1 : ℝ) x y

theorem wedge2_neg_right {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (-y) = - wedge2 x y := by
  simpa using wedge2_smul_right (-1 : ℝ) x y

theorem wedge2_sub_left {n : ℕ} (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    wedge2 (x₁ - x₂) y = wedge2 x₁ y - wedge2 x₂ y := by
  rw [sub_eq_add_neg, wedge2_add_left, wedge2_neg_left, ← sub_eq_add_neg]

theorem wedge2_sub_right {n : ℕ} (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    wedge2 x (y₁ - y₂) = wedge2 x y₁ - wedge2 x y₂ := by
  rw [sub_eq_add_neg, wedge2_add_right, wedge2_neg_right, ← sub_eq_add_neg]

/-- The dimension of `⋀^2 ℝ^n` is `n.choose 2`. -/
theorem finrank_bivector (n : ℕ) : Module.finrank ℝ (Bivector n) = n.choose 2 := by
  simp

/-- In `ℝ^2`, `x ∧ y = (x_0 y_1 - x_1 y_0) • (e_0 ∧ e_1)`. -/
theorem wedge2_fin_two_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    wedge2 x y = (x 0 * y 1 - x 1 * y 0) •
      wedge2 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx : x = x 0 • e0 + x 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have hy : y = y 0 • e0 + y 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  conv_lhs => rw [hx, hy]
  rw [wedge2_add_left, wedge2_add_right, wedge2_add_right,
    wedge2_smul_left, wedge2_smul_right, wedge2_self, smul_zero, smul_zero, zero_add,
    wedge2_smul_left, wedge2_smul_right, smul_smul,
    wedge2_smul_left, wedge2_smul_right, smul_smul, wedge2_swap e1 e0, smul_neg,
    wedge2_smul_left, wedge2_smul_right, wedge2_self, smul_zero, smul_zero, add_zero,
    ← sub_eq_add_neg, ← sub_smul]

/-- The standard basis bivector `e_0 ∧ e_1` in `⋀^2 ℝ^2` is nonzero. -/
theorem wedge2_basis_fin_two_ne_zero :
    wedge2 (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1) ≠ 0 := by
  intro h0
  have hall : ∀ w : Bivector 2, w = 0 := by
    intro w
    have hsp : ∀ x y : EuclideanSpace ℝ (Fin 2), wedge2 x y = 0 := by
      intro x y
      rw [wedge2_fin_two_eq, h0, smul_zero]
    have htop : (⊤ : Submodule ℝ (Bivector 2)) ≤ ⊥ := by
      rw [← exteriorPower.ιMulti_span ℝ 2, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      have hv : v = ![v 0, v 1] := by
        ext i; fin_cases i <;> rfl
      rw [hv]
      exact hsp (v 0) (v 1)
    exact (Submodule.mem_bot ℝ).mp (htop Submodule.mem_top)
  have h1 : Module.finrank ℝ (Bivector 2) = 1 := by simp
  have h0' : Module.finrank ℝ (Bivector 2) = 0 := by
    have : Subsingleton (Bivector 2) := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    exact Module.finrank_zero_of_subsingleton
  omega

end ExteriorBivectors

/-! ### Non-Degenerate Bar-Joint Frameworks in `ℝ^n` -/

section Frameworks

/-- A bar-joint framework `(G, p)` in `ℝ^n` whose edges are realized as straight line segments of
strictly positive length (`pos u ≠ pos v` for every edge `{u, v}`). -/
@[ext]
structure BarJointFramework (V : Type*) (G : SimpleGraph V) (n : ℕ) where
  /-- Geometric realization assigning coordinates in `ℝ^n` to every vertex. -/
  pos : V → EuclideanSpace ℝ (Fin n)
  /-- Non-degeneracy: every edge of `G` connects distinct points in `ℝ^n`. -/
  nondegenerate : ∀ ⦃u v : V⦄, G.Adj u v → pos u ≠ pos v

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- The oriented edge vector `p(dst e) - p(src e) ∈ ℝ^n` along an edge `e`. -/
def edgeDirection (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) : EuclideanSpace ℝ (Fin n) :=
  F.pos (orient.dst e) - F.pos (orient.src e)

@[simp]
theorem edgeDirection_apply (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) :
    edgeDirection F orient e = F.pos (orient.dst e) - F.pos (orient.src e) := rfl

theorem edgeDirection_ne_zero (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (e : G.edgeSet) : edgeDirection F orient e ≠ 0 :=
  sub_ne_zero.mpr (F.nondegenerate (orient.adj_src_dst e)).symm

/-- The `1`-dimensional subspace `e ⊂ ℝ^n` parallel to the bar `e` (independent of orientation). -/
noncomputable def edgeLineSubmodule (F : BarJointFramework V G n) (e : G.edgeSet) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {edgeDirection F G.defaultOrientation e}

theorem edgeLineSubmodule_def (F : BarJointFramework V G n) (e : G.edgeSet) :
    edgeLineSubmodule F e = Submodule.span ℝ {edgeDirection F G.defaultOrientation e} := rfl

@[simp]
theorem finrank_edgeLineSubmodule (F : BarJointFramework V G n) (e : G.edgeSet) :
    Module.finrank ℝ (edgeLineSubmodule F e) = 1 :=
  finrank_span_singleton (edgeDirection_ne_zero F G.defaultOrientation e)

theorem edgeDirection_mem_edgeLineSubmodule (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (e : G.edgeSet) :
    edgeDirection F orient e ∈ edgeLineSubmodule F e := by
  let o₀ := G.defaultOrientation
  by_cases hsrc : orient.src e = o₀.src e
  · have hdst : orient.dst e = o₀.dst e := (o₀.dst_eq_of_src_eq hsrc.symm).symm
    have heq : edgeDirection F orient e = edgeDirection F o₀ e := by
      simp [edgeDirection, hsrc, hdst]
    rw [heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  · have hsrc' : orient.src e = o₀.dst e := (o₀.dst_eq_src_of_src_ne (Ne.symm hsrc)).symm
    have hdst' : orient.dst e = o₀.src e := (o₀.src_eq_dst_of_src_ne (Ne.symm hsrc)).symm
    have heq : edgeDirection F orient e = - edgeDirection F o₀ e := by
      simp [edgeDirection, hsrc', hdst', neg_sub]
    rw [heq]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))

theorem sub_mem_edgeLineSubmodule (F : BarJointFramework V G n)
    {e : G.edgeSet} {v : V} (hv : v ∈ e.1) :
    F.pos v - F.pos (Sym2.Mem.other hv) ∈ edgeLineSubmodule F e := by
  let orient := G.orientAt v
  have hsrc : orient.src e = v := orientAt_src_of_mem hv
  have hother : orient.dst e = Sym2.Mem.other hv := by
    have hmk : s(v, orient.dst e) = s(v, Sym2.Mem.other hv) := by
      calc
        s(v, orient.dst e) = s(orient.src e, orient.dst e) := by rw [hsrc]
        _ = e.1 := orient.mk_eq e
        _ = s(v, Sym2.Mem.other hv) := (Sym2.other_spec hv).symm
    exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨_, h2⟩ ↦
      absurd (hsrc.trans h2.symm) (orient.src_ne_dst e)
  have heq : F.pos v - F.pos (Sym2.Mem.other hv) = - edgeDirection F orient e := by
    simp [edgeDirection, hsrc, hother, neg_sub]
  rw [heq]
  exact Submodule.neg_mem _ (edgeDirection_mem_edgeLineSubmodule F orient e)

theorem mem_edgeLineSubmodule_iff (F : BarJointFramework V G n)
    {e : G.edgeSet} {v : V} (hv : v ∈ e.1) (f : EuclideanSpace ℝ (Fin n)) :
    f ∈ edgeLineSubmodule F e ↔
      ∃ t : ℝ, t • (F.pos v - F.pos (Sym2.Mem.other hv)) = f := by
  let d := F.pos v - F.pos (Sym2.Mem.other hv)
  have hd_ne : d ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hadj : G.Adj v (Sym2.Mem.other hv) := by
      rw [← G.mem_edgeSet, Sym2.other_spec hv]
      exact e.2
    exact F.nondegenerate hadj heq
  have hspan : edgeLineSubmodule F e = Submodule.span ℝ {d} := by
    apply le_antisymm
    · conv_lhs => rw [edgeLineSubmodule]
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hmem := sub_mem_edgeLineSubmodule F hv
      rw [edgeLineSubmodule, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc
        exact hd_ne hc.symm
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨c⁻¹, ?_⟩
      dsimp [d]
      rw [← hc, inv_smul_smul₀ hc0]
      rfl
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact sub_mem_edgeLineSubmodule F hv
  rw [hspan, Submodule.mem_span_singleton]

end Frameworks

end Papers.arxiv_2404_07184
