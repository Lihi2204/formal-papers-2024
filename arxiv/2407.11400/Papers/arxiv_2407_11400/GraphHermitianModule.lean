module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumalya Joardar, Atibur Rahaman, "Twisted
   edge Laplacians on finite graphs from a K\"{a}hler structure", arXiv:2407.11400,
   https://arxiv.org/abs/2407.11400v1, DOI: https://doi.org/10.1016/j.geomphys.2025.105719.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumKahler.HolomorphicHermitian
public import Papers.arxiv_2407_11400.PolygonKahler
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Hermitian and Holomorphic Graph Modules over Finite Points

This module formalizes the first part of Section 3 (`\label{holomorphic}`, and
`\label{connection}`) of Joardar and Rahaman
(*Twisted Edge Laplacians on finite graphs from a Kähler structure*, `arXiv:2407.11400v1`) under
standard Lean axioms:

- `EdgeModule V E`: the left `C(V)`-module `C(E)` of complex functions on the edge set `E` of a
  finite directed graph `(V, E)`, with source-vertex multiplication `(a • ξ) e = a e.1.1 * ξ e`,
  indicator basis `edgeChi`, `edgeBasis`, and `finrank_edgeModule`.
- `completeEdgeEquivFree`, `completeGraphRestrict`, `completeGraphExtend`,
  `completeGraphIdempotent`, `edgeModule_finite`, `edgeModule_projective`: finiteness and
  projectivity of `EdgeModule V E` via the surjective idempotent from the free complete-graph
  module.
- `edgeDualPhi`, `edgeDualBasis`, `edgeHermitianStructure`, `edgeHermitianModule`,
  `edgeHermitianStructure_isStrictlyPositiveDefinite`, `edgeIsometricSplitting`: left dual basis,
  canonical strictly positive-definite Hermitian structure and bundled `HermitianModule`, and
  isometric splitting.
- `polygon_twistedMetric_mem_starPositiveCone`, `polygon_eq_zero_of_twistedMetric_eq_zero`,
  `polygonFaithfulState`: positive-definiteness of the twisted bundle metric $g_{\mathcal{E}}$
  and the canonical faithful normalized trace $\tau$ on `C(V)`.
- `polygonTheta`, `baseDelBarConnection`, `edgeDelBarConnection`, `edgeHolomorphicModule`,
  `form01EdgeEquiv`, `potentialOfCoeffs`, `potentialCoeff`, `potentialCoeffMatrix`,
  `potential_edgeChi_expansion`: base $(0, 1)$-connection $\nabla_0$, affine parameterization
  $\bar{\partial}_{\mathcal{E}} = \nabla_0 + \zeta$, automatic flatness,
  and potential matrix coefficients $c^\mu_{\nu, \nu'}$.
-/

public section

namespace Papers.arxiv_2407_11400

open MulOpposite QuantumKahler TauCeti
open scoped BigOperators

noncomputable section

/-! ### 1. Graph Edge Left Module `EdgeModule V E` -/

/-- The space `C(E)` of complex-valued functions on the edge set `E` of a finite directed graph
on `V`, equipped with the left `C(V)`-module action `(a • ξ)(e) = a(s(e)) ξ(e)`. -/
@[ext] structure EdgeModule (V : Type*) (E : Finset (V × V)) where
  /-- Underlying complex-valued function on `↥E`. -/
  val : ↥E → ℂ

namespace EdgeModule

variable {V : Type*} {E : Finset (V × V)}

instance instFunLike : FunLike (EdgeModule V E) ↥E ℂ where
  coe ξ := ξ.val
  coe_injective _ _ h := EdgeModule.ext h

@[simp] theorem val_eq_coe (ξ : EdgeModule V E) : ξ.val = ⇑ξ := rfl

@[simp] theorem coe_mk (f : ↥E → ℂ) : ⇑(⟨f⟩ : EdgeModule V E) = f := rfl

theorem ext_apply {ξ η : EdgeModule V E} (h : ∀ e : ↥E, ξ e = η e) : ξ = η :=
  DFunLike.ext ξ η h

instance instZero : Zero (EdgeModule V E) := ⟨⟨0⟩⟩
instance instAdd : Add (EdgeModule V E) := ⟨fun ξ η ↦ ⟨ξ + η⟩⟩
instance instNeg : Neg (EdgeModule V E) := ⟨fun ξ ↦ ⟨-ξ⟩⟩
instance instSub : Sub (EdgeModule V E) := ⟨fun ξ η ↦ ⟨ξ - η⟩⟩
instance instSMulNat : SMul ℕ (EdgeModule V E) := ⟨fun k ξ ↦ ⟨k • ⇑ξ⟩⟩
instance instSMulInt : SMul ℤ (EdgeModule V E) := ⟨fun k ξ ↦ ⟨k • ⇑ξ⟩⟩
instance instSMulComplex : SMul ℂ (EdgeModule V E) := ⟨fun c ξ ↦ ⟨c • ⇑ξ⟩⟩
instance instSMulVertex : SMul (V → ℂ) (EdgeModule V E) :=
  ⟨fun a ξ ↦ ⟨fun e ↦ a e.1.1 * ξ e⟩⟩

@[simp] theorem zero_apply (e : ↥E) : (0 : EdgeModule V E) e = 0 := rfl
@[simp] theorem add_apply (ξ η : EdgeModule V E) (e : ↥E) : (ξ + η) e = ξ e + η e := rfl
@[simp] theorem neg_apply (ξ : EdgeModule V E) (e : ↥E) : (-ξ) e = -ξ e := rfl
@[simp] theorem sub_apply (ξ η : EdgeModule V E) (e : ↥E) : (ξ - η) e = ξ e - η e := rfl
@[simp] theorem nsmul_apply (k : ℕ) (ξ : EdgeModule V E) (e : ↥E) : (k • ξ) e = k • ξ e := rfl
@[simp] theorem zsmul_apply (k : ℤ) (ξ : EdgeModule V E) (e : ↥E) : (k • ξ) e = k • ξ e := rfl
@[simp] theorem smul_complex_apply (c : ℂ) (ξ : EdgeModule V E) (e : ↥E) :
    (c • ξ) e = c * ξ e := rfl
@[simp] theorem smul_vertex_apply (a : V → ℂ) (ξ : EdgeModule V E) (e : ↥E) :
    (a • ξ) e = a e.1.1 * ξ e := rfl

instance instAddCommGroup : AddCommGroup (EdgeModule V E) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → EdgeModule V E) (e : ↥E) :
    (∑ i ∈ s, f i) e = ∑ i ∈ s, f i e := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

instance instModuleComplex : Module ℂ (EdgeModule V E) where
  one_smul ξ := ext_apply fun e ↦ one_mul (ξ e)
  mul_smul c d ξ := ext_apply fun e ↦ mul_assoc c d (ξ e)
  smul_zero c := ext_apply fun _ ↦ mul_zero c
  smul_add c ξ η := ext_apply fun e ↦ mul_add c (ξ e) (η e)
  add_smul c d ξ := ext_apply fun e ↦ add_mul c d (ξ e)
  zero_smul ξ := ext_apply fun _ ↦ zero_mul (ξ _)

instance instModuleVertex : Module (V → ℂ) (EdgeModule V E) where
  one_smul ξ := ext_apply fun e ↦ one_mul (ξ e)
  mul_smul a b ξ := ext_apply fun e ↦ mul_assoc (a e.1.1) (b e.1.1) (ξ e)
  smul_zero a := ext_apply fun e ↦ mul_zero (a e.1.1)
  smul_add a ξ η := ext_apply fun e ↦ mul_add (a e.1.1) (ξ e) (η e)
  add_smul a b ξ := ext_apply fun e ↦ add_mul (a e.1.1) (b e.1.1) (ξ e)
  zero_smul ξ := ext_apply fun e ↦ zero_mul (ξ e)

instance instIsScalarTower : IsScalarTower ℂ (V → ℂ) (EdgeModule V E) where
  smul_assoc c a ξ := ext_apply fun e ↦ mul_assoc c (a e.1.1) (ξ e)

instance instSMulCommClass : SMulCommClass (V → ℂ) ℂ (EdgeModule V E) where
  smul_comm a c ξ := ext_apply fun e ↦ mul_left_comm (a e.1.1) c (ξ e)

/-- Canonical `ℂ`-linear isomorphism `EdgeModule V E ≃ₗ[ℂ] (↥E → ℂ)`. -/
def toPiLinearEquiv (V : Type*) (E : Finset (V × V)) : EdgeModule V E ≃ₗ[ℂ] (↥E → ℂ) where
  toFun ξ := ⇑ξ
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toPiLinearEquiv_apply (V : Type*) (E : Finset (V × V)) (ξ : EdgeModule V E) :
    toPiLinearEquiv V E ξ = ⇑ξ := by
  change ⇑ξ = ⇑ξ
  rfl

@[simp] theorem toPiLinearEquiv_symm_apply (V : Type*) (E : Finset (V × V)) (f : ↥E → ℂ) :
    (toPiLinearEquiv V E).symm f = ⟨f⟩ := by
  change (⟨f⟩ : EdgeModule V E) = ⟨f⟩
  rfl

instance instFiniteDimensional (V : Type*) (E : Finset (V × V)) :
    FiniteDimensional ℂ (EdgeModule V E) :=
  LinearEquiv.finiteDimensional (toPiLinearEquiv V E).symm

end EdgeModule

/-- Indicator function `χ_e ∈ EdgeModule V E` taking value `1` at `e` and `0` elsewhere. -/
def edgeChi {V : Type*} [DecidableEq V] (E : Finset (V × V)) (e : ↥E) : EdgeModule V E :=
  ⟨Pi.single e 1⟩

/-- Coordinate formula for `edgeChi E e` at an edge `f`. -/
theorem edgeChi_apply {V : Type*} [DecidableEq V] (E : Finset (V × V)) (e f : ↥E) :
    edgeChi E e f = if f = e then 1 else 0 := by
  change (Pi.single e (1 : ℂ) : ↥E → ℂ) f = _
  simp [Pi.single_apply]

@[simp] theorem edgeChi_same {V : Type*} [DecidableEq V] (E : Finset (V × V)) (e : ↥E) :
    edgeChi E e e = 1 := by
  simp [edgeChi_apply]

@[simp] theorem edgeChi_ne {V : Type*} [DecidableEq V] (E : Finset (V × V)) {e f : ↥E}
    (h : f ≠ e) : edgeChi E e f = 0 := by
  simp [edgeChi_apply, h]

/-- Left `C(V)`-action on `edgeChi` multiplies by the scalar value at the source vertex `e.1.1`. -/
@[simp] theorem smul_edgeChi {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (a : V → ℂ) (e : ↥E) :
    a • edgeChi E e = (a e.1.1) • edgeChi E e := by
  apply EdgeModule.ext_apply
  intro f
  by_cases hf : f = e
  · subst hf; simp
  · simp [hf]

/-- Coordinate formula for `vertexDelta n w` at a vertex `μ`. -/
theorem vertexDelta_apply (n : ℕ) (w μ : ZMod n) :
    vertexDelta n w μ = if μ = w then 1 else 0 := by
  change (Pi.single w (1 : ℂ) : ZMod n → ℂ) μ = _
  simp [Pi.single_apply]

@[simp] theorem vertexDelta_same (n : ℕ) (w : ZMod n) : vertexDelta n w w = 1 := by
  simp [vertexDelta_apply]

@[simp] theorem vertexDelta_ne (n : ℕ) {w μ : ZMod n} (h : μ ≠ w) :
    vertexDelta n w μ = 0 := by
  simp [vertexDelta_apply, h]

/-- Action of a vertex indicator `δ_w` on an edge basis element `χ_e`. -/
theorem vertexDelta_smul_edgeChi {n : ℕ} (E : Finset (ZMod n × ZMod n)) (w : ZMod n) (e : ↥E) :
    vertexDelta n w • edgeChi E e = if w = e.1.1 then edgeChi E e else 0 := by
  rw [smul_edgeChi, vertexDelta_apply]
  by_cases hw : e.1.1 = w
  · subst hw; simp
  · have hw' : w ≠ e.1.1 := Ne.symm hw
    simp [hw, hw']

/-- The standard `ℂ`-basis `{χ_e}_{e ∈ E}` of `EdgeModule V E`. -/
def edgeBasis (V : Type*) (E : Finset (V × V)) :
    Module.Basis ↥E ℂ (EdgeModule V E) :=
  (Pi.basisFun ℂ ↥E).map (EdgeModule.toPiLinearEquiv V E).symm

@[simp] theorem edgeBasis_apply (V : Type*) [DecidableEq V] (E : Finset (V × V)) (e : ↥E) :
    edgeBasis V E e = edgeChi E e := by
  rw [edgeBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  apply EdgeModule.ext_apply
  intro f
  rw [EdgeModule.toPiLinearEquiv_symm_apply, EdgeModule.coe_mk, edgeChi_apply, Pi.single_apply]

@[simp] theorem edgeBasis_repr_apply (V : Type*) (E : Finset (V × V))
    (ξ : EdgeModule V E) (e : ↥E) :
    (edgeBasis V E).repr ξ e = ξ e := by
  rw [edgeBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Pi.basisFun_repr, EdgeModule.toPiLinearEquiv_apply]

/-- Expansion of any element of `EdgeModule V E` in the edge indicator basis `edgeChi`. -/
theorem edgeModule_eq_sum_edgeChi {V : Type*} [DecidableEq V] {E : Finset (V × V)}
    (ξ : EdgeModule V E) :
    ξ = ∑ e : ↥E, ξ e • edgeChi E e := by
  conv_lhs => rw [← (edgeBasis V E).sum_repr ξ]
  simp

/-- The complex dimension of `EdgeModule V E` equals `E.card`. -/
@[simp] theorem finrank_edgeModule (V : Type*) (E : Finset (V × V)) :
    Module.finrank ℂ (EdgeModule V E) = E.card := by
  rw [Module.finrank_eq_card_basis (edgeBasis V E), Fintype.card_coe]

/-! ### 2. Finiteness and Projectivity via the Complete Graph -/

/-- Edge set `V × V` of the complete directed graph on a finite vertex type `V`. -/
abbrev completeEdges (V : Type*) [Fintype V] : Finset (V × V) := Finset.univ

theorem mem_completeEdges (V : Type*) [Fintype V] (p : V × V) :
    p ∈ completeEdges V :=
  Finset.mem_univ p

/-- Left `C(V)`-module isomorphism between the complete-graph edge module `C(V × V)` and the
free left `C(V)`-module `V →₀ (V → ℂ)` indexed by target vertices. -/
def completeEdgeEquivFree (V : Type*) [Fintype V] :
    EdgeModule V (completeEdges V) ≃ₗ[V → ℂ] (V →₀ (V → ℂ)) where
  toFun ξ := Finsupp.equivFunOnFinite.symm fun w u ↦ ξ ⟨(u, w), Finset.mem_univ (u, w)⟩
  invFun f := ⟨fun e ↦ f e.1.2 e.1.1⟩
  left_inv ξ := EdgeModule.ext_apply fun ⟨⟨u, w⟩, _⟩ ↦ rfl
  right_inv f := Finsupp.ext fun w ↦ funext fun u ↦ rfl
  map_add' ξ₁ ξ₂ := Finsupp.ext fun w ↦ funext fun u ↦ rfl
  map_smul' a ξ := Finsupp.ext fun w ↦ funext fun u ↦ by
    rw [RingHom.id_apply]
    change (a • ξ) ⟨(u, w), Finset.mem_univ (u, w)⟩ = _
    rw [EdgeModule.smul_vertex_apply]
    rfl

@[simp] theorem completeEdgeEquivFree_apply (V : Type*) [Fintype V]
    (ξ : EdgeModule V (completeEdges V)) (w u : V) :
    completeEdgeEquivFree V ξ w u = ξ ⟨(u, w), Finset.mem_univ (u, w)⟩ := by
  change (Finsupp.equivFunOnFinite.symm fun w u ↦ ξ ⟨(u, w), Finset.mem_univ (u, w)⟩) w u = _
  rfl

@[simp] theorem completeEdgeEquivFree_symm_apply (V : Type*) [Fintype V]
    (f : V →₀ (V → ℂ)) (e : ↥(completeEdges V)) :
    (completeEdgeEquivFree V).symm f e = f e.1.2 e.1.1 := by
  change (completeEdgeEquivFree V).invFun f e = _
  rfl

/-- The edge module of the complete directed graph on `V` is a free left `C(V)`-module. -/
theorem completeEdgeModule_free (V : Type*) [Fintype V] :
    Module.Free (V → ℂ) (EdgeModule V (completeEdges V)) := by
  let _ : Module.Free (V → ℂ) (V →₀ (V → ℂ)) :=
    Module.Free.of_basis (Finsupp.basisSingleOne : Module.Basis V (V → ℂ) (V →₀ (V → ℂ)))
  exact Module.Free.of_equiv (completeEdgeEquivFree V).symm

/-- Surjective left `C(V)`-linear restriction from the complete-graph edge module to
`EdgeModule V E`. -/
def completeGraphRestrict (V : Type*) [Fintype V] (E : Finset (V × V)) :
    EdgeModule V (completeEdges V) →ₗ[V → ℂ] EdgeModule V E where
  toFun ξ := ⟨fun e ↦ ξ ⟨e.1, Finset.mem_univ e.1⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem completeGraphRestrict_apply (V : Type*) [Fintype V] (E : Finset (V × V))
    (ξ : EdgeModule V (completeEdges V)) (e : ↥E) :
    completeGraphRestrict V E ξ e = ξ ⟨e.1, Finset.mem_univ e.1⟩ := by
  change (completeGraphRestrict V E).toFun ξ e = _
  rfl

/-- Left `C(V)`-linear extension by zero from `EdgeModule V E` to the complete-graph edge module. -/
def completeGraphExtend (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    EdgeModule V E →ₗ[V → ℂ] EdgeModule V (completeEdges V) where
  toFun η := ⟨fun e ↦ if h : e.1 ∈ E then η ⟨e.1, h⟩ else 0⟩
  map_add' η₁ η₂ := EdgeModule.ext_apply fun e ↦ by
    rw [EdgeModule.add_apply]
    change (if h : e.1 ∈ E then (η₁ + η₂) ⟨e.1, h⟩ else 0) =
      (if h : e.1 ∈ E then η₁ ⟨e.1, h⟩ else 0) + (if h : e.1 ∈ E then η₂ ⟨e.1, h⟩ else 0)
    split_ifs with h
    · exact EdgeModule.add_apply η₁ η₂ ⟨e.1, h⟩
    · simp only [add_zero]
  map_smul' a η := EdgeModule.ext_apply fun e ↦ by
    rw [RingHom.id_apply, EdgeModule.smul_vertex_apply]
    change (if h : e.1 ∈ E then (a • η) ⟨e.1, h⟩ else 0) =
      a e.1.1 * (if h : e.1 ∈ E then η ⟨e.1, h⟩ else 0)
    split_ifs with h
    · exact EdgeModule.smul_vertex_apply a η ⟨e.1, h⟩
    · simp only [mul_zero]

@[simp] theorem completeGraphExtend_apply (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (η : EdgeModule V E) (e : ↥(completeEdges V)) :
    completeGraphExtend V E η e = if h : e.1 ∈ E then η ⟨e.1, h⟩ else 0 := by
  change (completeGraphExtend V E).toFun η e = _
  rfl

/-- Left `C(V)`-linear idempotent endomorphism `I` of `C(E_n)` projecting onto edges in `E`. -/
def completeGraphIdempotent (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    EdgeModule V (completeEdges V) →ₗ[V → ℂ] EdgeModule V (completeEdges V) :=
  (completeGraphExtend V E).comp (completeGraphRestrict V E)

theorem completeGraphIdempotent_def (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) :
    completeGraphIdempotent V E =
      (completeGraphExtend V E).comp (completeGraphRestrict V E) := by
  change (completeGraphExtend V E).comp (completeGraphRestrict V E) = _
  rfl

@[simp] theorem completeGraphIdempotent_apply (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (ξ : EdgeModule V (completeEdges V)) (e : ↥(completeEdges V)) :
    completeGraphIdempotent V E ξ e = if e.1 ∈ E then ξ e else 0 := by
  rw [completeGraphIdempotent_def, LinearMap.comp_apply, completeGraphExtend_apply]
  split_ifs with h
  · rw [completeGraphRestrict_apply]
  · rfl

/-- Restricting the zero-extension of an element of `EdgeModule V E` recovers the element. -/
@[simp] theorem completeGraphRestrict_comp_extend (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) :
    (completeGraphRestrict V E).comp (completeGraphExtend V E) = LinearMap.id := by
  ext η e
  simp [e.2]

/-- The projection `completeGraphIdempotent V E` on `EdgeModule V (completeEdges V)` is
idempotent. -/
@[simp] theorem completeGraphIdempotent_sq (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) :
    (completeGraphIdempotent V E).comp (completeGraphIdempotent V E) =
      completeGraphIdempotent V E := by
  rw [completeGraphIdempotent_def, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (completeGraphRestrict V E),
    completeGraphRestrict_comp_extend, LinearMap.id_comp]

/-- Every graph edge module `EdgeModule V E` is finitely generated as a left `C(V)`-module. -/
theorem edgeModule_finite (V : Type*) (E : Finset (V × V)) :
    Module.Finite (V → ℂ) (EdgeModule V E) :=
  Module.Finite.of_restrictScalars_finite ℂ (V → ℂ) (EdgeModule V E)

instance instModuleFiniteEdgeModule (V : Type*) (E : Finset (V × V)) :
    Module.Finite (V → ℂ) (EdgeModule V E) :=
  edgeModule_finite V E

/-- Every graph edge module `EdgeModule V E` over a finite vertex set `V` is a projective left
`C(V)`-module. -/
theorem edgeModule_projective (V : Type*) [Finite V] (E : Finset (V × V)) :
    Module.Projective (V → ℂ) (EdgeModule V E) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Module.Free (V → ℂ) (EdgeModule V (completeEdges V)) := completeEdgeModule_free V
  exact Module.Projective.of_split (completeGraphExtend V E) (completeGraphRestrict V E)
    (completeGraphRestrict_comp_extend V E)

instance instModuleProjectiveEdgeModule (V : Type*) [Finite V] (E : Finset (V × V)) :
    Module.Projective (V → ℂ) (EdgeModule V E) :=
  edgeModule_projective V E

/-! ### 3. Left Dual Basis and Canonical Hermitian Structure -/

/-- Dual element `Φ^e ∈ LeftBimoduleDual (V → ℂ) (EdgeModule V E)` sending `ξ` to
`ξ(e) δ_{s(e)}`. -/
def edgeDualPhi {V : Type*} [DecidableEq V] (E : Finset (V × V)) (e : ↥E) :
    LeftBimoduleDual (V → ℂ) (EdgeModule V E) :=
  LeftBimoduleDual.of
    { toFun := fun ξ v ↦ if v = e.1.1 then ξ e else 0
      map_add' := fun ξ η ↦ funext fun v ↦ by
        rw [EdgeModule.add_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a ξ ↦ funext fun v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Pi.mul_apply, EdgeModule.smul_vertex_apply]
        split_ifs with hv
        · subst hv; rfl
        · simp }

@[simp] theorem edgeDualPhi_apply {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (e : ↥E) (ξ : EdgeModule V E) (v : V) :
    edgeDualPhi E e ξ v = if v = e.1.1 then ξ e else 0 := by
  change (LeftBimoduleDual.of
    { toFun := fun ξ v ↦ if v = e.1.1 then ξ e else 0
      map_add' := _
      map_smul' := _ } : LeftBimoduleDual (V → ℂ) (EdgeModule V E)) ξ v = _
  rw [LeftBimoduleDual.of_apply]
  rfl

/-- Evaluation of `Φ^e` on `χ_f` gives `δ_{e, f} δ_{s(e)}`. -/
@[simp] theorem edgeDualPhi_edgeChi {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (e f : ↥E) :
    edgeDualPhi E e (edgeChi E f) = if e = f then Pi.single e.1.1 1 else 0 := by
  ext v
  simp only [edgeDualPhi_apply, edgeChi_apply]
  by_cases hef : e = f
  · subst hef
    simp [Pi.single_apply]
  · simp [hef]

/-- For any left `C(V)`-linear functional `Φ` on `EdgeModule V E`, `Φ(χ_e)` vanishes at every
vertex `w ≠ s(e)`. -/
theorem leftBimoduleDual_edgeChi_apply_eq_zero_of_ne {V : Type*} [DecidableEq V]
    {E : Finset (V × V)} (Φ : LeftBimoduleDual (V → ℂ) (EdgeModule V E)) (e : ↥E)
    {w : V} (hw : w ≠ e.1.1) :
    Φ (edgeChi E e) w = 0 := by
  have hsmul : (Pi.single w (1 : ℂ) : V → ℂ) • edgeChi E e = 0 := by
    rw [smul_edgeChi, Pi.single_eq_of_ne (Ne.symm hw), zero_smul]
  have h0 : Φ ((Pi.single w (1 : ℂ) : V → ℂ) • edgeChi E e) = 0 := by
    rw [hsmul, map_zero]
  have h1 : (Φ ((Pi.single w (1 : ℂ) : V → ℂ) • edgeChi E e)) w = 0 := by
    rw [h0]
    rfl
  rw [Φ.map_smul_left, Pi.mul_apply, Pi.single_eq_same, one_mul] at h1
  exact h1

/-- Every left `C(V)`-linear functional `Φ` expands uniquely in the dual family `{Φ^e}_{e ∈ E}`. -/
theorem leftBimoduleDual_eq_sum_edgeDualPhi {V : Type*} [DecidableEq V] {E : Finset (V × V)}
    (Φ : LeftBimoduleDual (V → ℂ) (EdgeModule V E)) :
    Φ = ∑ e : ↥E, (Φ (edgeChi E e) e.1.1) • edgeDualPhi E e := by
  ext ξ v
  conv_lhs => rw [edgeModule_eq_sum_edgeChi ξ]
  have hlin : Φ (∑ e : ↥E, ξ e • edgeChi E e) = ∑ e : ↥E, ξ e • Φ (edgeChi E e) := by
    have h := map_sum Φ.toLinearMap (fun e : ↥E ↦ ξ e • edgeChi E e) Finset.univ
    rw [LeftBimoduleDual.coe_toLinearMap] at h
    rw [h]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    calc Φ (ξ e • edgeChi E e)
      _ = Φ (algebraMap ℂ (V → ℂ) (ξ e) • edgeChi E e) := by rw [algebraMap_smul]
      _ = algebraMap ℂ (V → ℂ) (ξ e) * Φ (edgeChi E e) := Φ.map_smul_left _ _
      _ = ξ e • Φ (edgeChi E e) := by rw [← Algebra.smul_def]
  rw [hlin, LeftBimoduleDual.sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LeftBimoduleDual.smul_base_apply,
    edgeDualPhi_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hv : v = e.1.1
  · subst hv; simp [mul_comm]
  · rw [leftBimoduleDual_edgeChi_apply_eq_zero_of_ne Φ e hv]
    simp [hv]

private def edgeDualEquivPi (V : Type*) [DecidableEq V] (E : Finset (V × V)) :
    LeftBimoduleDual (V → ℂ) (EdgeModule V E) ≃ₗ[ℂ] (↥E → ℂ) where
  toFun Φ e := Φ (edgeChi E e) e.1.1
  invFun c := ∑ e : ↥E, c e • edgeDualPhi E e
  left_inv Φ := (leftBimoduleDual_eq_sum_edgeDualPhi Φ).symm
  right_inv c := funext fun f ↦ by
    simp only [LeftBimoduleDual.sum_apply, LeftBimoduleDual.smul_base_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, edgeDualPhi_apply, edgeChi_apply]
    have hterm : ∀ e : ↥E,
        c e * (if f.1.1 = e.1.1 then if e = f then (1 : ℂ) else 0 else 0) =
          if e = f then c f else 0 := fun e ↦ by
      by_cases hef : e = f
      · subst hef; simp
      · simp [hef]
    simp_rw [hterm]
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `ℂ`-linear basis `{Φ^e}_{e ∈ E}` of the left dual
`LeftBimoduleDual (V → ℂ) (EdgeModule V E)`. -/
def edgeDualBasis (V : Type*) [DecidableEq V] (E : Finset (V × V)) :
    Module.Basis ↥E ℂ (LeftBimoduleDual (V → ℂ) (EdgeModule V E)) :=
  (Pi.basisFun ℂ ↥E).map (edgeDualEquivPi V E).symm

@[simp] theorem edgeDualBasis_apply (V : Type*) [DecidableEq V] (E : Finset (V × V)) (e : ↥E) :
    edgeDualBasis V E e = edgeDualPhi E e := by
  rw [edgeDualBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ∑ f : ↥E, ((Pi.single e (1 : ℂ) : ↥E → ℂ) f) • edgeDualPhi E f = edgeDualPhi E e
  have hterm : ∀ f : ↥E, ((Pi.single e (1 : ℂ) : ↥E → ℂ) f) • edgeDualPhi E f =
      if f = e then edgeDualPhi E e else 0 := fun f ↦ by
    by_cases hfe : f = e
    · subst hfe; simp
    · simp [hfe]
  simp_rw [hterm]
  simp

/-- The complex dimension of the left dual `LeftBimoduleDual (V → ℂ) (EdgeModule V E)` equals
`E.card`. -/
@[simp] theorem finrank_edgeDual (V : Type*) (E : Finset (V × V)) :
    Module.finrank ℂ (LeftBimoduleDual (V → ℂ) (EdgeModule V E)) = E.card := by
  classical
  rw [Module.finrank_eq_card_basis (edgeDualBasis V E), Fintype.card_coe]

/-- Canonical left Hermitian structure on `EdgeModule V E` sending `ξ̄_e` to `Φ^e`, with
sesquilinear pairing `h(ξ, η) = ∑_{e ∈ E} ξ(e) conj(η(e)) δ_{s(e)}`. -/
def edgeHermitianStructure (V : Type*) [DecidableEq V] (E : Finset (V × V)) :
    HermitianStructure (V → ℂ) (EdgeModule V E) where
  toLinearEquiv :=
    { toFun := fun η ↦
        LeftBimoduleDual.of
          { toFun := fun ξ v ↦ ∑ e : ↥E, if v = e.1.1 then ξ e * star (η.val e) else 0
            map_add' := fun ξ₁ ξ₂ ↦ funext fun v ↦ by
              simp only [EdgeModule.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              split_ifs <;> ring
            map_smul' := fun a ξ ↦ funext fun v ↦ by
              simp only [EdgeModule.smul_vertex_apply, RingHom.id_apply, smul_eq_mul, Pi.mul_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              split_ifs with hv
              · subst hv; ring
              · simp }
      map_add' := fun η₁ η₂ ↦ by
        ext ξ v
        simp only [ConjugateModule.val_add, EdgeModule.add_apply, star_add,
          LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk, LeftBimoduleDual.add_apply,
          Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> ring
      map_smul' := fun a η ↦ by
        ext ξ v
        rw [RingHom.id_apply]
        conv_rhs => rw [← op_unop a, LeftBimoduleDual.smul_right_apply]
        simp only [LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ConjugateModule.val_smul_op, EdgeModule.smul_vertex_apply, star_mul, Pi.star_apply,
          star_star, Pi.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs with hv
        · subst hv; ring
        · simp
      invFun := fun Φ ↦ ⟨⟨fun e ↦ star (Φ (edgeChi E e) e.1.1)⟩⟩
      left_inv := fun η ↦ ConjugateModule.ext <| EdgeModule.ext_apply fun f ↦ by
        simp only [EdgeModule.coe_mk, LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
          edgeChi_apply]
        have hterm : ∀ e : ↥E,
            (if f.1.1 = e.1.1 then (if e = f then (1 : ℂ) else 0) * star (η.val e) else 0) =
              if e = f then star (η.val f) else 0 := fun e ↦ by
          by_cases hef : e = f
          · subst hef; simp
          · simp [hef]
        simp_rw [hterm]
        simp
      right_inv := fun Φ ↦ by
        ext ξ v
        conv_rhs => rw [leftBimoduleDual_eq_sum_edgeDualPhi Φ]
        simp [LeftBimoduleDual.sum_apply, mul_comm] }
  pairing_symm ξ η := funext fun v ↦ by
    simp only [LinearEquiv.coe_mk, LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.star_apply, star_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  pairing_pos ξ := by
    rw [mem_starPositiveCone_pi_complex_iff]
    intro v
    simp only [LinearEquiv.coe_mk, LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hre : (∑ e : ↥E, if v = e.1.1 then ξ e * star (ξ e) else 0).re =
        ∑ e : ↥E, if v = e.1.1 then Complex.normSq (ξ e) else 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp [Complex.mul_conj]
    have him : (∑ e : ↥E, if v = e.1.1 then ξ e * star (ξ e) else 0).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs <;> simp [Complex.mul_conj]
    refine ⟨?_, him⟩
    rw [hre]
    exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> simp [Complex.normSq_nonneg]

@[simp] theorem edgeHermitianStructure_toLinearEquiv_edgeChi (V : Type*) [DecidableEq V]
    (E : Finset (V × V)) (e : ↥E) :
    (edgeHermitianStructure V E).toLinearEquiv ⟨edgeChi E e⟩ = edgeDualPhi E e := by
  ext ξ v
  have hlhs : (edgeHermitianStructure V E).toLinearEquiv ⟨edgeChi E e⟩ ξ v =
      ∑ f : ↥E, if v = f.1.1 then ξ f * star (edgeChi E e f) else 0 := by
    change (LeftBimoduleDual.of _ : LeftBimoduleDual (V → ℂ) (EdgeModule V E)) ξ v = _
    rw [LeftBimoduleDual.of_apply]
    rfl
  rw [hlhs]
  have hterm : ∀ f : ↥E,
      (if v = f.1.1 then ξ f * star (edgeChi E e f) else 0) =
        if f = e then (if v = e.1.1 then ξ e else 0) else 0 := fun f ↦ by
    by_cases hfe : f = e
    · subst hfe; simp
    · simp [hfe]
  simp_rw [hterm]
  simp [edgeDualPhi_apply]

/-- Explicit vertexwise formula for the Hermitian pairing on `EdgeModule V E`. -/
@[simp] theorem edgeHermitianStructure_pairing (V : Type*) [DecidableEq V] (E : Finset (V × V))
    (ξ η : EdgeModule V E) (v : V) :
    (edgeHermitianStructure V E).pairing ξ η v =
      ∑ e : ↥E, if v = e.1.1 then ξ e * star (η e) else 0 := by
  rw [HermitianStructure.pairing_def]
  change (LeftBimoduleDual.of _ : LeftBimoduleDual (V → ℂ) (EdgeModule V E)) ξ v = _
  rw [LeftBimoduleDual.of_apply]
  rfl

/-- Pairing of basis elements `χ_e` and `χ_f` under `edgeHermitianStructure`. -/
@[simp] theorem edgeHermitianStructure_pairing_edgeChi (V : Type*) [DecidableEq V]
    (E : Finset (V × V)) (e f : ↥E) :
    (edgeHermitianStructure V E).pairing (edgeChi E e) (edgeChi E f) =
      if e = f then Pi.single e.1.1 1 else 0 := by
  rw [HermitianStructure.pairing_def, edgeHermitianStructure_toLinearEquiv_edgeChi,
    edgeDualPhi_edgeChi]
  by_cases h : e = f
  · subst h; simp
  · have hf : f ≠ e := Ne.symm h
    simp [h, hf]

/-- The canonical Hermitian structure on `EdgeModule V E` is strictly positive definite. -/
theorem edgeHermitianStructure_isStrictlyPositiveDefinite (V : Type*) [DecidableEq V]
    (E : Finset (V × V)) :
    (edgeHermitianStructure V E).IsStrictlyPositiveDefinite := by
  intro ξ hξ
  apply EdgeModule.ext_apply
  intro e
  have hv := congrArg Complex.re (congrFun hξ e.1.1)
  simp only [edgeHermitianStructure_pairing, Pi.zero_apply, Complex.zero_re,
    Complex.re_sum] at hv
  have hnonneg : ∀ f ∈ (Finset.univ : Finset ↥E),
      0 ≤ (if e.1.1 = f.1.1 then ξ f * star (ξ f) else 0).re := fun f _ ↦ by
    split_ifs <;> simp [Complex.mul_conj, Complex.normSq_nonneg]
  have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hv e (Finset.mem_univ e)
  rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_zero] at he0
  exact he0

/-- `\label{Hermitian}`: bundled `QuantumKahler.HermitianModule` structure on `EdgeModule V E`
combining `edgeHermitianStructure`, `edgeModule_finite`, and `edgeModule_projective`. -/
def edgeHermitianModule (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    HermitianModule (V → ℂ) (EdgeModule V E) where
  toHermitianStructure := edgeHermitianStructure V E
  finite := edgeModule_finite V E
  projective := edgeModule_projective V E

/-- Isometric left `C(V)`-linear splitting of `(EdgeModule V E, edgeHermitianStructure V E)`
into the standard free Hermitian module of rank `E.card`. -/
def edgeIsometricSplitting (V : Type*) [DecidableEq V] (E : Finset (V × V)) :
    IsometricSplitting (edgeHermitianStructure V E) E.card where
  toFun :=
    { toFun := fun ξ j v ↦
        if v = (E.equivFin.symm j).1.1 then ξ (E.equivFin.symm j) else 0
      map_add' := fun ξ₁ ξ₂ ↦ funext fun j ↦ funext fun v ↦ by
        rw [Pi.add_apply, Pi.add_apply, EdgeModule.add_apply]
        split_ifs <;> simp
      map_smul' := fun a ξ ↦ funext fun j ↦ funext fun v ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, EdgeModule.smul_vertex_apply]
        change (if v = (E.equivFin.symm j).1.1 then a (E.equivFin.symm j).1.1 *
          ξ (E.equivFin.symm j) else 0) =
          a v * (if v = (E.equivFin.symm j).1.1 then ξ (E.equivFin.symm j) else 0)
        split_ifs with hv
        · subst hv; rfl
        · rw [mul_zero] }
  retract :=
    { toFun := fun u ↦ ⟨fun e ↦ u (E.equivFin e) e.1.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  retract_comp := by
    ext ξ e
    simp
  isometry ξ η := funext fun v ↦ by
    simp only [standardFreeHermitian_pairing, Finset.sum_apply, Pi.mul_apply, Pi.star_apply,
      LinearMap.coe_mk, AddHom.coe_mk, edgeHermitianStructure_pairing]
    rw [← E.equivFin.sum_comp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> simp

@[simp] theorem edgeIsometricSplitting_toFun_apply (V : Type*) [DecidableEq V]
    (E : Finset (V × V)) (ξ : EdgeModule V E) (j : Fin E.card) (v : V) :
    (edgeIsometricSplitting V E).toFun ξ j v =
      if v = (E.equivFin.symm j).1.1 then ξ (E.equivFin.symm j) else 0 := by
  change (edgeIsometricSplitting V E).toFun.toFun ξ j v = _
  rfl

@[simp] theorem edgeIsometricSplitting_retract_apply (V : Type*) [DecidableEq V]
    (E : Finset (V × V)) (u : Fin E.card → (V → ℂ)) (e : ↥E) :
    (edgeIsometricSplitting V E).retract u e = u (E.equivFin e) e.1.1 := by
  change (edgeIsometricSplitting V E).retract.toFun u e = _
  rfl

/-! ### 4. Positive-Definiteness of the Twisted Bundle Metric and Canonical Faithful State -/

/-- Positivity `g_E(x, x) ∈ C(V)⁺` of the twisted bundle metric on
`PolygonForm n ⊗_{C(V)} EdgeModule (ZMod n) E`. -/
theorem polygon_twistedMetric_mem_starPositiveCone (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (x : BalancedTensorProduct ℂ (ZMod n → ℂ) (PolygonForm n) (EdgeModule (ZMod n) E)) :
    twistedMetric (polygonKahler n).dimOneHodgeStar (edgeHermitianStructure (ZMod n) E) x x ∈
      starPositiveCone (ZMod n → ℂ) :=
  (edgeIsometricSplitting (ZMod n) E).twistedMetric_mem_starPositiveCone
    (polygonKahler n).dimOneHodgeStar (polygon_kahlerMetric_isPositiveDefinite n).1 x

/-- Strict positive-definiteness `g_E(x, x) = 0 → x = 0` of the twisted bundle metric on
`PolygonForm n ⊗_{C(V)} EdgeModule (ZMod n) E`. -/
theorem polygon_eq_zero_of_twistedMetric_eq_zero (n : ℕ) (E : Finset (ZMod n × ZMod n))
    {x : BalancedTensorProduct ℂ (ZMod n → ℂ) (PolygonForm n) (EdgeModule (ZMod n) E)}
    (hx : twistedMetric (polygonKahler n).dimOneHodgeStar
      (edgeHermitianStructure (ZMod n) E) x x = 0) :
    x = 0 :=
  (edgeIsometricSplitting (ZMod n) E).eq_zero_of_twistedMetric_eq_zero
    (polygonKahler n).dimOneHodgeStar (polygon_kahlerMetric_isPositiveDefinite n)
    (fun _ hp hnp ↦ eq_zero_of_mem_starPositiveCone_of_neg_mem hp hnp) hx

/-- The canonical faithful normalized counting state `τ(f) = n⁻¹ ∑_μ f(μ)` on `ZMod n → ℂ`. -/
def polygonFaithfulState (n : ℕ) [NeZero n] : FaithfulState (ZMod n → ℂ) where
  toLinearMap :=
    { toFun := fun f ↦ (n : ℂ)⁻¹ * ∑ μ : ZMod n, f μ
      map_add' := fun f g ↦ by
        simp_rw [Pi.add_apply]
        rw [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_left_comm] }
  map_one' := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp [ZMod.card, hn]
  map_pos' {p} hp := by
    have hp' := mem_starPositiveCone_pi_complex_iff.mp hp
    have hcast : ((n : ℂ)⁻¹ * ∑ μ : ZMod n, p μ) =
        (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ μ : ZMod n, p μ := by
      push_cast; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hcast, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
    refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun μ _ ↦ (hp' μ).1), ?_⟩
    rw [Finset.sum_eq_zero fun μ _ ↦ (hp' μ).2, mul_zero]
  faithful' {p} hp h0 := by
    have hp' := mem_starPositiveCone_pi_complex_iff.mp hp
    have hn : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
    simp only [LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hsum : ∑ μ : ZMod n, p μ = 0 := (mul_eq_zero.mp h0).resolve_left hn
    have hre : ∑ μ : ZMod n, (p μ).re = 0 := by
      have := congrArg Complex.re hsum
      rwa [Complex.re_sum, Complex.zero_re] at this
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ (hp' μ).1).mp hre
    ext μ
    exact Complex.ext (hall μ (Finset.mem_univ μ)) (hp' μ).2

@[simp] theorem polygonFaithfulState_apply (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    polygonFaithfulState n f = (n : ℂ)⁻¹ * ∑ μ : ZMod n, f μ := by
  change (polygonFaithfulState n).toLinearMap.toFun f = _
  rfl

theorem polygonFaithfulState_vertexDelta (n : ℕ) [NeZero n] (μ : ZMod n) :
    polygonFaithfulState n (vertexDelta n μ) = (n : ℂ)⁻¹ := by
  simp_rw [polygonFaithfulState_apply, vertexDelta_apply]
  simp

/-! ### 5. Holomorphic Modules, Base `(0, 1)`-Connection, and Potential Coefficients -/

/-- Bidegree-`(0, 1)` forms on `PolygonForm n`. -/
abbrev Polygon01Form (n : ℕ) : Type := ↥((polygonAlmostComplex n).formBidegree 0 1)

instance instModuleLeftForm01Edge (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    Module (ZMod n → ℂ)
      (BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :=
  BalancedTensorProduct.leftModule (ZMod n → ℂ)

instance instIsScalarTowerLeftForm01Edge (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    IsScalarTower ℂ (ZMod n → ℂ)
      (BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :=
  BalancedTensorProduct.leftIsScalarTower (ZMod n → ℂ)

instance instSMulCommClassLeftForm01Edge (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    SMulCommClass (ZMod n → ℂ) ℂ
      (BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :=
  BalancedTensorProduct.leftSMulCommClass (ZMod n → ℂ)

instance instModuleLeftPolygonFormEdge (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    Module (ZMod n → ℂ)
      (BalancedTensorProduct ℂ (ZMod n → ℂ) (PolygonForm n) (EdgeModule (ZMod n) E)) :=
  BalancedTensorProduct.leftModule (ZMod n → ℂ)

instance instIsScalarTowerLeftPolygonFormEdge (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    IsScalarTower ℂ (ZMod n → ℂ)
      (BalancedTensorProduct ℂ (ZMod n → ℂ) (PolygonForm n) (EdgeModule (ZMod n) E)) :=
  BalancedTensorProduct.leftIsScalarTower (ZMod n → ℂ)

instance instSMulCommClassLeftPolygonFormEdge (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    SMulCommClass (ZMod n → ℂ) ℂ
      (BalancedTensorProduct ℂ (ZMod n → ℂ) (PolygonForm n) (EdgeModule (ZMod n) E)) :=
  BalancedTensorProduct.leftSMulCommClass (ZMod n → ℂ)

/-- Basis `(0, 1)`-form `ξ_{μ+1 → μ}` bundled in `Polygon01Form n`. -/
def xiBwd01 (n : ℕ) (μ : ZMod n) : Polygon01Form n :=
  ⟨xiBwd μ, xiBwd_mem_01 μ⟩

@[simp] theorem coe_xiBwd01 (n : ℕ) (μ : ZMod n) :
    (xiBwd01 n μ : PolygonForm n) = xiBwd μ := by
  change (⟨xiBwd μ, xiBwd_mem_01 μ⟩ : Polygon01Form n).1 = _
  rfl

@[simp] theorem smul_left_xiBwd01 (n : ℕ) (a : ZMod n → ℂ) (μ : ZMod n) :
    a • xiBwd01 n μ = a (μ + 1) • xiBwd01 n μ := by
  apply Subtype.ext
  rw [AlmostComplexStructure.coe_bidegree_smul_left, Submodule.coe_smul_of_tower, coe_xiBwd01]
  ext ν
  · simp [xiBwd_deg0]
  · simp [xiBwd_deg10]
  · simp only [PolygonForm.smul_left_def, PolygonForm.mul_deg01, PolygonForm.iota_deg0,
      PolygonForm.iota_deg01, xiBwd_deg01, xiBwd_deg0, Pi.zero_apply, mul_zero, add_zero,
      PolygonForm.smul_deg01, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h; simp
    · simp
  · simp [xiBwd_deg11]

@[simp] theorem smul_right_xiBwd01 (n : ℕ) (a : ZMod n → ℂ) (μ : ZMod n) :
    op a • xiBwd01 n μ = a μ • xiBwd01 n μ := by
  apply Subtype.ext
  rw [AlmostComplexStructure.coe_bidegree_smul_right, Submodule.coe_smul_of_tower, coe_xiBwd01]
  ext ν
  · simp [xiBwd_deg0]
  · simp [xiBwd_deg10]
  · simp only [PolygonForm.smul_right_def, PolygonForm.mul_deg01, PolygonForm.iota_deg0,
      PolygonForm.iota_deg01, xiBwd_deg01, xiBwd_deg0, Pi.zero_apply, mul_zero, zero_add,
      PolygonForm.smul_deg01, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · simp
  · simp [xiBwd_deg11]

/-- Balancing kills `ξ_{μ+1 → μ} ⊗ χ_e` whenever `μ ≠ s(e)`. -/
theorem tmul_xiBwd01_edgeChi_of_ne (n : ℕ) (E : Finset (ZMod n × ZMod n))
    {μ : ZMod n} {e : ↥E} (h : μ ≠ e.1.1) :
    BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n μ) (edgeChi E e) = 0 := by
  have h1 : xiBwd01 n μ = op (vertexDelta n μ) • xiBwd01 n μ := by
    rw [smul_right_xiBwd01, vertexDelta_same, one_smul]
  conv_lhs => rw [h1]
  rw [BalancedTensorProduct.balance, vertexDelta_smul_edgeChi, ite_eq_right_iff.mpr (fun heq ↦
    False.elim (h heq)), BalancedTensorProduct.tmul_zero]

/-- The fundamental `(0, 1)`-form `θ = ∑_μ ξ_{μ+1 → μ}` on `PolygonForm n`. -/
def polygonTheta (n : ℕ) : Polygon01Form n :=
  ⟨⟨0, 0, fun _ ↦ 1, 0⟩, (mem_polygon_formBidegree_01_iff n).mpr ⟨rfl, rfl, rfl⟩⟩

@[simp] theorem coe_polygonTheta_deg0 (n : ℕ) :
    (polygonTheta n : PolygonForm n).deg0 = 0 := by
  change (⟨0, 0, fun _ ↦ 1, 0⟩ : PolygonForm n).deg0 = 0
  rfl

@[simp] theorem coe_polygonTheta_deg10 (n : ℕ) :
    (polygonTheta n : PolygonForm n).deg10 = 0 := by
  change (⟨0, 0, fun _ ↦ 1, 0⟩ : PolygonForm n).deg10 = 0
  rfl

@[simp] theorem coe_polygonTheta_deg01 (n : ℕ) (μ : ZMod n) :
    (polygonTheta n : PolygonForm n).deg01 μ = 1 := by
  change (⟨0, 0, fun _ ↦ 1, 0⟩ : PolygonForm n).deg01 μ = 1
  rfl

@[simp] theorem coe_polygonTheta_deg11 (n : ℕ) :
    (polygonTheta n : PolygonForm n).deg11 = 0 := by
  change (⟨0, 0, fun _ ↦ 1, 0⟩ : PolygonForm n).deg11 = 0
  rfl

/-- Decomposition `θ = ∑_μ ξ_{μ+1 → μ}` for `n ≠ 0`. -/
theorem polygonTheta_eq_sum (n : ℕ) [NeZero n] :
    polygonTheta n = ∑ μ : ZMod n, xiBwd01 n μ := by
  apply Subtype.ext
  have hcoe : ((∑ μ : ZMod n, xiBwd01 n μ : Polygon01Form n) : PolygonForm n) =
      ∑ μ : ZMod n, xiBwd μ := by
    induction (Finset.univ : Finset (ZMod n)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, coe_xiBwd01, ih]
  rw [hcoe]
  have h0 : ∀ s : Finset (ZMod n), (∑ μ ∈ s, xiBwd μ).deg0 = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PolygonForm.add_deg0, ih, xiBwd_deg0, add_zero]
  have h10 : ∀ s : Finset (ZMod n), (∑ μ ∈ s, xiBwd μ).deg10 = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PolygonForm.add_deg10, ih, xiBwd_deg10, add_zero]
  have h01 : ∀ (s : Finset (ZMod n)) (ν : ZMod n),
      (∑ μ ∈ s, xiBwd μ).deg01 ν = ∑ μ ∈ s, (xiBwd μ).deg01 ν := fun s ν ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PolygonForm.add_deg01, Pi.add_apply, ih]
  have h11 : ∀ s : Finset (ZMod n), (∑ μ ∈ s, xiBwd μ).deg11 = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PolygonForm.add_deg11, ih, xiBwd_deg11, add_zero]
  ext ν
  · simp [h0 Finset.univ]
  · simp [h10 Finset.univ]
  · simp [h01 Finset.univ, xiBwd_deg01]
  · simp [h11 Finset.univ]

private lemma polygon_dBar₀_deg0 (n : ℕ) (a : ZMod n → ℂ) :
    ((polygonAlmostComplex n).dBar₀ a : PolygonForm n).deg0 = 0 :=
  ((mem_polygon_formBidegree_01_iff n).mp ((polygonAlmostComplex n).dBar₀ a).2).1

private lemma polygon_dBar₀_deg10 (n : ℕ) (a : ZMod n → ℂ) :
    ((polygonAlmostComplex n).dBar₀ a : PolygonForm n).deg10 = 0 :=
  ((mem_polygon_formBidegree_01_iff n).mp ((polygonAlmostComplex n).dBar₀ a).2).2.1

private lemma polygon_dBar₀_deg11 (n : ℕ) (a : ZMod n → ℂ) :
    ((polygonAlmostComplex n).dBar₀ a : PolygonForm n).deg11 = 0 :=
  ((mem_polygon_formBidegree_01_iff n).mp ((polygonAlmostComplex n).dBar₀ a).2).2.2

private lemma polygon_dBar₀_deg01 (n : ℕ) (a : ZMod n → ℂ) (μ : ZMod n) :
    ((polygonAlmostComplex n).dBar₀ a : PolygonForm n).deg01 μ = a μ - a (μ + 1) := by
  rw [QuantumKahler.AlmostComplexStructure.coe_dBar₀,
    QuantumKahler.AlmostComplexStructure.proj01_apply]
  have hd : ((polygonCalculus n).d ((polygonCalculus n).ι a)).deg01 μ = a μ - a (μ + 1) := by
    change (polygonD n (PolygonForm.iota n a)).deg01 μ = a μ - a (μ + 1)
    rw [polygonD_deg01, PolygonForm.iota_deg0]
  have hJ : ((polygonAlmostComplex n).J
      ((polygonCalculus n).d ((polygonCalculus n).ι a))).deg01 μ =
      (-Complex.I) * (a μ - a (μ + 1)) := by
    change (polygonJ n (polygonD n (PolygonForm.iota n a))).deg01 μ = _
    rw [polygonJ_deg01, polygonD_deg01, PolygonForm.iota_deg0]
  rw [PolygonForm.smul_deg01, Pi.smul_apply, smul_eq_mul, PolygonForm.add_deg01]
  simp only [PolygonForm.smul_deg01, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, hJ]
  have hI : Complex.I * (-Complex.I * (a μ - a (μ + 1))) = a μ - a (μ + 1) := by
    calc Complex.I * (-Complex.I * (a μ - a (μ + 1)))
      _ = -(Complex.I * Complex.I) * (a μ - a (μ + 1)) := by ring
      _ = -(-1) * (a μ - a (μ + 1)) := by rw [Complex.I_mul_I]
      _ = a μ - a (μ + 1) := by ring
  rw [hI]
  ring

private lemma polygon_dBar₀_eq_comm_theta (n : ℕ) (a : ZMod n → ℂ) :
    op a • polygonTheta n = (polygonAlmostComplex n).dBar₀ a + a • polygonTheta n := by
  apply Subtype.ext
  rw [QuantumKahler.AlmostComplexStructure.coe_bidegree_smul_right, Submodule.coe_add,
    QuantumKahler.AlmostComplexStructure.coe_bidegree_smul_left]
  ext μ
  · rw [PolygonForm.smul_right_def, PolygonForm.mul_deg0, PolygonForm.add_deg0, Pi.add_apply,
      polygon_dBar₀_deg0]
    simp [PolygonForm.smul_left_def, coe_polygonTheta_deg0]
  · rw [PolygonForm.smul_right_def, PolygonForm.mul_deg10, PolygonForm.add_deg10, Pi.add_apply,
      polygon_dBar₀_deg10]
    simp [PolygonForm.smul_left_def, coe_polygonTheta_deg0, coe_polygonTheta_deg10]
  · simp only [PolygonForm.smul_right_def, PolygonForm.mul_deg01, coe_polygonTheta_deg0,
      coe_polygonTheta_deg01, Pi.zero_apply, mul_zero, PolygonForm.iota_deg0, zero_add, one_mul,
      PolygonForm.add_deg01, PolygonForm.smul_left_def, PolygonForm.iota_deg01]
    rw [Pi.add_apply, polygon_dBar₀_deg01, PolygonForm.mul_deg01]
    simp [coe_polygonTheta_deg0, coe_polygonTheta_deg01]
  · rw [PolygonForm.smul_right_def, PolygonForm.mul_deg11, PolygonForm.add_deg11, Pi.add_apply,
      polygon_dBar₀_deg11]
    simp [PolygonForm.smul_left_def, coe_polygonTheta_deg0, coe_polygonTheta_deg11]

/-- The base left `(0, 1)`-connection `∇_0(ω) = θ ⊗ ω` on `EdgeModule (ZMod n) E`. -/
def baseDelBarConnection (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    LeftConnection (polygonAlmostComplex n).dBar₀ (EdgeModule (ZMod n) E) where
  toLinearMap :=
    { toFun := fun ω ↦ BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (polygonTheta n) ω
      map_add' := fun _ _ ↦ BalancedTensorProduct.tmul_add _ _ _ _ _
      map_smul' := fun _ _ ↦ BalancedTensorProduct.tmul_smul _ _ _ _ _ }
  leibniz_left' a ω := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← BalancedTensorProduct.balance, polygon_dBar₀_eq_comm_theta,
      BalancedTensorProduct.add_tmul, BalancedTensorProduct.smul_tmul_left]

@[simp] theorem baseDelBarConnection_apply (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ω : EdgeModule (ZMod n) E) :
    baseDelBarConnection n E ω =
      BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (polygonTheta n) ω := by
  change (baseDelBarConnection n E).toLinearMap.toFun ω = _
  rfl

theorem tmul_polygonTheta_edgeChi (n : ℕ) (E : Finset (ZMod n × ZMod n)) (e : ↥E) :
    BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (polygonTheta n) (edgeChi E e) =
      BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e) := by
  have he : edgeChi E e = vertexDelta n e.1.1 • edgeChi E e := by
    rw [vertexDelta_smul_edgeChi, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hθ : op (vertexDelta n e.1.1) • polygonTheta n = xiBwd01 n e.1.1 := by
    apply Subtype.ext
    rw [QuantumKahler.AlmostComplexStructure.coe_bidegree_smul_right, coe_xiBwd01]
    ext μ
    · simp [xiBwd_deg0]
    · simp [xiBwd_deg10]
    · simp [vertexDelta_apply, xiBwd_deg01]
    · simp [xiBwd_deg11]
  conv_lhs => rw [he]
  rw [← BalancedTensorProduct.balance, hθ]

/-- Action of the base `(0, 1)`-connection `∇_0` on an edge basis element `χ_e`. -/
theorem baseDelBarConnection_edgeChi (n : ℕ) (E : Finset (ZMod n × ZMod n)) (e : ↥E) :
    baseDelBarConnection n E (edgeChi E e) =
      BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e) := by
  rw [baseDelBarConnection_apply, tmul_polygonTheta_edgeChi]

/-- Every left `(0, 1)`-connection on `EdgeModule (ZMod n) E` is automatically flat. -/
theorem polygon_isFlatDelBar (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (nabla : LeftConnection (polygonAlmostComplex n).dBar₀ (EdgeModule (ZMod n) E)) :
    IsFlatDelBar (isIntegrable_polygonAlmostComplex n) nabla :=
  isFlatDelBar_of_dim_one (polygonKahler n) (isIntegrable_polygonAlmostComplex n) nabla

/-- The `(0, 1)`-connection `∂̄_E = ∇_0 + ζ` associated with a left `C(V)`-linear potential `ζ`. -/
def edgeDelBarConnection (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    LeftConnection (polygonAlmostComplex n).dBar₀ (EdgeModule (ZMod n) E) :=
  addConnectionMap (baseDelBarConnection n E) ζ

theorem edgeDelBarConnection_def (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    edgeDelBarConnection n E ζ = addConnectionMap (baseDelBarConnection n E) ζ := by
  change addConnectionMap (baseDelBarConnection n E) ζ = _
  rfl

@[simp] theorem edgeDelBarConnection_apply (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (ω : EdgeModule (ZMod n) E) :
    edgeDelBarConnection n E ζ ω = baseDelBarConnection n E ω + ζ ω := by
  rw [edgeDelBarConnection_def, addConnectionMap_apply]

/-- Canonical holomorphic module structure `(EdgeModule (ZMod n) E, ∇_0 + ζ)` over `ZMod n → ℂ`
for `n ≠ 0`. -/
def edgeHolomorphicModule (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    HolomorphicModule (isIntegrable_polygonAlmostComplex n) (EdgeModule (ZMod n) E) where
  finite := edgeModule_finite (ZMod n) E
  projective := edgeModule_projective (ZMod n) E
  dBarE := edgeDelBarConnection n E ζ
  flat := polygon_isFlatDelBar n E (edgeDelBarConnection n E ζ)

@[simp] theorem edgeHolomorphicModule_dBarE (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    (edgeHolomorphicModule n E ζ).dBarE = edgeDelBarConnection n E ζ := by
  change edgeDelBarConnection n E ζ = _
  rfl

/-- Decomposition `∂̄_E = ∇_0 + (∂̄_E - ∇_0)` for any left `(0, 1)`-connection `∂̄_E`. -/
theorem eq_edgeDelBarConnection_subConnection (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (nabla : LeftConnection (polygonAlmostComplex n).dBar₀ (EdgeModule (ZMod n) E)) :
    nabla = edgeDelBarConnection n E (subConnection nabla (baseDelBarConnection n E)) := by
  ext ω
  simp

/-- Affine parameterization of left `(0, 1)`-connections on `EdgeModule (ZMod n) E` by left
`C(V)`-linear maps `ζ`. -/
def edgeDelBarConnectionEquiv (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    (EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) ≃
    LeftConnection (polygonAlmostComplex n).dBar₀ (EdgeModule (ZMod n) E) where
  toFun := edgeDelBarConnection n E
  invFun nabla := subConnection nabla (baseDelBarConnection n E)
  left_inv ζ := by ext ω; simp
  right_inv nabla := (eq_edgeDelBarConnection_subConnection n E nabla).symm

/-- Every left `(0, 1)`-connection `nabla` on `EdgeModule (ZMod n) E` is uniquely written as
`∇_0 + ζ` for a left `C(V)`-linear map `ζ`. -/
theorem existsUnique_edgeDelBarConnection (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (nabla : LeftConnection (polygonAlmostComplex n).dBar₀ (EdgeModule (ZMod n) E)) :
    ∃! ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E),
      nabla = edgeDelBarConnection n E ζ := by
  refine ⟨subConnection nabla (baseDelBarConnection n E),
    eq_edgeDelBarConnection_subConnection n E nabla, fun ζ hζ ↦ ?_⟩
  subst hζ
  ext ω
  simp

private def form01EdgeLift (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) →ₗ[ℂ]
      EdgeModule (ZMod n) E :=
  BalancedTensorProduct.lift
    { toFun := fun ω ↦
        { toFun := fun ξ ↦ ⟨fun e ↦ ω.1.deg01 e.1.1 * ξ e⟩
          map_add' := fun ξ₁ ξ₂ ↦ EdgeModule.ext_apply fun e ↦ mul_add _ _ _
          map_smul' := fun c ξ ↦ EdgeModule.ext_apply fun e ↦ by
            simp [mul_left_comm] }
      map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun ξ ↦ EdgeModule.ext_apply fun e ↦
        add_mul _ _ _
      map_smul' := fun c ω ↦ LinearMap.ext fun ξ ↦ EdgeModule.ext_apply fun e ↦ by
        simp [mul_assoc] }
    fun a ω ξ ↦ EdgeModule.ext_apply fun e ↦ by
      have h0 : ω.1.deg0 = 0 := ((mem_polygon_formBidegree_01_iff n).mp ω.2).1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, EdgeModule.coe_mk,
        QuantumKahler.AlmostComplexStructure.coe_bidegree_smul_right, PolygonForm.smul_right_def,
        PolygonForm.mul_deg01, PolygonForm.iota_deg01, Pi.zero_apply, mul_zero,
        PolygonForm.iota_deg0, zero_add, EdgeModule.smul_vertex_apply, h0, mul_assoc]

/-- Complex linear isomorphism identifying `Ω^{0,1}(C(V)) ⊗_{C(V)} EdgeModule (ZMod n) E` with
`EdgeModule (ZMod n) E` in the basis `{ξ_{λ+1 → λ} ⊗ χ_{λ → ν}}`. -/
def form01EdgeEquiv (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) ≃ₗ[ℂ]
      EdgeModule (ZMod n) E where
  toFun := form01EdgeLift n E
  invFun η := ∑ e : ↥E,
    η e • BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)
  left_inv x := by
    induction x using BalancedTensorProduct.induction_on with
    | ht ω ξ =>
      dsimp only
      rw [form01EdgeLift, BalancedTensorProduct.lift_tmul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, EdgeModule.coe_mk]
      conv_rhs => rw [edgeModule_eq_sum_edgeChi ξ]
      simp only [← BalancedTensorProduct.mk_apply, map_sum, LinearMap.map_smul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [BalancedTensorProduct.mk_apply, BalancedTensorProduct.mk_apply, mul_comm, ← smul_smul]
      congr 1
      have he : edgeChi E e = vertexDelta n e.1.1 • edgeChi E e := by
        rw [vertexDelta_smul_edgeChi, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have hω : op (vertexDelta n e.1.1) • ω = ω.1.deg01 e.1.1 • xiBwd01 n e.1.1 := by
        apply Subtype.ext
        have h01 := (mem_polygon_formBidegree_01_iff n).mp ω.2
        rw [AlmostComplexStructure.coe_bidegree_smul_right, Submodule.coe_smul_of_tower,
          coe_xiBwd01]
        ext ν
        · simp [h01.1, xiBwd_deg0]
        · simp [h01.2.1, xiBwd_deg10]
        · simp only [PolygonForm.smul_right_def, PolygonForm.mul_deg01, PolygonForm.iota_deg01,
            Pi.zero_apply, mul_zero, PolygonForm.iota_deg0, zero_add, PolygonForm.smul_deg01,
            Pi.smul_apply, smul_eq_mul, vertexDelta_apply, xiBwd_deg01, h01.1]
          split_ifs with h
          · subst h; ring
          · simp
        · simp [h01.2.2, xiBwd_deg11]
      conv_rhs => rw [he]
      rw [← BalancedTensorProduct.balance, hω, BalancedTensorProduct.smul_tmul]
    | ha u v hu hv =>
      dsimp only at hu hv ⊢
      rw [map_add]
      simp only [EdgeModule.add_apply, add_smul, Finset.sum_add_distrib]
      rw [hu, hv]
  right_inv η := EdgeModule.ext_apply fun f ↦ by
    dsimp only
    rw [map_sum]
    simp only [map_smul, form01EdgeLift, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
      AddHom.coe_mk, EdgeModule.sum_apply, EdgeModule.smul_complex_apply, EdgeModule.coe_mk,
      coe_xiBwd01, xiBwd_deg01, edgeChi_apply]
    have hterm : ∀ e : ↥E,
        η e * ((if f.1.1 = e.1.1 then (1 : ℂ) else 0) * if f = e then 1 else 0) =
          if e = f then η f else 0 := fun e ↦ by
      by_cases hef : e = f
      · subst hef; simp
      · have hfe : f ≠ e := Ne.symm hef
        simp [hef, hfe]
    simp_rw [hterm]
    simp
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

@[simp] theorem form01EdgeEquiv_tmul (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ω : Polygon01Form n) (ξ : EdgeModule (ZMod n) E) (e : ↥E) :
    form01EdgeEquiv n E (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) ω ξ) e =
      ω.1.deg01 e.1.1 * ξ e := by
  change form01EdgeLift n E (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) ω ξ) e = _
  rw [form01EdgeLift, BalancedTensorProduct.lift_tmul]
  rfl

@[simp] theorem form01EdgeEquiv_tmul_xiBwd01_edgeChi (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (e : ↥E) :
    form01EdgeEquiv n E
      (BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e)) =
      edgeChi E e := by
  apply EdgeModule.ext_apply
  intro f
  rw [form01EdgeEquiv_tmul, coe_xiBwd01, xiBwd_deg01, edgeChi_apply]
  by_cases hfe : f = e
  · subst hfe; simp
  · simp [hfe]

theorem form01EdgeEquiv_symm_apply (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (η : EdgeModule (ZMod n) E) :
    (form01EdgeEquiv n E).symm η =
      ∑ e : ↥E,
        η e • BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e) := by
  change (form01EdgeEquiv n E).invFun η = _
  rfl

@[simp] theorem form01EdgeEquiv_symm_edgeChi (n : ℕ) (E : Finset (ZMod n × ZMod n)) (e : ↥E) :
    (form01EdgeEquiv n E).symm (edgeChi E e) =
      BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n e.1.1) (edgeChi E e) := by
  rw [LinearEquiv.symm_apply_eq, form01EdgeEquiv_tmul_xiBwd01_edgeChi]

/-- Left `C(V)`-action under `form01EdgeEquiv` shifts the vertex index by `+1`. -/
theorem form01EdgeEquiv_smul_left (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ)
    (x : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    form01EdgeEquiv n E (a • x) e = a (e.1.1 + 1) * form01EdgeEquiv n E x e := by
  induction x using BalancedTensorProduct.induction_on with
  | ht ω ξ =>
    rw [BalancedTensorProduct.smul_tmul_left, form01EdgeEquiv_tmul, form01EdgeEquiv_tmul]
    have h0 : ω.1.deg0 = 0 := ((mem_polygon_formBidegree_01_iff n).mp ω.2).1
    simp [AlmostComplexStructure.coe_bidegree_smul_left, h0, mul_assoc]
  | ha u v hu hv =>
    rw [smul_add, map_add, map_add, EdgeModule.add_apply, EdgeModule.add_apply, hu, hv, mul_add]

/-- Left `C(V)`-linear potential `ζ` built from scalar coefficients `c μ ν ν'`, sending `χ_{μ → ν}`
to `∑_{μ-1 → ν' ∈ E} c^μ_{ν, ν'} ξ_{μ → μ-1} ⊗ χ_{μ-1 → ν'}`. -/
def potentialOfCoeffs (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (c : ZMod n → ZMod n → ZMod n → ℂ) :
    EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E) where
  toFun ξ := ∑ e : ↥E, ξ e • ∑ e' : ↥E,
    if e'.1.1 = e.1.1 - 1 then
      c e.1.1 e.1.2 e'.1.2 •
        BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e')
    else 0
  map_add' ξ₁ ξ₂ := by
    simp only [EdgeModule.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a ξ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [EdgeModule.smul_vertex_apply, mul_smul]
    have hterm : a e.1.1 • ∑ e' : ↥E,
        (if e'.1.1 = e.1.1 - 1 then
          c e.1.1 e.1.2 e'.1.2 •
            BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e')
        else 0) =
        a • ∑ e' : ↥E,
          (if e'.1.1 = e.1.1 - 1 then
            c e.1.1 e.1.2 e'.1.2 •
              BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e')
          else 0) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      split_ifs with he'
      · rw [smul_comm (a e.1.1) (c e.1.1 e.1.2 e'.1.2), smul_comm a (c e.1.1 e.1.2 e'.1.2)]
        congr 1
        rw [BalancedTensorProduct.smul_tmul_left, smul_left_xiBwd01, sub_add_cancel,
          BalancedTensorProduct.smul_tmul]
      · simp
    rw [smul_comm (a e.1.1) (ξ e), hterm, smul_comm a (ξ e)]

theorem potentialOfCoeffs_apply (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (c : ZMod n → ZMod n → ZMod n → ℂ) (ξ : EdgeModule (ZMod n) E) :
    potentialOfCoeffs n E c ξ = ∑ e : ↥E, ξ e • ∑ e' : ↥E,
      if e'.1.1 = e.1.1 - 1 then
        c e.1.1 e.1.2 e'.1.2 •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e')
      else 0 := by
  change (potentialOfCoeffs n E c).toFun ξ = _
  rfl

@[simp] theorem potentialOfCoeffs_edgeChi (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (c : ZMod n → ZMod n → ZMod n → ℂ) (e : ↥E) :
    potentialOfCoeffs n E c (edgeChi E e) = ∑ e' : ↥E,
      if e'.1.1 = e.1.1 - 1 then
        c e.1.1 e.1.2 e'.1.2 •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e')
      else 0 := by
  rw [potentialOfCoeffs_apply]
  have hterm : ∀ f : ↥E, edgeChi E e f • (∑ e' : ↥E,
      if e'.1.1 = f.1.1 - 1 then
        c f.1.1 f.1.2 e'.1.2 •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (f.1.1 - 1)) (edgeChi E e')
      else 0) =
      if f = e then ∑ e' : ↥E,
        if e'.1.1 = e.1.1 - 1 then
          c e.1.1 e.1.2 e'.1.2 •
            BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e')
        else 0
      else 0 := fun f ↦ by
    by_cases hfe : f = e
    · subst hfe; simp
    · simp [hfe]
  simp_rw [hterm]
  simp

/-- Edge-pair coordinate `form01EdgeEquiv n E (ζ (edgeChi E e)) e'` of a left `C(V)`-linear
potential `ζ`. -/
def potentialCoeff (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e e' : ↥E) : ℂ :=
  form01EdgeEquiv n E (ζ (edgeChi E e)) e'

theorem potentialCoeff_def (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e e' : ↥E) :
    potentialCoeff n E ζ e e' = form01EdgeEquiv n E (ζ (edgeChi E e)) e' := by
  change form01EdgeEquiv n E (ζ (edgeChi E e)) e' = _
  rfl

/-- Potential coefficient tensor `c^μ_{ν, ν'}` of a left `C(V)`-linear map `ζ`, extended by `0`
when `(μ, ν) ∉ E` or `(μ - 1, ν') ∉ E`. -/
def potentialCoeffMatrix (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (μ ν ν' : ZMod n) : ℂ :=
  if h : (μ, ν) ∈ E then
    if h' : (μ - 1, ν') ∈ E then
      potentialCoeff n E ζ ⟨(μ, ν), h⟩ ⟨(μ - 1, ν'), h'⟩
    else 0
  else 0

theorem potentialCoeffMatrix_def (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (μ ν ν' : ZMod n) :
    potentialCoeffMatrix n E ζ μ ν ν' =
      if h : (μ, ν) ∈ E then
        if h' : (μ - 1, ν') ∈ E then
          potentialCoeff n E ζ ⟨(μ, ν), h⟩ ⟨(μ - 1, ν'), h'⟩
        else 0
      else 0 := by
  change (if h : (μ, ν) ∈ E then
    if h' : (μ - 1, ν') ∈ E then
      potentialCoeff n E ζ ⟨(μ, ν), h⟩ ⟨(μ - 1, ν'), h'⟩
    else 0
  else 0) = _
  rfl

@[simp] theorem potentialCoeff_potentialOfCoeffs (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (c : ZMod n → ZMod n → ZMod n → ℂ) (e e' : ↥E) :
    potentialCoeff n E (potentialOfCoeffs n E c) e e' =
      if e'.1.1 = e.1.1 - 1 then c e.1.1 e.1.2 e'.1.2 else 0 := by
  rw [potentialCoeff_def, potentialOfCoeffs_edgeChi, map_sum, EdgeModule.sum_apply]
  have hterm : ∀ f : ↥E, form01EdgeEquiv n E
      (if f.1.1 = e.1.1 - 1 then
        c e.1.1 e.1.2 f.1.2 •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E f)
      else 0) e' =
      if f = e' then (if e'.1.1 = e.1.1 - 1 then c e.1.1 e.1.2 e'.1.2 else 0) else 0 := fun f ↦ by
    by_cases hf : f.1.1 = e.1.1 - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hf)), map_smul, EdgeModule.smul_complex_apply,
        ← hf, form01EdgeEquiv_tmul_xiBwd01_edgeChi, edgeChi_apply]
      by_cases hfe : f = e'
      · subst hfe; simp [hf]
      · have hef : e' ≠ f := Ne.symm hfe
        simp [hfe, hef]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hf h)), map_zero, EdgeModule.zero_apply]
      by_cases hfe : f = e'
      · subst hfe; simp [hf]
      · simp [hfe]
  simp_rw [hterm]
  simp

@[simp] theorem potentialCoeffMatrix_potentialOfCoeffs (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (c : ZMod n → ZMod n → ZMod n → ℂ) (μ ν ν' : ZMod n) :
    potentialCoeffMatrix n E (potentialOfCoeffs n E c) μ ν ν' =
      if (μ, ν) ∈ E ∧ (μ - 1, ν') ∈ E then c μ ν ν' else 0 := by
  rw [potentialCoeffMatrix_def]
  by_cases h1 : (μ, ν) ∈ E
  · by_cases h2 : (μ - 1, ν') ∈ E
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- Left `C(V)`-linearity forces `potentialCoeff n E ζ e e' = 0` whenever `s(e') ≠ s(e) - 1`. -/
theorem potentialCoeff_eq_zero_of_ne (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e e' : ↥E) (h : e'.1.1 ≠ e.1.1 - 1) :
    potentialCoeff n E ζ e e' = 0 := by
  have he : edgeChi E e = vertexDelta n e.1.1 • edgeChi E e := by
    rw [vertexDelta_smul_edgeChi, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim)]
  have hne : e'.1.1 + 1 ≠ e.1.1 := fun heq ↦ h (eq_sub_of_add_eq heq)
  rw [potentialCoeff_def]
  conv_lhs => rw [he, ζ.map_smul, form01EdgeEquiv_smul_left]
  rw [vertexDelta_ne n hne, zero_mul]

/-- Basis expansion of any left `C(V)`-linear map `ζ` in terms of `potentialCoeffMatrix n E ζ`:
`ζ(χ_{μ → ν}) = ∑_{μ-1 → ν' ∈ E} c^μ_{ν, ν'} ξ_{μ → μ-1} ⊗ χ_{μ-1 → ν'}`. -/
theorem potential_edgeChi_expansion (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (e : ↥E) :
    ζ (edgeChi E e) = ∑ e' : ↥E,
      if e'.1.1 = e.1.1 - 1 then
        potentialCoeffMatrix n E ζ e.1.1 e.1.2 e'.1.2 •
          BalancedTensorProduct.tmul ℂ (ZMod n → ℂ) (xiBwd01 n (e.1.1 - 1)) (edgeChi E e')
      else 0 := by
  conv_lhs => rw [← (form01EdgeEquiv n E).symm_apply_apply (ζ (edgeChi E e))]
  rw [form01EdgeEquiv_symm_apply]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases he' : e'.1.1 = e.1.1 - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h he')), ← potentialCoeff_def]
    have hmat : potentialCoeffMatrix n E ζ e.1.1 e.1.2 e'.1.2 = potentialCoeff n E ζ e e' := by
      have he_mem : (e.1.1, e.1.2) ∈ E := e.2
      have he'_mem : (e.1.1 - 1, e'.1.2) ∈ E := he' ▸ e'.2
      rw [potentialCoeffMatrix_def, dite_eq_left he_mem, dite_eq_left he'_mem]
      have he_eq : (⟨(e.1.1, e.1.2), he_mem⟩ : ↥E) = e := Subtype.ext (Prod.ext rfl rfl)
      have he'_eq : (⟨(e.1.1 - 1, e'.1.2), he'_mem⟩ : ↥E) = e' :=
        Subtype.ext (Prod.ext he'.symm rfl)
      rw [he_eq, he'_eq]
    rw [hmat, he']
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he' h)), ← potentialCoeff_def,
      potentialCoeff_eq_zero_of_ne n E ζ e e' he', zero_smul]

/-- Every left `C(V)`-linear potential `ζ` equals
`potentialOfCoeffs n E (potentialCoeffMatrix n E ζ)`. -/
theorem potential_eq_potentialOfCoeffs (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    ζ = potentialOfCoeffs n E (potentialCoeffMatrix n E ζ) := by
  ext ξ
  conv_lhs => rw [edgeModule_eq_sum_edgeChi ξ]
  have hlin : ∀ L : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E),
      L (∑ e : ↥E, ξ e • edgeChi E e) = ∑ e : ↥E, ξ e • L (edgeChi E e) := fun L ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← algebraMap_smul (ZMod n → ℂ) (ξ e) (edgeChi E e), L.map_smul, algebraMap_smul]
  rw [hlin ζ, potentialOfCoeffs_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [potential_edgeChi_expansion]

end

end Papers.arxiv_2407_11400
