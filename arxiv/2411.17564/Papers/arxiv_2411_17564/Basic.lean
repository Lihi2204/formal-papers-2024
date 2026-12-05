module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v2), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.W1p.Convex
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Shared Foundation: Optimization Lemmas, Conforming `P^1` Spaces, and `W^{2,∞} ∩ H^1_0` Lift

Shared analytical and finite element foundation of `arXiv:2411.17564v2` (standard Lean axioms):
1. **Optimization (Section 3.1)**: `young_ineq`, `abs_mul_le_young`, `invLinearFun`,
   `invLinearArgmin`, `hasDerivAt_invLinearFun`, `invLinearFun_invLinearArgmin`,
   `two_mul_sqrt_le_invLinearFun`, `invLinearFun_eq_min_iff`, `isStrictMinOn_invLinearFun`, and
   `add_le_sqrt_two_mul_add_of_sq_add_sq_le`.
2. **Conforming simplicial meshes**: `IsConformingSimplicialMesh`,
   `IsConformingSimplicialMesh.of_partition`, and `isConformingSimplicialMesh_singleton`.
3. **Global nodal `P^1` space `V_h^0` & `Π_h`**: `ConformingP1Space`, `conformingP1ToW1p0`,
   `sum_barycentricCoord_mul_eq`, `globalLagrangeP1Fun`, `globalLagrangeP1FE`, and
   `globalLagrangeP1Zero`.
4. **Weak Poisson & global `W^{2,∞}(Ω) ∩ H^1_0(Ω)` lift**: `IsWeakPoissonSolution`,
   `existsUnique_weakPoissonSolution`, `globalW1InfExt`, `globalLipschitzRep`,
   `globalLipschitzRep_eq_zero_of_notMem`, and `nodalInterpP1Zero`.

## Source correspondence
* `main.tex` (`arXiv:2411.17564v2`): Sections 2.1, 3, and 3.1
  (weak Poisson form, Lemma 3, Lemma 5, and Theorem 6).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Elementary Optimization and Algebraic Inequalities -/

/-- Weighted Young inequality `a * b ≤ a ^ 2 / (2 * r) + r * b ^ 2 / 2` for `0 < r`. -/
theorem young_ineq {a b r : ℝ} (hr : 0 < r) : a * b ≤ a ^ 2 / (2 * r) + r * b ^ 2 / 2 := by
  have h2r : 0 < 2 * r := by positivity
  have hdiff : a ^ 2 / (2 * r) + r * b ^ 2 / 2 - a * b = (a - r * b) ^ 2 / (2 * r) := by
    field_simp [hr.ne']; ring
  linarith [div_nonneg (sq_nonneg (a - r * b)) h2r.le]
/-- Absolute-value weighted Young inequality `|a * b| ≤ a ^ 2 / (2 * r) + r * b ^ 2 / 2`. -/
theorem abs_mul_le_young {a b r : ℝ} (hr : 0 < r) :
    |a * b| ≤ a ^ 2 / (2 * r) + r * b ^ 2 / 2 := by
  have h := young_ineq (a := |a|) (b := |b|) hr; rwa [← abs_mul, sq_abs, sq_abs] at h

/-- Rational-linear objective `g(x) = a / x + b * x` used to balance tempering error terms. -/
def invLinearFun (a b x : ℝ) : ℝ := a / x + b * x
theorem invLinearFun_def (a b x : ℝ) : invLinearFun a b x = a / x + b * x := rfl
/-- Unique positive minimizer `x_min = √(a / b)` of `invLinearFun a b` on `(0, ∞)`. -/
def invLinearArgmin (a b : ℝ) : ℝ := Real.sqrt (a / b)
theorem invLinearArgmin_def (a b : ℝ) : invLinearArgmin a b = Real.sqrt (a / b) := rfl
/-- Positivity `0 < invLinearArgmin a b` for `0 < a` and `0 < b`. -/
theorem invLinearArgmin_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < invLinearArgmin a b :=
  Real.sqrt_pos.mpr (div_pos ha hb)
/-- Exact derivative `g'(x) = b - a / x ^ 2` of `invLinearFun a b` at any `x ≠ 0`. -/
theorem hasDerivAt_invLinearFun {x : ℝ} (hx : x ≠ 0) (a b : ℝ) :
    HasDerivAt (invLinearFun a b) (b - a / x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a / y) (-(a / x ^ 2)) x := by
    have hinv := (hasDerivAt_inv hx).const_mul a
    have hfun : (fun y : ℝ ↦ a * y⁻¹) = fun y : ℝ ↦ a / y :=
      funext fun y ↦ (div_eq_mul_inv a y).symm
    have hval : a * -(x ^ 2)⁻¹ = -(a / x ^ 2) := by rw [mul_neg, ← div_eq_mul_inv]
    rwa [hfun, hval] at hinv
  have hsum := h1.add (by simpa using (hasDerivAt_id x).const_mul b : HasDerivAt (b * ·) b x)
  rwa [show -(a / x ^ 2) + b = b - a / x ^ 2 by ring] at hsum
/-- On `(0, ∞)`, `deriv (invLinearFun a b) x = 0` holds iff `x = invLinearArgmin a b`. -/
theorem deriv_invLinearFun_eq_zero_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    deriv (invLinearFun a b) x = 0 ↔ x = invLinearArgmin a b := by
  rw [(hasDerivAt_invLinearFun hx.ne' a b).deriv, sub_eq_zero, invLinearArgmin_def]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : x ^ 2 * b = a := by rw [h, mul_comm, div_mul_cancel₀ a hx2]
    rw [(div_eq_iff hb.ne').mpr hm.symm, Real.sqrt_sq hx.le]
  · rw [h, Real.sq_sqrt (div_nonneg ha.le hb.le)]; field_simp [ha.ne', hb.ne']

private lemma invLinearFun_sub_two_mul_sqrt {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≠ 0) :
    invLinearFun a b x - 2 * Real.sqrt (a * b) = (Real.sqrt a - Real.sqrt b * x) ^ 2 / x := by
  rw [invLinearFun_def, Real.sqrt_mul ha b, sub_sq, Real.sq_sqrt ha, mul_pow, Real.sq_sqrt hb]
  field_simp [hx]; ring
/-- Exact minimum value `invLinearFun a b (invLinearArgmin a b) = 2 * √(a * b)` for `a, b > 0`. -/
theorem invLinearFun_invLinearArgmin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    invLinearFun a b (invLinearArgmin a b) = 2 * Real.sqrt (a * b) := by
  have hsub := invLinearFun_sub_two_mul_sqrt ha.le hb.le (invLinearArgmin_pos ha hb).ne'
  have hzero : Real.sqrt a - Real.sqrt b * invLinearArgmin a b = 0 := by
    rw [invLinearArgmin_def, Real.sqrt_div ha.le b, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hb).ne',
      sub_self]
  rw [hzero, zero_pow two_ne_zero, zero_div] at hsub; linarith
/-- Global lower bound `2 * √(a * b) ≤ invLinearFun a b x` for all `a, b, x > 0`. -/
theorem two_mul_sqrt_le_invLinearFun {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    2 * Real.sqrt (a * b) ≤ invLinearFun a b x := by
  linarith [invLinearFun_sub_two_mul_sqrt ha.le hb.le hx.ne',
    div_nonneg (sq_nonneg (Real.sqrt a - Real.sqrt b * x)) hx.le]
/-- Equality `invLinearFun a b x = 2 * √(a * b) ↔ x = invLinearArgmin a b` on `(0, ∞)`. -/
theorem invLinearFun_eq_min_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    invLinearFun a b x = 2 * Real.sqrt (a * b) ↔ x = invLinearArgmin a b := by
  refine ⟨fun heq ↦ ?_, fun hx_eq ↦ hx_eq ▸ invLinearFun_invLinearArgmin ha hb⟩
  have hsub := invLinearFun_sub_two_mul_sqrt ha.le hb.le hx.ne'
  rw [heq, sub_self, eq_comm, div_eq_zero_iff, or_iff_left hx.ne', sq_eq_zero_iff,
    sub_eq_zero] at hsub
  rw [invLinearArgmin_def, Real.sqrt_div ha.le b, hsub,
    mul_div_cancel_left₀ x (Real.sqrt_pos.mpr hb).ne']
/-- Global and strict minimum of `invLinearFun a b` on `Set.Ioi 0` at `invLinearArgmin a b`. -/
theorem isStrictMinOn_invLinearFun {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMinOn (invLinearFun a b) (Set.Ioi 0) (invLinearArgmin a b) ∧
    ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ invLinearArgmin a b →
      invLinearFun a b (invLinearArgmin a b) < invLinearFun a b x :=
  ⟨fun _ hx ↦ by
      rw [invLinearFun_invLinearArgmin ha hb]; exact two_mul_sqrt_le_invLinearFun ha hb hx,
    fun _ hx hne ↦ by
      rw [invLinearFun_invLinearArgmin ha hb]
      exact lt_of_le_of_ne (two_mul_sqrt_le_invLinearFun ha hb hx) fun heq ↦
        hne ((invLinearFun_eq_min_iff ha hb hx).mp heq.symm)⟩
/-- Planar `ℓ^1`–`ℓ^2` norm bound: `a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 → a + b ≤ √2 * (c + d)`. -/
theorem add_le_sqrt_two_mul_add_of_sq_add_sq_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2) :
    a + b ≤ Real.sqrt 2 * (c + d) := by
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt 2 * (c + d)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith [sq_nonneg (a - b), mul_nonneg hc hd]
  exact (sq_le_sq₀ (add_nonneg ha hb) (by positivity)).mp hsq

/-! ### 2. Parameter-Free Conforming Face-to-Face Simplicial Meshes -/

/-- Parameter-free conforming face-to-face simplicial mesh on an open domain `Ω ⊆ ℝ^d`: there
exist constants `(σ, Q)` for `FiniteElement.IsConformingMesh` and any two closed cells intersect
in the convex hull of their shared vertices. -/
structure IsConformingSimplicialMesh {d : ℕ} (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) :
    Prop where
  /-- Existence of `(σ, Q)` witnessing `FiniteElement.IsConformingMesh Ω mesh σ Q`. -/
  exists_conformingMesh : ∃ σ Q : ℝ, FiniteElement.IsConformingMesh Ω mesh σ Q
  /-- Face-to-face conformity: closed simplices meet in the convex hull of shared vertices. -/
  inter_closedInterior_subset : ∀ {T₁}, T₁ ∈ mesh → ∀ {T₂}, T₂ ∈ mesh →
    T₁.closedInterior ∩ T₂.closedInterior ⊆
      convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points)

namespace IsConformingSimplicialMesh
variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}

/-- Chosen shape-regularity parameter `σ`. -/
def chooseσ (hmesh : IsConformingSimplicialMesh Ω mesh) : ℝ := hmesh.exists_conformingMesh.choose
/-- Chosen quasi-uniformity parameter `Q`. -/
def chooseQ (hmesh : IsConformingSimplicialMesh Ω mesh) : ℝ :=
  hmesh.exists_conformingMesh.choose_spec.choose
/-- Underlying `FiniteElement.IsConformingMesh` structure with `(chooseσ, chooseQ)`. -/
theorem toConformingMesh (hmesh : IsConformingSimplicialMesh Ω mesh) :
    FiniteElement.IsConformingMesh Ω mesh hmesh.chooseσ hmesh.chooseQ :=
  hmesh.exists_conformingMesh.choose_spec.choose_spec
theorem isOpen (hmesh : IsConformingSimplicialMesh Ω mesh) : IsOpen Ω :=
  hmesh.toConformingMesh.isOpen
/-- Bundled `TopologicalSpace.Opens` domain `⟨Ω, hmesh.isOpen⟩`. -/
def openDomain (hmesh : IsConformingSimplicialMesh Ω mesh) : TopologicalSpace.Opens Euc[d] :=
  ⟨Ω, hmesh.isOpen⟩
@[simp, grind =] theorem coe_openDomain (hmesh : IsConformingSimplicialMesh Ω mesh) :
    (hmesh.openDomain : Set Euc[d]) = Ω := rfl
theorem isCompact_closure (hmesh : IsConformingSimplicialMesh Ω mesh) : IsCompact (closure Ω) :=
  hmesh.toConformingMesh.isCompact_closure
theorem isBounded (hmesh : IsConformingSimplicialMesh Ω mesh) : Bornology.IsBounded Ω :=
  hmesh.toConformingMesh.isBounded
theorem nonempty (hmesh : IsConformingSimplicialMesh Ω mesh) : mesh.Nonempty :=
  hmesh.toConformingMesh.nonempty
theorem nonempty_domain [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh) : Ω.Nonempty :=
  hmesh.toConformingMesh.nonempty_domain
theorem interior_closure (hmesh : IsConformingSimplicialMesh Ω mesh) :
    interior (closure Ω) = Ω := hmesh.toConformingMesh.interior_closure
theorem iUnion_closedInterior (hmesh : IsConformingSimplicialMesh Ω mesh) :
    (⋃ T ∈ mesh, T.closedInterior) = closure Ω := hmesh.toConformingMesh.iUnion_closedInterior
theorem interior_subset (hmesh : IsConformingSimplicialMesh Ω mesh) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) : interior T.closedInterior ⊆ Ω := hmesh.toConformingMesh.interior_subset hT
theorem closedInterior_subset_closure (hmesh : IsConformingSimplicialMesh Ω mesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) : T.closedInterior ⊆ closure Ω :=
  hmesh.toConformingMesh.closedInterior_subset_closure hT
theorem disjoint_interior (hmesh : IsConformingSimplicialMesh Ω mesh) {T₁ : MeshSimplex[d]}
    (h₁ : T₁ ∈ mesh) {T₂ : MeshSimplex[d]} (h₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂) :
    Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior) :=
  hmesh.toConformingMesh.disjoint_interior h₁ h₂ hne
theorem frontier_eq (hmesh : IsConformingSimplicialMesh Ω mesh) :
    frontier Ω = ⋃ T ∈ mesh, ⋃ (i : Fin (d + 1)) (_ : FiniteElement.simplexFace T i ⊆ frontier Ω),
      FiniteElement.simplexFace T i := hmesh.toConformingMesh.frontier_eq

/-- Volume integral decomposition `∫_Ω g = ∑_{T ∈ mesh} ∫_T g`. -/
theorem setIntegral_eq_sum_closedInterior [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingSimplicialMesh Ω mesh) {g : Euc[d] → F}
    (hg : IntegrableOn g Ω volume) :
    ∫ x in Ω, g x = ∑ T ∈ mesh, ∫ x in T.closedInterior, g x :=
  hmesh.toConformingMesh.setIntegral_eq_sum_closedInterior hg

/-- Any finite nonempty face-to-face simplicial partition of a regular open domain `Ω`
satisfies `IsConformingSimplicialMesh Ω mesh`, synthesizing `σ` and `Q` automatically. -/
theorem of_partition [NeZero d] (hopen : IsOpen Ω) (hne : mesh.Nonempty)
    (hiUnion : (⋃ T ∈ mesh, T.closedInterior) = closure Ω)
    (hint_sub : ∀ {T}, T ∈ mesh → interior T.closedInterior ⊆ Ω)
    (hint_cl : interior (closure Ω) = Ω)
    (hdisj : ∀ {T₁}, T₁ ∈ mesh → ∀ {T₂}, T₂ ∈ mesh → T₁ ≠ T₂ →
      Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior))
    (hfront : frontier Ω = ⋃ T ∈ mesh,
      ⋃ (i : Fin (d + 1)) (_ : FiniteElement.simplexFace T i ⊆ frontier Ω),
        FiniteElement.simplexFace T i)
    (hdich : ∀ {T}, T ∈ mesh → ∀ i : Fin (d + 1),
      FiniteElement.simplexFace T i ⊆ frontier Ω ∨
        (FiniteElement.openSimplexFace T i ⊆ Ω ∧ ∃ T' ∈ mesh, ∃ i' : Fin (d + 1),
          FiniteElement.simplexFace T i = FiniteElement.simplexFace T' i' ∧
          FiniteElement.simplexOutwardNormal T' i' = -FiniteElement.simplexOutwardNormal T i))
    (hinter : ∀ {T₁}, T₁ ∈ mesh → ∀ {T₂}, T₂ ∈ mesh →
      T₁.closedInterior ∩ T₂.closedInterior ⊆
        convexHull ℝ (Set.range T₁.points ∩ Set.range T₂.points)) :
    IsConformingSimplicialMesh Ω mesh :=
  ⟨⟨mesh.sup' hne fun T ↦ Metric.diam T.closedInterior / FiniteElement.simplexInradius T,
    max 1 (mesh.sup' hne
      fun T ↦ FiniteElement.simplexMeshDiam mesh / Metric.diam T.closedInterior),
    { isOpen := hopen, nonempty := hne, one_le_Q := le_max_left 1 _,
      iUnion_closedInterior := hiUnion, interior_subset := hint_sub, interior_closure := hint_cl,
      disjoint_interior := hdisj, frontier_eq := hfront, facet_dichotomy := hdich,
      isShapeRegularSimplex := fun {T} hT ↦ FiniteElement.isShapeRegularSimplex_iff.mpr <|
        (div_le_iff₀ (FiniteElement.simplexInradius_pos T)).mp <|
          Finset.le_sup' (fun S : MeshSimplex[d] ↦
            Metric.diam S.closedInterior / FiniteElement.simplexInradius S) hT,
      simplexMeshDiam_le_mul_diam := fun {T} hT ↦
        (div_le_iff₀ (FiniteElement.diam_closedInterior_pos T)).mp <|
          (Finset.le_sup' (fun S : MeshSimplex[d] ↦
            FiniteElement.simplexMeshDiam mesh / Metric.diam S.closedInterior) hT).trans
            (le_max_right 1 _) }⟩, hinter⟩
end IsConformingSimplicialMesh

private lemma vertex_mem_closedInterior {d : ℕ} (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    T.points i ∈ T.closedInterior := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]; intro j
  rw [FiniteElement.barycentricCoord_apply_vertex]; split_ifs <;> norm_num

private lemma closedInterior_subset_convexHull_range {d : ℕ} (T : MeshSimplex[d]) :
    T.closedInterior ⊆ convexHull ℝ (Set.range T.points) := fun x hx ↦ by
  have hcomb := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  have hnn := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx
  have heq : Finset.univ.affineCombination ℝ T.points
      (fun i ↦ FiniteElement.barycentricCoord T i x) = x := by
    simpa [FiniteElement.simplexAffineBasis_def, FiniteElement.barycentricCoord_def] using hcomb
  rw [← heq]
  exact affineCombination_mem_convexHull (fun i _ ↦ hnn i)
    (FiniteElement.sum_barycentricCoord T x)

/-- Every single `d`-simplex `T` (`d ≥ 1`) forms a conforming face-to-face simplicial mesh `{T}`
on `interior T.closedInterior`. -/
theorem isConformingSimplicialMesh_singleton {d : ℕ} [NeZero d] (T : MeshSimplex[d]) :
    IsConformingSimplicialMesh (interior T.closedInterior) {T} where
  exists_conformingMesh := ⟨_, _, FiniteElement.isConformingMesh_singleton T⟩
  inter_closedInterior_subset {T₁} h₁ {T₂} h₂ := by
    rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂, Set.inter_self, Set.inter_self]
    exact closedInterior_subset_convexHull_range T

/-! ### 3. Global Nodal `P^1` Lagrange Space, `V_h^0`, and Vertex Interpolation `Π_h` -/

section NodalLagrangeP1
variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}

/-- Homogeneous Dirichlet conforming `P^1` finite element space `V_h^0 ⊂ H^1_0(Ω)`. -/
abbrev ConformingP1Space (hmesh : IsConformingSimplicialMesh Ω mesh) :=
  FiniteElement.zeroOnFacetsScalarSubmodule hmesh.toConformingMesh 1
    (FiniteElement.boundaryMeshFacets Ω mesh)

/-- Membership in `ConformingP1Space hmesh` is equivalent to vanishing on `frontier Ω`. -/
theorem mem_conformingP1Space_iff (hmesh : IsConformingSimplicialMesh Ω mesh)
    {v : FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1} :
    v ∈ ConformingP1Space hmesh ↔ ∀ x ∈ frontier Ω, v x = 0 := by
  refine ⟨fun hv x hx ↦ ?_, fun hv b hb x hx ↦
    hv x ((FiniteElement.mem_boundaryMeshFacets_iff.mp hb).2 hx)⟩
  rw [hmesh.frontier_eq] at hx
  rcases mem_iUnion₂.mp hx with ⟨T, hT, h⟩; rcases mem_iUnion₂.mp h with ⟨i, hsub, hxF⟩
  exact hv (T, i) (FiniteElement.mem_boundaryMeshFacets_iff.mpr ⟨hT, hsub⟩) x hxF

/-- Canonical linear embedding `V_h^0 →ₗ[ℝ] H^1_0(Ω)` into `TauCeti.w1p0Submodule`. -/
def conformingP1ToW1p0 [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh) :
    ConformingP1Space hmesh →ₗ[ℝ] TauCeti.w1p0Submodule volume hmesh.openDomain 2 where
  toFun v_h := ⟨FiniteElement.scalarFEToW1p hmesh.toConformingMesh v_h.1,
    FiniteElement.scalarFEToW1p_mem_w1p0Submodule hmesh.toConformingMesh
      ((mem_conformingP1Space_iff hmesh).mp v_h.2)⟩
  map_add' u v := Subtype.ext <|
    map_add (FiniteElement.scalarFEToW1p hmesh.toConformingMesh) u.1 v.1
  map_smul' r v := Subtype.ext <|
    map_smul (FiniteElement.scalarFEToW1p hmesh.toConformingMesh) r v.1
@[grind =] theorem coe_conformingP1ToW1p0 [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (v_h : ConformingP1Space hmesh) :
    (conformingP1ToW1p0 hmesh v_h : TauCeti.W1p volume hmesh.openDomain 2) =
      FiniteElement.scalarFEToW1p hmesh.toConformingMesh v_h.1 := rfl
/-- Almost-everywhere value agreement of `conformingP1ToW1p0 hmesh v_h` with `v_h` on `Ω`. -/
theorem value_conformingP1ToW1p0_ae [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (v_h : ConformingP1Space hmesh) :
    (TauCeti.W1p.value (conformingP1ToW1p0 hmesh v_h).1 : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (v_h.1 : Euc[d] → ℝ) :=
  FiniteElement.value_scalarFEToW1p_ae hmesh.toConformingMesh v_h.1
/-- Almost-everywhere gradient agreement of `conformingP1ToW1p0 hmesh v_h` with `v_h.1.grad`. -/
theorem gradient_conformingP1ToW1p0_ae [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (v_h : ConformingP1Space hmesh) :
    (TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh v_h).1 : Euc[d] → Euc[d])
      =ᵐ[volume.restrict Ω] v_h.1.grad :=
  FiniteElement.gradient_scalarFEToW1p_ae hmesh.toConformingMesh v_h.1

private lemma differentiableAt_and_fderiv_single_mvPoly (r : MvPolynomial (Fin d) ℝ)
    (l : Fin d) (x : Euc[d]) :
    DifferentiableAt ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp r) x ∧
      fderiv ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp r) x (EuclideanSpace.single l 1) =
        MvPolynomial.eval x.ofLp (MvPolynomial.pderiv l r) := by
  induction r using MvPolynomial.induction_on with
  | C a => exact ⟨by simp only [MvPolynomial.eval_C]; exact differentiableAt_const a,
      by simp [fderiv_const_apply]⟩
  | add p q hp hq =>
    have hsum : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p + q)) =
        (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) +
          fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp q := by ext y; simp
    rw [hsum]; refine ⟨hp.1.add hq.1, ?_⟩
    rw [(hp.1.hasFDerivAt.add hq.1.hasFDerivAt).fderiv, add_apply, hp.2, hq.2, map_add, map_add]
  | mul_X p i hp =>
    let coordCLM : Euc[d] →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : DifferentiableAt ℝ coordCLM x := coordCLM.differentiableAt
    have hmul : (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp (p * MvPolynomial.X i)) =
        fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p * coordCLM y := by ext y; simp [coordCLM]
    rw [hmul]; refine ⟨hp.1.mul hc, ?_⟩
    rw [(hp.1.hasFDerivAt.fun_mul hc.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
      coordCLM.fderiv, smul_eq_mul, smul_eq_mul]
    change MvPolynomial.eval x.ofLp p * (EuclideanSpace.single l (1 : ℝ)).ofLp i +
        coordCLM x *
          fderiv ℝ (fun y : Euc[d] ↦ MvPolynomial.eval y.ofLp p) x (EuclideanSpace.single l 1) =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv l (p * MvPolynomial.X i))
    rw [hp.2, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
    have hsingle : (EuclideanSpace.single l (1 : ℝ)).ofLp i = if i = l then (1 : ℝ) else 0 := by
      simp [PiLp.single_apply, eq_comm]
    have hx_eval : coordCLM x = MvPolynomial.eval x.ofLp (MvPolynomial.X i) := by simp [coordCLM]
    rw [hsingle, hx_eval]; by_cases hil : i = l
    · subst hil; simp [Pi.single_eq_same]
    · simp [hil, Pi.single_eq_of_ne]

private lemma gradient_polyFunSubmodule_one_eq_const (p : Module.polyFunSubmodule Euc[d] 1)
    (x : Euc[d]) : gradient (p : Euc[d] → ℝ) x = gradient (p : Euc[d] → ℝ) 0 := by
  ext l; obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp p.2
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp <|
    Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_pderiv_le l r).trans (by omega))
  have hfun : (p : Euc[d] → ℝ) = fun z ↦ MvPolynomial.eval z.ofLp r := funext hpr
  have heval (y : Euc[d]) : (gradient (p : Euc[d] → ℝ) y).ofLp l =
      MvPolynomial.eval 0 (MvPolynomial.pderiv l r) := by
    have hfd := (differentiableAt_and_fderiv_single_mvPoly r l y).2
    rw [← hfun] at hfd
    have hg : (gradient (p : Euc[d] → ℝ) y).ofLp l =
        fderiv ℝ (p : Euc[d] → ℝ) y (EuclideanSpace.single l 1) := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul]
      simp only [conj_trivial]
    rw [hg, hfd, hC, MvPolynomial.eval_C, MvPolynomial.eval_C]
  rw [heval x, heval 0]

/-- On every `T ∈ mesh`, `TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh v_h).1` equals the
constant vector `gradient (localPolyRep hT v_h.1.toSubmoduleLM) 0` a.e. on `T.closedInterior`. -/
theorem gradient_conformingP1ToW1p0_ae_on_closedInterior [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (v_h : ConformingP1Space hmesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    (TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh v_h).1 : Euc[d] → Euc[d])
      =ᵐ[volume.restrict T.closedInterior]
      fun _ ↦ gradient (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM v_h.1) : Euc[d] → ℝ) 0 := by
  rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hmesh.interior_subset hT)
      (gradient_conformingP1ToW1p0_ae hmesh v_h),
    (ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (.of_forall fun x hx ↦ hmesh.toConformingMesh.piecewiseGrad_eq_of_mem_interior hT
        (FiniteElement.ConformingFE.toSubmoduleLM v_h.1) hx)] with x hx1 hx2
  exact hx1.trans (hx2.trans (gradient_polyFunSubmodule_one_eq_const _ x))

/-- Local affine `P^1` nodal interpolant `∑ i, g (T.points i) • barycentricCoord T i` on `T`. -/
def localLagrangeP1 (T : MeshSimplex[d]) (g : Euc[d] → ℝ) : Euc[d] →ᵃ[ℝ] ℝ :=
  ∑ i : Fin (d + 1), g (T.points i) • FiniteElement.barycentricCoord T i
theorem localLagrangeP1_def (T : MeshSimplex[d]) (g : Euc[d] → ℝ) :
    localLagrangeP1 T g =
      ∑ i : Fin (d + 1), g (T.points i) • FiniteElement.barycentricCoord T i := rfl
@[simp, grind =] theorem localLagrangeP1_apply (T : MeshSimplex[d]) (g : Euc[d] → ℝ)
    (x : Euc[d]) : localLagrangeP1 T g x =
      ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T i x * g (T.points i) := by
  rw [localLagrangeP1_def]
  suffices ∀ s : Finset (Fin (d + 1)),
      (∑ i ∈ s, g (T.points i) • FiniteElement.barycentricCoord T i) x =
        ∑ i ∈ s, FiniteElement.barycentricCoord T i x * g (T.points i) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, mul_comm]
@[grind =] theorem localLagrangeP1_vertex (T : MeshSimplex[d]) (g : Euc[d] → ℝ)
    (j : Fin (d + 1)) : localLagrangeP1 T g (T.points j) = g (T.points j) := by
  rw [localLagrangeP1_apply]; simp [FiniteElement.barycentricCoord_apply_vertex]

private lemma affineMap_mem_polyFunSubmodule_one (A : Euc[d] →ᵃ[ℝ] ℝ) :
    (A : Euc[d] → ℝ) ∈ Module.polyFunSubmodule Euc[d] 1 := by
  have hconst : (fun _ : Euc[d] ↦ A 0) ∈ Module.polyFunSubmodule Euc[d] 1 :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.C (A 0), by simp [MvPolynomial.mem_restrictTotalDegree], fun _ ↦ by simp⟩
  have hcoord (c : Fin d) : (fun x : Euc[d] ↦ x.ofLp c) ∈ Module.polyFunSubmodule Euc[d] 1 :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.X c,
      by simp [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X], fun _ ↦ by simp⟩
  have hfun : (A : Euc[d] → ℝ) =
      (∑ c : Fin d, A.linear (EuclideanSpace.single c 1) • fun x : Euc[d] ↦ x.ofLp c) +
        fun _ : Euc[d] ↦ A 0 := by
    ext x; have hm := A.map_vadd 0 (∑ c : Fin d, x.ofLp c • EuclideanSpace.single c (1 : ℝ))
    have hx : x = (∑ c : Fin d, x.ofLp c • EuclideanSpace.single c (1 : ℝ)) +ᵥ (0 : Euc[d]) := by
      ext i
      simp [vadd_eq_add, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
    rw [← hx] at hm; rw [hm, vadd_eq_add, map_sum]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_smul, smul_eq_mul, mul_comm]
  rw [hfun]; exact Submodule.add_mem _
    (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (hcoord c)) hconst

private lemma gradient_affineMap_eq_affineGrad (A : Euc[d] →ᵃ[ℝ] ℝ) (x : Euc[d]) :
    gradient (A : Euc[d] → ℝ) x = FiniteElement.affineGrad A := by
  refine HasGradientAt.gradient (hasGradientAt_iff_tendsto.mpr ?_)
  have hzero : (fun x' ↦ ‖x' - x‖⁻¹ * ‖A x' - A x - ⟪FiniteElement.affineGrad A, x' - x⟫‖) =
      fun _ ↦ (0 : ℝ) := by
    ext x'; rw [FiniteElement.inner_affineGrad_sub, sub_self, norm_zero, mul_zero]
  rw [hzero]; exact tendsto_const_nhds

/-- **Face-to-face barycentric nodal agreement**: for any `g : ℝ^d → ℝ` and `T₁, T₂ ∈ mesh`,
local `P^1` nodal interpolants agree on `T₁.closedInterior ∩ T₂.closedInterior`. -/
theorem sum_barycentricCoord_mul_eq (hmesh : IsConformingSimplicialMesh Ω mesh) (g : Euc[d] → ℝ)
    {T₁ : MeshSimplex[d]} (hT₁ : T₁ ∈ mesh) {T₂ : MeshSimplex[d]} (hT₂ : T₂ ∈ mesh)
    {x : Euc[d]} (hx : x ∈ T₁.closedInterior ∩ T₂.closedInterior) :
    ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T₁ i x * g (T₁.points i) =
      ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T₂ i x * g (T₂.points i) := by
  rw [← localLagrangeP1_apply, ← localLagrangeP1_apply]
  let E : Set Euc[d] := {y | localLagrangeP1 T₁ g y = localLagrangeP1 T₂ g y}
  have hconv : Convex ℝ E := fun y hy z hz a b _ _ hab ↦ by
    change localLagrangeP1 T₁ g (a • y + b • z) = localLagrangeP1 T₂ g (a • y + b • z)
    have hline : a • y + b • z = AffineMap.lineMap z y a := by
      rw [AffineMap.lineMap_apply_module, show b = 1 - a by linarith]; module
    rw [hline, (localLagrangeP1 T₁ g).apply_lineMap, (localLagrangeP1 T₂ g).apply_lineMap, hy, hz]
  have hsub : Set.range T₁.points ∩ Set.range T₂.points ⊆ E := by
    rintro p ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩; change localLagrangeP1 T₁ g p = localLagrangeP1 T₂ g p
    exact (by rw [← hi₁, localLagrangeP1_vertex] : localLagrangeP1 T₁ g p = g p).trans
      (by rw [← hi₂, localLagrangeP1_vertex] : localLagrangeP1 T₂ g p = g p).symm
  exact convexHull_min hsub hconv (hmesh.inter_closedInterior_subset hT₁ hT₂ hx)

/-- Global nodal `P^1` Lagrange interpolant `Π_h g : ℝ^d → ℝ` agreeing with
`∑ i, barycentricCoord T i x * g (T.points i)` on every `T ∈ mesh` and `0` outside `closure Ω`. -/
def globalLagrangeP1Fun (hmesh : IsConformingSimplicialMesh Ω mesh) (g : Euc[d] → ℝ)
    (x : Euc[d]) : ℝ :=
  have _ : Decidable (x ∈ closure Ω) := Classical.dec _
  if hx : x ∈ closure Ω then
    localLagrangeP1 (mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)).choose g x
  else 0
/-- Elementwise barycentric evaluation of `globalLagrangeP1Fun hmesh g` on `T.closedInterior`. -/
theorem globalLagrangeP1Fun_apply_of_mem_closedInterior
    (hmesh : IsConformingSimplicialMesh Ω mesh) (g : Euc[d] → ℝ) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) {x : Euc[d]} (hx : x ∈ T.closedInterior) :
    globalLagrangeP1Fun hmesh g x =
      ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T i x * g (T.points i) := by
  unfold globalLagrangeP1Fun; split_ifs with hxcl
  · obtain ⟨hS, hxS⟩ := (mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hxcl)).choose_spec
    rw [localLagrangeP1_apply]; exact sum_barycentricCoord_mul_eq hmesh g hS hT ⟨hxS, hx⟩
  · exact absurd (hmesh.closedInterior_subset_closure hT hx) hxcl
/-- Outside `closure Ω`, `globalLagrangeP1Fun hmesh g` vanishes identically. -/
theorem globalLagrangeP1Fun_eq_zero_of_notMem_closure (hmesh : IsConformingSimplicialMesh Ω mesh)
    (g : Euc[d] → ℝ) {x : Euc[d]} (hx : x ∉ closure Ω) :
    globalLagrangeP1Fun hmesh g x = 0 := by unfold globalLagrangeP1Fun; split_ifs; rfl
private lemma continuousOn_biUnion_isClosed {ι α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (s : Finset ι) {t : ι → Set α} (ht : ∀ i ∈ s, IsClosed (t i))
    {f : α → β} (hf : ∀ i ∈ s, ContinuousOn f (t i)) : ContinuousOn f (⋃ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have ht2 : ∀ i ∈ s, IsClosed (t i) := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    exact ContinuousOn.union_of_isClosed (hf a (Finset.mem_insert_self a s))
      (ih ht2 fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (ht a (Finset.mem_insert_self a s))
      (s.finite_toSet.isClosed_biUnion ht2)
/-- `globalLagrangeP1Fun hmesh g` belongs to `FiniteElement.lagrangeSimplexSubmodule Ω mesh 1`. -/
theorem globalLagrangeP1Fun_mem_lagrangeSimplexSubmodule
    (hmesh : IsConformingSimplicialMesh Ω mesh) (g : Euc[d] → ℝ) :
    globalLagrangeP1Fun hmesh g ∈ FiniteElement.lagrangeSimplexSubmodule Ω mesh 1 := by
  have heqOn : ∀ T ∈ mesh, EqOn (globalLagrangeP1Fun hmesh g)
      (localLagrangeP1 T g : Euc[d] → ℝ) T.closedInterior := fun T hT x hx ↦ by
    rw [globalLagrangeP1Fun_apply_of_mem_closedInterior hmesh g hT hx, localLagrangeP1_apply]
  refine ⟨?_, fun T hT ↦ ⟨localLagrangeP1 T g,
    affineMap_mem_polyFunSubmodule_one (localLagrangeP1 T g), heqOn T hT⟩⟩
  rw [← hmesh.iUnion_closedInterior]
  exact continuousOn_biUnion_isClosed mesh (fun T _ ↦ FiniteElement.isClosed_closedInterior T)
    fun T hT ↦
      (localLagrangeP1 T g).continuous_of_finiteDimensional.continuousOn.congr (heqOn T hT)

/-- Bundled linear global nodal `P^1` interpolation operator `Π_h` into
`FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1`. -/
def globalLagrangeP1FE (hmesh : IsConformingSimplicialMesh Ω mesh) :
    (Euc[d] → ℝ) →ₗ[ℝ] FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1 where
  toFun g := ⟨globalLagrangeP1Fun hmesh g,
    globalLagrangeP1Fun_mem_lagrangeSimplexSubmodule hmesh g,
    fun _ hx ↦ globalLagrangeP1Fun_eq_zero_of_notMem_closure hmesh g hx⟩
  map_add' g₁ g₂ := FiniteElement.ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
    change globalLagrangeP1Fun hmesh (g₁ + g₂) x =
      globalLagrangeP1Fun hmesh g₁ x + globalLagrangeP1Fun hmesh g₂ x
    rw [globalLagrangeP1Fun_apply_of_mem_closedInterior hmesh (g₁ + g₂) hT hxT,
      globalLagrangeP1Fun_apply_of_mem_closedInterior hmesh g₁ hT hxT,
      globalLagrangeP1Fun_apply_of_mem_closedInterior hmesh g₂ hT hxT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]
  map_smul' c g := FiniteElement.ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ by
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
    change globalLagrangeP1Fun hmesh (c • g) x = c * globalLagrangeP1Fun hmesh g x
    rw [globalLagrangeP1Fun_apply_of_mem_closedInterior hmesh (c • g) hT hxT,
      globalLagrangeP1Fun_apply_of_mem_closedInterior hmesh g hT hxT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
@[grind =] theorem globalLagrangeP1FE_apply (hmesh : IsConformingSimplicialMesh Ω mesh)
    (g : Euc[d] → ℝ) (x : Euc[d]) :
    globalLagrangeP1FE hmesh g x = globalLagrangeP1Fun hmesh g x := rfl
/-- Elementwise barycentric evaluation of `globalLagrangeP1FE hmesh g` on `T.closedInterior`. -/
theorem globalLagrangeP1FE_apply_of_mem_closedInterior
    (hmesh : IsConformingSimplicialMesh Ω mesh) (g : Euc[d] → ℝ) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) {x : Euc[d]} (hx : x ∈ T.closedInterior) :
    globalLagrangeP1FE hmesh g x =
      ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T i x * g (T.points i) :=
  globalLagrangeP1Fun_apply_of_mem_closedInterior hmesh g hT hx
/-- Exact nodal interpolation `(Π_h g)(T.points i) = g (T.points i)` at every mesh vertex. -/
@[simp, grind =] theorem globalLagrangeP1FE_vertex (hmesh : IsConformingSimplicialMesh Ω mesh)
    (g : Euc[d] → ℝ) {T : MeshSimplex[d]} (hT : T ∈ mesh) (i : Fin (d + 1)) :
    globalLagrangeP1FE hmesh g (T.points i) = g (T.points i) := by
  rw [globalLagrangeP1FE_apply_of_mem_closedInterior hmesh g hT (vertex_mem_closedInterior T i),
    ← localLagrangeP1_apply, localLagrangeP1_vertex]

/-- Piecewise gradient formula for `globalLagrangeP1FE hmesh g` on `T.closedInterior`. -/
theorem grad_globalLagrangeP1FE_ae_on_closedInterior [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (g : Euc[d] → ℝ) {T : MeshSimplex[d]}
    (hT : T ∈ mesh) :
    (globalLagrangeP1FE hmesh g).grad =ᵐ[volume.restrict T.closedInterior]
      fun _ ↦ ∑ i : Fin (d + 1),
        g (T.points i) • FiniteElement.affineGrad (FiniteElement.barycentricCoord T i) := by
  have hrep : FiniteElement.localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM (globalLagrangeP1FE hmesh g)) =
      ⟨localLagrangeP1 T g, affineMap_mem_polyFunSubmodule_one (localLagrangeP1 T g)⟩ :=
    FiniteElement.localPolyRep_eq_of_eqOn hT fun x hx ↦ by
      change globalLagrangeP1FE hmesh g x = localLagrangeP1 T g x
      rw [globalLagrangeP1FE_apply_of_mem_closedInterior hmesh g hT hx, localLagrangeP1_apply]
  filter_upwards [hmesh.toConformingMesh.piecewiseGrad_ae_eq_on_closedInterior hT
    (FiniteElement.ConformingFE.toSubmoduleLM (globalLagrangeP1FE hmesh g))] with x hx
  change FiniteElement.piecewiseGrad
    (FiniteElement.ConformingFE.toSubmoduleLM (globalLagrangeP1FE hmesh g)) x = _
  rw [hx, hrep]; change gradient (localLagrangeP1 T g : Euc[d] → ℝ) x = _
  rw [gradient_affineMap_eq_affineGrad, localLagrangeP1_def, FiniteElement.affineGrad_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ FiniteElement.affineGrad_smul _ _

/-- Whenever `g = 0` on `frontier Ω`, `globalLagrangeP1FE hmesh g ∈ ConformingP1Space hmesh`. -/
theorem globalLagrangeP1FE_mem_conformingP1Space (hmesh : IsConformingSimplicialMesh Ω mesh)
    {g : Euc[d] → ℝ} (hg : ∀ x ∈ frontier Ω, g x = 0) :
    globalLagrangeP1FE hmesh g ∈ ConformingP1Space hmesh := fun b hb x hx ↦ by
  obtain ⟨hT, hsub⟩ := FiniteElement.mem_boundaryMeshFacets_iff.mp hb
  obtain ⟨hxT, hbi⟩ := FiniteElement.mem_simplexFace_iff.mp hx
  rw [globalLagrangeP1FE_apply_of_mem_closedInterior hmesh g hT hxT]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hji : j = b.2
  · subst hji; rw [hbi, zero_mul]
  · have hv_face : b.1.points j ∈ FiniteElement.simplexFace b.1 b.2 :=
      FiniteElement.mem_simplexFace_iff.mpr ⟨vertex_mem_closedInterior b.1 j, by
        rw [FiniteElement.barycentricCoord_apply_vertex]
        split_ifs with h
        · exact absurd h.symm hji
        · rfl⟩
    rw [hg (b.1.points j) (hsub hv_face), mul_zero]
/-- Canonical homogeneous-Dirichlet `P^1` interpolant `Π_h g ∈ V_h^0` for `g = 0` on `∂Ω`. -/
def globalLagrangeP1Zero (hmesh : IsConformingSimplicialMesh Ω mesh) (g : Euc[d] → ℝ)
    (hg : ∀ x ∈ frontier Ω, g x = 0) : ConformingP1Space hmesh :=
  ⟨globalLagrangeP1FE hmesh g, globalLagrangeP1FE_mem_conformingP1Space hmesh hg⟩
@[simp, grind =] theorem coe_globalLagrangeP1Zero (hmesh : IsConformingSimplicialMesh Ω mesh)
    (g : Euc[d] → ℝ) (hg : ∀ x ∈ frontier Ω, g x = 0) :
    (globalLagrangeP1Zero hmesh g hg :
      FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1) =
      globalLagrangeP1FE hmesh g := rfl
end NodalLagrangeP1

/-! ### 4. Weak Poisson Problem and Global `W^{2,∞}(Ω) ∩ H^1_0(Ω)` Lipschitz Representative -/

section WeakPoissonAndLipschitzRep
/-- Weak homogeneous-Dirichlet Poisson equation `\eqref{eq:weak}` on an open domain `Ω ⊆ ℝ^d`:
`∫_Ω ⟪∇u₀, ∇v⟫ = ∫_Ω f * v` for all `v ∈ H^1_0(Ω)`. -/
def IsWeakPoissonSolution {d : ℕ} (Ω : TopologicalSpace.Opens Euc[d])
    (f : Lp ℝ 2 (volume.restrict (Ω : Set Euc[d])))
    (u₀ : TauCeti.w1p0Submodule volume Ω 2) : Prop :=
  ∀ v : TauCeti.w1p0Submodule volume Ω 2,
    ∫ x in (Ω : Set Euc[d]), ⟪TauCeti.W1p.gradient u₀.1 x, TauCeti.W1p.gradient v.1 x⟫ =
    ∫ x in (Ω : Set Euc[d]), (f : Euc[d] → ℝ) x * TauCeti.W1p.value v.1 x
theorem isWeakPoissonSolution_def {d : ℕ} (Ω : TopologicalSpace.Opens Euc[d])
    (f : Lp ℝ 2 (volume.restrict (Ω : Set Euc[d])))
    (u₀ : TauCeti.w1p0Submodule volume Ω 2) :
    IsWeakPoissonSolution Ω f u₀ = ∀ v : TauCeti.w1p0Submodule volume Ω 2,
      ∫ x in (Ω : Set Euc[d]), ⟪TauCeti.W1p.gradient u₀.1 x, TauCeti.W1p.gradient v.1 x⟫ =
      ∫ x in (Ω : Set Euc[d]), (f : Euc[d] → ℝ) x * TauCeti.W1p.value v.1 x := rfl

section AbstractPoisson
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {U : Opens E}
private def poissonGradForm (mu : Measure E) [mu.IsAddHaarMeasure] (U : Opens E) :
    TauCeti.W1p0 mu U 2 →L[ℝ] TauCeti.W1p0 mu U 2 →L[ℝ] ℝ :=
  let gL := TauCeti.W1p.gradientL.comp (TauCeti.W1p0 mu U 2).subtypeL
  ((ContinuousLinearMap.compL ℝ (TauCeti.W1p0 mu U 2)
    (Lp E 2 (mu.restrict U)) ℝ).flip gL).comp ((innerSL ℝ).comp gL)
private def poissonForcing (f : Lp ℝ 2 (mu.restrict U)) : StrongDual ℝ (TauCeti.W1p0 mu U 2) :=
  (innerSL ℝ f).comp (TauCeti.W1p.valueL.comp (TauCeti.W1p0 mu U 2).subtypeL)

private lemma existsUnique_weakPoisson_of_poincare {C : ℝ}
    (hpoinc : ∀ u : TauCeti.W1p0 mu U 2, ‖TauCeti.W1p.value u.1‖ ≤ C * ‖TauCeti.W1p.gradient u.1‖)
    (f : Lp ℝ 2 (mu.restrict U)) :
    ∃! u₀ : TauCeti.w1p0Submodule mu U 2, ∀ v : TauCeti.w1p0Submodule mu U 2,
      ∫ x in (U : Set E), ⟪TauCeti.W1p.gradient u₀.1 x, TauCeti.W1p.gradient v.1 x⟫ ∂mu =
      ∫ x in (U : Set E), (f : E → ℝ) x * TauCeti.W1p.value v.1 x ∂mu := by
  have hB (u v : TauCeti.W1p0 mu U 2) :
      poissonGradForm mu U u v = ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient v.1⟫ := by
    simp [poissonGradForm]
  have hℓ (v : TauCeti.W1p0 mu U 2) : poissonForcing f v = ⟪f, TauCeti.W1p.value v.1⟫ := by
    simp [poissonForcing]
  have hpos : 0 < C ^ 2 + 1 := by positivity
  have hcoer : IsCoercive (poissonGradForm mu U) := ⟨(C ^ 2 + 1)⁻¹, by positivity, fun u ↦ by
    have hpsq : ‖TauCeti.W1p.value u.1‖ ^ 2 ≤ C ^ 2 * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpoinc u) 2
    have hnsq : ‖u‖ ^ 2 ≤ (C ^ 2 + 1) * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
      rw [show ‖u‖ = ‖u.1‖ from rfl,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1, add_one_mul]
      exact add_le_add hpsq le_rfl
    calc (C ^ 2 + 1)⁻¹ * ‖u‖ * ‖u‖ = (C ^ 2 + 1)⁻¹ * ‖u‖ ^ 2 := by ring
      _ ≤ (C ^ 2 + 1)⁻¹ * ((C ^ 2 + 1) * ‖TauCeti.W1p.gradient u.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnsq (inv_nonneg.mpr hpos.le)
      _ = poissonGradForm mu U u u := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hB u u, real_inner_self_eq_norm_sq]⟩
  have heq (u₀ : TauCeti.W1p0 mu U 2) :
      (∀ v : TauCeti.W1p0 mu U 2, poissonGradForm mu U u₀ v = poissonForcing f v) ↔
        ∀ v : TauCeti.w1p0Submodule mu U 2,
          ∫ x in (U : Set E), ⟪TauCeti.W1p.gradient u₀.1 x, TauCeti.W1p.gradient v.1 x⟫ ∂mu =
          ∫ x in (U : Set E), (f : E → ℝ) x * TauCeti.W1p.value v.1 x ∂mu :=
    ⟨fun h v ↦ by
        have hv := h ⟨v.1, v.2⟩
        rw [hB, L2.inner_def, hℓ, L2.inner_def] at hv
        exact hv.trans (integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])),
      fun h v ↦ by
        rw [hB, L2.inner_def, hℓ, L2.inner_def]
        exact (h ⟨v.1, v.2⟩).trans (integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm]))⟩
  obtain ⟨u₀, hu₀, huniq⟩ := hcoer.existsUnique_forall_eq (poissonForcing f)
  exact ⟨⟨u₀.1, u₀.2⟩, (heq u₀).mp hu₀, fun w hw ↦
    Subtype.ext (congrArg Subtype.val (huniq ⟨w.1, w.2⟩ ((heq ⟨w.1, w.2⟩).mpr hw)))⟩
end AbstractPoisson

/-- Lax–Milgram existence and uniqueness of the weak homogeneous-Dirichlet Poisson solution on any
bounded open domain `Ω ⊆ ℝ^d` (`d ≥ 1`) for `f ∈ L^2(Ω)`. -/
theorem existsUnique_weakPoissonSolution {d : ℕ} [hd : NeZero d]
    (Ω : TopologicalSpace.Opens Euc[d]) (hΩ : Bornology.IsBounded (Ω : Set Euc[d]))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set Euc[d]))) :
    ∃! u₀ : TauCeti.w1p0Submodule volume Ω 2, IsWeakPoissonSolution Ω f u₀ := by
  cases d with
  | zero => exact absurd rfl hd.out
  | succ n =>
    obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : Euc[n + 1])
    exact existsUnique_weakPoisson_of_poincare
      (fun u ↦ TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR₀ u.2) f

/-- Testing a weak Poisson solution `u₀` against any `v_h ∈ ConformingP1Space hmesh`. -/
theorem IsWeakPoissonSolution.integral_inner_gradient_conformingP1 {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {hmesh : IsConformingSimplicialMesh Ω mesh}
    {f : Lp ℝ 2 (volume.restrict (hmesh.openDomain : Set Euc[d]))}
    {u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2}
    (hu₀ : IsWeakPoissonSolution hmesh.openDomain f u₀) (v_h : ConformingP1Space hmesh) :
    ∫ x in Ω, ⟪TauCeti.W1p.gradient u₀.1 x, v_h.1.grad x⟫ =
      ∫ x in Ω, (f : Euc[d] → ℝ) x * v_h.1 x := by
  have h1 : (∫ x in Ω, ⟪TauCeti.W1p.gradient u₀.1 x,
      TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh v_h).1 x⟫) =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient u₀.1 x, v_h.1.grad x⟫ :=
    integral_congr_ae <| (gradient_conformingP1ToW1p0_ae hmesh v_h).mono fun _ hx ↦ by
      dsimp only; rw [hx]
  have h2 : (∫ x in Ω, (f : Euc[d] → ℝ) x *
      TauCeti.W1p.value (conformingP1ToW1p0 hmesh v_h).1 x) =
      ∫ x in Ω, (f : Euc[d] → ℝ) x * v_h.1 x :=
    integral_congr_ae <| (value_conformingP1ToW1p0_ae hmesh v_h).mono fun _ hx ↦ by
      dsimp only; rw [hx]
  exact h1.symm.trans ((hu₀ (conformingP1ToW1p0 hmesh v_h)).trans h2)

section GlobalLipschitzLift
variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
  (hmesh : IsConformingSimplicialMesh Ω mesh)
  (u : TauCeti.Wkp volume hmesh.openDomain ∞ 2)
  (u₀ : TauCeti.w1p0Submodule volume hmesh.openDomain 2)
  (hu : (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1)

/-- Zero-extended `W^{1,∞}(ℝ^d)` lift of `u ∈ W^{2,∞}(Ω)` agreeing a.e. on `Ω` with
`u₀ ∈ H^1_0(Ω)`. -/
def globalW1InfExt : TauCeti.W1p (volume : Measure Euc[d]) (⊤ : Opens Euc[d]) ∞ :=
  let u₁ := TauCeti.Wkp.firstOrder 1 u
  let topSet : Set Euc[d] := ((⊤ : Opens Euc[d]) : Set Euc[d])
  let valTop : Lp ℝ ∞ ((volume : Measure Euc[d]).restrict topSet) :=
    TauCeti.extendByZeroLpₗᵢ ℝ volume hmesh.isOpen.measurableSet.nullMeasurableSet
      (Set.subset_univ Ω) (TauCeti.W1p.value u₁)
  let gradTop : Lp Euc[d] ∞ ((volume : Measure Euc[d]).restrict topSet) :=
    TauCeti.extendByZeroLpₗᵢ ℝ volume hmesh.isOpen.measurableSet.nullMeasurableSet
      (Set.subset_univ Ω) (TauCeti.W1p.gradient u₁)
  TauCeti.W1p.mk valTop gradTop <| by
    have hval_ae : (TauCeti.W1p.value u₁ : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
        TauCeti.W1p.value u₀.1 := by simpa [u₁, TauCeti.Wkp.value_firstOrder] using hu
    have hgrad_ae : (TauCeti.W1p.gradient u₁ : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
        TauCeti.W1p.gradient u₀.1 :=
      (((TauCeti.W1p.hasWeakFDerivOn u₁).congr_ae hval_ae).ae_eq
        (TauCeti.W1p.hasWeakFDerivOn u₀.1)).mono fun _ hx ↦
          (InnerProductSpace.toDual ℝ Euc[d]).injective hx
    have hind := TauCeti.W1p0.hasWeakFDerivOn_indicator (le_top : hmesh.openDomain ≤ ⊤) u₀
    have hval_top : (Ω.indicator (TauCeti.W1p.value u₀.1 : Euc[d] → ℝ))
        =ᵐ[(volume : Measure Euc[d]).restrict topSet] valTop := by
      filter_upwards [ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq
          hmesh.isOpen.measurableSet).mp hval_ae.symm),
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmesh.isOpen.measurableSet.nullMeasurableSet
          (Set.subset_univ Ω) (TauCeti.W1p.value u₁)] with x hx1 hx2
      exact hx1.trans hx2.symm
    have hgrad_top : (fun x ↦ innerSL ℝ
        (Ω.indicator (TauCeti.W1p.gradient u₀.1 : Euc[d] → Euc[d]) x))
        =ᵐ[(volume : Measure Euc[d]).restrict topSet] fun x ↦ innerSL ℝ (gradTop x) := by
      filter_upwards [ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq
          hmesh.isOpen.measurableSet).mp hgrad_ae.symm),
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hmesh.isOpen.measurableSet.nullMeasurableSet
          (Set.subset_univ Ω) (TauCeti.W1p.gradient u₁)] with x hx1 hx2
      congr 1; exact hx1.trans hx2.symm
    exact (hind.congr_ae hval_top).congr_ae_deriv hgrad_top
/-- Isometric gradient norm identity for `globalW1InfExt`. -/
theorem norm_gradient_globalW1InfExt :
    ‖TauCeti.W1p.gradient (globalW1InfExt hmesh u u₀ hu)‖ =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖ := by
  rw [globalW1InfExt, TauCeti.W1p.gradient_mk]; exact LinearIsometry.norm_map _ _
/-- Global Lipschitz representative on `ℝ^d` of `u ∈ W^{2,∞}(Ω) ∩ H^1_0(Ω)`, defined as the
precise representative of `globalW1InfExt hmesh u u₀ hu`. -/
def globalLipschitzRep : Euc[d] → ℝ :=
  TauCeti.MeasureTheory.preciseRepresentative volume
    (TauCeti.W1p.value (globalW1InfExt hmesh u u₀ hu))
theorem globalLipschitzRep_def :
    globalLipschitzRep hmesh u u₀ hu =
      TauCeti.MeasureTheory.preciseRepresentative volume
        (TauCeti.W1p.value (globalW1InfExt hmesh u u₀ hu)) := rfl
/-- Global Lipschitz bound `LipschitzWith ‖∇u‖_{L^∞(Ω)} (globalLipschitzRep hmesh u u₀ hu)`. -/
theorem lipschitzWith_globalLipschitzRep :
    LipschitzWith ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖₊
      (globalLipschitzRep hmesh u u₀ hu) := by
  have hnn : ‖TauCeti.W1p.gradient (globalW1InfExt hmesh u u₀ hu)‖₊ =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)‖₊ :=
    Subtype.ext (norm_gradient_globalW1InfExt hmesh u u₀ hu)
  rw [globalLipschitzRep_def, ← hnn]
  exact TauCeti.W1p.lipschitzWith_preciseRepresentative (globalW1InfExt hmesh u u₀ hu)
/-- Global continuity of `globalLipschitzRep hmesh u u₀ hu` on `ℝ^d`. -/
theorem continuous_globalLipschitzRep : Continuous (globalLipschitzRep hmesh u u₀ hu) :=
  (lipschitzWith_globalLipschitzRep hmesh u u₀ hu).continuous

/-- Almost-everywhere agreement of `globalLipschitzRep hmesh u u₀ hu` on `Ω` with both
`TauCeti.Wkp.value 2 u` and `TauCeti.W1p.value u₀.1`. -/
theorem globalLipschitzRep_ae_eq :
    (globalLipschitzRep hmesh u u₀ hu =ᵐ[volume.restrict Ω] TauCeti.Wkp.value 2 u) ∧
      (globalLipschitzRep hmesh u u₀ hu =ᵐ[volume.restrict Ω] TauCeti.W1p.value u₀.1) := by
  have hprec := TauCeti.W1p.ae_eq_preciseRepresentative (globalW1InfExt hmesh u u₀ hu)
  simp only [Opens.coe_top, Measure.restrict_univ] at hprec
  have hmk : TauCeti.W1p.value (globalW1InfExt hmesh u u₀ hu) =
      TauCeti.extendByZeroLpₗᵢ ℝ volume hmesh.isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ Ω) (TauCeti.Wkp.value 2 u) := by
    simp [globalW1InfExt, TauCeti.W1p.value_mk]
  have h1 : globalLipschitzRep hmesh u u₀ hu =ᵐ[volume.restrict Ω] TauCeti.Wkp.value 2 u := by
    filter_upwards [ae_restrict_of_ae hprec.symm,
      TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ hmesh.isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ Ω) (TauCeti.Wkp.value 2 u)] with y hy1 hy2
    exact hy1.trans (by rw [hmk]; exact hy2)
  exact ⟨h1, h1.trans hu⟩

/-- Identical vanishing of `globalLipschitzRep hmesh u u₀ hu` outside `Ω` (`∀ x ∉ Ω, ... = 0`). -/
theorem globalLipschitzRep_eq_zero_of_notMem {x : Euc[d]} (hx : x ∉ Ω) :
    globalLipschitzRep hmesh u u₀ hu x = 0 := by
  let g := globalLipschitzRep hmesh u u₀ hu
  have hprec := TauCeti.W1p.ae_eq_preciseRepresentative (globalW1InfExt hmesh u u₀ hu)
  simp only [Opens.coe_top, Measure.restrict_univ] at hprec
  have hoff := (ae_restrict_iff' MeasurableSet.univ).mp <|
    TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ hmesh.isOpen.measurableSet.nullMeasurableSet
      (Set.subset_univ Ω) (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u))
  have hae_compl : ∀ᵐ y ∂volume, y ∉ Ω → g y = 0 := by
    filter_upwards [hprec, hoff] with y hy1 hy2 hyΩ
    dsimp only [g, globalLipschitzRep]
    rw [← hy1, globalW1InfExt, TauCeti.W1p.value_mk]; exact hy2 (mem_univ y) hyΩ
  let U : Set Euc[d] := interior (Ωᶜ)
  have hae_U : EqOn g 0 U := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (hae_compl.mono fun _ hy hyU ↦ hy (interior_subset hyU))) isOpen_interior
    (continuous_globalLipschitzRep hmesh u u₀ hu).continuousOn continuousOn_const
  have hcl_eq : closure U = Ωᶜ := by
    dsimp only [U]; rw [interior_compl, closure_compl, hmesh.interior_closure]
  exact closure_minimal hae_U
    (isClosed_singleton.preimage (continuous_globalLipschitzRep hmesh u u₀ hu)) (hcl_eq.symm ▸ hx)
/-- Pointwise vanishing of `globalLipschitzRep hmesh u u₀ hu` on `frontier Ω`. -/
theorem globalLipschitzRep_eq_zero_on_frontier (x : Euc[d]) (hx : x ∈ frontier Ω) :
    globalLipschitzRep hmesh u u₀ hu x = 0 :=
  globalLipschitzRep_eq_zero_of_notMem hmesh u u₀ hu ((hmesh.isOpen.frontier_eq ▸ hx).2)
/-- Canonical global homogeneous-Dirichlet `P^1` Lagrange interpolant `Π_h u ∈ V_h^0` of
`u ∈ W^{2,∞}(Ω) ∩ H^1_0(Ω)`. -/
def nodalInterpP1Zero : ConformingP1Space hmesh :=
  globalLagrangeP1Zero hmesh (globalLipschitzRep hmesh u u₀ hu)
    (globalLipschitzRep_eq_zero_on_frontier hmesh u u₀ hu)
theorem nodalInterpP1Zero_def :
    nodalInterpP1Zero hmesh u u₀ hu =
      globalLagrangeP1Zero hmesh (globalLipschitzRep hmesh u u₀ hu)
        (globalLipschitzRep_eq_zero_on_frontier hmesh u u₀ hu) := rfl
/-- Barycentric formula for `nodalInterpP1Zero hmesh u u₀ hu` on `T.closedInterior`. -/
theorem nodalInterpP1Zero_apply_of_mem_closedInterior {T : MeshSimplex[d]} (hT : T ∈ mesh)
    {x : Euc[d]} (hx : x ∈ T.closedInterior) :
    (nodalInterpP1Zero hmesh u u₀ hu :
      FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1) x =
      ∑ i : Fin (d + 1), FiniteElement.barycentricCoord T i x *
        globalLipschitzRep hmesh u u₀ hu (T.points i) :=
  globalLagrangeP1FE_apply_of_mem_closedInterior hmesh _ hT hx
/-- Nodal evaluation `(Π_h u)(T.points i) = globalLipschitzRep hmesh u u₀ hu (T.points i)`. -/
@[simp, grind =] theorem nodalInterpP1Zero_vertex {T : MeshSimplex[d]} (hT : T ∈ mesh)
    (i : Fin (d + 1)) :
    (nodalInterpP1Zero hmesh u u₀ hu :
      FiniteElement.ConformingScalarFE hmesh.toConformingMesh 1) (T.points i) =
      globalLipschitzRep hmesh u u₀ hu (T.points i) :=
  globalLagrangeP1FE_vertex hmesh _ hT i
end GlobalLipschitzLift
end WeakPoissonAndLipschitzRep
end Papers.arxiv_2411_17564
end
