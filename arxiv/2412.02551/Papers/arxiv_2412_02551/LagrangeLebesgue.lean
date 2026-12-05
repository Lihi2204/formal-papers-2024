module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Order.Compact

/-!
# High-Order Simplicial Lagrange Interpolation and Lebesgue Quasi-Optimal $L^\infty$ Bounds

This module formalizes under standard Lean axioms the multivariate simplicial Lagrange
interpolation framework, reference-to-physical affine element charts, global broken-polynomial
vector and gradient interpolants, simplicial Lebesgue constants, best piecewise polynomial
$L^\infty$-approximation existence, and Lebesgue quasi-optimality error bounds for
`arXiv:2412.02551v1`.

## Main declarations

* `Papers.«arxiv-2412.02551».numInterpPoints`,
  `Papers.«arxiv-2412.02551».numInterpPoints_eq_div_factorial`,
  `Papers.«arxiv-2412.02551».finrank_polyFunSubmodule_eq_numInterpPoints`: polynomial count
  $N_p = \binom{k+d}{d} = \frac{(k+d)!}{k!\,d!}$ and dimension of `Module.polyFunSubmodule`.
* `Papers.«arxiv-2412.02551».IsUnisolventRefNodes`,
  `Papers.«arxiv-2412.02551».principalRefNodes`,
  `Papers.«arxiv-2412.02551».isUnisolventRefNodes_principalRefNodes`,
  `Papers.«arxiv-2412.02551».canonicalFinRefNodes`,
  `Papers.«arxiv-2412.02551».isUnisolventRefNodes_canonicalFinRefNodes`: unisolvent nodal families
  on the reference $d$-simplex and canonical principal-lattice realizations for all `(d, k)`.
* `Papers.«arxiv-2412.02551».lagrangeBasisPoly`, `Papers.«arxiv-2412.02551».refToPhysMap`,
  `Papers.«arxiv-2412.02551».physToRefMap`, `Papers.«arxiv-2412.02551».physInterpPoint`,
  `Papers.«arxiv-2412.02551».elemScalarInterp`, `Papers.«arxiv-2412.02551».elemVecInterp`,
  `Papers.«arxiv-2412.02551».meshVecInterp`, `Papers.«arxiv-2412.02551».gradOn`,
  `Papers.«arxiv-2412.02551».meshGradInterp`: dual multivariate Lagrange basis polynomials,
  affine simplex charts, local nodal interpolants, and global vector/gradient interpolants.
* `Papers.«arxiv-2412.02551».simplicialLebesgueConst`,
  `Papers.«arxiv-2412.02551».one_le_simplicialLebesgueConst`,
  `Papers.«arxiv-2412.02551».simplicialLebesgueConst_principal_degree_zero`,
  `Papers.«arxiv-2412.02551».simplicialLebesgueConst_principal_degree_one`: simplicial Lebesgue
  constant $\Lambda = \sup_{\boldsymbol{\xi} \in \widehat{K}} \sum_m |L_m(\boldsymbol{\xi})|$,
  compact attainment, lower bound $1 \le \Lambda$, and exact values $\Lambda = 1$ for $k = 0, 1$.
* `Papers.«arxiv-2412.02551».scalarLInfNorm`, `Papers.«arxiv-2412.02551».vecLInfNorm`,
  `Papers.«arxiv-2412.02551».IsBrokenVecPoly`,
  `Papers.«arxiv-2412.02551».IsBestPiecewiseVecPolyApprox`,
  `Papers.«arxiv-2412.02551».exists_isBestPiecewiseVecPolyApprox`,
  `Papers.«arxiv-2412.02551».scalarLInfNorm_sub_elemScalarInterp_le`,
  `Papers.«arxiv-2412.02551».vecLInfNorm_sub_elemVecInterp_le`,
  `Papers.«arxiv-2412.02551».vecLInfNorm_sub_meshVecInterp_le`,
  `Papers.«arxiv-2412.02551».vecLInfNorm_gradOn_sub_meshGradInterp_le`: broken polynomial best
  $L^\infty$-approximation existence, $(1 + \Lambda)$ Lebesgue error estimates, and $L^\infty$/$L^2$
  integrability of the interpolation error.

## Source correspondence

* `lipics-v2021-sample-article.tex`:
  * Subsection 3.3 (`\label{isotropic_theory_section}`, lines 536–611, `\label{element_map_fig}`,
    `\label{optimal_delaunay_remark}`):
    `numInterpPoints`, `numInterpPoints_eq_div_factorial`, `IsUnisolventRefNodes`,
    `principalRefNodes`, `canonicalFinRefNodes`, `lagrangeBasisPoly`, `refToPhysMap`,
    `physToRefMap`, `physInterpPoint`, `elemScalarInterp`, `elemVecInterp`, `meshVecInterp`,
    `gradOn`, `meshGradInterp`, `simplicialLebesgueConst`.
  * Appendix A.3 (`\label{functional_error_estimate_lemma_proof}`, lines 1039–1092,
    `\label{iso_error_one}`, `\label{iso_error_two}`, `\label{iso_error_three}`,
    `\label{iso_error_four}`, `\label{iso_error_five}`): `IsBrokenVecPoly`,
    `IsBestPiecewiseVecPolyApprox`, `exists_isBestPiecewiseVecPolyApprox`,
    `scalarLInfNorm_elemScalarInterp_triangle`, `scalarLInfNorm_sub_elemScalarInterp_poly_le`,
    `scalarLInfNorm_sub_elemScalarInterp_le`, `vecLInfNorm_sub_elemVecInterp_poly_le`,
    `vecLInfNorm_sub_elemVecInterp_le`, `vecLInfNorm_sub_meshVecInterp_le`,
    `vecLInfNorm_gradOn_sub_meshGradInterp_le`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02551

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

local notation "Euc" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Degree-`≤ k` Polynomial Count and Unisolvent Reference Simplicial Nodes -/

/-- Number of interpolation nodes $N_p = \binom{k + d}{d}$ for polynomials of total degree at most
`k` in `d` spatial dimensions. -/
def numInterpPoints (d k : ℕ) : ℕ := (k + d).choose d

/-- Definitional formula for `numInterpPoints`. -/
theorem numInterpPoints_def (d k : ℕ) : numInterpPoints d k = (k + d).choose d := rfl

/-- `numInterpPoints d k` is strictly positive for all `d, k : ℕ`. -/
theorem numInterpPoints_pos (d k : ℕ) : 0 < numInterpPoints d k :=
  Nat.choose_pos (Nat.le_add_left d k)

/-- Exact factorial product identity $N_p \cdot (k!\,d!) = (k + d)!$. -/
theorem numInterpPoints_mul_factorial (d k : ℕ) :
    numInterpPoints d k * (Nat.factorial k * Nat.factorial d) = Nat.factorial (k + d) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d k)
  rw [Nat.add_sub_cancel] at h
  linarith [show numInterpPoints d k * (Nat.factorial k * Nat.factorial d) =
    (k + d).choose d * Nat.factorial d * Nat.factorial k by rw [numInterpPoints_def]; ring]

/-- Explicit factorial ratio formula $N_p = \frac{(k + d)!}{k!\,d!}$ over `ℝ`. -/
theorem numInterpPoints_eq_div_factorial (d k : ℕ) :
    (numInterpPoints d k : ℝ) =
      (Nat.factorial (k + d) : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial d : ℝ)) := by
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))]
  exact_mod_cast numInterpPoints_mul_factorial d k

/-- The dimension of `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k` equals
`numInterpPoints d k`. -/
theorem finrank_polyFunSubmodule_eq_numInterpPoints (d k : ℕ) :
    Module.finrank ℝ (Module.polyFunSubmodule (Euc d) k) = numInterpPoints d k := by
  rw [Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin, numInterpPoints_def,
    add_comm d k, Nat.choose_symm_add]

/-- A finite family `ξ : ι → EuclideanSpace ℝ (Fin d)` is a **unisolvent reference simplicial node
family** of degree `k` if every node lies in `(FiniteElement.refSimplex d).closedInterior` and point
evaluation at `ξ` is unisolvent on `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
structure IsUnisolventRefNodes {d : ℕ} (k : ℕ) {ι : Type*} [Fintype ι] (ξ : ι → Euc d) : Prop where
  /-- Every reference node belongs to the closed reference `d`-simplex. -/
  mem_ref : ∀ j : ι, ξ j ∈ (FiniteElement.refSimplex d).closedInterior
  /-- Point evaluation at `ξ` is unisolvent on degree-`≤ k` polynomial functions. -/
  unisolvent : (Module.polyFunSubmodule (Euc d) k).IsUnisolvent
    (fun j : ι ↦ (LinearMap.proj (ξ j) : (Euc d → ℝ) →ₗ[ℝ] ℝ))

/-- Equivalence characterization of `IsUnisolventRefNodes`. -/
@[grind =]
theorem isUnisolventRefNodes_iff {d k : ℕ} {ι : Type*} [Fintype ι] {ξ : ι → Euc d} :
    IsUnisolventRefNodes k ξ ↔ (∀ j : ι, ξ j ∈ (FiniteElement.refSimplex d).closedInterior) ∧
      (Module.polyFunSubmodule (Euc d) k).IsUnisolvent
        (fun j : ι ↦ (LinearMap.proj (ξ j) : (Euc d → ℝ) →ₗ[ℝ] ℝ)) :=
  ⟨fun h ↦ ⟨h.mem_ref, h.unisolvent⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Any unisolvent reference node family of degree `k` has cardinality `numInterpPoints d k`. -/
theorem IsUnisolventRefNodes.card_eq_numInterpPoints {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) : Fintype.card ι = numInterpPoints d k :=
  hξ.unisolvent.finrank_eq.symm.trans (finrank_polyFunSubmodule_eq_numInterpPoints d k)

/-- The index type `ι` of any unisolvent reference node family is nonempty. -/
theorem IsUnisolventRefNodes.nonempty {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) : Nonempty ι :=
  Fintype.card_pos_iff.mp (hξ.card_eq_numInterpPoints.symm ▸ numInterpPoints_pos d k)

/-- Distinct indices in a unisolvent reference node family map to distinct points. -/
theorem IsUnisolventRefNodes.injective {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) : Function.Injective ξ := fun i j hij ↦ by
  by_contra hne
  have h1 : (hξ.unisolvent.nodalBasis i : Euc d → ℝ) (ξ i) = 1 :=
    hξ.unisolvent.apply_nodalBasis_self i
  have h0 : (hξ.unisolvent.nodalBasis i : Euc d → ℝ) (ξ j) = 0 :=
    hξ.unisolvent.apply_nodalBasis_of_ne hne
  rw [hij, h0] at h1
  exact zero_ne_one h1

/-- Reindexing a unisolvent reference node family along a bijection preserves unisolvency. -/
theorem IsUnisolventRefNodes.comp_equiv {d k : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (e : ι' ≃ ι) :
    IsUnisolventRefNodes k (ξ ∘ e) where
  mem_ref j := hξ.mem_ref (e j)
  unisolvent := by
    rw [Submodule.isUnisolvent_iff]
    have hcomp : ((Module.polyFunSubmodule (Euc d) k).nodalEvalMap
        (fun j : ι' ↦ (LinearMap.proj ((ξ ∘ e) j) : (Euc d → ℝ) →ₗ[ℝ] ℝ)) : _ → (ι' → ℝ)) =
        (LinearEquiv.funCongrLeft ℝ ℝ e) ∘ (Module.polyFunSubmodule (Euc d) k).nodalEvalMap
          (fun j : ι ↦ (LinearMap.proj (ξ j) : (Euc d → ℝ) →ₗ[ℝ] ℝ)) := by ext p j; rfl
    rw [hcomp]; exact (LinearEquiv.funCongrLeft ℝ ℝ e).bijective.comp hξ.unisolvent

/-- Principal simplicial lattice nodes on `FiniteElement.refSimplex d` of degree `k`. -/
noncomputable def principalRefNodes (d k : ℕ) : MvPolynomial.PrincipalLattice d k → Euc d :=
  (FiniteElement.refSimplex d).principalNode (k := k)

/-- Definitional formula for `principalRefNodes`. -/
theorem principalRefNodes_def (d k : ℕ) :
    principalRefNodes d k = (FiniteElement.refSimplex d).principalNode (k := k) := rfl

/-- Pointwise evaluation of `principalRefNodes`. -/
@[simp, grind =]
theorem principalRefNodes_apply (d k : ℕ) (α : MvPolynomial.PrincipalLattice d k) :
    principalRefNodes d k α = (FiniteElement.refSimplex d).principalNode α := rfl

/-- The principal simplicial lattice `principalRefNodes d k` is unisolvent for every `(d, k)`. -/
theorem isUnisolventRefNodes_principalRefNodes (d k : ℕ) :
    IsUnisolventRefNodes k (principalRefNodes d k) where
  mem_ref α := (FiniteElement.refSimplex d).principalNode_mem_closedInterior α
  unisolvent := (FiniteElement.refSimplex d).isUnisolvent_polyFunSubmodule_euclidean_principalNode k

/-- Canonical `Fin (numInterpPoints d k)`-indexed unisolvent reference node family obtained from
`principalRefNodes d k` via `Fintype.equivFinOfCardEq`. -/
noncomputable def canonicalFinRefNodes (d k : ℕ) : Fin (numInterpPoints d k) → Euc d :=
  principalRefNodes d k ∘
    (Fintype.equivFinOfCardEq
      (isUnisolventRefNodes_principalRefNodes d k).card_eq_numInterpPoints).symm

/-- Definitional formula for `canonicalFinRefNodes`. -/
theorem canonicalFinRefNodes_def (d k : ℕ) :
    canonicalFinRefNodes d k = principalRefNodes d k ∘
      (Fintype.equivFinOfCardEq
        (isUnisolventRefNodes_principalRefNodes d k).card_eq_numInterpPoints).symm := rfl

/-- `canonicalFinRefNodes d k` is unisolvent for every `d, k : ℕ`. -/
theorem isUnisolventRefNodes_canonicalFinRefNodes (d k : ℕ) :
    IsUnisolventRefNodes k (canonicalFinRefNodes d k) :=
  (isUnisolventRefNodes_principalRefNodes d k).comp_equiv _

/-! ### 2. Multivariate Lagrange Basis, Physical-Reference Map, and Nodal Interpolants -/

/-- Every constant scalar function belongs to `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`
for all `d, k : ℕ`. -/
theorem const_mem_polyFunSubmodule {d k : ℕ} (c : ℝ) :
    (fun _ : Euc d ↦ c) ∈ Module.polyFunSubmodule (Euc d) k := by
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C c, ?_, fun _ ↦ by simp⟩
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]; exact Nat.zero_le k

/-- Multivariate Lagrange cardinal basis polynomial $L_j$ on the reference simplex associated with
a unisolvent reference node family `hξ`. -/
noncomputable def lagrangeBasisPoly {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (j : ι) : Euc d → ℝ :=
  (hξ.unisolvent.nodalBasis j : Euc d → ℝ)

/-- Definitional formula for `lagrangeBasisPoly`. -/
theorem lagrangeBasisPoly_def {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (j : ι) :
    lagrangeBasisPoly hξ j = (hξ.unisolvent.nodalBasis j : Euc d → ℝ) := rfl

/-- `lagrangeBasisPoly hξ j` belongs to `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
theorem lagrangeBasisPoly_mem {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (j : ι) :
    lagrangeBasisPoly hξ j ∈ Module.polyFunSubmodule (Euc d) k :=
  (hξ.unisolvent.nodalBasis j).2

/-- Every Lagrange basis polynomial `lagrangeBasisPoly hξ j` is continuous. -/
theorem continuous_lagrangeBasisPoly {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (j : ι) :
    Continuous (lagrangeBasisPoly hξ j) :=
  (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    (lagrangeBasisPoly_mem hξ j)).1.continuous

/-- Diagonal Kronecker delta identity $L_j(\boldsymbol{\xi}_j) = 1$. -/
@[simp, grind =]
theorem lagrangeBasisPoly_self {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (j : ι) :
    lagrangeBasisPoly hξ j (ξ j) = 1 :=
  hξ.unisolvent.apply_nodalBasis_self j

/-- Off-diagonal Kronecker delta identity $L_j(\boldsymbol{\xi}_i) = 0$ for $i \ne j$. -/
theorem lagrangeBasisPoly_of_ne {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) {i j : ι} (hij : i ≠ j) :
    lagrangeBasisPoly hξ j (ξ i) = 0 :=
  hξ.unisolvent.apply_nodalBasis_of_ne hij.symm

/-- Lagrange basis expansion $p(\boldsymbol{\xi}) = \sum_j p(\boldsymbol{\xi}_j)
L_j(\boldsymbol{\xi})$ for `p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
theorem poly_eq_sum_lagrangeBasisPoly {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) {p : Euc d → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (Euc d) k) (x : Euc d) :
    p x = ∑ j : ι, p (ξ j) * lagrangeBasisPoly hξ j x := by
  simpa [Submodule.IsUnisolvent.nodalInterpolant_def, Finset.sum_apply, lagrangeBasisPoly_def]
    using congrFun (hξ.unisolvent.nodalInterpolant_of_mem hp).symm x

/-- Partition of unity $\sum_j L_j(\boldsymbol{\xi}) = 1$ for the multivariate Lagrange basis. -/
@[simp]
theorem sum_lagrangeBasisPoly {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (x : Euc d) :
    ∑ j : ι, lagrangeBasisPoly hξ j x = 1 := by
  simpa using (poly_eq_sum_lagrangeBasisPoly hξ (const_mem_polyFunSubmodule (k := k) 1) x).symm

/-- Invertible affine map $\boldsymbol{x}(\boldsymbol{\xi})$ from reference space onto `K`. -/
noncomputable def refToPhysMap {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d) : Euc d ≃ᵃ[ℝ] Euc d :=
  FiniteElement.simplexChart K

/-- Definitional formula for `refToPhysMap`. -/
theorem refToPhysMap_def {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d) :
    refToPhysMap K = FiniteElement.simplexChart K := rfl

/-- Invertible affine map $\boldsymbol{\xi}(\boldsymbol{x})$ from physical space onto the reference
simplex, inverse to `refToPhysMap K`. -/
noncomputable def physToRefMap {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d) : Euc d ≃ᵃ[ℝ] Euc d :=
  (FiniteElement.simplexChart K).symm

/-- Definitional formula for `physToRefMap`. -/
theorem physToRefMap_def {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d) :
    physToRefMap K = (FiniteElement.simplexChart K).symm := rfl

/-- Left-inverse identity `physToRefMap K (refToPhysMap K u) = u`. -/
@[simp, grind =]
theorem physToRefMap_refToPhysMap {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d) (u : Euc d) :
    physToRefMap K (refToPhysMap K u) = u :=
  (FiniteElement.simplexChart K).symm_apply_apply u

/-- Right-inverse identity `refToPhysMap K (physToRefMap K x) = x`. -/
@[simp, grind =]
theorem refToPhysMap_physToRefMap {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d) (x : Euc d) :
    refToPhysMap K (physToRefMap K x) = x :=
  (FiniteElement.simplexChart K).apply_symm_apply x

/-- `physToRefMap K x` lies in the closed reference simplex iff `x ∈ K.closedInterior`. -/
@[simp, grind =]
theorem physToRefMap_mem_closedInterior_iff {d : ℕ}
    (K : Affine.Simplex ℝ (Euc d) d) (x : Euc d) :
    physToRefMap K x ∈ (FiniteElement.refSimplex d).closedInterior ↔ x ∈ K.closedInterior := by
  rw [← FiniteElement.image_closedInterior_simplexChart K, ← refToPhysMap_def]
  exact ⟨fun hu ↦ ⟨physToRefMap K x, hu, refToPhysMap_physToRefMap K x⟩,
    fun ⟨u, hu, hux⟩ ↦ by rwa [← hux, physToRefMap_refToPhysMap]⟩

/-- Physical interpolation point $\boldsymbol{x}_j = \boldsymbol{x}(\boldsymbol{\xi}_j)$ on `K`. -/
noncomputable def physInterpPoint {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} (ξ : ι → Euc d) (j : ι) : Euc d :=
  refToPhysMap K (ξ j)

/-- Definitional formula for `physInterpPoint`. -/
theorem physInterpPoint_def {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} (ξ : ι → Euc d) (j : ι) : physInterpPoint K ξ j = refToPhysMap K (ξ j) := rfl

/-- Mapping `physInterpPoint K ξ j` back to reference space recovers `ξ j`. -/
@[simp, grind =]
theorem physToRefMap_physInterpPoint {d : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} (ξ : ι → Euc d) (j : ι) : physToRefMap K (physInterpPoint K ξ j) = ξ j :=
  physToRefMap_refToPhysMap K (ξ j)

/-- Every physical interpolation point `physInterpPoint K ξ j` lies in `K.closedInterior`. -/
theorem physInterpPoint_mem_closedInterior {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (j : ι) :
    physInterpPoint K ξ j ∈ K.closedInterior := by
  rw [← physToRefMap_mem_closedInterior_iff, physToRefMap_physInterpPoint]; exact hξ.mem_ref j

/-- Local scalar Lagrange interpolant $g_h(\boldsymbol{x}) = \sum_j g(\boldsymbol{x}_j)
L_j(\boldsymbol{\xi}(\boldsymbol{x}))$ on an element `K`. -/
noncomputable def elemScalarInterp {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (g : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ j : ι, g (physInterpPoint K ξ j) * lagrangeBasisPoly hξ j (physToRefMap K x)

/-- Definitional formula for `elemScalarInterp`. -/
theorem elemScalarInterp_def {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (g : Euc d → ℝ) :
    elemScalarInterp K hξ g =
      fun x ↦ ∑ j : ι, g (physInterpPoint K ξ j) * lagrangeBasisPoly hξ j (physToRefMap K x) := rfl

/-- Pointwise evaluation formula for `elemScalarInterp`. -/
@[simp, grind =]
theorem elemScalarInterp_apply {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (g : Euc d → ℝ) (x : Euc d) :
    elemScalarInterp K hξ g x =
      ∑ j : ι, g (physInterpPoint K ξ j) * lagrangeBasisPoly hξ j (physToRefMap K x) := rfl

/-- Every local scalar Lagrange interpolant belongs to
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
theorem elemScalarInterp_mem_polyFunSubmodule {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (g : Euc d → ℝ) :
    elemScalarInterp K hξ g ∈ Module.polyFunSubmodule (Euc d) k := by
  have hbasis : ∀ j : ι, (fun x ↦ lagrangeBasisPoly hξ j (physToRefMap K x)) ∈
      Module.polyFunSubmodule (Euc d) k := fun j ↦ by
    refine (FiniteElement.comp_simplexChart_mem_polyFunSubmodule K).mp ?_
    have heq : (fun x ↦ lagrangeBasisPoly hξ j (physToRefMap K x)) ∘ FiniteElement.simplexChart K =
        lagrangeBasisPoly hξ j := by ext u; simp [physToRefMap_def]
    rw [heq]; exact lagrangeBasisPoly_mem hξ j
  have hexp : elemScalarInterp K hξ g =
      ∑ j : ι, g (physInterpPoint K ξ j) • (fun x ↦ lagrangeBasisPoly hξ j (physToRefMap K x)) := by
    ext x; simp [elemScalarInterp_apply, Finset.sum_apply, smul_eq_mul]
  rw [hexp]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hbasis j)

/-- Every local scalar Lagrange interpolant is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_elemScalarInterp {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (g : Euc d → ℝ) :
    Continuous (elemScalarInterp K hξ g) :=
  (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    (elemScalarInterp_mem_polyFunSubmodule K hξ g)).1.continuous

/-- Subtraction linearity of `elemScalarInterp`. -/
theorem elemScalarInterp_sub {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (g₁ g₂ : Euc d → ℝ) :
    elemScalarInterp K hξ (g₁ - g₂) = elemScalarInterp K hξ g₁ - elemScalarInterp K hξ g₂ := by
  ext x; simp [elemScalarInterp_apply, sub_mul, Finset.sum_sub_distrib]

/-- Nodal exactness `elemScalarInterp K hξ g (physInterpPoint K ξ i) = g (physInterpPoint K ξ i)`.
-/
theorem elemScalarInterp_physInterpPoint {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (g : Euc d → ℝ) (i : ι) :
    elemScalarInterp K hξ g (physInterpPoint K ξ i) = g (physInterpPoint K ξ i) := by
  classical
  rw [elemScalarInterp_apply, physToRefMap_physInterpPoint]
  calc
    ∑ j : ι, g (physInterpPoint K ξ j) * lagrangeBasisPoly hξ j (ξ i)
      = ∑ j : ι, if j = i then g (physInterpPoint K ξ i) else 0 := Finset.sum_congr rfl fun j _ ↦ by
          split_ifs with hji
          · subst hji; simp
          · rw [lagrangeBasisPoly_of_ne hξ (Ne.symm hji), mul_zero]
    _ = g (physInterpPoint K ξ i) := by simp

/-- **Scalar polynomial reproduction**: `elemScalarInterp K hξ p = p` for every
`p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
@[simp]
theorem elemScalarInterp_reproduces_poly {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {p : Euc d → ℝ} (hp : p ∈ Module.polyFunSubmodule (Euc d) k) :
    elemScalarInterp K hξ p = p := by
  have hq := (FiniteElement.comp_simplexChart_mem_polyFunSubmodule K).mpr hp
  ext x
  simpa [Function.comp_apply, ← refToPhysMap_def, refToPhysMap_physToRefMap, physInterpPoint_def,
    elemScalarInterp_apply] using (poly_eq_sum_lagrangeBasisPoly hξ hq (physToRefMap K x)).symm

/-- Local componentwise Lagrange vector-field interpolant $\boldsymbol{f}_h(\boldsymbol{x})$ on `K`.
-/
noncomputable def elemVecInterp {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (f : Euc d → Euc d) (x : Euc d) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d ↦ elemScalarInterp K hξ (fun y ↦ f y i) x)

/-- Definitional formula for `elemVecInterp`. -/
theorem elemVecInterp_def {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (f : Euc d → Euc d) :
    elemVecInterp K hξ f =
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ elemScalarInterp K hξ (fun y ↦ f y i) x) := rfl

/-- Coordinate evaluation of `elemVecInterp`. -/
@[simp, grind =]
theorem elemVecInterp_apply {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (f : Euc d → Euc d) (x : Euc d) (i : Fin d) :
    elemVecInterp K hξ f x i = elemScalarInterp K hξ (fun y ↦ f y i) x := rfl

/-- Vector expansion `elemVecInterp K hξ f x = ∑ j, L_j(ξ(x)) • f(x_j)`. -/
theorem elemVecInterp_eq_sum_smul {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (f : Euc d → Euc d) (x : Euc d) :
    elemVecInterp K hξ f x =
      ∑ j : ι, lagrangeBasisPoly hξ j (physToRefMap K x) • f (physInterpPoint K ξ j) := by
  ext i; simp [elemVecInterp_apply, elemScalarInterp_apply, mul_comm]

/-- Subtraction linearity of `elemVecInterp`. -/
theorem elemVecInterp_sub {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (f₁ f₂ : Euc d → Euc d) :
    elemVecInterp K hξ (f₁ - f₂) = elemVecInterp K hξ f₁ - elemVecInterp K hξ f₂ := by
  ext x i
  simp only [Pi.sub_apply, PiLp.sub_apply, elemVecInterp_apply]
  exact congrFun (elemScalarInterp_sub K hξ (fun y ↦ f₁ y i) (fun y ↦ f₂ y i)) x

/-- Every local vector Lagrange interpolant `elemVecInterp K hξ f` is continuous. -/
theorem continuous_elemVecInterp {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (f : Euc d → Euc d) :
    Continuous (elemVecInterp K hξ f) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_elemScalarInterp K hξ (fun y ↦ f y i))

/-- **Vector polynomial reproduction**: if every component `x ↦ p x i` belongs to
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`, then `elemVecInterp K hξ p = p`. -/
@[simp]
theorem elemVecInterp_reproduces_poly {d k : ℕ} (K : Affine.Simplex ℝ (Euc d) d)
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) {p : Euc d → Euc d}
    (hp : ∀ i : Fin d, (fun x ↦ p x i) ∈ Module.polyFunSubmodule (Euc d) k) :
    elemVecInterp K hξ p = p := by
  ext x i; rw [elemVecInterp_apply, elemScalarInterp_reproduces_poly K hξ (hp i)]

/-- Global broken-polynomial vector interpolant $\boldsymbol{f}_h$ over a simplicial mesh `T`,
evaluating `elemVecInterp K hξ f x` on `interior K.closedInterior` for `K ∈ T` and `0` outside. -/
noncomputable def meshVecInterp {d k : ℕ} (T : Finset (Affine.Simplex ℝ (Euc d) d))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (f : Euc d → Euc d) (x : Euc d) : Euc d :=
  @dite _ (∃ K ∈ T, x ∈ interior K.closedInterior) (Classical.propDecidable _)
    (fun h ↦ elemVecInterp h.choose hξ f x) (fun _ ↦ 0)

/-- Definitional formula for `meshVecInterp`. -/
theorem meshVecInterp_def {d k : ℕ} (T : Finset (Affine.Simplex ℝ (Euc d) d))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    (f : Euc d → Euc d) (x : Euc d) :
    meshVecInterp T hξ f x =
      @dite _ (∃ K ∈ T, x ∈ interior K.closedInterior) (Classical.propDecidable _)
        (fun h ↦ elemVecInterp h.choose hξ f x) (fun _ ↦ 0) := rfl

/-- On a mesh `T` with pairwise-disjoint open element interiors, `meshVecInterp T hξ f` agrees with
`elemVecInterp K hξ f` on `interior K.closedInterior` (`K ∈ T`). -/
theorem meshVecInterp_eq_on_interior {d k : ℕ} {T : Finset (Affine.Simplex ℝ (Euc d) d)}
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (f : Euc d → Euc d) :
    ∀ K ∈ T, ∀ x ∈ interior K.closedInterior,
      meshVecInterp T hξ f x = elemVecInterp K hξ f x := fun K hKT x hx ↦ by
  rw [meshVecInterp_def]; split_ifs with h
  · congr 1; by_contra hne
    exact Set.disjoint_left.mp (hdisj h.choose_spec.1 hKT hne) h.choose_spec.2 hx
  · exact (h ⟨K, hKT, hx⟩).elim

private lemma ae_mem_interior_closedInterior {d : ℕ} [NeZero d] (K : Affine.Simplex ℝ (Euc d) d) :
    ∀ᵐ x ∂volume.restrict K.closedInterior, x ∈ interior K.closedInterior := by
  have hmem := ae_restrict_mem (μ := volume) (FiniteElement.isClosed_closedInterior K).measurableSet
  have hnot_fr : ∀ᵐ x ∂volume.restrict K.closedInterior, x ∉ frontier K.closedInterior := by
    rw [ae_iff]; simp only [Classical.not_not]
    have hle := Measure.restrict_le_self (μ := volume) (s := K.closedInterior)
      (frontier K.closedInterior)
    rwa [FiniteElement.volume_frontier_closedInterior_eq_zero K, nonpos_iff_eq_zero] at hle
  filter_upwards [hmem, hnot_fr] with x hxK hxfr
  rw [(FiniteElement.isClosed_closedInterior K).frontier_eq, Set.mem_sdiff] at hxfr
  by_contra hxint; exact hxfr ⟨hxK, hxint⟩

/-- On a mesh `T` with pairwise-disjoint open element interiors (`d ≥ 1`), `meshVecInterp T hξ f`
agrees `volume`-a.e. on each `K.closedInterior` (`K ∈ T`) with `elemVecInterp K hξ f`. -/
theorem meshVecInterp_ae_eq_on_closedInterior {d k : ℕ} [NeZero d]
    {T : Finset (Affine.Simplex ℝ (Euc d) d)}
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (f : Euc d → Euc d) :
    ∀ K ∈ T, meshVecInterp T hξ f =ᵐ[volume.restrict K.closedInterior] elemVecInterp K hξ f :=
  fun K hKT ↦
    (ae_mem_interior_closedInterior K).mono (meshVecInterp_eq_on_interior hdisj hξ f K hKT)

/-- Domain Euclidean gradient $\nabla v(\boldsymbol{x}) \in \mathbb{R}^d$ of `v` within `Ω`. -/
noncomputable def gradOn {d : ℕ} (Ω : Set (Euc d)) (v : Euc d → ℝ) (x : Euc d) : Euc d :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm (fderivWithin ℝ v Ω x)

/-- Definitional formula for `gradOn`. -/
theorem gradOn_def {d : ℕ} (Ω : Set (Euc d)) (v : Euc d → ℝ) (x : Euc d) :
    gradOn Ω v x = (InnerProductSpace.toDual ℝ (Euc d)).symm (fderivWithin ℝ v Ω x) := rfl

/-- Riesz inner-product pairing `⟪gradOn Ω v x, y⟫ = fderivWithin ℝ v Ω x y`. -/
@[simp, grind =]
theorem inner_gradOn {d : ℕ} (Ω : Set (Euc d)) (v : Euc d → ℝ) (x y : Euc d) :
    ⟪gradOn Ω v x, y⟫ = fderivWithin ℝ v Ω x y := by
  rw [gradOn_def, InnerProductSpace.toDual_symm_apply]

/-- Coordinate partial-derivative characterization
`(gradOn Ω v x) i = fderivWithin ℝ v Ω x (EuclideanSpace.single i 1)`. -/
@[simp, grind =]
theorem gradOn_apply {d : ℕ} (Ω : Set (Euc d)) (v : Euc d → ℝ) (x : Euc d) (i : Fin d) :
    gradOn Ω v x i = fderivWithin ℝ v Ω x (EuclideanSpace.single i 1) := by
  simpa [PiLp.inner_apply, PiLp.single_apply] using
    inner_gradOn Ω v x (EuclideanSpace.single i (1 : ℝ))

/-- Global piecewise polynomial gradient interpolant $(\nabla v)_h$ on a simplicial mesh `T`. -/
noncomputable def meshGradInterp {d k : ℕ} (Ω : Set (Euc d))
    (T : Finset (Affine.Simplex ℝ (Euc d) d)) {ι : Type*} [Fintype ι] {ξ : ι → Euc d}
    (hξ : IsUnisolventRefNodes k ξ) (v : Euc d → ℝ) : Euc d → Euc d :=
  meshVecInterp T hξ (gradOn Ω v)

/-- Definitional formula for `meshGradInterp`. -/
theorem meshGradInterp_def {d k : ℕ} (Ω : Set (Euc d)) (T : Finset (Affine.Simplex ℝ (Euc d) d))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (v : Euc d → ℝ) :
    meshGradInterp Ω T hξ v = meshVecInterp T hξ (gradOn Ω v) := rfl

/-- Coordinate expansion of `meshGradInterp` on `interior K.closedInterior`. -/
theorem meshGradInterp_apply_on_interior {d k : ℕ} (Ω : Set (Euc d))
    {T : Finset (Affine.Simplex ℝ (Euc d) d)}
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (v : Euc d → ℝ)
    {K : Affine.Simplex ℝ (Euc d) d} (hKT : K ∈ T) {x : Euc d} (hx : x ∈ interior K.closedInterior)
    (i : Fin d) :
    meshGradInterp Ω T hξ v x i =
      ∑ j : ι, fderivWithin ℝ v Ω (physInterpPoint K ξ j) (EuclideanSpace.single i 1) *
        lagrangeBasisPoly hξ j (physToRefMap K x) := by
  rw [meshGradInterp_def, meshVecInterp_eq_on_interior hdisj hξ (gradOn Ω v) K hKT x hx,
    elemVecInterp_apply, elemScalarInterp_apply]; simp_rw [gradOn_apply]

/-! ### 3. Simplicial Lebesgue Constant $\Lambda$ and Exact Low-Degree Evaluations -/

/-- The **simplicial Lebesgue constant**
$\Lambda = \sup_{\boldsymbol{\xi} \in \widehat{K}} \sum_m |L_m(\boldsymbol{\xi})|$ of `hξ`. -/
noncomputable def simplicialLebesgueConst {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) : ℝ :=
  sSup ((fun x ↦ ∑ m : ι, |lagrangeBasisPoly hξ m x|) ''
    (FiniteElement.refSimplex d).closedInterior)

/-- Definitional formula for `simplicialLebesgueConst`. -/
theorem simplicialLebesgueConst_def {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) :
    simplicialLebesgueConst hξ = sSup ((fun x ↦ ∑ m : ι, |lagrangeBasisPoly hξ m x|) ''
      (FiniteElement.refSimplex d).closedInterior) := rfl

private lemma isCompact_image_lebesgueFun {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) :
    IsCompact ((fun x ↦ ∑ m : ι, |lagrangeBasisPoly hξ m x|) ''
      (FiniteElement.refSimplex d).closedInterior) :=
  (FiniteElement.isCompact_closedInterior (FiniteElement.refSimplex d)).image
    (continuous_finsetSum _ fun m _ ↦ continuous_abs.comp (continuous_lagrangeBasisPoly hξ m))

/-- **Compact attainment of `simplicialLebesgueConst`** on `(FiniteElement.refSimplex d)`. -/
theorem exists_mem_refSimplex_sum_abs_lagrangeBasisPoly_eq {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) :
    ∃ x ∈ (FiniteElement.refSimplex d).closedInterior,
      (∑ m : ι, |lagrangeBasisPoly hξ m x|) = simplicialLebesgueConst hξ := by
  obtain ⟨j₀⟩ := hξ.nonempty
  have hne : ((FiniteElement.refSimplex d).closedInterior).Nonempty := ⟨ξ j₀, hξ.mem_ref j₀⟩
  exact (isCompact_image_lebesgueFun hξ).sSup_mem (Set.Nonempty.image _ hne)

/-- Pointwise bound $\sum_m |L_m(\boldsymbol{\xi})| \le \Lambda$ on the reference simplex. -/
theorem sum_abs_lagrangeBasisPoly_le {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {x : Euc d} (hx : x ∈ (FiniteElement.refSimplex d).closedInterior) :
    (∑ m : ι, |lagrangeBasisPoly hξ m x|) ≤ simplicialLebesgueConst hξ :=
  le_csSup (isCompact_image_lebesgueFun hξ).bddAbove ⟨x, hx, rfl⟩

/-- **Universal lower bound $1 \le \Lambda$** for every unisolvent reference node family `hξ`. -/
theorem one_le_simplicialLebesgueConst {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) : 1 ≤ simplicialLebesgueConst hξ := by
  obtain ⟨j₀⟩ := hξ.nonempty
  calc
    (1 : ℝ) = |∑ m : ι, lagrangeBasisPoly hξ m (ξ j₀)| := by rw [sum_lagrangeBasisPoly, abs_one]
    _ ≤ ∑ m : ι, |lagrangeBasisPoly hξ m (ξ j₀)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ simplicialLebesgueConst hξ := sum_abs_lagrangeBasisPoly_le hξ (hξ.mem_ref j₀)

/-- Every simplicial Lebesgue constant is strictly positive. -/
theorem simplicialLebesgueConst_pos {d k : ℕ} {ι : Type*} [Fintype ι]
    {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) : 0 < simplicialLebesgueConst hξ :=
  zero_lt_one.trans_le (one_le_simplicialLebesgueConst hξ)

/-- At degree `k = 0`, the principal reference lattice has exact Lebesgue constant $\Lambda = 1$. -/
@[simp]
theorem simplicialLebesgueConst_principal_degree_zero (d : ℕ) :
    simplicialLebesgueConst (isUnisolventRefNodes_principalRefNodes d 0) = 1 := by
  apply le_antisymm _ (one_le_simplicialLebesgueConst _)
  obtain ⟨j₀⟩ := (isUnisolventRefNodes_principalRefNodes d 0).nonempty
  refine csSup_le ⟨_, ⟨principalRefNodes d 0 j₀,
    (isUnisolventRefNodes_principalRefNodes d 0).mem_ref j₀, rfl⟩⟩ ?_
  rintro _ ⟨x, _, rfl⟩; dsimp only
  have huniq : ∀ m : MvPolynomial.PrincipalLattice d 0,
      lagrangeBasisPoly (isUnisolventRefNodes_principalRefNodes d 0) m x = 1 := fun m ↦ by
    have hsum := sum_lagrangeBasisPoly (isUnisolventRefNodes_principalRefNodes d 0) x
    rwa [Finset.sum_eq_single m (fun b _ hbm ↦ (hbm (Subsingleton.elim b m)).elim)
      (fun hm ↦ (hm (Finset.mem_univ m)).elim)] at hsum
  have hsum_abs : (∑ m : MvPolynomial.PrincipalLattice d 0,
      |lagrangeBasisPoly (isUnisolventRefNodes_principalRefNodes d 0) m x|) =
      ∑ m : MvPolynomial.PrincipalLattice d 0,
        lagrangeBasisPoly (isUnisolventRefNodes_principalRefNodes d 0) m x :=
    Finset.sum_congr rfl fun m _ ↦ by rw [huniq m, abs_one]
  rw [hsum_abs, sum_lagrangeBasisPoly]

private lemma refAffineEquiv_symm_coords_of_mem_closedInterior {d : ℕ}
    (S : Affine.Simplex ℝ (Euc d) d) {x : Euc d} (hx : x ∈ S.closedInterior) :
    (∀ j : Fin d, 0 ≤ (S.refAffineEquiv finrank_euclideanSpace_fin).symm x j) ∧
      ∑ j : Fin d, (S.refAffineEquiv finrank_euclideanSpace_fin).symm x j ≤ 1 := by
  let y : Fin d → ℝ := (S.refAffineEquiv finrank_euclideanSpace_fin).symm x
  let w : Fin (d + 1) → ℝ := Fin.snoc y (1 - ∑ j : Fin d, y j)
  have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by rw [Fin.sum_univ_castSucc]; simp [w]
  have hcomb : Finset.univ.affineCombination ℝ S.points w = x := by
    rw [Finset.univ.affineCombination_eq_linear_combination S.points w hw_sum,
      Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_comm, ← S.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin y]
    exact (S.refAffineEquiv finrank_euclideanSpace_fin).apply_symm_apply x
  rw [← hcomb, S.affineCombination_mem_closedInterior_iff hw_sum] at hx
  refine ⟨fun j ↦ by simpa [w] using (hx (Fin.castSucc j)).1, ?_⟩
  linarith [show 0 ≤ 1 - ∑ j : Fin d, y j by simpa [w] using (hx (Fin.last d)).1]

/-- At degree `k = 1`, the principal reference lattice has exact Lebesgue constant $\Lambda = 1$. -/
@[simp]
theorem simplicialLebesgueConst_principal_degree_one (d : ℕ) :
    simplicialLebesgueConst (isUnisolventRefNodes_principalRefNodes d 1) = 1 := by
  apply le_antisymm _ (one_le_simplicialLebesgueConst _)
  obtain ⟨j₀⟩ := (isUnisolventRefNodes_principalRefNodes d 1).nonempty
  refine csSup_le ⟨_, ⟨principalRefNodes d 1 j₀,
    (isUnisolventRefNodes_principalRefNodes d 1).mem_ref j₀, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  let S := FiniteElement.refSimplex d
  obtain ⟨hy_nn, hy_sum⟩ := refAffineEquiv_symm_coords_of_mem_closedInterior S hx
  have hbasis_nn : ∀ α : MvPolynomial.PrincipalLattice d 1,
      0 ≤ lagrangeBasisPoly (isUnisolventRefNodes_principalRefNodes d 1) α x := fun α ↦ by
    have hcoe := congrFun
      (S.coe_nodalBasis_polyFunSubmodule_principalNode finrank_euclideanSpace_fin zero_lt_one α) x
    change 0 ≤ ((S.isUnisolvent_polyFunSubmodule_principalNode finrank_euclideanSpace_fin 1
      |>.nodalBasis α : Euc d → ℝ)) x
    rw [hcoe, MvPolynomial.eval_simplicialRefLagrange, Nat.cast_one, one_smul,
      MvPolynomial.simplicialNewtonLagrange_def, map_mul, map_prod, map_prod]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Finset.prod_nonneg fun m hm ↦ ?_)
    · rw [map_prod]
      refine Finset.prod_nonneg fun m hm ↦ ?_
      have := α.apply_le j; have := Finset.mem_range.mp hm
      have hm0 : m = 0 := by omega
      have hα1 : α.1 j = 1 := by omega
      subst hm0; simp [hα1, hy_nn j]
    · have := MvPolynomial.barycentricSlack_le α; have := Finset.mem_range.mp hm
      have hm0 : m = 0 := by omega
      have hsl1 : MvPolynomial.barycentricSlack α = 1 := by omega
      subst hm0
      simp only [hsl1, Nat.cast_one, Nat.cast_zero, sub_zero, inv_one, map_mul, MvPolynomial.eval_C,
        one_mul, map_sub, map_sum, MvPolynomial.eval_X]
      linarith
  rw [Finset.sum_congr rfl fun α _ ↦ abs_of_nonneg (hbasis_nn α), sum_lagrangeBasisPoly]

/-! ### 4. Broken Polynomial Spaces, Best $L^\infty$-Approximation, and Lebesgue Estimates -/

/-- Essential-supremum $L^\infty$ seminorm $\|g\|_{L_\infty(A)}$ of a scalar function `g`. -/
noncomputable def scalarLInfNorm {d : ℕ} (g : Euc d → ℝ) (A : Set (Euc d)) : ℝ :=
  (eLpNorm g ⊤ (volume.restrict A)).toReal

/-- Definitional formula for `scalarLInfNorm`. -/
theorem scalarLInfNorm_def {d : ℕ} (g : Euc d → ℝ) (A : Set (Euc d)) :
    scalarLInfNorm g A = (eLpNorm g ⊤ (volume.restrict A)).toReal := rfl

/-- `scalarLInfNorm g A` is always nonnegative. -/
theorem scalarLInfNorm_nonneg {d : ℕ} (g : Euc d → ℝ) (A : Set (Euc d)) :
    0 ≤ scalarLInfNorm g A := ENNReal.toReal_nonneg

/-- Essential-supremum $L^\infty$ seminorm $\|\boldsymbol{f}\|_{L_\infty(A)}$ of a vector field. -/
noncomputable def vecLInfNorm {d : ℕ} (f : Euc d → Euc d) (A : Set (Euc d)) : ℝ :=
  (eLpNorm f ⊤ (volume.restrict A)).toReal

/-- Definitional formula for `vecLInfNorm`. -/
theorem vecLInfNorm_def {d : ℕ} (f : Euc d → Euc d) (A : Set (Euc d)) :
    vecLInfNorm f A = (eLpNorm f ⊤ (volume.restrict A)).toReal := rfl

/-- `vecLInfNorm f A` is always nonnegative. -/
theorem vecLInfNorm_nonneg {d : ℕ} (f : Euc d → Euc d) (A : Set (Euc d)) :
    0 ≤ vecLInfNorm f A := ENNReal.toReal_nonneg

private lemma memLp_of_continuousOn_isCompact {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {A : Set (Euc d)} (hA_cpt : IsCompact A) {g : Euc d → F} (hg : ContinuousOn g A) (p : ℝ≥0∞) :
    MemLp g p (volume.restrict A) := by
  have hA_meas : MeasurableSet A := hA_cpt.isClosed.measurableSet
  have hA_fin : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA_cpt.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hA_cpt.exists_bound_of_continuousOn hg
  exact MemLp.of_bound (hg.aestronglyMeasurable_of_isCompact hA_cpt hA_meas) M
    ((ae_restrict_mem hA_meas).mono hM)

private lemma eLpNorm_top_restrict_eq_ofReal_sSup {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {A : Set (Euc d)} (hA_cpt : IsCompact A) (hA_reg : A ⊆ closure (interior A))
    {g : Euc d → F} (hg : ContinuousOn g A) :
    eLpNorm g ⊤ (volume.restrict A) = ENNReal.ofReal (sSup ((fun x ↦ ‖g x‖) '' A)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  · have hA_meas : MeasurableSet A := hA_cpt.isClosed.measurableSet
    have hg_aesm := hg.aestronglyMeasurable_of_isCompact (μ := volume) hA_cpt hA_meas
    let M : ℝ := sSup ((fun x ↦ ‖g x‖) '' A)
    have himg_cpt : IsCompact ((fun x ↦ ‖g x‖) '' A) := hA_cpt.image_of_continuousOn hg.norm
    have h_upper : eLpNorm g ⊤ (volume.restrict A) ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top hg_aesm]
      exact eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem hA_meas).mono
        fun x hx ↦ le_csSup himg_cpt.bddAbove ⟨x, hx, rfl⟩)
    apply le_antisymm h_upper
    have htop : eLpNorm g ⊤ (volume.restrict A) ≠ ⊤ := (h_upper.trans_lt ENNReal.ofReal_lt_top).ne
    let c : ℝ := (eLpNorm g ⊤ (volume.restrict A)).toReal
    have hc_eq : ENNReal.ofReal c = eLpNorm g ⊤ (volume.restrict A) := ENNReal.ofReal_toReal htop
    rw [← hc_eq]; refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    rcases (himg_cpt.sSup_mem (Set.Nonempty.image _ hA_ne) : M ∈ (fun x ↦ ‖g x‖) '' A)
      with ⟨x₀, hx₀A, hx₀M⟩
    have hgt : c < ‖g x₀‖ := by dsimp only at hx₀M; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hg.norm x₀ hx₀A ((‖g x₀‖ - c) / 2)
      (by linarith)
    let W : Set (Euc d) := Metric.ball x₀ δ ∩ interior A
    have hW_open : IsOpen W := Metric.isOpen_ball.inter isOpen_interior
    have hW_pos : 0 < (volume.restrict A) W := by
      rw [Measure.restrict_apply hW_open.measurableSet,
        inter_eq_self_of_subset_left (inter_subset_right.trans interior_subset)]
      exact hW_open.measure_pos volume (mem_closure_iff.mp (hA_reg hx₀A) (Metric.ball x₀ δ)
        Metric.isOpen_ball (Metric.mem_ball_self hδ))
    have hae : ∀ᵐ y ∂volume.restrict A, ‖g y‖ₑ ≤ ENNReal.ofReal c := by
      have h1 : eLpNormEssSup g (volume.restrict A) = ENNReal.ofReal c := by
        rw [← eLpNorm_exponent_top hg_aesm, hc_eq]
      exact h1 ▸ ae_le_eLpNormEssSup
    have hsub : W ⊆ {y | ¬ ‖g y‖ₑ ≤ ENNReal.ofReal c} := fun y hy hle ↦ by
      have hdist := Real.dist_eq (‖g y‖) (‖g x₀‖) ▸ hball y (interior_subset hy.2) hy.1
      have hy_gt : c < ‖g y‖ := by linarith [(abs_lt.mp hdist).1]
      exact not_le_of_gt (by rw [← ofReal_norm]; exact
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hy_gt)).mpr hy_gt) hle
    exact hW_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))

private lemma toReal_eLpNorm_top_simplex_eq_sSup {d : ℕ} [NeZero d] {F : Type*}
    [NormedAddCommGroup F] (K : Affine.Simplex ℝ (Euc d) d)
    {g : Euc d → F} (hg : ContinuousOn g K.closedInterior) :
    (eLpNorm g ⊤ (volume.restrict K.closedInterior)).toReal =
      sSup ((fun x ↦ ‖g x‖) '' K.closedInterior) := by
  rw [eLpNorm_top_restrict_eq_ofReal_sSup (FiniteElement.isCompact_closedInterior K)
    (FiniteElement.closure_interior_closedInterior K).symm.subset hg,
    ENNReal.toReal_ofReal (Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _))]

private lemma norm_le_toReal_eLpNorm_top_simplex {d : ℕ} [NeZero d] {F : Type*}
    [NormedAddCommGroup F] (K : Affine.Simplex ℝ (Euc d) d)
    {g : Euc d → F} (hg : ContinuousOn g K.closedInterior) {x : Euc d} (hx : x ∈ K.closedInterior) :
    ‖g x‖ ≤ (eLpNorm g ⊤ (volume.restrict K.closedInterior)).toReal := by
  rw [toReal_eLpNorm_top_simplex_eq_sSup K hg]
  exact le_csSup ((FiniteElement.isCompact_closedInterior K).image_of_continuousOn hg.norm).bddAbove
    ⟨x, hx, rfl⟩

private lemma toReal_eLpNorm_top_simplex_le_of_forall {d : ℕ} [NeZero d] {F : Type*}
    [NormedAddCommGroup F] (K : Affine.Simplex ℝ (Euc d) d)
    {g : Euc d → F} (hg : ContinuousOn g K.closedInterior) {M : ℝ}
    (hM : ∀ x ∈ K.closedInterior, ‖g x‖ ≤ M) :
    (eLpNorm g ⊤ (volume.restrict K.closedInterior)).toReal ≤ M := by
  rw [toReal_eLpNorm_top_simplex_eq_sSup K hg]
  exact csSup_le (((FiniteElement.nonempty_interior_closedInterior K).mono interior_subset).image _)
    (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

private lemma eLpNormEssSup_restrict_biUnion_le {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (T : Finset (Affine.Simplex ℝ (Euc d) d)) (g : Euc d → F) {C : ℝ≥0∞}
    (hC : ∀ K ∈ T, eLpNormEssSup g (volume.restrict K.closedInterior) ≤ C) :
    eLpNormEssSup g (volume.restrict (⋃ K ∈ T, K.closedInterior)) ≤ C := by
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  rw [ae_restrict_biUnion_finset_iff]
  exact fun K hKT ↦ ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans (hC K hKT)

/-- A vector field `p` is a **broken vector polynomial** of degree at most `k` over a simplicial
mesh `T` if `p` is a.e. strongly measurable on $\bigcup_{K \in T} K$ and agrees `volume`-a.e. on
each `K.closedInterior` (`K ∈ T`) with a componentwise degree-`≤ k` vector polynomial. -/
def IsBrokenVecPoly {d : ℕ} (T : Finset (Affine.Simplex ℝ (Euc d) d)) (k : ℕ)
    (p : Euc d → Euc d) : Prop :=
  AEStronglyMeasurable p (volume.restrict (⋃ K ∈ T, K.closedInterior)) ∧
    ∀ K ∈ T, ∃ q : Fin d → Euc d → ℝ,
      (∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) ∧
      p =ᵐ[volume.restrict K.closedInterior] (fun x ↦ WithLp.toLp 2 (fun i ↦ q i x))

/-- Definitional unfolding of `IsBrokenVecPoly`. -/
theorem isBrokenVecPoly_def {d : ℕ} (T : Finset (Affine.Simplex ℝ (Euc d) d)) (k : ℕ)
    (p : Euc d → Euc d) :
    IsBrokenVecPoly T k p =
      (AEStronglyMeasurable p (volume.restrict (⋃ K ∈ T, K.closedInterior)) ∧
        ∀ K ∈ T, ∃ q : Fin d → Euc d → ℝ,
          (∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) ∧
          p =ᵐ[volume.restrict K.closedInterior] (fun x ↦ WithLp.toLp 2 (fun i ↦ q i x))) := rfl

/-- Equivalence characterization of `IsBrokenVecPoly`. -/
@[grind =]
theorem isBrokenVecPoly_iff {d : ℕ} {T : Finset (Affine.Simplex ℝ (Euc d) d)} {k : ℕ}
    {p : Euc d → Euc d} :
    IsBrokenVecPoly T k p ↔
      AEStronglyMeasurable p (volume.restrict (⋃ K ∈ T, K.closedInterior)) ∧
        ∀ K ∈ T, ∃ q : Fin d → Euc d → ℝ,
          (∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) ∧
          p =ᵐ[volume.restrict K.closedInterior] (fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) := Iff.rfl

private lemma continuous_toLp_poly {d k : ℕ} {q : Fin d → Euc d → ℝ}
    (hq : ∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) :
    Continuous (fun x : Euc d ↦ WithLp.toLp 2 (fun i ↦ q i x)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hq i)).1.continuous)

private lemma isBrokenVecPoly_of_forall_ae_eq {d k : ℕ}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} {p : Euc d → Euc d}
    (h : ∀ K ∈ T, ∃ q : Fin d → Euc d → ℝ,
      (∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) ∧
      p =ᵐ[volume.restrict K.closedInterior] (fun x ↦ WithLp.toLp 2 (fun i ↦ q i x))) :
    IsBrokenVecPoly T k p := by
  refine ⟨?_, h⟩
  have hunion : (⋃ K ∈ T, K.closedInterior) = ⋃ K : ↥T, K.1.closedInterior := by ext x; simp
  rw [hunion, aestronglyMeasurable_iUnion_iff]
  rintro ⟨K, hKT⟩; obtain ⟨q, hq, hpq⟩ := h K hKT
  exact (continuous_toLp_poly hq).aestronglyMeasurable.congr hpq.symm

/-- On a mesh `T` with pairwise-disjoint open element interiors (`d ≥ 1`), `meshVecInterp T hξ f`
belongs to `IsBrokenVecPoly T k`. -/
theorem isBrokenVecPoly_meshVecInterp {d k : ℕ} [NeZero d]
    {T : Finset (Affine.Simplex ℝ (Euc d) d)}
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (f : Euc d → Euc d) :
    IsBrokenVecPoly T k (meshVecInterp T hξ f) :=
  isBrokenVecPoly_of_forall_ae_eq fun K hKT ↦
    ⟨fun i ↦ elemScalarInterp K hξ (fun y ↦ f y i),
      fun i ↦ elemScalarInterp_mem_polyFunSubmodule K hξ (fun y ↦ f y i),
      meshVecInterp_ae_eq_on_closedInterior hdisj hξ f K hKT⟩

/-- `meshGradInterp Ω T hξ v` belongs to `IsBrokenVecPoly T k` (`d ≥ 1`). -/
theorem isBrokenVecPoly_meshGradInterp {d k : ℕ} [NeZero d] (Ω : Set (Euc d))
    {T : Finset (Affine.Simplex ℝ (Euc d) d)}
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ) (v : Euc d → ℝ) :
    IsBrokenVecPoly T k (meshGradInterp Ω T hξ v) :=
  isBrokenVecPoly_meshVecInterp hdisj hξ (gradOn Ω v)

private lemma exists_ae_bound_of_isBrokenVecPoly {d k : ℕ}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} {p : Euc d → Euc d} (hp : IsBrokenVecPoly T k p) :
    ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (⋃ K ∈ T, K.closedInterior), ‖p x‖ ≤ M := by
  have hlocal : ∀ K : ↥T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x ∂volume.restrict K.1.closedInterior, ‖p x‖ ≤ M := fun ⟨K, hKT⟩ ↦ by
    obtain ⟨q, hq, hpq⟩ := hp.2 K hKT
    obtain ⟨M, hM⟩ := (FiniteElement.isCompact_closedInterior K).exists_bound_of_continuousOn
      (continuous_toLp_poly hq).continuousOn
    refine ⟨max M 0, le_max_right M 0, ?_⟩
    filter_upwards [hpq, ae_restrict_mem (FiniteElement.isClosed_closedInterior K).measurableSet]
      with x hxp hxK
    rw [hxp]; exact (hM x hxK).trans (le_max_left M 0)
  choose M hM_nn hM_ae using hlocal
  refine ⟨∑ K : ↥T, M K, ?_⟩; rw [ae_restrict_biUnion_finset_iff]
  exact fun K hKT ↦ (hM_ae ⟨K, hKT⟩).mono fun x hx ↦ hx.trans
    (Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ (⟨K, hKT⟩ : ↥T)))

/-- Every broken vector polynomial `p` on a finite mesh `T` belongs to $L^\infty$ on
$\bigcup_{K \in T} K$. -/
theorem memLp_top_of_isBrokenVecPoly {d k : ℕ}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} {p : Euc d → Euc d} (hp : IsBrokenVecPoly T k p) :
    MemLp p ⊤ (volume.restrict (⋃ K ∈ T, K.closedInterior)) := by
  obtain ⟨M, hM⟩ := exists_ae_bound_of_isBrokenVecPoly hp; exact memLp_top_of_bound hp.1 M hM

/-- Every broken vector polynomial `p` on a finite mesh `T` belongs to $L^2$ on
$\bigcup_{K \in T} K$. -/
theorem memLp_two_of_isBrokenVecPoly {d k : ℕ}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} {p : Euc d → Euc d} (hp : IsBrokenVecPoly T k p) :
    MemLp p 2 (volume.restrict (⋃ K ∈ T, K.closedInterior)) := by
  have hΩ_cpt := T.isCompact_biUnion fun K _ ↦ FiniteElement.isCompact_closedInterior K
  have hΩ_fin : IsFiniteMeasure (volume.restrict (⋃ K ∈ T, K.closedInterior)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_cpt.measure_lt_top⟩
  obtain ⟨M, hM⟩ := exists_ae_bound_of_isBrokenVecPoly hp; exact MemLp.of_bound hp.1 M hM

/-- `fStar` is a **best piecewise vector polynomial approximation** of `f` of degree at most `k`
over `T` in `L^\infty(Ω)` if `fStar` is a broken vector polynomial minimizing
`vecLInfNorm (f - ·) Ω` over `IsBrokenVecPoly T k`. -/
def IsBestPiecewiseVecPolyApprox {d : ℕ} (Ω : Set (Euc d))
    (T : Finset (Affine.Simplex ℝ (Euc d) d)) (k : ℕ) (f fStar : Euc d → Euc d) : Prop :=
  IsBrokenVecPoly T k fStar ∧
    ∀ q, IsBrokenVecPoly T k q → vecLInfNorm (f - fStar) Ω ≤ vecLInfNorm (f - q) Ω

/-- Definitional unfolding of `IsBestPiecewiseVecPolyApprox`. -/
theorem isBestPiecewiseVecPolyApprox_def {d : ℕ} (Ω : Set (Euc d))
    (T : Finset (Affine.Simplex ℝ (Euc d) d)) (k : ℕ) (f fStar : Euc d → Euc d) :
    IsBestPiecewiseVecPolyApprox Ω T k f fStar =
      (IsBrokenVecPoly T k fStar ∧
        ∀ q, IsBrokenVecPoly T k q → vecLInfNorm (f - fStar) Ω ≤ vecLInfNorm (f - q) Ω) := rfl

/-- Equivalence characterization of `IsBestPiecewiseVecPolyApprox`. -/
@[grind =]
theorem isBestPiecewiseVecPolyApprox_iff {d : ℕ} {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} {k : ℕ} {f fStar : Euc d → Euc d} :
    IsBestPiecewiseVecPolyApprox Ω T k f fStar ↔
      IsBrokenVecPoly T k fStar ∧
        ∀ q, IsBrokenVecPoly T k q → vecLInfNorm (f - fStar) Ω ≤ vecLInfNorm (f - q) Ω := Iff.rfl

private lemma exists_elem_bestVecPolyApprox {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (Euc d) d) (k : ℕ) {f : Euc d → Euc d}
    (hf : ContinuousOn f K.closedInterior) :
    ∃ qStar : Fin d → Euc d → ℝ,
      (∀ i : Fin d, qStar i ∈ Module.polyFunSubmodule (Euc d) k) ∧
      ∀ q : Fin d → Euc d → ℝ, (∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) →
        vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ qStar i x)) K.closedInterior ≤
          vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) K.closedInterior := by
  let ι := MvPolynomial.PrincipalLattice d k
  let hξ := isUnisolventRefNodes_principalRefNodes d k
  let V : Type := Fin d → ι → ℝ
  let evalV : V → Euc d → Euc d := fun c x ↦
    WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : ι, c i j * lagrangeBasisPoly hξ j (physToRefMap K x))
  have hevalV_mem : ∀ c : V, ∀ i : Fin d,
      (fun x ↦ evalV c x i) ∈ Module.polyFunSubmodule (Euc d) k := fun c i ↦ by
    have hexp : (fun x ↦ evalV c x i) = elemScalarInterp K hξ
        (fun y ↦ ∑ j : ι, c i j * lagrangeBasisPoly hξ j (physToRefMap K y)) := by
      ext x
      simp only [evalV, elemScalarInterp_apply, physToRefMap_physInterpPoint]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
      classical
      calc
        c i j = ∑ m : ι, if m = j then c i m else 0 := by simp
        _ = ∑ m : ι, c i m * lagrangeBasisPoly hξ m (principalRefNodes d k j) :=
          Finset.sum_congr rfl fun m _ ↦ by
            split_ifs with hmj
            · subst hmj; rw [lagrangeBasisPoly_self, mul_one]
            · rw [lagrangeBasisPoly_of_ne hξ (Ne.symm hmj), mul_zero]
    rw [hexp]; exact elemScalarInterp_mem_polyFunSubmodule K hξ _
  have hevalV_cont : ∀ c : V, Continuous (evalV c) := fun c ↦ continuous_toLp_poly (hevalV_mem c)
  let errFun : V → ℝ := fun c ↦ vecLInfNorm (f - evalV c) K.closedInterior
  have herr_cont : Continuous errFun := by
    rw [Metric.continuous_iff]; intro c₁ ε hε
    let L : ℝ := simplicialLebesgueConst hξ
    have hL_pos : 0 < L := simplicialLebesgueConst_pos hξ
    refine ⟨ε / (2 * ((d : ℝ) + 1) * L), by positivity, fun c₂ hc₂ ↦ ?_⟩
    have hdiff_le : ∀ x ∈ K.closedInterior, ‖evalV c₁ x - evalV c₂ x‖ ≤ ε / 2 := fun x hx ↦ by
      have hcoord : ∀ i : Fin d, |evalV c₁ x i - evalV c₂ x i| ≤ ‖c₁ - c₂‖ * L := fun i ↦ by
        have hsub : evalV c₁ x i - evalV c₂ x i =
            ∑ j : ι, (c₁ i j - c₂ i j) * lagrangeBasisPoly hξ j (physToRefMap K x) := by
          simp [evalV, ← Finset.sum_sub_distrib, sub_mul]
        rw [hsub]
        calc
          |∑ j : ι, (c₁ i j - c₂ i j) * lagrangeBasisPoly hξ j (physToRefMap K x)|
            ≤ ∑ j : ι, |c₁ i j - c₂ i j| * |lagrangeBasisPoly hξ j (physToRefMap K x)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
          _ ≤ ∑ j : ι, ‖c₁ - c₂‖ * |lagrangeBasisPoly hξ j (physToRefMap K x)| :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                ((norm_le_pi_norm ((c₁ - c₂) i) j).trans (norm_le_pi_norm (c₁ - c₂) i))
                (abs_nonneg _)
          _ = ‖c₁ - c₂‖ * ∑ j : ι, |lagrangeBasisPoly hξ j (physToRefMap K x)| :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ‖c₁ - c₂‖ * L := mul_le_mul_of_nonneg_left
              (sum_abs_lagrangeBasisPoly_le hξ ((physToRefMap_mem_closedInterior_iff K x).mpr hx))
              (norm_nonneg _)
      have hnorm_sum : ‖evalV c₁ x - evalV c₂ x‖ ≤ ∑ i : Fin d, |evalV c₁ x i - evalV c₂ x i| := by
        refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsq_eq : ∑ i : Fin d, (evalV c₁ x - evalV c₂ x) i ^ 2 =
            ∑ i : Fin d, |evalV c₁ x i - evalV c₂ x i| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, sq_abs]
        rw [hsq_eq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      have hlt : ‖c₁ - c₂‖ < ε / (2 * ((d : ℝ) + 1) * L) := by simpa [dist_eq_norm'] using hc₂
      calc
        ‖evalV c₁ x - evalV c₂ x‖
          ≤ (d : ℝ) * (‖c₁ - c₂‖ * L) := by
              simpa using hnorm_sum.trans (Finset.sum_le_sum fun i _ ↦ hcoord i)
        _ ≤ ((d : ℝ) + 1) * ((ε / (2 * ((d : ℝ) + 1) * L)) * L) :=
            (mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (norm_nonneg _) hL_pos.le)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlt.le hL_pos.le)
                (by positivity))
        _ = ε / 2 := by
            have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hd1, hL_pos.ne']
    have h12 : errFun c₂ ≤ errFun c₁ + ε / 2 := by
      refine toReal_eLpNorm_top_simplex_le_of_forall K (hf.sub (hevalV_cont c₂).continuousOn)
        fun x hx ↦ ?_
      have hpt : ‖(f - evalV c₂) x‖ ≤ ‖(f - evalV c₁) x‖ + ‖evalV c₁ x - evalV c₂ x‖ := by
        simpa [Pi.sub_apply] using norm_sub_le_norm_sub_add_norm_sub (f x) (evalV c₁ x) (evalV c₂ x)
      exact hpt.trans (add_le_add
        (norm_le_toReal_eLpNorm_top_simplex K (hf.sub (hevalV_cont c₁).continuousOn) hx)
        (hdiff_le x hx))
    have h21 : errFun c₁ ≤ errFun c₂ + ε / 2 := by
      refine toReal_eLpNorm_top_simplex_le_of_forall K (hf.sub (hevalV_cont c₁).continuousOn)
        fun x hx ↦ ?_
      have hpt : ‖(f - evalV c₁) x‖ ≤ ‖(f - evalV c₂) x‖ + ‖evalV c₁ x - evalV c₂ x‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (f x) (evalV c₂ x) (evalV c₁ x)
        simpa [Pi.sub_apply, norm_sub_rev (evalV c₂ x)] using this
      exact hpt.trans (add_le_add
        (norm_le_toReal_eLpNorm_top_simplex K (hf.sub (hevalV_cont c₂).continuousOn) hx)
        (hdiff_le x hx))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  let Mf : ℝ := vecLInfNorm f K.closedInterior
  let R : ℝ := 2 * Mf
  have hcoercive : ∀ c : V, R < ‖c‖ → errFun 0 ≤ errFun c := fun c hc ↦ by
    have herr0 : errFun 0 = Mf := by
      have hev0 : evalV (0 : Fin d → ι → ℝ) = 0 := by ext x i; simp [evalV]
      simpa [errFun, Mf] using congrArg (fun g ↦ vecLInfNorm (f - g) K.closedInterior) hev0
    have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hd_ne (fun i : Fin d ↦ ‖c i‖₊)
    have hci₀ : ‖c‖ = ‖c i₀‖ := congrArg NNReal.toReal
      ((by rw [Pi.nnNorm_def, Finset.sup'_eq_sup] : ‖c‖₊ = _).trans hi₀)
    obtain ⟨j_inh⟩ := hξ.nonempty
    have hι_ne : (Finset.univ : Finset ι).Nonempty := ⟨j_inh, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hι_ne (fun j : ι ↦ ‖c i₀ j‖₊)
    have hcj₀ : ‖c i₀‖ = |c i₀ j₀| := by
      simpa [Real.norm_eq_abs] using congrArg NNReal.toReal
        ((by rw [Pi.nnNorm_def, Finset.sup'_eq_sup] : ‖c i₀‖₊ = _).trans hj₀)
    let x₀ := physInterpPoint K (principalRefNodes d k) j₀
    have hx₀_mem : x₀ ∈ K.closedInterior := physInterpPoint_mem_closedInterior K hξ j₀
    have heval_x₀ : evalV c x₀ i₀ = c i₀ j₀ := by
      simp only [evalV, x₀, physToRefMap_physInterpPoint]; classical
      calc
        ∑ j : ι, c i₀ j * lagrangeBasisPoly hξ j (principalRefNodes d k j₀)
          = ∑ j : ι, if j = j₀ then c i₀ j₀ else 0 := Finset.sum_congr rfl fun j _ ↦ by
              split_ifs with hjj
              · subst hjj; rw [lagrangeBasisPoly_self, mul_one]
              · rw [lagrangeBasisPoly_of_ne hξ (Ne.symm hjj), mul_zero]
        _ = c i₀ j₀ := by simp
    have hnorm_eval : ‖c‖ ≤ ‖evalV c x₀‖ := by
      rw [hci₀, hcj₀, ← heval_x₀, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (evalV c x₀) i₀
    have hfx₀ : ‖f x₀‖ ≤ Mf := norm_le_toReal_eLpNorm_top_simplex K hf hx₀_mem
    have herr_x₀ : ‖(f - evalV c) x₀‖ ≤ errFun c :=
      norm_le_toReal_eLpNorm_top_simplex K (hf.sub (hevalV_cont c).continuousOn) hx₀_mem
    have hrev : ‖evalV c x₀‖ - ‖f x₀‖ ≤ ‖(f - evalV c) x₀‖ := by
      simpa [Pi.sub_apply, norm_sub_rev] using norm_sub_norm_le (evalV c x₀) (f x₀)
    rw [herr0]; dsimp only [R] at hc; linarith
  let B : Set V := Metric.closedBall (0 : V) R
  have h0B : (0 : V) ∈ B :=
    Metric.mem_closedBall_self (mul_nonneg zero_le_two (vecLInfNorm_nonneg _ _))
  obtain ⟨cStar, _, hcStar_min⟩ :=
    (isCompact_closedBall (0 : V) R).exists_isMinOn ⟨0, h0B⟩ herr_cont.continuousOn
  refine ⟨fun i x ↦ evalV cStar x i, hevalV_mem cStar, fun q hq ↦ ?_⟩
  let cq : V := fun i j ↦ q i (physInterpPoint K (principalRefNodes d k) j)
  have heval_cq : evalV cq = fun x ↦ WithLp.toLp 2 (fun i ↦ q i x) := by
    ext x i
    exact congrFun (elemScalarInterp_reproduces_poly K hξ (hq i)) x
  have hglob : errFun cStar ≤ errFun cq := by
    by_cases hcq : cq ∈ B
    · exact hcStar_min hcq
    · exact (hcStar_min h0B).trans
        (hcoercive cq (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hcq))
  simpa [errFun, evalV, heval_cq] using hglob

/-- **Existence of Best Piecewise Polynomial $L^\infty$-Approximation**: on any finite simplicial
mesh `T` (`d ≥ 1`) with `Ω = ⋃ K ∈ T, K.closedInterior` and pairwise-disjoint open element
interiors, every vector field `f` continuous on `Ω` admits a best piecewise polynomial
approximation `fStar` of degree at most `k` in $L^\infty(\Omega)$. -/
theorem exists_isBestPiecewiseVecPolyApprox {d : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (k : ℕ) (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {f : Euc d → Euc d} (hf : ContinuousOn f Ω) :
    ∃ fStar, IsBestPiecewiseVecPolyApprox Ω T k f fStar := by
  have helem : ∀ K : ↥T, ∃ qStar : Fin d → Euc d → ℝ,
      (∀ i : Fin d, qStar i ∈ Module.polyFunSubmodule (Euc d) k) ∧
      ∀ q : Fin d → Euc d → ℝ, (∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) →
        vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ qStar i x)) K.1.closedInterior ≤
          vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) K.1.closedInterior :=
    fun ⟨K, hKT⟩ ↦ exists_elem_bestVecPolyApprox K k (hf.mono (hΩ ▸ subset_biUnion_of_mem hKT))
  choose qStar hqStar_mem hqStar_min using helem
  let fStar : Euc d → Euc d := fun x ↦
    @dite _ (∃ K ∈ T, x ∈ interior K.closedInterior) (Classical.propDecidable _)
      (fun h ↦ WithLp.toLp 2 (fun i ↦ qStar ⟨h.choose, h.choose_spec.1⟩ i x)) (fun _ ↦ 0)
  have hfStar_ae : ∀ K : ↥T, fStar =ᵐ[volume.restrict K.1.closedInterior]
      (fun x ↦ WithLp.toLp 2 (fun i ↦ qStar K i x)) := fun ⟨K, hKT⟩ ↦ by
    filter_upwards [ae_mem_interior_closedInterior K] with x hx
    dsimp only [fStar]; split_ifs with h
    · have heq : h.choose = K := by
        by_contra hne; exact Set.disjoint_left.mp (hdisj h.choose_spec.1 hKT hne) h.choose_spec.2 hx
      rw [show (⟨h.choose, h.choose_spec.1⟩ : ↥T) = ⟨K, hKT⟩ from Subtype.ext heq]
    · exact (h ⟨K, hKT, hx⟩).elim
  have hfStar_broken : IsBrokenVecPoly T k fStar :=
    isBrokenVecPoly_of_forall_ae_eq fun K hKT ↦
      ⟨qStar ⟨K, hKT⟩, hqStar_mem ⟨K, hKT⟩, hfStar_ae ⟨K, hKT⟩⟩
  refine ⟨fStar, hfStar_broken, fun g hg ↦ ?_⟩; subst hΩ
  have hΩ_cpt := T.isCompact_biUnion fun K _ ↦ FiniteElement.isCompact_closedInterior K
  have hf_memLp := memLp_of_continuousOn_isCompact hΩ_cpt hf ⊤
  have hfg_memLp := hf_memLp.sub (memLp_top_of_isBrokenVecPoly hg)
  have hffStar_memLp := hf_memLp.sub (memLp_top_of_isBrokenVecPoly hfStar_broken)
  have hbound : eLpNorm (f - fStar) ⊤ (volume.restrict (⋃ K ∈ T, K.closedInterior)) ≤
      ENNReal.ofReal (vecLInfNorm (f - g) (⋃ K ∈ T, K.closedInterior)) := by
    rw [eLpNorm_exponent_top hffStar_memLp.aestronglyMeasurable]
    refine eLpNormEssSup_restrict_biUnion_le T (f - fStar) fun K hKT ↦ ?_
    obtain ⟨r, hr_mem, hgr⟩ := hg.2 K hKT
    have hK_le : volume.restrict K.closedInterior ≤
        volume.restrict (⋃ K' ∈ T, K'.closedInterior) :=
      Measure.restrict_mono (subset_biUnion_of_mem hKT) le_rfl
    have hffStar_K := hffStar_memLp.mono_measure hK_le
    have hstep : vecLInfNorm (f - fStar) K.closedInterior ≤
        vecLInfNorm (f - g) (⋃ K' ∈ T, K'.closedInterior) := by
      calc
        vecLInfNorm (f - fStar) K.closedInterior
          = vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ qStar ⟨K, hKT⟩ i x))
              K.closedInterior := by
              rw [vecLInfNorm_def, vecLInfNorm_def,
                eLpNorm_congr_ae ((EventuallyEq.refl _ f).sub (hfStar_ae ⟨K, hKT⟩))]
        _ ≤ vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ r i x)) K.closedInterior :=
            hqStar_min ⟨K, hKT⟩ r hr_mem
        _ = vecLInfNorm (f - g) K.closedInterior := by
            rw [vecLInfNorm_def, vecLInfNorm_def,
              eLpNorm_congr_ae ((EventuallyEq.refl _ f).sub hgr)]
        _ ≤ vecLInfNorm (f - g) (⋃ K' ∈ T, K'.closedInterior) :=
            ENNReal.toReal_mono hfg_memLp.ne (eLpNorm_mono_measure (f - g) hK_le)
    rw [← eLpNorm_exponent_top hffStar_K.aestronglyMeasurable,
      ← ENNReal.ofReal_toReal hffStar_K.ne]
    exact ENNReal.ofReal_le_ofReal hstep
  rw [vecLInfNorm_def]; exact ENNReal.toReal_le_of_le_ofReal (vecLInfNorm_nonneg _ _) hbound

/-- **Existence of Best Piecewise Polynomial Gradient Approximation** for `gradOn Ω v`. -/
theorem exists_isBestPiecewiseVecPolyApprox_gradOn {d : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (k : ℕ) (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {v : Euc d → ℝ} (hv : ContinuousOn (gradOn Ω v) Ω) :
    ∃ gStar, IsBestPiecewiseVecPolyApprox Ω T k (gradOn Ω v) gStar :=
  exists_isBestPiecewiseVecPolyApprox k hΩ hdisj hv

/-- Elementwise scalar triangle inequality $\|g - g_h\|_{L_\infty(K)} \le \|g - q\|_{L_\infty(K)} +
\|q - g_h\|_{L_\infty(K)}$. -/
theorem scalarLInfNorm_elemScalarInterp_triangle {d k : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (Euc d) d) {ι : Type*} [Fintype ι] {ξ : ι → Euc d}
    (hξ : IsUnisolventRefNodes k ξ) {g q : Euc d → ℝ}
    (hg : ContinuousOn g K.closedInterior) (hq : ContinuousOn q K.closedInterior) :
    scalarLInfNorm (g - elemScalarInterp K hξ g) K.closedInterior ≤
      scalarLInfNorm (g - q) K.closedInterior +
        scalarLInfNorm (q - elemScalarInterp K hξ g) K.closedInterior := by
  have hi_cont : ContinuousOn (elemScalarInterp K hξ g) K.closedInterior :=
    (continuous_elemScalarInterp K hξ g).continuousOn
  refine toReal_eLpNorm_top_simplex_le_of_forall K (hg.sub hi_cont) fun x hx ↦ ?_
  have hpt : ‖(g - elemScalarInterp K hξ g) x‖ ≤
      ‖(g - q) x‖ + ‖(q - elemScalarInterp K hξ g) x‖ := by
    simpa [Pi.sub_apply] using norm_sub_le_norm_sub_add_norm_sub (g x) (q x)
      (elemScalarInterp K hξ g x)
  exact hpt.trans (add_le_add
    (norm_le_toReal_eLpNorm_top_simplex K (hg.sub hq) hx)
    (norm_le_toReal_eLpNorm_top_simplex K (hq.sub hi_cont) hx))

/-- **Elementwise scalar Lebesgue stability bound**: $\|q - g_h\|_{L_\infty(K)} \le \Lambda
\|g - q\|_{L_\infty(K)}$ for `q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
theorem scalarLInfNorm_sub_elemScalarInterp_poly_le {d k : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (Euc d) d) {ι : Type*} [Fintype ι] {ξ : ι → Euc d}
    (hξ : IsUnisolventRefNodes k ξ) {g q : Euc d → ℝ} (hg : ContinuousOn g K.closedInterior)
    (hq : q ∈ Module.polyFunSubmodule (Euc d) k) :
    scalarLInfNorm (q - elemScalarInterp K hξ g) K.closedInterior ≤
      simplicialLebesgueConst hξ * scalarLInfNorm (g - q) K.closedInterior := by
  have hq_cont : ContinuousOn q K.closedInterior :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hq).1.continuous.continuousOn
  refine toReal_eLpNorm_top_simplex_le_of_forall K
    (hq_cont.sub (continuous_elemScalarInterp K hξ g).continuousOn) fun x hx ↦ ?_
  have hrep : (q - elemScalarInterp K hξ g) x = elemScalarInterp K hξ (q - g) x := by
    rw [elemScalarInterp_sub, elemScalarInterp_reproduces_poly K hξ hq]
  rw [hrep, Real.norm_eq_abs, elemScalarInterp_apply]
  calc
    |∑ j : ι, (q - g) (physInterpPoint K ξ j) * lagrangeBasisPoly hξ j (physToRefMap K x)|
      ≤ ∑ j : ι, |(q - g) (physInterpPoint K ξ j)| *
          |lagrangeBasisPoly hξ j (physToRefMap K x)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
    _ ≤ ∑ j : ι, scalarLInfNorm (g - q) K.closedInterior *
          |lagrangeBasisPoly hξ j (physToRefMap K x)| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by
          simpa [Pi.sub_apply, abs_sub_comm, scalarLInfNorm_def] using
            norm_le_toReal_eLpNorm_top_simplex K (hg.sub hq_cont)
              (physInterpPoint_mem_closedInterior K hξ j)) (abs_nonneg _)
    _ = (∑ j : ι, |lagrangeBasisPoly hξ j (physToRefMap K x)|) *
          scalarLInfNorm (g - q) K.closedInterior := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ simplicialLebesgueConst hξ * scalarLInfNorm (g - q) K.closedInterior :=
        mul_le_mul_of_nonneg_right
          (sum_abs_lagrangeBasisPoly_le hξ ((physToRefMap_mem_closedInterior_iff K x).mpr hx))
          (scalarLInfNorm_nonneg _ _)

/-- **Elementwise scalar Lebesgue error estimate**: $\|g - g_h\|_{L_\infty(K)} \le (1 + \Lambda)
\|g - q\|_{L_\infty(K)}$ for `q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`. -/
theorem scalarLInfNorm_sub_elemScalarInterp_le {d k : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (Euc d) d) {ι : Type*} [Fintype ι] {ξ : ι → Euc d}
    (hξ : IsUnisolventRefNodes k ξ) {g q : Euc d → ℝ} (hg : ContinuousOn g K.closedInterior)
    (hq : q ∈ Module.polyFunSubmodule (Euc d) k) :
    scalarLInfNorm (g - elemScalarInterp K hξ g) K.closedInterior ≤
      (1 + simplicialLebesgueConst hξ) * scalarLInfNorm (g - q) K.closedInterior := by
  have hq_cont : ContinuousOn q K.closedInterior :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hq).1.continuous.continuousOn
  linarith [scalarLInfNorm_elemScalarInterp_triangle K hξ hg hq_cont,
    scalarLInfNorm_sub_elemScalarInterp_poly_le K hξ hg hq]

/-- **Elementwise vector Lebesgue stability bound**: $\|\boldsymbol{q} -
\boldsymbol{f}_h\|_{L_\infty(K)} \le \Lambda \|\boldsymbol{f} - \boldsymbol{q}\|_{L_\infty(K)}$
for componentwise degree-`≤ k` polynomials `q`. -/
theorem vecLInfNorm_sub_elemVecInterp_poly_le {d k : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (Euc d) d) {ι : Type*} [Fintype ι] {ξ : ι → Euc d}
    (hξ : IsUnisolventRefNodes k ξ) {f : Euc d → Euc d} (hf : ContinuousOn f K.closedInterior)
    {q : Fin d → Euc d → ℝ} (hq : ∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) :
    vecLInfNorm ((fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) - elemVecInterp K hξ f)
      K.closedInterior ≤
      simplicialLebesgueConst hξ *
        vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) K.closedInterior := by
  let Q : Euc d → Euc d := fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)
  have hQ_cont : ContinuousOn Q K.closedInterior := (continuous_toLp_poly hq).continuousOn
  refine toReal_eLpNorm_top_simplex_le_of_forall K
    (hQ_cont.sub (continuous_elemVecInterp K hξ f).continuousOn) fun x hx ↦ ?_
  have hrep : (Q - elemVecInterp K hξ f) x = elemVecInterp K hξ (Q - f) x := by
    rw [elemVecInterp_sub, elemVecInterp_reproduces_poly K hξ (p := Q) hq]
  rw [hrep, elemVecInterp_eq_sum_smul]
  calc
    ‖∑ j : ι, lagrangeBasisPoly hξ j (physToRefMap K x) • (Q - f) (physInterpPoint K ξ j)‖
      ≤ ∑ j : ι, |lagrangeBasisPoly hξ j (physToRefMap K x)| *
          ‖(Q - f) (physInterpPoint K ξ j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ∑ j : ι, |lagrangeBasisPoly hξ j (physToRefMap K x)| *
          vecLInfNorm (f - Q) K.closedInterior :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
          simpa [Pi.sub_apply, norm_sub_rev, vecLInfNorm_def] using
            norm_le_toReal_eLpNorm_top_simplex K (hf.sub hQ_cont)
              (physInterpPoint_mem_closedInterior K hξ j)) (abs_nonneg _)
    _ = (∑ j : ι, |lagrangeBasisPoly hξ j (physToRefMap K x)|) *
          vecLInfNorm (f - Q) K.closedInterior := (Finset.sum_mul _ _ _).symm
    _ ≤ simplicialLebesgueConst hξ * vecLInfNorm (f - Q) K.closedInterior :=
        mul_le_mul_of_nonneg_right
          (sum_abs_lagrangeBasisPoly_le hξ ((physToRefMap_mem_closedInterior_iff K x).mpr hx))
          (vecLInfNorm_nonneg _ _)

/-- **Elementwise vector Lebesgue error estimate**:
$\|\boldsymbol{f} - \boldsymbol{f}_h\|_{L_\infty(K)} \le (1 + \Lambda)
\|\boldsymbol{f} - \boldsymbol{q}\|_{L_\infty(K)}$ for componentwise degree-`≤ k` polynomials `q`.
-/
theorem vecLInfNorm_sub_elemVecInterp_le {d k : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (Euc d) d) {ι : Type*} [Fintype ι] {ξ : ι → Euc d}
    (hξ : IsUnisolventRefNodes k ξ) {f : Euc d → Euc d} (hf : ContinuousOn f K.closedInterior)
    {q : Fin d → Euc d → ℝ} (hq : ∀ i : Fin d, q i ∈ Module.polyFunSubmodule (Euc d) k) :
    vecLInfNorm (f - elemVecInterp K hξ f) K.closedInterior ≤
      (1 + simplicialLebesgueConst hξ) *
        vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) K.closedInterior := by
  let Q : Euc d → Euc d := fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)
  have hQ_cont : ContinuousOn Q K.closedInterior := (continuous_toLp_poly hq).continuousOn
  have hi_cont : ContinuousOn (elemVecInterp K hξ f) K.closedInterior :=
    (continuous_elemVecInterp K hξ f).continuousOn
  have htri : vecLInfNorm (f - elemVecInterp K hξ f) K.closedInterior ≤
      vecLInfNorm (f - Q) K.closedInterior +
        vecLInfNorm (Q - elemVecInterp K hξ f) K.closedInterior := by
    refine toReal_eLpNorm_top_simplex_le_of_forall K (hf.sub hi_cont) fun x hx ↦ ?_
    have hpt : ‖(f - elemVecInterp K hξ f) x‖ ≤
        ‖(f - Q) x‖ + ‖(Q - elemVecInterp K hξ f) x‖ := by
      simpa [Pi.sub_apply] using norm_sub_le_norm_sub_add_norm_sub (f x) (Q x)
        (elemVecInterp K hξ f x)
    exact hpt.trans (add_le_add
      (norm_le_toReal_eLpNorm_top_simplex K (hf.sub hQ_cont) hx)
      (norm_le_toReal_eLpNorm_top_simplex K (hQ_cont.sub hi_cont) hx))
  linarith [vecLInfNorm_sub_elemVecInterp_poly_le K hξ hf hq]

/-- `f - meshVecInterp T hξ f` belongs to $L^\infty(\Omega)$ when `ContinuousOn f Ω` (`d ≥ 1`). -/
theorem memLp_top_sub_meshVecInterp {d k : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {f : Euc d → Euc d} (hf : ContinuousOn f Ω) :
    MemLp (f - meshVecInterp T hξ f) ⊤ (volume.restrict Ω) := by
  subst hΩ
  exact (memLp_of_continuousOn_isCompact
    (T.isCompact_biUnion fun K _ ↦ FiniteElement.isCompact_closedInterior K) hf ⊤).sub
    (memLp_top_of_isBrokenVecPoly (isBrokenVecPoly_meshVecInterp hdisj hξ f))

/-- `f - meshVecInterp T hξ f` belongs to $L^2(\Omega)$ when `ContinuousOn f Ω` (`d ≥ 1`). -/
theorem memLp_two_sub_meshVecInterp {d k : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {f : Euc d → Euc d} (hf : ContinuousOn f Ω) :
    MemLp (f - meshVecInterp T hξ f) 2 (volume.restrict Ω) := by
  subst hΩ
  exact (memLp_of_continuousOn_isCompact
    (T.isCompact_biUnion fun K _ ↦ FiniteElement.isCompact_closedInterior K) hf 2).sub
    (memLp_two_of_isBrokenVecPoly (isBrokenVecPoly_meshVecInterp hdisj hξ f))

/-- **Global Mesh Lebesgue Quasi-Optimality Bound**: on a finite simplicial mesh `T` (`d ≥ 1`) with
`Ω = ⋃ K ∈ T, K.closedInterior` and pairwise-disjoint open element interiors, for every continuous
vector field `f` on `Ω` and every broken vector polynomial `fStar` of degree at most `k`,
$\|\boldsymbol{f} - \boldsymbol{f}_h\|_{L_\infty(\Omega)} \le (1 + \Lambda) \|\boldsymbol{f} -
\boldsymbol{f}^\ast\|_{L_\infty(\Omega)}$. -/
theorem vecLInfNorm_sub_meshVecInterp_le {d k : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {f fStar : Euc d → Euc d} (hf : ContinuousOn f Ω) (hfStar : IsBrokenVecPoly T k fStar) :
    vecLInfNorm (f - meshVecInterp T hξ f) Ω ≤
      (1 + simplicialLebesgueConst hξ) * vecLInfNorm (f - fStar) Ω := by
  have herr_memLp := memLp_top_sub_meshVecInterp hΩ hdisj hξ hf; subst hΩ
  have hffStar_memLp := (memLp_of_continuousOn_isCompact
    (T.isCompact_biUnion fun K _ ↦ FiniteElement.isCompact_closedInterior K) hf ⊤).sub
    (memLp_top_of_isBrokenVecPoly hfStar)
  let RHS : ℝ :=
    (1 + simplicialLebesgueConst hξ) * vecLInfNorm (f - fStar) (⋃ K ∈ T, K.closedInterior)
  have hbound : eLpNorm (f - meshVecInterp T hξ f) ⊤
      (volume.restrict (⋃ K ∈ T, K.closedInterior)) ≤ ENNReal.ofReal RHS := by
    rw [eLpNorm_exponent_top herr_memLp.aestronglyMeasurable]
    refine eLpNormEssSup_restrict_biUnion_le T (f - meshVecInterp T hξ f) fun K hKT ↦ ?_
    obtain ⟨q, hq, hfq⟩ := hfStar.2 K hKT
    have hK_le : volume.restrict K.closedInterior ≤
        volume.restrict (⋃ K' ∈ T, K'.closedInterior) :=
      Measure.restrict_mono (subset_biUnion_of_mem hKT) le_rfl
    have herr_K := herr_memLp.mono_measure hK_le
    have hstep : vecLInfNorm (f - meshVecInterp T hξ f) K.closedInterior ≤ RHS := by
      calc
        vecLInfNorm (f - meshVecInterp T hξ f) K.closedInterior
          = vecLInfNorm (f - elemVecInterp K hξ f) K.closedInterior := by
              rw [vecLInfNorm_def, vecLInfNorm_def, eLpNorm_congr_ae
                ((EventuallyEq.refl _ f).sub
                  (meshVecInterp_ae_eq_on_closedInterior hdisj hξ f K hKT))]
        _ ≤ (1 + simplicialLebesgueConst hξ) *
              vecLInfNorm (f - fun x ↦ WithLp.toLp 2 (fun i ↦ q i x)) K.closedInterior :=
            vecLInfNorm_sub_elemVecInterp_le K hξ (hf.mono (subset_biUnion_of_mem hKT)) hq
        _ = (1 + simplicialLebesgueConst hξ) * vecLInfNorm (f - fStar) K.closedInterior := by
            rw [vecLInfNorm_def, vecLInfNorm_def,
              eLpNorm_congr_ae ((EventuallyEq.refl _ f).sub hfq)]
        _ ≤ RHS := mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono hffStar_memLp.ne (eLpNorm_mono_measure (f - fStar) hK_le))
            (by linarith [simplicialLebesgueConst_pos hξ])
    rw [← eLpNorm_exponent_top herr_K.aestronglyMeasurable, ← ENNReal.ofReal_toReal herr_K.ne]
    exact ENNReal.ofReal_le_ofReal hstep
  rw [vecLInfNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by linarith [simplicialLebesgueConst_pos hξ]) (vecLInfNorm_nonneg _ _)) hbound

/-- **Global Mesh Lebesgue Quasi-Optimality Bound for Best Piecewise Polynomial Approximation**. -/
theorem vecLInfNorm_sub_meshVecInterp_le_of_bestApprox {d k : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {f fStar : Euc d → Euc d} (hf : ContinuousOn f Ω)
    (hfStar : IsBestPiecewiseVecPolyApprox Ω T k f fStar) :
    vecLInfNorm (f - meshVecInterp T hξ f) Ω ≤
      (1 + simplicialLebesgueConst hξ) * vecLInfNorm (f - fStar) Ω :=
  vecLInfNorm_sub_meshVecInterp_le hΩ hdisj hξ hf hfStar.1

/-- $L^\infty(\Omega)$ membership of `gradOn Ω v - meshGradInterp Ω T hξ v`. -/
theorem memLp_top_gradOn_sub_meshGradInterp {d k : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {v : Euc d → ℝ} (hv : ContinuousOn (gradOn Ω v) Ω) :
    MemLp (gradOn Ω v - meshGradInterp Ω T hξ v) ⊤ (volume.restrict Ω) :=
  memLp_top_sub_meshVecInterp hΩ hdisj hξ hv

/-- $L^2(\Omega)$ membership of `gradOn Ω v - meshGradInterp Ω T hξ v`. -/
theorem memLp_two_gradOn_sub_meshGradInterp {d k : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {v : Euc d → ℝ} (hv : ContinuousOn (gradOn Ω v) Ω) :
    MemLp (gradOn Ω v - meshGradInterp Ω T hξ v) 2 (volume.restrict Ω) :=
  memLp_two_sub_meshVecInterp hΩ hdisj hξ hv

/-- **Global Gradient Interpolation Lebesgue Error Bound**:
$\|\nabla v - (\nabla v)_h\|_{L_\infty(\Omega)} \le (1 + \Lambda)
\|\nabla v - (\nabla v)^\ast\|_{L_\infty(\Omega)}$ for any broken polynomial `gStar`. -/
theorem vecLInfNorm_gradOn_sub_meshGradInterp_le {d k : ℕ} [NeZero d] {Ω : Set (Euc d)}
    {T : Finset (Affine.Simplex ℝ (Euc d) d)} (hΩ : Ω = ⋃ K ∈ T, K.closedInterior)
    (hdisj : (T : Set (Affine.Simplex ℝ (Euc d) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior))
    {ι : Type*} [Fintype ι] {ξ : ι → Euc d} (hξ : IsUnisolventRefNodes k ξ)
    {v : Euc d → ℝ} {gStar : Euc d → Euc d}
    (hv : ContinuousOn (gradOn Ω v) Ω) (hgStar : IsBrokenVecPoly T k gStar) :
    vecLInfNorm (gradOn Ω v - meshGradInterp Ω T hξ v) Ω ≤
      (1 + simplicialLebesgueConst hξ) * vecLInfNorm (gradOn Ω v - gStar) Ω :=
  vecLInfNorm_sub_meshVecInterp_le hΩ hdisj hξ hv hgStar

end Papers.arxiv_2412_02551

end
