module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Wu, "Simulating Irregular Symmetry
   Breaking in Gut Cross Sections Using a Novel Energy-Optimization Approach in
   Growth-Elasticity", arXiv:2402.10923, https://arxiv.org/abs/2402.10923. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10923.MeshDefs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Rayleigh–Ritz Assembly, Galerkin Equivalence, Sparse Hessian, and Continuation

Mesh-level Rayleigh–Ritz assembly under standard Lean axioms on a planar triangulation with
clamped Dirichlet boundary nodes: nodal gradient and force equilibrium, global Rayleigh–Ritz vs.
$P_1$ Bubnov–Galerkin equivalence, $2 \times 2$ neo-Hookean Hessian assembly and sparsity across
heterogeneous/bilayer moduli and growth tensors without special interface treatment, stress-free
$\mathrm{SO}(2)$ positive semidefiniteness, and continuation and saddle-escape protocols.

## Main declarations
- Nodal assembly & force balance: `assembledNodalGrad`, `assembledNodalForce`, `elemPullbackCLM`,
  `hasGradientAt_globalEnergy`, `criticalPoint_iff_nodalForce_balance`.
- Galerkin $P_1$ equivalence: `freeTestNodalMap`, `elemTestMotion`, `globalGalerkinResidual`,
  `globalGalerkinResidual_eq_inner_gradient`, `rayleighRitz_critical_iff_bubnovGalerkin`.
- Sparse neo-Hookean Hessian: `assembledHessianBlock`, `contDiffAt_globalNeoHookeanEnergy`,
  `hessianMat_globalNeoHookeanEnergy_apply`,
  `hessianMat_globalNeoHookeanEnergy_eq_zero_of_not_adjacent`,
  `posSemidef_hessianMat_globalNeoHookeanEnergy_of_isSO2`.
- Continuation & saddle-escape protocols: `forwardContinuation`, `saddleBranchSearch`,
  `backwardContinuation`, `exists_saddleBranchSearch_init_energy_lt`,
  `exists_saddleBranchSearch_stageOne_escape`, `exists_globalNeoHookean_saddle_escape_init`.

## Source correspondence
Abstract (line 164), Section 1 (line 221), Section 3.1–3.3 (`\label{Energy_d}`, lines 333–419), and
Section 4 (lines 426, 524) of
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_10923

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

local notation "E[" ι "]" => EuclideanSpace ℝ ι
local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℝ

private lemma ccw_tri {V T : Type*} {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (α : T) : IsCounterclockwiseTri (M.elemRefCoord α) :=
  PlanarTriangulation.allCounterclockwise_iff.mp hM α
private lemma ccw_det_ne {V T : Type*} {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (α : T) : (triEdgeMat (M.elemRefCoord α) 0).det ≠ 0 :=
  (isCounterclockwiseTri_iff.mp (ccw_tri hM α)).ne'
private lemma nonsing_det_ne {V T : Type*} {M : PlanarTriangulation V T}
    {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u) (α : T) :
    (triEdgeMat (M.elemDeformedCoord u α) 0).det ≠ 0 :=
  PlanarTriangulation.isNonsingularDeformation_iff.mp hu α
private lemma euclid_sum_apply {α κ : Type*} (s : Finset α) (f : α → E[κ]) (p : κ) :
    (∑ a ∈ s, f a) p = ∑ a ∈ s, f a p := by rw [WithLp.ofLp_sum, Finset.sum_apply]
private lemma triEdgeMat_eq_sum_update (ψ : Fin 3 → E[Fin 2]) :
    triEdgeMat ψ 0 = ∑ j : Fin 3, triEdgeMat (Function.update 0 j (ψ j)) 0 := by
  ext r c; rw [Matrix.sum_apply, Fin.sum_univ_three]; fin_cases c <;> simp <;> ring

/-! ### 1. Global Nodal Gradient Assembly, Element Pullback, and Nodal Force Balance -/

namespace PlanarTriangulation
/-- Finite set $\{\alpha_v\}$ of mesh triangles `α : T` incident to node `v : V`. -/
def incidentTriangles {V T : Type*} [Fintype T] [DecidableEq V]
    (M : PlanarTriangulation V T) (v : V) : Finset T :=
  Finset.univ.filter fun α ↦ ∃ j : Fin 3, M.triVertices α j = v
/-- Membership characterization for `PlanarTriangulation.incidentTriangles`. -/
@[simp, grind =] lemma mem_incidentTriangles {V T : Type*} [Fintype T] [DecidableEq V]
    {M : PlanarTriangulation V T} {v : V} {α : T} :
    α ∈ M.incidentTriangles v ↔ ∃ j : Fin 3, M.triVertices α j = v := by simp [incidentTriangles]
/-- Local vertex index in `Fin 3` matching `v` on triangle `α` (defaulting to `2` when absent). -/
def localVertexIdx {V T : Type*} [DecidableEq V]
    (M : PlanarTriangulation V T) (α : T) (v : V) : Fin 3 :=
  if M.triVertices α 0 = v then 0 else if M.triVertices α 1 = v then 1 else 2
/-- Whenever `v` is a vertex of `α`, `localVertexIdx` recovers a local index with vertex `v`. -/
theorem triVertices_localVertexIdx {V T : Type*} [DecidableEq V] (M : PlanarTriangulation V T)
    {α : T} {v : V} (h : ∃ j : Fin 3, M.triVertices α j = v) :
    M.triVertices α (M.localVertexIdx α v) = v := by
  rcases h with ⟨j, rfl⟩; unfold localVertexIdx; fin_cases j <;> split_ifs <;> simp_all
end PlanarTriangulation

section NodalAssemblyDefs
variable {V T : Type*} [Fintype T] [DecidableEq V] (M : PlanarTriangulation V T)
  (W : T → Mat2 → ℝ) (G : T → Mat2) (u : E[M.FreeNode × Fin 2]) (k : M.FreeNode)
/-- Assembled analytical global nodal energy gradient at free node `k : M.FreeNode`. -/
def assembledNodalGrad : E[Fin 2] := ∑ α : T, ∑ j : Fin 3, if M.triVertices α j = k.1 then
  elemNodalGradFormula (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α) j else 0
/-- Definitional formula for `assembledNodalGrad`. -/
lemma assembledNodalGrad_def : assembledNodalGrad M W G u k = ∑ α : T, ∑ j : Fin 3,
    if M.triVertices α j = k.1 then
      elemNodalGradFormula (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α) j
    else 0 := by rfl
/-- Assembled global nodal mechanical force exerted on free node `k : M.FreeNode`. -/
def assembledNodalForce : E[Fin 2] := ∑ α : T, ∑ j : Fin 3, if M.triVertices α j = k.1 then
  elemNodalForce (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α) j else 0
/-- Definitional formula for `assembledNodalForce`. -/
lemma assembledNodalForce_def : assembledNodalForce M W G u k = ∑ α : T, ∑ j : Fin 3,
    if M.triVertices α j = k.1 then
      elemNodalForce (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α) j else 0 := by rfl
/-- The assembled global nodal mechanical force equals `-assembledNodalGrad`. -/
@[simp] theorem assembledNodalForce_eq_neg_assembledNodalGrad :
    assembledNodalForce M W G u k = -assembledNodalGrad M W G u k := by
  simp only [assembledNodalForce_def, assembledNodalGrad_def, elemNodalForce_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
end NodalAssemblyDefs

/-- Incident-triangle sum representation of `assembledNodalGrad` on a counterclockwise mesh. -/
theorem assembledNodalGrad_eq_sum_incident {V T : Type*} [Fintype T] [DecidableEq V]
    {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise) (W : T → Mat2 → ℝ) (G : T → Mat2)
    (u : E[M.FreeNode × Fin 2]) (k : M.FreeNode) :
    assembledNodalGrad M W G u k = ∑ α ∈ M.incidentTriangles k.1,
      elemNodalGradFormula (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α)
        (M.localVertexIdx α k.1) := by
  rw [assembledNodalGrad_def, ← Finset.sum_subset (Finset.subset_univ (M.incidentTriangles k.1))]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    have huniq (j : Fin 3) : M.triVertices α j = k.1 ↔ j = M.localVertexIdx α k.1 := by
      conv_lhs => rw [← M.triVertices_localVertexIdx (M.mem_incidentTriangles.mp hα)]
      exact (hM.injective_triVertices α).eq_iff
    simp [huniq]
  · exact fun α _ hα ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [show M.triVertices α j ≠ k.1 from fun h ↦ hα (M.mem_incidentTriangles.mpr ⟨j, h⟩)]

/-- Clamped reference-coordinate 6-vector of triangle `α` (`0` on free nodes, else `refCoord`). -/
def elemClampedVec {V T : Type*} (M : PlanarTriangulation V T) (α : T) : E[Fin 3 × Fin 2] :=
  WithLp.toLp 2 fun p ↦
    if M.isFreeNode (M.triVertices α p.1) = true then 0 else M.refCoord (M.triVertices α p.1) p.2
/-- Coordinate evaluation of `elemClampedVec`. -/
@[simp, grind =] lemma elemClampedVec_apply {V T : Type*} (M : PlanarTriangulation V T) (α : T)
    (j : Fin 3) (i : Fin 2) : elemClampedVec M α (j, i) =
      if M.isFreeNode (M.triVertices α j) = true then 0
      else M.refCoord (M.triVertices α j) i := by rfl

section PullbackDefs
variable {V T : Type*} [Fintype V] (M : PlanarTriangulation V T)
/-- Continuous linear element-restriction map extracting free-node coordinates on triangle `α`. -/
def elemPullbackCLM (α : T) : E[M.FreeNode × Fin 2] →L[ℝ] E[Fin 3 × Fin 2] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun p ↦ if h : M.isFreeNode (M.triVertices α p.1) = true then
        u (⟨M.triVertices α p.1, h⟩, p.2) else 0
      map_add' := fun _ _ ↦ by ext ⟨j, i⟩; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext ⟨j, i⟩; dsimp; split_ifs <;> simp }
/-- Coordinate evaluation of `elemPullbackCLM`. -/
@[simp, grind =] lemma elemPullbackCLM_apply (α : T) (u : E[M.FreeNode × Fin 2])
    (j : Fin 3) (i : Fin 2) : elemPullbackCLM M α u (j, i) =
      if h : M.isFreeNode (M.triVertices α j) = true then
        u (⟨M.triVertices α j, h⟩, i) else 0 := by rfl
/-- Affine decomposition of `nodesToElemVec (M.elemDeformedCoord u α)`. -/
theorem nodesToElemVec_elemDeformedCoord (u : E[M.FreeNode × Fin 2]) (α : T) :
    nodesToElemVec (M.elemDeformedCoord u α) = elemPullbackCLM M α u + elemClampedVec M α := by
  ext ⟨j, i⟩; simp only [nodesToElemVec_apply, PlanarTriangulation.elemDeformedCoord_apply,
    PlanarTriangulation.fullNodalMap_def, PiLp.add_apply, elemPullbackCLM_apply,
    elemClampedVec_apply]; split_ifs <;> simp
end PullbackDefs

private lemma globalEnergy_eq_sum_pullback {V T : Type*} [Fintype V] [Fintype T]
    (M : PlanarTriangulation V T) (W : T → Mat2 → ℝ) (G : T → Mat2) :
    globalEnergy M W G = fun v ↦ ∑ α : T, elemEnergyVec (W α) (M.elemRefCoord α) (G α)
      (elemPullbackCLM M α v + elemClampedVec M α) := by
  ext v; rw [globalEnergy_def]; exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← nodesToElemVec_elemDeformedCoord M v α, elemEnergyVec_nodesToElemVec]
private def elemPushforwardCLM {V T : Type*} [Fintype V] [DecidableEq V]
    (M : PlanarTriangulation V T) (α : T) : E[Fin 3 × Fin 2] →L[ℝ] E[M.FreeNode × Fin 2] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun p ↦
        ∑ j : Fin 3, if M.triVertices α j = p.1.1 then w (j, p.2) else 0
      map_add' := fun _ _ ↦ by ext ⟨k, i⟩; simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
                               exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext ⟨k, i⟩; simp only [RingHom.id_apply, PiLp.smul_apply,
                                  smul_eq_mul, Finset.mul_sum]
                                exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp }
@[simp] private lemma elemPushforwardCLM_apply {V T : Type*} [Fintype V] [DecidableEq V]
    (M : PlanarTriangulation V T) (α : T) (w : E[Fin 3 × Fin 2]) (k : M.FreeNode) (i : Fin 2) :
    elemPushforwardCLM M α w (k, i) =
      ∑ j : Fin 3, if M.triVertices α j = k.1 then w (j, i) else 0 := by rfl
private lemma sum_elemPushforwardCLM_grad {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (M : PlanarTriangulation V T) (W : T → Mat2 → ℝ) (G : T → Mat2) (v : E[M.FreeNode × Fin 2]) :
    (∑ α : T, elemPushforwardCLM M α (nodesToElemVec
      (elemNodalGradFormula (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord v α)))) =
      WithLp.toLp 2 fun p : M.FreeNode × Fin 2 ↦ assembledNodalGrad M W G v p.1 p.2 := by
  ext ⟨k, i⟩; rw [euclid_sum_apply]; simp only [assembledNodalGrad_def, elemPushforwardCLM_apply,
    nodesToElemVec_apply, euclid_sum_apply, apply_ite (fun x : E[Fin 2] ↦ x i), PiLp.zero_apply]
private lemma inner_elemPullbackCLM {V T : Type*} [Fintype V] [DecidableEq V]
    (M : PlanarTriangulation V T) (α : T) (w : E[Fin 3 × Fin 2]) (δu : E[M.FreeNode × Fin 2]) :
    ⟪w, elemPullbackCLM M α δu⟫_ℝ = ⟪elemPushforwardCLM M α w, δu⟫_ℝ := by
  have hnode (j : Fin 3) (i : Fin 2) : (if h : M.isFreeNode (M.triVertices α j) = true then
      δu (⟨M.triVertices α j, h⟩, i) else 0) * w (j, i) =
      ∑ k : M.FreeNode, δu (k, i) * (if M.triVertices α j = k.1 then w (j, i) else 0) := by
    by_cases hj : M.isFreeNode (M.triVertices α j) = true
    · simp [hj, show ∀ k : M.FreeNode, M.triVertices α j = k.1 ↔ k = ⟨M.triVertices α j, hj⟩ from
        fun _ ↦ by rw [Subtype.ext_iff, eq_comm]]
    · simp [hj, show ∀ k : M.FreeNode, M.triVertices α j ≠ k.1 from fun k heq ↦ hj (heq ▸ k.2)]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, elemPullbackCLM_apply,
    elemPushforwardCLM_apply, RCLike.inner_apply, RCLike.conj_to_real, hnode]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (Finset.mul_sum _ _ _).symm

private def elemElasticDeformationVecCLM (X : Fin 3 → E[Fin 2]) (G : Mat2) :
    E[Fin 3 × Fin 2] →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ elemElasticDeformation X (elemVecToNodes y) G
      map_add' := fun y₁ y₂ ↦ by
        rw [elemElasticDeformation_def, elemElasticDeformation_def, elemElasticDeformation_def,
          ← add_mul, ← add_mul]; congr 2; ext r c; fin_cases c <;> simp <;> ring
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, elemElasticDeformation_def, elemElasticDeformation_def,
          ← smul_mul_assoc, ← smul_mul_assoc]
        congr 2; ext r c'; fin_cases c' <;> simp [mul_sub] }
private lemma hasFDerivAt_elemEnergyVec {W : Mat2 → ℝ} {X : Fin 3 → E[Fin 2]}
    (hX : (triEdgeMat X 0).det ≠ 0) {G : Mat2} (hG : G.det ≠ 0) {φ : Fin 3 → E[Fin 2]}
    (hφ : (triEdgeMat φ 0).det ≠ 0) (hW : DifferentiableAt ℝ W (elemElasticDeformation X φ G)) :
    HasFDerivAt (elemEnergyVec W X G)
      (toDual ℝ E[Fin 3 × Fin 2] (nodesToElemVec (elemNodalGradFormula W X G φ)))
      (nodesToElemVec φ) := by
  let L := elemElasticDeformationVecCLM X G
  have hL : L (nodesToElemVec φ) = elemElasticDeformation X φ G := by
    change elemElasticDeformation X (elemVecToNodes (nodesToElemVec φ)) G = _
    rw [elemVecToNodes_nodesToElemVec]
  have hW_comp : HasFDerivAt (fun y ↦ W (L y))
      ((frobInnerSL (matrixGrad W (elemElasticDeformation X φ G))).comp L)
      (nodesToElemVec φ) := by
    have hc := (hasFDerivAt_matrixGrad (hL.symm ▸ hW)).comp (nodesToElemVec φ) L.hasFDerivAt
    rwa [hL] at hc
  rw [show elemEnergyVec W X G = fun y ↦ growthJacobian G * W (L y) * triSignedArea X from
    funext fun y ↦ by rw [elemEnergyVec_def, elemEnergy_def]; rfl]
  refine ((hW_comp.const_mul (growthJacobian G)).mul_const (triSignedArea X)).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  have hw : elemElasticDeformation X (elemVecToNodes w) G =
      ∑ j : Fin 3, elemElasticDeformation X (Function.update 0 j (elemVecToNodes w j)) G := by
    simp only [elemElasticDeformation_def, triEdgeMat_eq_sum_update (elemVecToNodes w),
      Finset.sum_mul]
  have ht (j : Fin 3) :=
    let ⟨h1, h2, h3, h4, h5, h6⟩ := appendixA_nodal_grad_chain W hX hG hφ j (elemVecToNodes w j)
    ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
  have hi : ⟪nodesToElemVec (elemNodalGradFormula W X G φ), w⟫_ℝ =
      ∑ j : Fin 3, ⟪elemNodalGradFormula W X G φ j, elemVecToNodes w j⟫_ℝ := by
    conv_lhs => rw [← nodesToElemVec_elemVecToNodes w, inner_nodesToElemVec]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, frobInnerSL_apply, smul_eq_mul,
    toDual_apply_apply, hi, L, elemElasticDeformationVecCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hw,
    Fin.sum_univ_three, Matrix.frobInner_add_right, ← ht 0, ← ht 1, ← ht 2]; ring

section GlobalGradient
variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
/-- Exact Euclidean `HasGradientAt` formula for `globalEnergy` on a counterclockwise mesh. -/
theorem hasGradientAt_globalEnergy {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise)
    {W : T → Mat2 → ℝ} {G : T → Mat2} (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]}
    (hu : M.IsNonsingularDeformation u) (hW : ∀ α, DifferentiableAt ℝ (W α)
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α))) :
    HasGradientAt (globalEnergy M W G)
      (WithLp.toLp 2 fun p : M.FreeNode × Fin 2 ↦ assembledNodalGrad M W G u p.1 p.2) u := by
  rw [hasGradientAt_iff_hasFDerivAt, globalEnergy_eq_sum_pullback]
  have hterm (α : T) : HasFDerivAt
      (fun v ↦ elemEnergyVec (W α) (M.elemRefCoord α) (G α)
        (elemPullbackCLM M α v + elemClampedVec M α))
      (toDual ℝ E[M.FreeNode × Fin 2] (elemPushforwardCLM M α (nodesToElemVec
        (elemNodalGradFormula (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α))))) u := by
    have hE := hasFDerivAt_elemEnergyVec (ccw_det_ne hM α) (hG α) (nonsing_det_ne hu α) (hW α)
    rw [nodesToElemVec_elemDeformedCoord M u α] at hE
    exact (hE.comp u (((elemPullbackCLM M α).hasFDerivAt (x := u)).add_const _)).congr_fderiv
      (ContinuousLinearMap.ext fun δu ↦ inner_elemPullbackCLM M α _ δu)
  refine (HasFDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) ↦ hterm α).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp only [sum_apply, toDual_apply_apply, ← sum_inner, sum_elemPushforwardCLM_grad]
/-- Componentwise evaluation of `gradient (globalEnergy M W G) u` at `(k, i)`. -/
theorem gradient_globalEnergy_apply {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise)
    {W : T → Mat2 → ℝ} {G : T → Mat2} (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]}
    (hu : M.IsNonsingularDeformation u) (hW : ∀ α, DifferentiableAt ℝ (W α)
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)))
    (k : M.FreeNode) (i : Fin 2) :
    gradient (globalEnergy M W G) u (k, i) = assembledNodalGrad M W G u k i := by
  rw [(hasGradientAt_globalEnergy hM hG hu hW).gradient]
/-- Energy criticality `gradient (globalEnergy M W G) u = 0` holds iff mechanical nodal force
balance `assembledNodalForce M W G u k = 0` holds at every free node `k : M.FreeNode`. -/
theorem criticalPoint_iff_nodalForce_balance {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) {W : T → Mat2 → ℝ} {G : T → Mat2} (hG : ∀ α, (G α).det ≠ 0)
    {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u)
    (hW : ∀ α, DifferentiableAt ℝ (W α)
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α))) :
    gradient (globalEnergy M W G) u = 0 ↔
      ∀ k : M.FreeNode, assembledNodalForce M W G u k = 0 := by
  refine ⟨fun hcrit k ↦ ?_, fun hbal ↦ ?_⟩
  · rw [assembledNodalForce_eq_neg_assembledNodalGrad, neg_eq_zero]
    ext i; simp [← gradient_globalEnergy_apply hM hG hu hW k i, hcrit]
  · ext ⟨k, i⟩; simp [gradient_globalEnergy_apply hM hG hu hW k i,
      neg_eq_zero.mp (assembledNodalForce_eq_neg_assembledNodalGrad M W G u k ▸ hbal k)]
end GlobalGradient

/-! ### 2. Global Rayleigh–Ritz Criticality $\iff$ Bubnov–Galerkin $P_1$ Weak Formulation -/

section TestMotionDefs
variable {V T : Type*} (M : PlanarTriangulation V T) (δu : E[M.FreeNode × Fin 2])
/-- Clamped-zero nodal virtual displacement map extending `δu` by `0` on fixed boundary nodes. -/
def freeTestNodalMap (v : V) : E[Fin 2] :=
  if hv : M.isFreeNode v = true then WithLp.toLp 2 fun i ↦ δu (⟨v, hv⟩, i) else 0
/-- Definitional formula for `freeTestNodalMap`. -/
lemma freeTestNodalMap_def (v : V) :
    freeTestNodalMap M δu v =
      if hv : M.isFreeNode v = true then WithLp.toLp 2 fun i ↦ δu (⟨v, hv⟩, i) else 0 := by rfl
/-- Evaluation of `freeTestNodalMap` at a free node `k : M.FreeNode`. -/
@[simp, grind =] lemma freeTestNodalMap_free (k : M.FreeNode) (i : Fin 2) :
    freeTestNodalMap M δu k.1 i = δu (k, i) := by simp [freeTestNodalMap_def, k.2]
/-- Clamped Dirichlet boundary vanishing of `freeTestNodalMap` when `M.isFreeNode v = false`. -/
@[simp, grind =] lemma freeTestNodalMap_clamped {v : V} (hv : M.isFreeNode v = false) :
    freeTestNodalMap M δu v = 0 := by simp [freeTestNodalMap_def, hv]
/-- Elementwise affine $P_1$ Lagrange virtual displacement field on triangle `α` for `δu`. -/
def elemTestMotion (α : T) (Y : E[Fin 2]) : E[Fin 2] :=
  ∑ j : Fin 3, triBaryCoord (M.elemRefCoord α) j Y • freeTestNodalMap M δu (M.triVertices α j)
/-- Definitional formula for `elemTestMotion`. -/
lemma elemTestMotion_def (α : T) (Y : E[Fin 2]) :
    elemTestMotion M δu α Y =
      ∑ j : Fin 3, triBaryCoord (M.elemRefCoord α) j Y •
        freeTestNodalMap M δu (M.triVertices α j) := by rfl
/-- Exact nodal interpolation of `elemTestMotion` at the three vertices of triangle `α`. -/
@[simp] theorem elemTestMotion_vertex {α : T} (hX : (triEdgeMat (M.elemRefCoord α) 0).det ≠ 0)
    (j : Fin 3) :
    elemTestMotion M δu α (M.refCoord (M.triVertices α j)) =
      freeTestNodalMap M δu (M.triVertices α j) := by
  rw [← M.elemRefCoord_apply α j, elemTestMotion_def,
    ← elemAffineMotion_eq_sum_triBaryCoord hX, elemAffineMotion_vertex hX]
end TestMotionDefs

/-- Global Bubnov–Galerkin $P_1$ internal virtual work residual over all mesh triangles. -/
def globalGalerkinResidual {V T : Type*} [Fintype T] (M : PlanarTriangulation V T)
    (W : T → Mat2 → ℝ) (G : T → Mat2) (u δu : E[M.FreeNode × Fin 2]) : ℝ :=
  ∑ α : T, ∫ Y in triDomain (M.elemRefCoord α), Matrix.frobInner (firstPiolaKirchhoff (W α)
    (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)) (G α))
    (Matrix.deformationMatrix (elemTestMotion M δu α) Y)
/-- Definitional formula for `globalGalerkinResidual`. -/
lemma globalGalerkinResidual_def {V T : Type*} [Fintype T] (M : PlanarTriangulation V T)
    (W : T → Mat2 → ℝ) (G : T → Mat2) (u δu : E[M.FreeNode × Fin 2]) :
    globalGalerkinResidual M W G u δu = ∑ α : T, ∫ Y in triDomain (M.elemRefCoord α),
      Matrix.frobInner (firstPiolaKirchhoff (W α)
        (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)) (G α))
        (Matrix.deformationMatrix (elemTestMotion M δu α) Y) := by rfl

/-- Exact Riesz representation of `globalGalerkinResidual` via `gradient (globalEnergy M W G)`. -/
theorem globalGalerkinResidual_eq_inner_gradient {V T : Type*} [Fintype V] [Fintype T]
    {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise) {W : T → Mat2 → ℝ} {G : T → Mat2}
    (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u)
    (hW : ∀ α, DifferentiableAt ℝ (W α)
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)))
    (δu : E[M.FreeNode × Fin 2]) :
    globalGalerkinResidual M W G u δu = ⟪gradient (globalEnergy M W G) u, δu⟫_ℝ := by
  classical
  rw [globalGalerkinResidual_def, (hasGradientAt_globalEnergy hM hG hu hW).gradient,
    ← sum_elemPushforwardCLM_grad, sum_inner]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let Pmat := firstPiolaKirchhoff (W α)
    (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)) (G α)
  let ψ : Fin 3 → E[Fin 2] := fun j ↦ freeTestNodalMap M δu (M.triVertices α j)
  have htest : elemTestMotion M δu α = elemAffineMotion (M.elemRefCoord α) ψ :=
    funext fun Z ↦ (elemTestMotion_def M δu α Z).trans
      (elemAffineMotion_eq_sum_triBaryCoord (ccw_det_ne hM α) ψ Z).symm
  have hupd (j : Fin 3) : (fun Z ↦ triBaryCoord (M.elemRefCoord α) j Z • ψ j) =
      elemAffineMotion (M.elemRefCoord α) (Function.update 0 j (ψ j)) := by
    ext Z i; rw [elemAffineMotion_eq_sum_triBaryCoord (ccw_det_ne hM α), Fin.sum_univ_three]
    fin_cases j <;> simp
  have h1 (Y : E[Fin 2]) :
      Matrix.frobInner Pmat (Matrix.deformationMatrix (elemTestMotion M δu α) Y) =
        ∑ j : Fin 3, Matrix.frobInner Pmat
          (elemDeformationGrad (M.elemRefCoord α) (Function.update 0 j (ψ j))) := by
    have hd : elemDeformationGrad (M.elemRefCoord α) ψ =
        ∑ j : Fin 3, elemDeformationGrad (M.elemRefCoord α) (Function.update 0 j (ψ j)) := by
      simp only [elemDeformationGrad_def, triEdgeMat_eq_sum_update ψ, Finset.sum_mul]
    rw [htest, deformationMatrix_elemAffineMotion, hd, Fin.sum_univ_three,
      Fin.sum_univ_three, Matrix.frobInner_add_right, Matrix.frobInner_add_right]
  have hint : (∫ Y in triDomain (M.elemRefCoord α),
        Matrix.frobInner Pmat (Matrix.deformationMatrix (elemTestMotion M δu α) Y)) =
      ∑ j : Fin 3, ∫ Y in triDomain (M.elemRefCoord α), Matrix.frobInner Pmat
        (Matrix.deformationMatrix (fun Z ↦ triBaryCoord (M.elemRefCoord α) j Z • ψ j) Y) := by
    simp only [h1, MeasureTheory.setIntegral_const, Finset.smul_sum, hupd,
      deformationMatrix_elemAffineMotion]
  rw [hint, ← inner_elemPullbackCLM M α, ← nodesToElemVec_elemVecToNodes (elemPullbackCLM M α δu),
    inner_nodesToElemVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bubnovGalerkin_residual_eq_inner_elemNodalGradFormula (W α)
    (ccw_tri hM α) (hG α) (nonsing_det_ne hu α) j (ψ j)]
  congr 1; ext i; simp [ψ, freeTestNodalMap_def]; split_ifs <;> rfl

/-- Global Rayleigh–Ritz vs. Bubnov–Galerkin $P_1$ equivalence for `globalEnergy M W G`. -/
theorem rayleighRitz_critical_iff_bubnovGalerkin {V T : Type*} [Fintype V] [Fintype T]
    {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise) {W : T → Mat2 → ℝ} {G : T → Mat2}
    (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u)
    (hW : ∀ α, DifferentiableAt ℝ (W α)
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α))) :
    gradient (globalEnergy M W G) u = 0 ↔
      ∀ δu : E[M.FreeNode × Fin 2], globalGalerkinResidual M W G u δu = 0 := by
  refine ⟨fun hcrit δu ↦ ?_, fun hgal ↦ ?_⟩
  · rw [globalGalerkinResidual_eq_inner_gradient hM hG hu hW δu, hcrit, inner_zero_left]
  · have h0 := hgal (gradient (globalEnergy M W G) u)
    rwa [globalGalerkinResidual_eq_inner_gradient hM hG hu hW, inner_self_eq_zero] at h0

/-! ### 3. Global Sparse Analytical Neo-Hookean Hessian Assembly and Sparsity -/

section HessianBlockDefs
variable {V T : Type*} [Fintype T] [DecidableEq V] (M : PlanarTriangulation V T)
  (μ K : T → ℝ) (G : T → Mat2) (u : E[M.FreeNode × Fin 2]) (k₁ k₂ : M.FreeNode)
/-- Assembled global $2 \times 2$ neo-Hookean Hessian block between free nodes `k₁` and `k₂`. -/
def assembledHessianBlock : Mat2 := ∑ α : T, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
  if M.triVertices α j₁ = k₁.1 ∧ M.triVertices α j₂ = k₂.1 then
    elemHessianBlock (μ α) (K α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α) j₁ j₂ else 0
/-- Definitional formula for `assembledHessianBlock`. -/
lemma assembledHessianBlock_def : assembledHessianBlock M μ K G u k₁ k₂ =
    ∑ α : T, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
      if M.triVertices α j₁ = k₁.1 ∧ M.triVertices α j₂ = k₂.1 then
        elemHessianBlock (μ α) (K α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α) j₁ j₂
      else 0 := by rfl
/-- Block-transpose symmetry `(assembledHessianBlock M μ K G u k₁ k₂)ᵀ = ... k₂ k₁`. -/
theorem transpose_assembledHessianBlock :
    (assembledHessianBlock M μ K G u k₁ k₂)ᵀ = assembledHessianBlock M μ K G u k₂ k₁ := by
  simp only [assembledHessianBlock_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
  by_cases h : M.triVertices α j₁ = k₁.1 ∧ M.triVertices α j₂ = k₂.1
  · simp [h, transpose_elemHessianBlock]
  · simp [h, show ¬ (M.triVertices α j₂ = k₂.1 ∧ M.triVertices α j₁ = k₁.1) from
      fun h2 ↦ h ⟨h2.2, h2.1⟩]
end HessianBlockDefs

/-- Non-adjacent block sparsity: `assembledHessianBlock M μ K G u k₁ k₂ = 0` when unshared. -/
theorem assembledHessianBlock_eq_zero_of_not_adjacent {V T : Type*} [Fintype T] [DecidableEq V]
    {M : PlanarTriangulation V T} (μ K : T → ℝ) (G : T → Mat2) (u : E[M.FreeNode × Fin 2])
    {k₁ k₂ : M.FreeNode}
    (hadj : ¬ ∃ α : T, (∃ j₁, M.triVertices α j₁ = k₁.1) ∧ (∃ j₂, M.triVertices α j₂ = k₂.1)) :
    assembledHessianBlock M μ K G u k₁ k₂ = 0 := by
  rw [assembledHessianBlock_def]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun j₁ _ ↦ ?_
  exact Finset.sum_eq_zero fun j₂ _ ↦ by
    simp [show ¬ (M.triVertices α j₁ = k₁.1 ∧ M.triVertices α j₂ = k₂.1) from
      fun ⟨h1, h2⟩ ↦ hadj ⟨α, ⟨j₁, h1⟩, ⟨j₂, h2⟩⟩]

/-- $C^2$ Fréchet regularity of `globalNeoHookeanEnergy M μ K G` at any nonsingular state `u`. -/
theorem contDiffAt_globalNeoHookeanEnergy {V T : Type*} [Fintype V] [Fintype T]
    {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise) (μ K : T → ℝ) {G : T → Mat2}
    (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u) :
    ContDiffAt ℝ 2 (globalNeoHookeanEnergy M μ K G) u := by
  rw [funext (globalNeoHookeanEnergy_def M μ K G), globalEnergy_eq_sum_pullback]
  refine ContDiffAt.sum fun α _ ↦ ?_
  have hE := contDiffAt_elemEnergyVec_neoHookean (μ α) (K α)
    (ccw_det_ne hM α) (hG α) (nonsing_det_ne hu α)
  rw [nodesToElemVec_elemDeformedCoord M u α] at hE
  exact hE.comp u (((elemPullbackCLM M α).contDiff.add contDiff_const).contDiffAt.of_le le_top)

private lemma differentiableAt_neoHookean_elem {V T : Type*} {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (μ K : T → ℝ) {G : T → Mat2} (hG : ∀ α, (G α).det ≠ 0)
    {v : E[M.FreeNode × Fin 2]} (hv : M.IsNonsingularDeformation v) (α : T) :
    DifferentiableAt ℝ (neoHookeanEnergy (μ α) (K α))
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord v α) (G α)) := by
  have hJg : growthJacobian (G α) ≠ 0 := by rw [growthJacobian_def]; exact hG α
  exact differentiableAt_neoHookeanEnergy (μ α) (K α)
    ((det_elemElasticDeformation (ccw_det_ne hM α) (hG α) _).symm ▸
      div_ne_zero (nonsing_det_ne hv α) (mul_ne_zero hJg (ccw_det_ne hM α)))
private lemma isNonsingularDeformation_of_isSO2 {V T : Type*} {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) {G : T → Mat2} (hG : ∀ α, 0 < growthJacobian (G α))
    {u : E[M.FreeNode × Fin 2]} (hFe : ∀ α,
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)).IsSO2) :
    M.IsNonsingularDeformation u :=
  PlanarTriangulation.isNonsingularDeformation_iff.mpr fun α ↦ by
    have hX := isCounterclockwiseTri_iff.mp (ccw_tri hM α)
    have hG_ne : (G α).det ≠ 0 := by have := (hG α).ne'; rwa [growthJacobian_def] at this
    have hd := det_elemElasticDeformation hX.ne' hG_ne (M.elemDeformedCoord u α)
    rw [(hFe α).det_eq_one, eq_div_iff (mul_pos (hG α) hX).ne', one_mul] at hd
    exact (hd.symm ▸ mul_pos (hG α) hX).ne'

/-- Vanishing gradient of `globalNeoHookeanEnergy` at any stress-free $\mathrm{SO}(2)$ state. -/
theorem gradient_globalNeoHookeanEnergy_eq_zero_of_isSO2 {V T : Type*} [Fintype V] [Fintype T]
    {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise) (μ K : T → ℝ) {G : T → Mat2}
    (hG : ∀ α, 0 < growthJacobian (G α)) {u : E[M.FreeNode × Fin 2]} (hFe : ∀ α,
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)).IsSO2) :
    gradient (globalNeoHookeanEnergy M μ K G) u = 0 := by
  classical
  have hG_ne : ∀ α, (G α).det ≠ 0 := fun α ↦ by
    have := (hG α).ne'; rwa [growthJacobian_def] at this
  have hu := isNonsingularDeformation_of_isSO2 hM hG hFe
  rw [funext (globalNeoHookeanEnergy_def M μ K G)]; ext ⟨k, i⟩
  rw [gradient_globalEnergy_apply hM hG_ne hu
    (differentiableAt_neoHookean_elem hM μ K hG_ne hu) k i]
  have hσ0 (α : T) : cauchyStress (neoHookeanEnergy (μ α) (K α))
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)) = 0 := by
    have h1 := (hFe α).det_eq_one
    rw [cauchyStress_neoHookeanEnergy (μ α) (K α) (h1 ▸ one_ne_zero),
      (hFe α).mul_transpose_self, h1]; simp [Matrix.trace_one, Fintype.card_fin]
  simp [show assembledNodalGrad M (fun α ↦ neoHookeanEnergy (μ α) (K α)) G u k = 0 from
    Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [elemNodalGradFormula_def, hσ0 α]]

section GlobalHessian
variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
private lemma toEuclideanLin_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : EuclideanSpace ℝ ι → ℝ) (φ v : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (Optimization.hessianMat E φ) v = TauCeti.hessianOperator E φ v :=
  WithLp.ofLp_injective 2 (Optimization.hessianMat_mulVec E φ v)
private lemma hessianMat_eq_inner_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : EuclideanSpace ℝ ι → ℝ) (φ : EuclideanSpace ℝ ι) (i j : ι) :
    Optimization.hessianMat E φ i j =
      ⟪EuclideanSpace.single i 1,
        TauCeti.hessianOperator E φ (EuclideanSpace.single j 1)⟫_ℝ := by
  rw [Optimization.hessianMat_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm]
/-- Symmetry of `Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u` on any nonsingular
state `u`. -/
theorem isSymm_hessianMat_globalNeoHookeanEnergy {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (μ K : T → ℝ) {G : T → Mat2}
    (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u) :
    (Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u).IsSymm :=
  Optimization.isSymm_hessianMat (contDiffAt_globalNeoHookeanEnergy hM μ K hG hu)

private lemma hessianOperator_globalNeoHookeanEnergy_eq_sum {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (μ K : T → ℝ) {G : T → Mat2}
    (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u) :
    TauCeti.hessianOperator (globalNeoHookeanEnergy M μ K G) u =
      ∑ α : T, (elemPushforwardCLM M α).comp
        ((TauCeti.hessianOperator
          (elemEnergyVec (neoHookeanEnergy (μ α) (K α)) (M.elemRefCoord α) (G α))
          (nodesToElemVec (M.elemDeformedCoord u α))).comp (elemPullbackCLM M α)) := by
  let Eα := fun α ↦ elemEnergyVec (neoHookeanEnergy (μ α) (K α)) (M.elemRefCoord α) (G α)
  have hev_ns : ∀ᶠ v in 𝓝 u, M.IsNonsingularDeformation v := by
    simp only [PlanarTriangulation.isNonsingularDeformation_iff, Filter.eventually_all]; intro α
    have hp (j : Fin 3) (i : Fin 2) : Continuous fun v ↦ M.elemDeformedCoord v α j i := by
      rw [show (fun v ↦ M.elemDeformedCoord v α j i) =
          fun v ↦ (elemPullbackCLM M α v + elemClampedVec M α) (j, i) from
        funext fun v ↦ (nodesToElemVec_apply _ (j, i)).symm.trans (congrArg
          (fun w : E[Fin 3 × Fin 2] ↦ w (j, i)) (nodesToElemVec_elemDeformedCoord M v α))]
      exact (EuclideanSpace.proj (j, i)).continuous.comp
        ((elemPullbackCLM M α).continuous.add continuous_const)
    have hcont : Continuous fun v ↦ (triEdgeMat (M.elemDeformedCoord v α) 0).det := by
      rw [show (fun v ↦ (triEdgeMat (M.elemDeformedCoord v α) 0).det) = fun v ↦
          (M.elemDeformedCoord v α 1 0 - M.elemDeformedCoord v α 0 0) *
            (M.elemDeformedCoord v α 2 1 - M.elemDeformedCoord v α 0 1) -
          (M.elemDeformedCoord v α 1 1 - M.elemDeformedCoord v α 0 1) *
            (M.elemDeformedCoord v α 2 0 - M.elemDeformedCoord v α 0 0) from
        funext fun v ↦ by simp [Matrix.det_fin_two]; ring]
      exact (((hp 1 0).sub (hp 0 0)).mul ((hp 2 1).sub (hp 0 1))).sub
        (((hp 1 1).sub (hp 0 1)).mul ((hp 2 0).sub (hp 0 0)))
    exact hcont.continuousAt.eventually_ne (nonsing_det_ne hu α)
  have hfderiv := HasFDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) ↦ by
    have hC2 := contDiffAt_elemEnergyVec_neoHookean (μ α) (K α)
      (ccw_det_ne hM α) (hG α) (nonsing_det_ne hu α)
    have hHd : HasFDerivAt (gradient (Eα α))
        (TauCeti.hessianOperator (Eα α) (nodesToElemVec (M.elemDeformedCoord u α)))
        (elemPullbackCLM M α u + elemClampedVec M α) := by
      rw [← nodesToElemVec_elemDeformedCoord M u α]
      exact hC2.hasFDerivAt_gradient
    exact ((elemPushforwardCLM M α).hasFDerivAt (x := _)).comp u
      (hHd.comp u (((elemPullbackCLM M α).hasFDerivAt (x := u)).add_const _))
  have hgrad_ev : gradient (globalNeoHookeanEnergy M μ K G) =ᶠ[𝓝 u] fun v ↦
      ∑ α ∈ Finset.univ, ((elemPushforwardCLM M α ∘ gradient (Eα α)) ∘
        fun w ↦ elemPullbackCLM M α w + elemClampedVec M α) v := by
    filter_upwards [hev_ns] with v hv
    rw [funext (globalNeoHookeanEnergy_def M μ K G),
      (hasGradientAt_globalEnergy hM hG hv
        (differentiableAt_neoHookean_elem hM μ K hG hv)).gradient, ← sum_elemPushforwardCLM_grad]
    refine Finset.sum_congr rfl fun α _ ↦ congrArg (elemPushforwardCLM M α) ?_
    dsimp only [Function.comp_apply]; rw [← nodesToElemVec_elemDeformedCoord M v α]
    exact (gradient_elemEnergyVec_neoHookean (μ α) (K α)
      (ccw_det_ne hM α) (hG α) (nonsing_det_ne hv α)).symm
  rw [← TauCeti.fderiv_gradient, (hfderiv.congr_of_eventuallyEq hgrad_ev).fderiv]

/-- Exact entrywise identification of `Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u`
with `assembledHessianBlock`, holding across heterogeneous/bilayer interfaces without special
terms. -/
theorem hessianMat_globalNeoHookeanEnergy_apply {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (μ K : T → ℝ) {G : T → Mat2}
    (hG : ∀ α, (G α).det ≠ 0) {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u)
    (k₁ k₂ : M.FreeNode) (i j : Fin 2) :
    Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u (k₁, i) (k₂, j) =
      assembledHessianBlock M μ K G u k₁ k₂ i j := by
  rw [hessianMat_eq_inner_single, hessianOperator_globalNeoHookeanEnergy_eq_sum hM μ K hG hu,
    sum_apply, inner_sum, assembledHessianBlock_def]
  simp only [Matrix.sum_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  let Hα := TauCeti.hessianOperator
    (elemEnergyVec (neoHookeanEnergy (μ α) (K α)) (M.elemRefCoord α) (G α))
    (nodesToElemVec (M.elemDeformedCoord u α))
  change ⟪EuclideanSpace.single (k₁, i) (1 : ℝ),
      elemPushforwardCLM M α (Hα (elemPullbackCLM M α (EuclideanSpace.single (k₂, j) 1)))⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
    elemPushforwardCLM_apply]
  have hpb : elemPullbackCLM M α (EuclideanSpace.single (k₂, j) (1 : ℝ)) =
      ∑ j₂ : Fin 3,
        if M.triVertices α j₂ = k₂.1 then EuclideanSpace.single (j₂, j) 1 else 0 := by
    ext ⟨m, r⟩; rw [euclid_sum_apply]; simp only [elemPullbackCLM_apply, PiLp.single_apply,
      Prod.ext_iff, apply_ite (fun x : E[Fin 3 × Fin 2] ↦ x (m, r)), PiLp.zero_apply]
    by_cases hm : M.isFreeNode (M.triVertices α m) = true
    · simp only [hm, ↓reduceDIte, Subtype.ext_iff, ite_and]
      rw [Fin.sum_univ_three]; fin_cases m <;> simp
    · simp only [hm]
      symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with hc hmc
      · exact (hm (hmc.1 ▸ hc ▸ k₂.2)).elim
      · rfl
      · rfl
  rw [hpb, map_sum]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [euclid_sum_apply]; split_ifs with h1
  · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    by_cases h2 : M.triVertices α j₂ = k₂.1
    · dsimp only [Hα]; simp only [h1, h2, ↓reduceIte, true_and,
        ← hessianMat_elemEnergyVec_neoHookean (μ α) (K α)
          (ccw_det_ne hM α) (hG α) (nonsing_det_ne hu α) j₁ j₂ i j,
        Optimization.hessianMat_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    · simp [h1, h2]
  · symm; exact Finset.sum_eq_zero fun j₂ _ ↦ by simp [h1]

/-- Global Hessian sparsity theorem between free nodes `k₁` and `k₂` sharing no mesh triangle. -/
theorem hessianMat_globalNeoHookeanEnergy_eq_zero_of_not_adjacent {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (μ K : T → ℝ) {G : T → Mat2} (hG : ∀ α, (G α).det ≠ 0)
    {u : E[M.FreeNode × Fin 2]} (hu : M.IsNonsingularDeformation u) {k₁ k₂ : M.FreeNode}
    (hadj : ¬ ∃ α : T, (∃ j₁, M.triVertices α j₁ = k₁.1) ∧ (∃ j₂, M.triVertices α j₂ = k₂.1))
    (i j : Fin 2) :
    Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u (k₁, i) (k₂, j) = 0 := by
  rw [hessianMat_globalNeoHookeanEnergy_apply hM μ K hG hu k₁ k₂ i j,
    assembledHessianBlock_eq_zero_of_not_adjacent μ K G u hadj, Matrix.zero_apply]

/-- Positive semidefiniteness of `Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u` at
any elementwise stress-free $\mathrm{SO}(2)$ state with `0 ≤ μ α`, `0 ≤ K α`,
`0 < growthJacobian`. -/
theorem posSemidef_hessianMat_globalNeoHookeanEnergy_of_isSO2 {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) {μ K : T → ℝ} (hμ : ∀ α, 0 ≤ μ α) (hK : ∀ α, 0 ≤ K α)
    {G : T → Mat2} (hG : ∀ α, 0 < growthJacobian (G α)) {u : E[M.FreeNode × Fin 2]}
    (hFe : ∀ α,
      (elemElasticDeformation (M.elemRefCoord α) (M.elemDeformedCoord u α) (G α)).IsSO2) :
    (Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u).PosSemidef := by
  have hG_ne : ∀ α, (G α).det ≠ 0 := fun α ↦ by
    have := (hG α).ne'; rwa [growthJacobian_def] at this
  have hu := isNonsingularDeformation_of_isSO2 hM hG hFe
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_hessianMat_globalNeoHookeanEnergy hM μ K hG_ne hu), fun x ↦ ?_⟩
  let b : E[M.FreeNode × Fin 2] := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ
      (Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u).mulVec x =
      ⟪b, Matrix.toEuclideanLin
        (Optimization.hessianMat (globalNeoHookeanEnergy M μ K G) u) b⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hdot, toEuclideanLin_hessianMat,
    hessianOperator_globalNeoHookeanEnergy_eq_sum hM μ K hG_ne hu, sum_apply, inner_sum]
  refine Finset.sum_nonneg fun α _ ↦ ?_
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [real_inner_comm, ← inner_elemPullbackCLM M α, real_inner_comm, ← toEuclideanLin_hessianMat,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_hessianMat_elemEnergyVec_neoHookean
      (hμ α) (hK α) (ccw_tri hM α) (hG α) (hFe α))).2 (elemPullbackCLM M α b).ofLp
end GlobalHessian

/-! ### 4. Continuation, Saddle Perturbation, and Stage-One Escape Protocols -/

section ContinuationSteps
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
  (E_seq : Fin (N + 1) → E[ι] → ℝ) (ΔsInc tol : ℝ) (maxIter₁ maxIter₂ : ℕ)
private def forwardContinuationAux (φ₀ : E[ι]) : (k : ℕ) → k < N + 1 → E[ι]
  | 0, _ => twoStageSearch (E_seq 0) ΔsInc tol maxIter₁ maxIter₂ φ₀
  | k + 1, hk => twoStageSearch (E_seq ⟨k + 1, hk⟩) ΔsInc tol maxIter₁ maxIter₂
      (forwardContinuationAux φ₀ k (Nat.lt_of_succ_lt hk))
/-- Discrete-time forward continuation along `E_seq` from `φ₀` via `twoStageSearch`. -/
def forwardContinuation (φ₀ : E[ι]) (j : Fin (N + 1)) : E[ι] :=
  forwardContinuationAux E_seq ΔsInc tol maxIter₁ maxIter₂ φ₀ j.1 j.2
/-- Definitional formula for `forwardContinuation`. -/
lemma forwardContinuation_def (φ₀ : E[ι]) (j : Fin (N + 1)) :
    forwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ₀ j =
      Fin.induction (motive := fun _ ↦ E[ι])
        (twoStageSearch (E_seq 0) ΔsInc tol maxIter₁ maxIter₂ φ₀)
        (fun i acc ↦ twoStageSearch (E_seq i.succ) ΔsInc tol maxIter₁ maxIter₂ acc) j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change twoStageSearch (E_seq i.succ) ΔsInc tol maxIter₁ maxIter₂
        (forwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ₀ i.castSucc) = _
    rw [Fin.induction_succ, ih]
/-- Initial-step equation (`j = 0`) for `forwardContinuation`. -/
@[simp, grind =] theorem forwardContinuation_zero (φ₀ : E[ι]) :
    forwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ₀ 0 =
      twoStageSearch (E_seq 0) ΔsInc tol maxIter₁ maxIter₂ φ₀ := by rfl
/-- Successor-step equation for `forwardContinuation`, initializing `j.succ` from `j.castSucc`. -/
@[simp, grind =] theorem forwardContinuation_succ (φ₀ : E[ι]) (j : Fin N) :
    forwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ₀ j.succ =
      twoStageSearch (E_seq j.succ) ΔsInc tol maxIter₁ maxIter₂
        (forwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ₀ j.castSucc) := by rfl
/-- Discrete-time backward continuation along `E_seq` from `φ_end` at `Fin.last N` down to `0`. -/
def backwardContinuation (φ_end : E[ι]) (j : Fin (N + 1)) : E[ι] :=
  forwardContinuation (fun k ↦ E_seq k.rev) ΔsInc tol maxIter₁ maxIter₂ φ_end j.rev
/-- Definitional formula for `backwardContinuation`. -/
lemma backwardContinuation_def (φ_end : E[ι]) (j : Fin (N + 1)) :
    backwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ_end j =
      forwardContinuation (fun k ↦ E_seq k.rev) ΔsInc tol maxIter₁ maxIter₂ φ_end
        j.rev := by rfl
/-- Terminal-time initialization equation (`j = Fin.last N`) for `backwardContinuation`. -/
@[simp] theorem backwardContinuation_last (φ_end : E[ι]) :
    backwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ_end (Fin.last N) =
      twoStageSearch (E_seq (Fin.last N)) ΔsInc tol maxIter₁ maxIter₂ φ_end := by
  rw [backwardContinuation_def, Fin.rev_last, forwardContinuation_zero, Fin.rev_zero]
/-- Backward-step equation for `backwardContinuation`, initializing `j.castSucc` from `j.succ`. -/
theorem backwardContinuation_castSucc (φ_end : E[ι]) (j : Fin N) :
    backwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ_end j.castSucc =
      twoStageSearch (E_seq j.castSucc) ΔsInc tol maxIter₁ maxIter₂
        (backwardContinuation E_seq ΔsInc tol maxIter₁ maxIter₂ φ_end j.succ) := by
  have hrev : (j.rev).succ.rev = j.castSucc := by rw [← Fin.rev_castSucc, Fin.rev_rev]
  rw [backwardContinuation_def, Fin.rev_castSucc, forwardContinuation_succ, hrev,
    ← Fin.rev_succ, ← backwardContinuation_def]
end ContinuationSteps

section SaddleSearch
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Saddle-point branch search perturbing `φ` to `φ + v` before executing `twoStageSearch`. -/
def saddleBranchSearch (E : E[ι] → ℝ) (ΔsInc tol : ℝ) (maxIter₁ maxIter₂ : ℕ)
    (φ v : E[ι]) : E[ι] :=
  twoStageSearch E ΔsInc tol maxIter₁ maxIter₂ (φ + v)
/-- Definitional formula for `saddleBranchSearch`. -/
lemma saddleBranchSearch_def (E : E[ι] → ℝ) (ΔsInc tol : ℝ) (maxIter₁ maxIter₂ : ℕ)
    (φ v : E[ι]) :
    saddleBranchSearch E ΔsInc tol maxIter₁ maxIter₂ φ v =
      twoStageSearch E ΔsInc tol maxIter₁ maxIter₂ (φ + v) := by rfl
/-- Along a negative-eigenvalue Hessian eigenvector `v ≠ 0` at a critical point `φ`, small nonzero
scalings `γ • v` strictly lower `E (φ + γ • v) < E φ` for `saddleBranchSearch`. -/
theorem exists_saddleBranchSearch_init_energy_lt {E : E[ι] → ℝ} {φ v : E[ι]} {lam : ℝ}
    (ΔsInc tol : ℝ) (maxIter₁ maxIter₂ : ℕ) (hE : ContDiffAt ℝ 2 E φ)
    (hcrit : gradient E φ = 0) (hv : v ≠ 0) (heig : TauCeti.hessianOperator E φ v = lam • v)
    (hlam : lam < 0) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ →
      saddleBranchSearch E ΔsInc tol maxIter₁ maxIter₂ φ (γ • v) =
        twoStageSearch E ΔsInc tol maxIter₁ maxIter₂ (φ + γ • v) ∧
      E (φ + γ • v) < E φ := by
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := exists_energy_lt_along_neg_eigenvector hE hcrit hv heig hlam
  exact ⟨γ₀, hγ₀_pos, fun γ hpos hlt ↦ ⟨saddleBranchSearch_def .., hγ₀ γ hpos hlt⟩⟩
/-- Callback-free Stage-1 saddle-point escape: under a uniform upper Hessian eigenvalue bound
`≤ M` (`0 < M`) and `0 ≤ Δs ≤ 2 / M`, perturbing a critical point `φ` along a negative-eigenvalue
eigenvector `v ≠ 0` gives strict initial drop and monotone Stage-1 escape `φ₁ ≠ φ` with
`E φ₁ ≤ E (φ + γ • v) < E φ`. -/
theorem exists_saddleBranchSearch_stageOne_escape {E : E[ι] → ℝ} (hE : ContDiff ℝ 2 E)
    {M Δs : ℝ} (hM_pos : 0 < M)
    (hM : ∀ x,
      (Optimization.isSymm_hessianMat (f := E) (x := x) hE.contDiffAt).maxEigenvalue ≤ M)
    (hΔs_nonneg : 0 ≤ Δs) (hΔs_le : Δs ≤ 2 / M) (ΔsInc tol : ℝ) (maxIter₁ maxIter₂ : ℕ)
    {φ v : E[ι]} {lam : ℝ} (hcrit : gradient E φ = 0) (hv : v ≠ 0)
    (heig : TauCeti.hessianOperator E φ v = lam • v) (hlam : lam < 0) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ →
      let φ₁ := iterateWhileGradGt E
        (fun x ↦ Optimization.steepestDescentStep x (gradient E x) Δs) tol maxIter₁ (φ + γ • v)
      saddleBranchSearch E ΔsInc tol maxIter₁ maxIter₂ φ (γ • v) =
          twoStageSearch E ΔsInc tol maxIter₁ maxIter₂ (φ + γ • v) ∧
        E (φ + γ • v) < E φ ∧ E φ₁ ≤ E (φ + γ • v) ∧ E φ₁ < E φ ∧ φ₁ ≠ φ := by
  obtain ⟨γ₁, hγ₁_pos, hinit⟩ :=
    exists_energy_lt_along_neg_eigenvector hE.contDiffAt hcrit hv heig hlam
  obtain ⟨γ₂, hγ₂_pos, hesc⟩ := exists_stageOne_saddleEscape_energy_lt hE hM_pos hM
    hΔs_nonneg hΔs_le tol maxIter₁ hcrit hv heig hlam
  refine ⟨min γ₁ γ₂, lt_min hγ₁_pos hγ₂_pos, fun γ hγ0 hγlt ↦ ?_⟩
  intro φ₁
  have h1 := hinit γ hγ0 (hγlt.trans_le (min_le_left _ _))
  obtain ⟨h2, h3, h4⟩ := hesc γ hγ0 (hγlt.trans_le (min_le_right _ _))
  exact ⟨saddleBranchSearch_def E ΔsInc tol maxIter₁ maxIter₂ φ (γ • v), h1, h2, h3, h4⟩
end SaddleSearch

/-- Specialization of `exists_saddleBranchSearch_init_energy_lt` to `globalNeoHookeanEnergy` at
any nonsingular saddle point `φ` with negative Hessian eigenvalue `lam < 0` and
eigenvector `v`. -/
theorem exists_globalNeoHookean_saddle_escape_init {V T : Type*} [Fintype V] [Fintype T]
    [DecidableEq V] {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise) (μ K : T → ℝ)
    {G : T → Mat2} (hG : ∀ α, (G α).det ≠ 0) {φ v : E[M.FreeNode × Fin 2]} {lam : ℝ}
    (ΔsInc tol : ℝ) (maxIter₁ maxIter₂ : ℕ) (hφ : M.IsNonsingularDeformation φ)
    (hcrit : gradient (globalNeoHookeanEnergy M μ K G) φ = 0) (hv : v ≠ 0)
    (heig : TauCeti.hessianOperator (globalNeoHookeanEnergy M μ K G) φ v = lam • v)
    (hlam : lam < 0) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ →
      saddleBranchSearch (globalNeoHookeanEnergy M μ K G) ΔsInc tol maxIter₁ maxIter₂ φ
          (γ • v) =
        twoStageSearch (globalNeoHookeanEnergy M μ K G) ΔsInc tol maxIter₁ maxIter₂
          (φ + γ • v) ∧
      globalNeoHookeanEnergy M μ K G (φ + γ • v) < globalNeoHookeanEnergy M μ K G φ :=
  exists_saddleBranchSearch_init_energy_lt ΔsInc tol maxIter₁ maxIter₂
    (contDiffAt_globalNeoHookeanEnergy hM μ K hG hφ) hcrit hv heig hlam

end Papers.arxiv_2402_10923
