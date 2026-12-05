module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v1),
   https://arxiv.org/abs/2403.02862v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02862.HDGDiscretization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HDG Edge Discretization, Static Condensation, and Dirichlet Edge-Block Errata

Remainder of Subsection 3.3 of Ha Pham, Florian Faucher, and Hélène Barucq, *Numerical
investigation of stabilization in the Hybridizable Discontinuous Galerkin method for linear
anisotropic elastic equation* (`arXiv:2403.02862v1`), formalized under standard Lean axioms.

## Main declarations

- Face surjectivity and edge assembly blocks: `MeshSkeleton.exists_localFace_eq`,
  `HDGBasisData.hdgEdgeMatBu`, `HDGBasisData.hdgEdgeMatBsigma`, `HDGBasisData.hdgEdgeMatLBlock`,
  `HDGBasisData.hdgEdgeSourceBlock`, `HDGBasisData.hdgEdgeMatB`, `HDGBasisData.hdgEdgeMatL`,
  `HDGBasisData.hdgEdgeSource`, `HDGBasisData.hdgEdgeProblem_iff_weakGlobal`.
- Concrete $P^0$ discretization on `twoBoxMesh` and Dirichlet edge-block errata counterexample:
  `twoBoxP0Basis`, `twoBoxP0Basis_mem_localPolySpace`, `twoBoxIsoCompliance`,
  `isElasticSymm_twoBoxIsoCompliance`, `errata3_dirichlet_edge_blocks_counterexample`.
- Coupled discrete system, static condensation, uniqueness, and non-vacuity on `twoBoxMesh`:
  `HDGBasisData.IsCoupledDiscreteHDG`, `HDGBasisData.hdgCondMatElem`,
  `HDGBasisData.hdgGlobalMatK`, `HDGBasisData.hdgGlobalRHS`,
  `HDGBasisData.coupledDiscreteHDG_iff_condensed`, `HDGBasisData.existsUnique_coupledDiscreteHDG`,
  `HDGBasisData.isCoupledDiscreteHDG_iff_weak`, `twoBoxP0_isUnit_hdgLocalMatA`,
  `twoBoxP0_isUnit_hdgGlobalMatK`, `twoBoxP0_existsUnique_coupledDiscreteHDG`.

## Source correspondence

- `sections/04-discretization.tex`: `\label{testfcnedge}`, `\label{dis_forwardHDG}`.

## Formalization Notes

- `sections/04-discretization.tex` (line 292): the Dirichlet block
  `[\mathbb{L}^{(e,\ell)}_{IJ}]_{ij}` omits the Kronecker delta `\delta_{IJ}`, producing a
  singular matrix (`det = 0`) that fails on non-isotropic Dirichlet data; repaired in
  `HDGBasisData.hdgEdgeMatLBlock` and verified in `errata3_dirichlet_edge_blocks_counterexample`.
- `sections/04-discretization.tex` (line 308): the Dirichlet edge source block conjugates the data
  `\overline{\mathsf{g}^{\mathrm{D}}_I}` rather than the test function `\overline{\xi^{(e,\ell)}_i}`
  of `\label{homDirc_cond}` (and prints index `j` instead of `i`); repaired in
  `HDGBasisData.hdgEdgeSourceBlock` and verified in `errata3_dirichlet_edge_blocks_counterexample`.
-/

public section
namespace Papers.arxiv_2403_02862
open Matrix Elasticity MeasureTheory

/-! ### 1. Face Surjectivity and Discretized Edge Problem Matrices -/

/-- Every skeleton face `k : Face` arises as `M.localFace e ℓ` for at least one element `e` and
local face index `ℓ`. -/
theorem MeshSkeleton.exists_localFace_eq {Elem Face : Type*} (M : MeshSkeleton Elem Face)
    (k : Face) : ∃ e ℓ, M.localFace e ℓ = k := by
  by_cases hk : M.faceKind k = .interior
  · exact ⟨M.posElem ⟨k, hk⟩, M.posLocalIdx ⟨k, hk⟩, M.localFace_pos ⟨k, hk⟩⟩
  · obtain ⟨⟨e, ℓ⟩, heℓ, -⟩ := M.boundary_incidence_unique k hk
    exact ⟨e, ℓ, heℓ⟩

section DiscretizedEdge
variable {Elem Face : Type*} {M : MeshSkeleton Elem Face} (B : HDGBasisData M)

/-- Element-face displacement edge coupling matrix $\mathbb{B}^{(e,\ell)}_{\mathbf{u}}$ on
non-Dirichlet faces, vanishing on $\Sigma_{\mathrm{D}}$. -/
noncomputable def HDGBasisData.hdgEdgeMatBu
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) :
    Matrix (Fin 3 × Fin (B.dofLocalFace e ℓ)) (B.DispDofIdx e) ℂ :=
  Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦ if M.faceKind (M.localFace e ℓ) = .dirichlet then 0 else
    ∫ x in M.faceSet (M.localFace e ℓ),
      τ e ℓ x I J * star (B.xiLocal e ℓ i x) * B.phi e j x ∂(M.faceMeasure (M.localFace e ℓ))

theorem HDGBasisData.hdgEdgeMatBu_def
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) :
    B.hdgEdgeMatBu τ e ℓ = Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
      if M.faceKind (M.localFace e ℓ) = .dirichlet then 0 else
        ∫ x in M.faceSet (M.localFace e ℓ), τ e ℓ x I J * star (B.xiLocal e ℓ i x) *
          B.phi e j x ∂(M.faceMeasure (M.localFace e ℓ)) := by rfl

/-- Element-face stress edge coupling matrix $\mathbb{B}^{(e,\ell)}_{\boldsymbol{\sigma}}$ on
non-Dirichlet faces, vanishing on $\Sigma_{\mathrm{D}}$. -/
noncomputable def HDGBasisData.hdgEdgeMatBsigma (e : Elem) (ℓ : Fin (M.numLocalFaces e)) :
    Matrix (Fin 3 × Fin (B.dofLocalFace e ℓ)) (B.StressDofIdx e) ℂ :=
  Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦ if M.faceKind (M.localFace e ℓ) = .dirichlet then 0 else
    ∫ x in M.faceSet (M.localFace e ℓ), star (B.xiLocal e ℓ i x) * B.psi e j x *
      voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) I J
      ∂(M.faceMeasure (M.localFace e ℓ))

theorem HDGBasisData.hdgEdgeMatBsigma_def (e : Elem) (ℓ : Fin (M.numLocalFaces e)) :
    B.hdgEdgeMatBsigma e ℓ = Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
      if M.faceKind (M.localFace e ℓ) = .dirichlet then 0 else
        ∫ x in M.faceSet (M.localFace e ℓ), star (B.xiLocal e ℓ i x) * B.psi e j x *
          voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) I J
          ∂(M.faceMeasure (M.localFace e ℓ)) := by rfl

/-- Local element-face trace block $\mathbb{L}^{(e,\ell)}$, incorporating $\boldsymbol{\tau}$ on
interior/Neumann faces, $\boldsymbol{\tau} + \mathrm{i}\omega \mathcal{Z}$ on Robin faces, and
the Kronecker-delta mass block $\delta_{IJ} \int \overline{\xi_i}\xi_j$ on Dirichlet faces. -/
noncomputable def HDGBasisData.hdgEdgeMatLBlock (ω : ℂ) (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) :
    Matrix (Fin 3 × Fin (B.dofLocalFace e ℓ)) (Fin 3 × Fin (B.dofLocalFace e ℓ)) ℂ :=
  Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦ match M.faceKind (M.localFace e ℓ) with
    | .interior | .neumann => ∫ x in M.faceSet (M.localFace e ℓ),
        τ e ℓ x I J * star (B.xiLocal e ℓ i x) * B.xiLocal e ℓ j x
        ∂(M.faceMeasure (M.localFace e ℓ))
    | .robin => ∫ x in M.faceSet (M.localFace e ℓ),
        (τ e ℓ x I J + (Complex.I * ω) * Z x I J) * star (B.xiLocal e ℓ i x) *
          B.xiLocal e ℓ j x ∂(M.faceMeasure (M.localFace e ℓ))
    | .dirichlet => if I = J then ∫ x in M.faceSet (M.localFace e ℓ),
        star (B.xiLocal e ℓ i x) * B.xiLocal e ℓ j x ∂(M.faceMeasure (M.localFace e ℓ)) else 0

theorem HDGBasisData.hdgEdgeMatLBlock_def (ω : ℂ) (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) :
    B.hdgEdgeMatLBlock ω Z τ e ℓ = Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
      match M.faceKind (M.localFace e ℓ) with
      | .interior | .neumann => ∫ x in M.faceSet (M.localFace e ℓ),
          τ e ℓ x I J * star (B.xiLocal e ℓ i x) * B.xiLocal e ℓ j x
          ∂(M.faceMeasure (M.localFace e ℓ))
      | .robin => ∫ x in M.faceSet (M.localFace e ℓ),
          (τ e ℓ x I J + (Complex.I * ω) * Z x I J) * star (B.xiLocal e ℓ i x) *
            B.xiLocal e ℓ j x ∂(M.faceMeasure (M.localFace e ℓ))
      | .dirichlet => if I = J then ∫ x in M.faceSet (M.localFace e ℓ),
          star (B.xiLocal e ℓ i x) * B.xiLocal e ℓ j x
          ∂(M.faceMeasure (M.localFace e ℓ)) else 0 := by rfl

/-- Local element-face Dirichlet source block $\boldsymbol{\mathfrak{s}}^{(e,\ell)}$, integrating
$\mathsf{g}^{\mathrm{D}}_I \overline{\xi^{(e,\ell)}_i}$ on $\Sigma_{\mathrm{D}}$ and vanishing
elsewhere. -/
noncomputable def HDGBasisData.hdgEdgeSourceBlock (gD : Space3 → Fin 3 → ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) : Fin 3 × Fin (B.dofLocalFace e ℓ) → ℂ :=
  fun ⟨I, i⟩ ↦ if M.faceKind (M.localFace e ℓ) = .dirichlet then
    ∫ x in M.faceSet (M.localFace e ℓ),
      gD x I * star (B.xiLocal e ℓ i x) ∂(M.faceMeasure (M.localFace e ℓ)) else 0

theorem HDGBasisData.hdgEdgeSourceBlock_def (gD : Space3 → Fin 3 → ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) :
    B.hdgEdgeSourceBlock gD e ℓ = fun ⟨I, i⟩ ↦ if M.faceKind (M.localFace e ℓ) = .dirichlet then
      ∫ x in M.faceSet (M.localFace e ℓ),
        gD x I * star (B.xiLocal e ℓ i x) ∂(M.faceMeasure (M.localFace e ℓ)) else 0 := by rfl

/-- Element volume-to-edge coupling matrix $\mathbb{B}^e$ assembling
$-\mathbb{B}^{(e,\ell)}_{\mathbf{u}}$ on displacement columns and
$\mathbb{B}^{(e,\ell)}_{\boldsymbol{\sigma}}$ on stress columns. -/
noncomputable def HDGBasisData.hdgEdgeMatB
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    Matrix (B.LocalEdgeDofIdx e) (B.VolDofIdx e) ℂ :=
  Matrix.of fun ⟨ℓ, row⟩ col ↦ match col with
    | Sum.inl p => -B.hdgEdgeMatBu τ e ℓ row p | Sum.inr p => B.hdgEdgeMatBsigma e ℓ row p

theorem HDGBasisData.hdgEdgeMatB_def
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    B.hdgEdgeMatB τ e = Matrix.of fun ⟨ℓ, row⟩ col ↦ match col with
      | Sum.inl p => -B.hdgEdgeMatBu τ e ℓ row p
      | Sum.inr p => B.hdgEdgeMatBsigma e ℓ row p := by rfl

/-- Element edge-to-edge block-diagonal matrix $\mathbb{L}^e$ across the local faces of $K^e$. -/
noncomputable def HDGBasisData.hdgEdgeMatL (ω : ℂ) (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    Matrix (B.LocalEdgeDofIdx e) (B.LocalEdgeDofIdx e) ℂ :=
  Matrix.blockDiagonal' fun ℓ ↦ B.hdgEdgeMatLBlock ω Z τ e ℓ

theorem HDGBasisData.hdgEdgeMatL_def (ω : ℂ) (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    B.hdgEdgeMatL ω Z τ e = Matrix.blockDiagonal' fun ℓ ↦ B.hdgEdgeMatLBlock ω Z τ e ℓ := by rfl

/-- Element edge source vector $\boldsymbol{\mathfrak{s}}^e$ stacked over local faces of $K^e$. -/
noncomputable def HDGBasisData.hdgEdgeSource (gD : Space3 → Fin 3 → ℂ) (e : Elem) :
    B.LocalEdgeDofIdx e → ℂ := fun ⟨ℓ, row⟩ ↦ B.hdgEdgeSourceBlock gD e ℓ row

theorem HDGBasisData.hdgEdgeSource_def (gD : Space3 → Fin 3 → ℂ) (e : Elem) :
    B.hdgEdgeSource gD e = fun ⟨ℓ, row⟩ ↦ B.hdgEdgeSourceBlock gD e ℓ row := by rfl

/-! ### 2. Global Edge Assembly Equivalence Theorem -/

private theorem hdgRestrictionMat_transpose_mulVec_apply [DecidableEq Face] (e : Elem)
    (v : B.LocalEdgeDofIdx e → ℂ) (k : Face) (I : Fin 3) (i : Fin (B.dofFace k)) :
    ((B.hdgRestrictionMat e)ᵀ *ᵥ v) ⟨k, (I, i)⟩ =
      ∑ ℓ : Fin (M.numLocalFaces e),
        if h : M.localFace e ℓ = k then v ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ else 0 := by
  rw [mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases h : M.localFace e ℓ = k
  · subst h
    have hsing : ∀ r : Fin 3 × Fin (B.dofLocalFace e ℓ),
        (B.hdgRestrictionMat e)ᵀ ⟨M.localFace e ℓ, (I, i)⟩ ⟨ℓ, r⟩ * v ⟨ℓ, r⟩ =
          if r = (I, i) then v ⟨ℓ, (I, i)⟩ else 0 := fun r ↦ by
      simp only [transpose_apply, HDGBasisData.hdgRestrictionMat_apply]
      by_cases hr : r = (I, i)
      · subst hr; simp
      · have hne : (⟨M.localFace e ℓ, (I, i)⟩ : B.GlobalEdgeDofIdx) ≠ ⟨M.localFace e ℓ, r⟩ :=
          fun heq ↦ hr (by simpa using heq : (I, i) = r).symm
        simp [hne, hr]
    simp_rw [hsing, Finset.sum_ite_eq']; simp
  · split_ifs
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (⟨k, (I, i)⟩ : B.GlobalEdgeDofIdx) ≠ ⟨M.localFace e ℓ, r⟩ :=
      fun heq ↦ h (congrArg Sigma.fst heq).symm
    simp [transpose_apply, HDGBasisData.hdgRestrictionMat_apply, hne]

private theorem continuous_voigtMatADagger_entry {ξ : Space3 → Fin 3 → ℂ} (hξ : Continuous ξ)
    (I : Fin 3) (J : Fin 6) : Continuous fun x ↦ voigtMatADagger (ξ x) I J := by
  have heq : ∀ x, voigtMatADagger (ξ x) I J = match I, J with
      | 0, 0 => ξ x 0 | 0, 4 => ξ x 2 | 0, 5 => ξ x 1 | 1, 1 => ξ x 1
      | 1, 3 => ξ x 2 | 1, 5 => ξ x 0 | 2, 2 => ξ x 2 | 2, 3 => ξ x 1
      | 2, 4 => ξ x 0 | _, _ => 0 := fun x ↦ by
    rw [voigtMatADagger_explicit]; fin_cases I <;> fin_cases J <;> rfl
  simp_rw [heq]; fin_cases I <;> fin_cases J <;>
    first | exact continuous_const | exact (continuous_apply _).comp hξ

private theorem star_single_dotProduct (c : ℂ) (I : Fin 3) (v : Fin 3 → ℂ) :
    v ⬝ᵥ star (c • (Pi.single I 1 : Fin 3 → ℂ)) = star c * v I := by
  have hs : star (Pi.single I 1 : Fin 3 → ℂ) = Pi.single I 1 := by
    ext k; by_cases hk : k = I <;> simp [hk]
  simp only [star_smul, dotProduct_smul, smul_eq_mul, hs, dotProduct_single_one, mul_comm]

private theorem sum_sum_mul_integral_eq {α β : Type*} [Fintype α] [Fintype β]
    (s : Set Space3) (μ : Measure Space3) (c : α → β → ℂ) (g : α → β → Space3 → ℂ)
    (hint : ∀ a b, IntegrableOn (fun x ↦ c a b * g a b x) s μ) :
    (∑ a : α, ∑ b : β, c a b * ∫ x in s, g a b x ∂μ) =
      ∫ x in s, (∑ a : α, ∑ b : β, c a b * g a b x) ∂μ := by
  rw [MeasureTheory.integral_finsetSum _ fun a _ ↦
    MeasureTheory.integrable_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ hint a b]
  exact Finset.sum_congr rfl fun b _ ↦ (integral_const_mul _ _).symm

private theorem edge_elem_nonDirichlet_term [Fintype Face] [DecidableEq Face]
    {ω : ℂ} {Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hZ : Continuous Z)
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hτ : ∀ e ℓ, Continuous (τ e ℓ)) (hν : ∀ e ℓ, Continuous (M.outwardNormal e ℓ))
    (hphi : ∀ e j, Continuous (B.phi e j)) (hpsi : ∀ e j, Continuous (B.psi e j))
    (hxi : ∀ k j, Continuous (B.xi k j))
    (W : (e : Elem) → B.VolDofIdx e → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ)
    (e : Elem) (ℓ : Fin (M.numLocalFaces e)) (I : Fin 3) (i' : Fin (B.dofLocalFace e ℓ))
    (hnd : M.faceKind (M.localFace e ℓ) ≠ .dirichlet) :
    (B.hdgEdgeMatB τ e *ᵥ W e) ⟨ℓ, (I, i')⟩ +
        (B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) ⟨ℓ, (I, i')⟩ =
      ∫ x in M.faceSet (M.localFace e ℓ),
        (vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (B.stressFieldOfVec W e x)
            (star (B.xiLocal e ℓ i' x • Pi.single I 1)) -
          vecMatVec (star (B.xiLocal e ℓ i' x • Pi.single I 1)) (τ e ℓ x)
            (B.dispFieldOfVec W e x - B.traceFieldOfVec Λ (M.localFace e ℓ) x) +
          if M.faceKind (M.localFace e ℓ) = .robin then
            (Complex.I * ω) * vecMatVec (star (B.xiLocal e ℓ i' x • Pi.single I 1)) (Z x)
              (B.traceFieldOfVec Λ (M.localFace e ℓ) x)
          else 0)
        ∂(M.faceMeasure (M.localFace e ℓ)) := by
  let s := M.faceSet (M.localFace e ℓ)
  let μ := M.faceMeasure (M.localFace e ℓ)
  have hxi_loc : ∀ j, Continuous (B.xiLocal e ℓ j) := fun j ↦
    (funext (B.xiLocal_apply e ℓ j)).symm ▸ hxi (M.localFace e ℓ) j
  have hB : (B.hdgEdgeMatB τ e *ᵥ W e) ⟨ℓ, (I, i')⟩ =
      -(∑ J : Fin 3, ∑ j : Fin (B.dofU e), W e (Sum.inl (J, j)) *
        ∫ x in s, τ e ℓ x I J * star (B.xiLocal e ℓ i' x) * B.phi e j x ∂μ) +
      (∑ J : Fin 6, ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) *
        ∫ x in s, star (B.xiLocal e ℓ i' x) * B.psi e j x *
          voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) I J ∂μ) := by
    rw [mulVec, dotProduct, Fintype.sum_sum_type]; congr 1
    · rw [Fintype.sum_prod_type]
      simp only [HDGBasisData.hdgEdgeMatB_def, of_apply, HDGBasisData.hdgEdgeMatBu_def, hnd,
        ↓reduceIte, neg_mul, Finset.sum_neg_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp [HDGBasisData.hdgEdgeMatB_def, HDGBasisData.hdgEdgeMatBsigma_def, hnd, mul_comm, s, μ]
  have hL : (B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) ⟨ℓ, (I, i')⟩ =
      ∑ J : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), Λ ⟨M.localFace e ℓ, (J, j)⟩ *
        B.hdgEdgeMatLBlock ω Z τ e ℓ (I, i') (J, j) := by
    rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp [HDGBasisData.hdgEdgeMatL_def, B.hdgRestrictionMat_mulVec_apply, mul_comm]
    · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [HDGBasisData.hdgEdgeMatL_def, blockDiagonal'_apply_ne _ _ _ hne.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ ℓ))
  have hintU : ∀ J j, IntegrableOn (fun x ↦ W e (Sum.inl (J, j)) *
      (τ e ℓ x I J * star (B.xiLocal e ℓ i' x) * B.phi e j x)) s μ := fun J j ↦
    (M.integrableOn_face _ (((((continuous_apply J).comp ((continuous_apply I).comp (hτ e ℓ))).mul
      (continuous_star.comp (hxi_loc i'))).mul (hphi e j)).continuousOn)).const_mul _
  have hintS : ∀ J j, IntegrableOn (fun x ↦ W e (Sum.inr (J, j)) *
      (star (B.xiLocal e ℓ i' x) * B.psi e j x *
        voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) I J)) s μ := fun J j ↦
    (M.integrableOn_face _ ((((continuous_star.comp (hxi_loc i')).mul (hpsi e j)).mul
      (continuous_voigtMatADagger_entry
        (continuous_realVecToComplex.comp (hν e ℓ)) I J)).continuousOn)).const_mul _
  have hintL : ∀ J (j : Fin (B.dofLocalFace e ℓ)), IntegrableOn (fun x ↦
      Λ ⟨M.localFace e ℓ, (J, j)⟩ * ((τ e ℓ x I J +
        if M.faceKind (M.localFace e ℓ) = .robin then (Complex.I * ω) * Z x I J else 0) *
          star (B.xiLocal e ℓ i' x) * B.xiLocal e ℓ j x)) s μ := fun J j ↦
    (M.integrableOn_face _ ((((((continuous_apply J).comp
      ((continuous_apply I).comp (hτ e ℓ))).add (by
        split_ifs
        · exact continuous_const.mul ((continuous_apply J).comp ((continuous_apply I).comp hZ))
        · exact continuous_const)).mul
      (continuous_star.comp (hxi_loc i'))).mul (hxi_loc j)).continuousOn)).const_mul _
  have hL_block : ∀ J (j : Fin (B.dofLocalFace e ℓ)),
      B.hdgEdgeMatLBlock ω Z τ e ℓ (I, i') (J, j) =
        ∫ x in s, ((τ e ℓ x I J +
            if M.faceKind (M.localFace e ℓ) = .robin then (Complex.I * ω) * Z x I J else 0) *
          star (B.xiLocal e ℓ i' x) * B.xiLocal e ℓ j x) ∂μ := fun J j ↦ by
    rw [HDGBasisData.hdgEdgeMatLBlock_def, of_apply]
    cases hk : M.faceKind (M.localFace e ℓ) <;> try exact False.elim (hnd hk)
    all_goals simp [s, μ]
  have hsumU := MeasureTheory.integrable_finsetSum Finset.univ fun J _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hintU J j
  have hsumS := MeasureTheory.integrable_finsetSum Finset.univ fun J _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hintS J j
  have hsumL := MeasureTheory.integrable_finsetSum Finset.univ fun J _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hintL J j
  have hsumSU : IntegrableOn (fun x ↦
      (∑ J : Fin 6, ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) *
        (star (B.xiLocal e ℓ i' x) * B.psi e j x *
          voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) I J)) -
      (∑ J : Fin 3, ∑ j : Fin (B.dofU e), W e (Sum.inl (J, j)) *
        (τ e ℓ x I J * star (B.xiLocal e ℓ i' x) * B.phi e j x))) s μ := hsumS.sub hsumU
  rw [hB, hL, sum_sum_mul_integral_eq s μ _ _ hintU, sum_sum_mul_integral_eq s μ _ _ hintS]
  simp_rw [hL_block]
  rw [sum_sum_mul_integral_eq s μ _ _ hintL, neg_add_eq_sub, ← integral_sub hsumS hsumU,
    ← integral_add hsumSU hsumL]
  refine setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ ?_
  have hσ_term : vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (B.stressFieldOfVec W e x)
      (star (B.xiLocal e ℓ i' x • Pi.single I 1)) =
      ∑ J : Fin 6, ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) *
        (star (B.xiLocal e ℓ i' x) * B.psi e j x *
          voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) I J) := by
    rw [vecMatVec_symm_swap (B.isSymm_stressFieldOfVec W e x), dotProduct_comm,
      star_single_dotProduct, (mulVec_eq_voigtMatADagger_mulVec (B.isSymm_stressFieldOfVec W e x)
        (realVecToComplex (M.outwardNormal e ℓ x))), mulVec, dotProduct, Finset.mul_sum]
    simp_rw [B.voigtVecGen_stressFieldOfVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvec_mat : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ),
      vecMatVec (star (B.xiLocal e ℓ i' x • Pi.single I 1)) A v =
        ∑ J : Fin 3, A I J * star (B.xiLocal e ℓ i' x) * v J := fun A v ↦ by
    rw [vecMatVec_def, dotProduct_comm, star_single_dotProduct, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hσ_term, hvec_mat (τ e ℓ x), hvec_mat (Z x)]
  simp only [Pi.sub_apply, HDGBasisData.dispFieldOfVec_apply, HDGBasisData.traceFieldOfVec_apply,
    HDGBasisData.xiLocal_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hU_eq : (∑ J : Fin 3, ∑ j : Fin (B.dofU e), W e (Sum.inl (J, j)) *
      (τ e ℓ x I J * star (B.xi (M.localFace e ℓ) i' x) * B.phi e j x)) =
      ∑ J : Fin 3, ∑ j : Fin (B.dofU e), τ e ℓ x I J *
        star (B.xi (M.localFace e ℓ) i' x) * (W e (Sum.inl (J, j)) * B.phi e j x) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hτ_eq : (∑ J : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), Λ ⟨M.localFace e ℓ, (J, j)⟩ *
      (τ e ℓ x I J * star (B.xi (M.localFace e ℓ) i' x) * B.xi (M.localFace e ℓ) j x)) =
      ∑ J : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), τ e ℓ x I J *
        star (B.xi (M.localFace e ℓ) i' x) *
        (Λ ⟨M.localFace e ℓ, (J, j)⟩ * B.xi (M.localFace e ℓ) j x) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  split_ifs
  · simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have hZ_eq : (∑ J : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), Λ ⟨M.localFace e ℓ, (J, j)⟩ *
        (Complex.I * ω * Z x I J * star (B.xi (M.localFace e ℓ) i' x) *
          B.xi (M.localFace e ℓ) j x)) =
        ∑ J : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), Complex.I * ω *
          (Z x I J * star (B.xi (M.localFace e ℓ) i' x) *
            (Λ ⟨M.localFace e ℓ, (J, j)⟩ * B.xi (M.localFace e ℓ) j x)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hU_eq, hτ_eq, hZ_eq]; ring
  · simp only [add_zero]; rw [hU_eq, hτ_eq]; ring

/-- Equivalence between the global assembled HDG edge linear system
$\sum_e \mathcal{R}_e^t (\mathbb{B}^e \boldsymbol{\mathsf{W}}^e + \mathbb{L}^e \mathcal{R}_e
\boldsymbol{\Lambda}) = \sum_e \mathcal{R}_e^t \boldsymbol{\mathfrak{s}}^e$ and the weak
global variational equations `IsWeakGlobalHDGSolution` across all global trace basis test vectors
$\xi^k_i \hat{\mathbf{e}}_I$. -/
theorem HDGBasisData.hdgEdgeProblem_iff_weakGlobal [Fintype Elem] [Fintype Face] [DecidableEq Face]
    {ω : ℂ} {Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hZ : Continuous Z)
    {gD : Space3 → Fin 3 → ℂ} (hgD : Continuous gD)
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hτ : ∀ e ℓ, Continuous (τ e ℓ)) (hν : ∀ e ℓ, Continuous (M.outwardNormal e ℓ))
    (hphi : ∀ e j, Continuous (B.phi e j)) (hpsi : ∀ e j, Continuous (B.psi e j))
    (hxi : ∀ k j, Continuous (B.xi k j))
    (W : (e : Elem) → B.VolDofIdx e → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) :
    (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ W e +
        B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))) =
      (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ B.hdgEdgeSource gD e) ↔
      ∀ (k : Face) (I : Fin 3) (i : Fin (B.dofFace k)),
        IsWeakGlobalHDGSolution M ω Z gD τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
          (B.traceFieldOfVec Λ) (fun k' x ↦ if k' = k then B.xi k i x • Pi.single I 1 else 0) := by
  have hrow : ∀ (k : Face) (I : Fin 3) (i : Fin (B.dofFace k)),
      (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ W e +
          B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))) ⟨k, (I, i)⟩ =
        (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ B.hdgEdgeSource gD e) ⟨k, (I, i)⟩ ↔
      IsWeakGlobalHDGSolution M ω Z gD τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
        (B.traceFieldOfVec Λ)
        (fun k' x ↦ if k' = k then B.xi k i x • Pi.single I 1 else 0) := fun k I i ↦ by
    set ξ₀ : Face → Space3 → Fin 3 → ℂ :=
      fun k' x ↦ if k' = k then B.xi k i x • Pi.single I 1 else 0
    have hdiff_coord : (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ W e +
          B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))) ⟨k, (I, i)⟩ -
        (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ B.hdgEdgeSource gD e) ⟨k, (I, i)⟩ =
        ∑ e, ∑ ℓ : Fin (M.numLocalFaces e), if h : M.localFace e ℓ = k then
          (B.hdgEdgeMatB τ e *ᵥ W e) ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ +
            (B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))
              ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ -
            B.hdgEdgeSource gD e ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ else 0 := by
      rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Pi.sub_apply, ← mulVec_sub, hdgRestrictionMat_transpose_mulVec_apply]; rfl
    rw [← sub_eq_zero, hdiff_coord, isWeakGlobalHDGSolution_def]
    have hξ_eq : ∀ {e ℓ} (h : M.localFace e ℓ = k) (x : Space3), ξ₀ (M.localFace e ℓ) x =
        B.xiLocal e ℓ (i.cast (congrArg B.dofFace h.symm)) x • Pi.single I 1 := by
      intro e ℓ h x; subst h; simp [ξ₀, HDGBasisData.xiLocal_apply]
    have hneu_vanish : M.faceKind k ≠ .interior → M.faceKind k ≠ .neumann →
        (∑ e, ∑ ℓ, intNeuFaceTerm M τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
          (B.traceFieldOfVec Λ) ξ₀ e ℓ) = 0 := fun h1 h2 ↦
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ by
        by_cases h : M.localFace e ℓ = k
        · simp [intNeuFaceTerm_def, h ▸ h1, h ▸ h2]
        · simp [intNeuFaceTerm_def, ξ₀, h, vecMatVec_def]
    have hrob_vanish : M.faceKind k ≠ .robin →
        (∑ e, ∑ ℓ, if M.faceKind (M.localFace e ℓ) = .robin then
          ∫ x in M.faceSet (M.localFace e ℓ),
            (vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (B.stressFieldOfVec W e x)
                (star (ξ₀ (M.localFace e ℓ) x)) -
              vecMatVec (star (ξ₀ (M.localFace e ℓ) x)) (τ e ℓ x)
                (B.dispFieldOfVec W e x - B.traceFieldOfVec Λ (M.localFace e ℓ) x) +
              (Complex.I * ω) * vecMatVec (star (ξ₀ (M.localFace e ℓ) x)) (Z x)
                (B.traceFieldOfVec Λ (M.localFace e ℓ) x))
            ∂(M.faceMeasure (M.localFace e ℓ)) else 0) = 0 := fun h1 ↦
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ by
        by_cases h : M.localFace e ℓ = k
        · simp [h ▸ h1]
        · simp [ξ₀, h, vecMatVec_def]
    have hdir_vanish : M.faceKind k ≠ .dirichlet →
        (∑ e, ∑ ℓ, if M.faceKind (M.localFace e ℓ) = .dirichlet then
          ∫ x in M.faceSet (M.localFace e ℓ),
            (B.traceFieldOfVec Λ (M.localFace e ℓ) x - gD x) ⬝ᵥ star (ξ₀ (M.localFace e ℓ) x)
            ∂(M.faceMeasure (M.localFace e ℓ)) else 0) = 0 := fun h1 ↦
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ by
        by_cases h : M.localFace e ℓ = k
        · simp [h ▸ h1]
        · simp [ξ₀, h]
    have hsum_nd : M.faceKind k ≠ .dirichlet →
        (∑ e, ∑ ℓ : Fin (M.numLocalFaces e), if h : M.localFace e ℓ = k then
            (B.hdgEdgeMatB τ e *ᵥ W e) ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ +
              (B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))
                ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ -
              B.hdgEdgeSource gD e ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ else 0) =
        ∑ e, ∑ ℓ : Fin (M.numLocalFaces e), if M.localFace e ℓ = k then
            ∫ x in M.faceSet (M.localFace e ℓ),
              (vecMatVec (realVecToComplex (M.outwardNormal e ℓ x)) (B.stressFieldOfVec W e x)
                  (star (ξ₀ (M.localFace e ℓ) x)) -
                vecMatVec (star (ξ₀ (M.localFace e ℓ) x)) (τ e ℓ x)
                  (B.dispFieldOfVec W e x - B.traceFieldOfVec Λ (M.localFace e ℓ) x) +
                if M.faceKind (M.localFace e ℓ) = .robin then
                  (Complex.I * ω) * vecMatVec (star (ξ₀ (M.localFace e ℓ) x)) (Z x)
                    (B.traceFieldOfVec Λ (M.localFace e ℓ) x) else 0)
              ∂(M.faceMeasure (M.localFace e ℓ)) else 0 := fun hnd_k ↦ by
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      by_cases h : M.localFace e ℓ = k
      · have hkind_nd : M.faceKind (M.localFace e ℓ) ≠ .dirichlet := h ▸ hnd_k
        have hsrc0 : B.hdgEdgeSource gD e ⟨ℓ, (I, i.cast (congrArg B.dofFace h.symm))⟩ = 0 := by
          simp [HDGBasisData.hdgEdgeSource_def, HDGBasisData.hdgEdgeSourceBlock_def, hkind_nd]
        rw [dite_eq_left h, ite_eq_left h, hsrc0, sub_zero,
          edge_elem_nonDirichlet_term B hZ hτ hν hphi hpsi hxi W Λ e ℓ I _ hkind_nd]
        refine setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ ?_; rw [hξ_eq h x]
      · rw [dite_eq_right h, ite_eq_right h]
    by_cases hk_dir : M.faceKind k = .dirichlet
    · rw [hneu_vanish (by simp [hk_dir]) (by simp [hk_dir]), hrob_vanish (by simp [hk_dir]),
        eq_self, true_and, true_and]
      refine iff_of_eq (congrArg (· = 0)
        (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_))
      by_cases h : M.localFace e ℓ = k
      · have hkind : M.faceKind (M.localFace e ℓ) = .dirichlet := h ▸ hk_dir
        let s := M.faceSet (M.localFace e ℓ); let μ := M.faceMeasure (M.localFace e ℓ)
        rw [dite_eq_left h, ite_eq_left hkind]
        set i' := i.cast (congrArg B.dofFace h.symm)
        have hB0 : (B.hdgEdgeMatB τ e *ᵥ W e) ⟨ℓ, (I, i')⟩ = 0 := by
          rw [mulVec, dotProduct, Fintype.sum_sum_type]
          simp [HDGBasisData.hdgEdgeMatB_def, HDGBasisData.hdgEdgeMatBu_def,
            HDGBasisData.hdgEdgeMatBsigma_def, hkind]
        have hxi_loc : ∀ j, Continuous (B.xiLocal e ℓ j) := fun j ↦
          (funext (B.xiLocal_apply e ℓ j)).symm ▸ hxi (M.localFace e ℓ) j
        have hintL : ∀ j : Fin (B.dofLocalFace e ℓ), IntegrableOn (fun x ↦
            Λ ⟨M.localFace e ℓ, (I, j)⟩ * (star (B.xiLocal e ℓ i' x) * B.xiLocal e ℓ j x)) s μ :=
          fun j ↦ (M.integrableOn_face _ (((continuous_star.comp (hxi_loc i')).mul
            (hxi_loc j)).continuousOn)).const_mul _
        have hL_dir : (B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) ⟨ℓ, (I, i')⟩ =
            ∫ x in s, B.traceFieldOfVec Λ (M.localFace e ℓ) x I *
              star (B.xiLocal e ℓ i' x) ∂μ := by
          rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single I]
            · simp_rw [HDGBasisData.hdgEdgeMatL_def, blockDiagonal'_apply_eq,
                B.hdgRestrictionMat_mulVec_apply, HDGBasisData.hdgEdgeMatLBlock_def, of_apply,
                hkind]
              simp only [↓reduceIte]
              simp_rw [mul_comm _ (Λ ⟨M.localFace e ℓ, (I, _)⟩), ← integral_const_mul]
              rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ hintL j]
              refine setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ ?_
              simp only [HDGBasisData.traceFieldOfVec_apply, HDGBasisData.xiLocal_apply,
                Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            · intro J _ hJI; exact Finset.sum_eq_zero fun j _ ↦ by
                simp [HDGBasisData.hdgEdgeMatL_def, HDGBasisData.hdgEdgeMatLBlock_def, hkind,
                  hJI.symm]
            · intro hm; exact False.elim (hm (Finset.mem_univ I))
          · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by
              simp [HDGBasisData.hdgEdgeMatL_def, blockDiagonal'_apply_ne _ _ _ hne.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ ℓ))
        have hS_dir : B.hdgEdgeSource gD e ⟨ℓ, (I, i')⟩ =
            ∫ x in s, gD x I * star (B.xiLocal e ℓ i' x) ∂μ := by
          simp [HDGBasisData.hdgEdgeSource_def, HDGBasisData.hdgEdgeSourceBlock_def, hkind, s, μ]
        have hint1 : IntegrableOn (fun x ↦
            B.traceFieldOfVec Λ (M.localFace e ℓ) x I * star (B.xiLocal e ℓ i' x)) s μ :=
          M.integrableOn_face _ (((by
            simp_rw [HDGBasisData.traceFieldOfVec_apply]
            exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hxi _ j) :
            Continuous (fun x ↦ B.traceFieldOfVec Λ (M.localFace e ℓ) x I)).mul
            (continuous_star.comp (hxi_loc i'))).continuousOn)
        have hint2 : IntegrableOn (fun x ↦ gD x I * star (B.xiLocal e ℓ i' x)) s μ :=
          M.integrableOn_face _ ((((continuous_apply I).comp hgD).mul
            (continuous_star.comp (hxi_loc i'))).continuousOn)
        rw [hB0, zero_add, hL_dir, hS_dir, ← integral_sub hint1 hint2]
        refine setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ ?_
        rw [hξ_eq h x, star_single_dotProduct, Pi.sub_apply]; ring
      · simp [h, ξ₀]
    · by_cases hk_rob : M.faceKind k = .robin
      · rw [hsum_nd hk_dir, hneu_vanish (by simp [hk_rob]) (by simp [hk_rob]),
          hdir_vanish hk_dir, eq_self, true_and, and_true]
        refine iff_of_eq (congrArg (· = 0)
          (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_))
        by_cases h : M.localFace e ℓ = k
        · have hkind : M.faceKind (M.localFace e ℓ) = .robin := h ▸ hk_rob
          rw [ite_eq_left h, ite_eq_left hkind]
          exact setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ by rw [ite_eq_left hkind]
        · simp [h, ξ₀, vecMatVec_def]
      · have hk_in : M.faceKind k = .interior ∨ M.faceKind k = .neumann := by
          cases hfk : M.faceKind k <;> first
          | exact Or.inl rfl | exact Or.inr rfl
          | exact False.elim (hk_dir hfk) | exact False.elim (hk_rob hfk)
        rw [hsum_nd hk_dir, hrob_vanish hk_rob, hdir_vanish hk_dir, eq_self, true_and, and_true]
        refine iff_of_eq (congrArg (· = 0)
          (Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_))
        by_cases h : M.localFace e ℓ = k
        · have hkind : M.faceKind (M.localFace e ℓ) = .interior ∨
              M.faceKind (M.localFace e ℓ) = .neumann := h ▸ hk_in
          have hnr : M.faceKind (M.localFace e ℓ) ≠ .robin := h ▸ hk_rob
          rw [ite_eq_left h, intNeuFaceTerm_def, ite_eq_left hkind]
          exact setIntegral_congr_fun (M.measurableSet_face _) fun x _ ↦ by
            rw [ite_eq_right hnr, add_zero]
        · simp [h, intNeuFaceTerm_def, ξ₀, vecMatVec_def]
  exact ⟨fun heq k I i ↦ (hrow k I i).mp (congr_fun heq ⟨k, (I, i)⟩),
    fun h ↦ by ext ⟨k, ⟨I, i⟩⟩; exact (hrow k I i).mpr (h k I i)⟩

end DiscretizedEdge

/-! ### 3. Concrete $P^0$ `twoBoxMesh` Basis and Dirichlet Edge-Block Errata -/

/-- Piecewise constant $P^0$ finite element basis data on `twoBoxMesh` ($\mathsf{n}_e =
\mathsf{m}_e = \hat{\mathrm{n}}_k = 1$, all scalar basis functions equal to $1$). -/
def twoBoxP0Basis : HDGBasisData twoBoxMesh where
  dofU _ := 1; dofSigma _ := 1; dofFace _ := 1
  phi _ _ _ := 1; psi _ _ _ := 1; xi _ _ _ := 1

@[simp] theorem twoBoxP0Basis_dofU (e : Fin 2) : twoBoxP0Basis.dofU e = 1 := by rfl
@[simp] theorem twoBoxP0Basis_dofSigma (e : Fin 2) : twoBoxP0Basis.dofSigma e = 1 := by rfl
@[simp] theorem twoBoxP0Basis_dofFace (k : Fin 11) : twoBoxP0Basis.dofFace k = 1 := by rfl
theorem twoBoxP0Basis_dofLocalFace (e : Fin 2)
    (ℓ : Fin (twoBoxMesh.numLocalFaces e)) : twoBoxP0Basis.dofLocalFace e ℓ = 1 := by rfl
@[simp] theorem twoBoxP0Basis_phi (e : Fin 2) (j : Fin (twoBoxP0Basis.dofU e)) (x : Space3) :
    twoBoxP0Basis.phi e j x = 1 := by rfl
@[simp] theorem twoBoxP0Basis_psi (e : Fin 2) (j : Fin (twoBoxP0Basis.dofSigma e)) (x : Space3) :
    twoBoxP0Basis.psi e j x = 1 := by rfl
@[simp] theorem twoBoxP0Basis_xi (k : Fin 11) (j : Fin (twoBoxP0Basis.dofFace k)) (x : Space3) :
    twoBoxP0Basis.xi k j x = 1 := by rfl

private theorem const_one_mem_localPolySpace (D : Set Space3) :
    (fun _ : Space3 ↦ (1 : ℂ)) ∈ localPolySpace D 0 := by
  rw [mem_localPolySpace_iff]
  exact ⟨1, by simp [mem_polySpace3_iff], fun _ _ ↦ by simp [evalSpace3_def]⟩

/-- Every scalar basis function of `twoBoxP0Basis` belongs to `localPolySpace _ 0`. -/
theorem twoBoxP0Basis_mem_localPolySpace :
    (∀ e j, twoBoxP0Basis.phi e j ∈ localPolySpace (twoBoxMesh.elemSet e) 0) ∧
    (∀ e j, twoBoxP0Basis.psi e j ∈ localPolySpace (twoBoxMesh.elemSet e) 0) ∧
    (∀ k j, twoBoxP0Basis.xi k j ∈ localPolySpace (twoBoxMesh.faceSet k) 0) :=
  ⟨fun _ _ ↦ const_one_mem_localPolySpace _, fun _ _ ↦ const_one_mem_localPolySpace _,
    fun _ _ ↦ const_one_mem_localPolySpace _⟩

/-- Constant isotropic compliance tensor field on $\mathbb{R}^3$ for unit Lamé parameters
$\lambda = \mu = 1$ ($E = 5/2$, $\nu = 1/4$). -/
noncomputable def twoBoxIsoCompliance : Space3 → FourthOrderGen ℂ :=
  fun _ i j k l ↦
    ((voigtToTensorGen (isoComplianceVoigt (youngModulus 1 1) (poissonRatio 1 1) 1) i j k l :
      ℝ) : ℂ)

theorem twoBoxIsoCompliance_def :
    twoBoxIsoCompliance = fun _ i j k l ↦ ((voigtToTensorGen
      (isoComplianceVoigt (youngModulus 1 1) (poissonRatio 1 1) 1) i j k l : ℝ) : ℂ) := by rfl

private theorem isSymm_isoComplianceVoigt_unit :
    (isoComplianceVoigt (youngModulus 1 1) (poissonRatio 1 1) 1).IsSymm := by
  let S := isoComplianceVoigt (youngModulus 1 1) (poissonRatio 1 1) 1
  let B := voigtDoubleDagger (isoStiffnessTensor 1 1)
  have hSB : S * B = 1 := isoComplianceVoigt_mul_voigtDoubleDagger one_pos (by norm_num)
  have hBsym : Bᵀ = B := (isSymm_voigtDoubleDagger
    (isElasticSymm_real_iff.mpr (isHookeTensor_isoStiffnessTensor 1 1))).eq
  have hST : B * Sᵀ = 1 := by
    have ht := congrArg Matrix.transpose hSB; rwa [transpose_mul, hBsym, transpose_one] at ht
  calc Sᵀ = (S * B) * Sᵀ := by rw [hSB, Matrix.one_mul]
    _ = S * (B * Sᵀ) := Matrix.mul_assoc _ _ _
    _ = S := by rw [hST, Matrix.mul_one]

/-- Full minor and major elastic symmetry of `twoBoxIsoCompliance` everywhere. -/
theorem isElasticSymm_twoBoxIsoCompliance (x : Space3) :
    IsElasticSymm (twoBoxIsoCompliance x) := by
  have hsym := isElasticSymm_iff.mp (isElasticSymm_voigtToTensorGen isSymm_isoComplianceVoigt_unit)
  rw [isElasticSymm_iff]; intro i j k l
  exact ⟨congrArg Complex.ofReal (hsym i j k l).1,
    congrArg Complex.ofReal (hsym i j k l).2.1, congrArg Complex.ofReal (hsym i j k l).2.2⟩

private theorem fin_eq_zero_of_eq_one {n : ℕ} (hn : n = 1) (i : Fin n) :
    i = ⟨0, by omega⟩ := Fin.ext (by omega)

private theorem sum_of_card_one {n : ℕ} {α : Type*} [AddCommMonoid α] (hn : n = 1)
    (g : Fin n → α) : (∑ i : Fin n, g i) = g ⟨0, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · intro i _ hi; exact False.elim (hi (Fin.ext (by omega)))
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private theorem twoBox_face_integral_const (e : Fin 2) (ℓ : Fin (twoBoxMesh.numLocalFaces e))
    (c : ℂ) :
    ∫ _ in twoBoxMesh.faceSet (twoBoxMesh.localFace e ℓ), c
      ∂(twoBoxMesh.faceMeasure (twoBoxMesh.localFace e ℓ)) = c := by
  rw [MeasureTheory.setIntegral_const, twoBoxMesh_faceReal, one_smul]

/-- Counterexample on `twoBoxMesh` with `twoBoxP0Basis` and purely imaginary Dirichlet datum
$\boldsymbol{\mathsf{g}}^{\mathrm{D}} = (\mathrm{i}, 0, 0)$ refuting the printed Dirichlet block
`[\mathbb{L}^{(e,\ell)}_{IJ}]_{ij}` omitting $\delta_{IJ}$ (`sections/04-discretization.tex:292`)
and the conjugated Dirichlet source block `\overline{\mathsf{g}^{\mathrm{D}}_I}`
(`sections/04-discretization.tex:308`), while verifying exact weak Dirichlet consistency and
nonsingular block solvability for the repaired `hdgEdgeMatLBlock` and `hdgEdgeSourceBlock`. -/
theorem errata3_dirichlet_edge_blocks_counterexample :
    let dirIdx : Fin (twoBoxMesh.numLocalFaces 0) := ⟨1, by simp⟩
    let gD : Space3 → Fin 3 → ℂ := fun _ ↦ ![Complex.I, 0, 0]
    let Λ : twoBoxP0Basis.GlobalEdgeDofIdx → ℂ :=
      fun q ↦ if q.1 = 1 then ![Complex.I, 0, 0] q.2.1 else 0
    let L_rep := twoBoxP0Basis.hdgEdgeMatLBlock 0 0 (fun _ _ _ ↦ 1) 0 dirIdx
    let s_rep := twoBoxP0Basis.hdgEdgeSourceBlock gD 0 dirIdx
    let L_printed : Matrix (Fin 3 × Fin (twoBoxP0Basis.dofLocalFace 0 dirIdx))
        (Fin 3 × Fin (twoBoxP0Basis.dofLocalFace 0 dirIdx)) ℂ :=
      Matrix.of fun ⟨_, i⟩ ⟨_, j⟩ ↦
        ∫ x in twoBoxMesh.faceSet (twoBoxMesh.localFace 0 dirIdx),
          star (twoBoxP0Basis.xiLocal 0 dirIdx i x) * twoBoxP0Basis.xiLocal 0 dirIdx j x
          ∂(twoBoxMesh.faceMeasure (twoBoxMesh.localFace 0 dirIdx))
    let s_printed : Fin 3 × Fin (twoBoxP0Basis.dofLocalFace 0 dirIdx) → ℂ :=
      fun ⟨I, i⟩ ↦
        ∫ x in twoBoxMesh.faceSet (twoBoxMesh.localFace 0 dirIdx),
          star (gD x I) * twoBoxP0Basis.xiLocal 0 dirIdx i x
          ∂(twoBoxMesh.faceMeasure (twoBoxMesh.localFace 0 dirIdx))
    let lamDir : Fin 3 × Fin (twoBoxP0Basis.dofLocalFace 0 dirIdx) → ℂ :=
      fun p ↦ (twoBoxP0Basis.hdgRestrictionMat 0 *ᵥ Λ) ⟨dirIdx, p⟩
    twoBoxP0Basis.traceFieldOfVec Λ ∈ hybridTraceSpace twoBoxMesh 0 ∧
      (∀ ξ : Fin 11 → Space3 → Fin 3 → ℂ,
        (∑ e, ∑ ℓ, if twoBoxMesh.faceKind (twoBoxMesh.localFace e ℓ) = .dirichlet then
          ∫ x in twoBoxMesh.faceSet (twoBoxMesh.localFace e ℓ),
            (twoBoxP0Basis.traceFieldOfVec Λ (twoBoxMesh.localFace e ℓ) x - gD x) ⬝ᵥ
              star (ξ (twoBoxMesh.localFace e ℓ) x)
            ∂(twoBoxMesh.faceMeasure (twoBoxMesh.localFace e ℓ))
        else 0) = 0) ∧
      IsUnit L_rep ∧ L_rep *ᵥ lamDir = s_rep ∧
      L_printed.det = 0 ∧ ¬ IsUnit L_printed ∧
      L_printed *ᵥ lamDir ≠ s_rep ∧ L_printed *ᵥ lamDir ≠ s_printed ∧
      L_rep *ᵥ lamDir ≠ s_printed := by
  intro dirIdx gD Λ L_rep s_rep L_printed s_printed lamDir
  have hmem : twoBoxP0Basis.traceFieldOfVec Λ ∈ hybridTraceSpace twoBoxMesh 0 :=
    (twoBoxP0Basis.reconstructed_mem_femSpaces twoBoxP0Basis_mem_localPolySpace.1
      twoBoxP0Basis_mem_localPolySpace.2.1 twoBoxP0Basis_mem_localPolySpace.2.2
      (fun _ _ ↦ 0) Λ).2.2
  have hweak : ∀ ξ : Fin 11 → Space3 → Fin 3 → ℂ,
      (∑ e, ∑ ℓ, if twoBoxMesh.faceKind (twoBoxMesh.localFace e ℓ) = .dirichlet then
        ∫ x in twoBoxMesh.faceSet (twoBoxMesh.localFace e ℓ),
          (twoBoxP0Basis.traceFieldOfVec Λ (twoBoxMesh.localFace e ℓ) x - gD x) ⬝ᵥ
            star (ξ (twoBoxMesh.localFace e ℓ) x)
          ∂(twoBoxMesh.faceMeasure (twoBoxMesh.localFace e ℓ)) else 0) = 0 := fun ξ ↦ by
    refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
    split_ifs with hkind
    · have h1 : twoBoxMesh.localFace e ℓ = 1 := (twoBoxMesh_faceKind_eq_dirichlet_iff _).mp hkind
      have hdiff : ∀ x, twoBoxP0Basis.traceFieldOfVec Λ (twoBoxMesh.localFace e ℓ) x - gD x = 0 :=
        fun x ↦ by ext I; simp [h1, Λ, gD, HDGBasisData.traceFieldOfVec_apply]
      simp [hdiff]
    · rfl
  have hloc01 : twoBoxMesh.localFace 0 dirIdx = 1 :=
    (twoBoxMesh_localFace_eq_one_iff 0 dirIdx).mpr ⟨rfl, rfl⟩
  have hkind01 : twoBoxMesh.faceKind (twoBoxMesh.localFace 0 dirIdx) = .dirichlet :=
    (twoBoxMesh_faceKind_eq_dirichlet_iff _).mpr hloc01
  have hL_rep_eq : L_rep = 1 := by
    ext ⟨I, i⟩ ⟨J, j⟩
    rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace 0 dirIdx) i,
      fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace 0 dirIdx) j]
    simp only [L_rep, HDGBasisData.hdgEdgeMatLBlock_def, of_apply, hkind01,
      HDGBasisData.xiLocal_apply, twoBoxP0Basis_xi, star_one, mul_one,
      twoBox_face_integral_const 0 dirIdx 1, Matrix.one_apply, Prod.mk.injEq, and_true]
  have hs_rep_eq : s_rep = fun p ↦ ![Complex.I, 0, 0] p.1 := by
    ext ⟨I, i⟩; simp only [s_rep, HDGBasisData.hdgEdgeSourceBlock_def, hkind01, ↓reduceIte, gD,
      HDGBasisData.xiLocal_apply, twoBoxP0Basis_xi, star_one, mul_one,
      twoBox_face_integral_const 0 dirIdx (![Complex.I, 0, 0] I)]
  have hlamDir_eq : lamDir = fun p ↦ ![Complex.I, 0, 0] p.1 := by
    ext ⟨I, i⟩; simp [lamDir, twoBoxP0Basis.hdgRestrictionMat_mulVec_apply, hloc01, Λ]
  have hL_printed_eq : L_printed = Matrix.of fun _ _ ↦ (1 : ℂ) := by
    ext ⟨I, i⟩ ⟨J, j⟩; simp [L_printed, twoBox_face_integral_const 0 dirIdx 1]
  have hs_printed_eq : s_printed = fun p ↦ ![-Complex.I, 0, 0] p.1 := by
    ext ⟨I, i⟩
    have hc : star (![Complex.I, 0, 0] I) = ![-Complex.I, 0, 0] I := by fin_cases I <;> simp
    simpa [s_printed, gD, HDGBasisData.xiLocal_apply, twoBoxP0Basis_xi,
      twoBox_face_integral_const 0 dirIdx (star (![Complex.I, 0, 0] I))] using hc
  have hdet0 : L_printed.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun p ↦ ![1, -1, 0] p.1, fun h0 ↦ ?_, ?_⟩
    · have h00 := congr_fun h0 (0, ⟨0, by simp⟩); norm_num at h00
    · ext ⟨I, i⟩
      rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace 0 dirIdx) i, hL_printed_eq, mulVec,
        dotProduct, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three]
  have hnotunit : ¬ IsUnit L_printed := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero
  have hne1 : L_printed *ᵥ lamDir ≠ s_rep := fun h ↦ by
    have h1 := congr_fun h (1, ⟨0, by simp⟩)
    rw [hL_printed_eq, hlamDir_eq, hs_rep_eq, mulVec, dotProduct, Fintype.sum_prod_type] at h1
    simp [Fin.sum_univ_three] at h1
  have hne2 : L_printed *ᵥ lamDir ≠ s_printed := fun h ↦ by
    have h1 := congr_fun h (1, ⟨0, by simp⟩)
    rw [hL_printed_eq, hlamDir_eq, hs_printed_eq, mulVec, dotProduct, Fintype.sum_prod_type] at h1
    simp [Fin.sum_univ_three] at h1
  have hne3 : L_rep *ᵥ lamDir ≠ s_printed := fun h ↦ by
    have h0 := congr_fun h (0, ⟨0, by simp⟩)
    rw [hL_rep_eq, one_mulVec, hlamDir_eq, hs_printed_eq] at h0; simp only [cons_val_zero] at h0
    exact (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (by linear_combination h0 : (2 : ℂ) * Complex.I = 0)
  refine ⟨hmem, hweak, by rw [hL_rep_eq]; exact isUnit_one,
    by rw [hL_rep_eq, one_mulVec, hlamDir_eq, hs_rep_eq], hdet0, hnotunit, hne1, hne2, hne3⟩

/-! ### 4. Coupled Discrete HDG System, Static Condensation, Uniqueness, and Non-Vacuity -/

section CoupledStaticCondensation
variable {Elem Face : Type*} {M : MeshSkeleton Elem Face} (B : HDGBasisData M)

/-- Coupled discrete HDG linear system combining element-wise local volume problems
$\mathbb{A}^e \boldsymbol{\mathsf{W}}^e + \mathbb{D}^e \mathcal{R}_e \boldsymbol{\Lambda} =
\boldsymbol{\mathsf{S}}^e$ and the assembled global edge problem
$\sum_e \mathcal{R}_e^t (\mathbb{B}^e \boldsymbol{\mathsf{W}}^e + \mathbb{L}^e \mathcal{R}_e
\boldsymbol{\Lambda}) = \sum_e \mathcal{R}_e^t \boldsymbol{\mathfrak{s}}^e$. -/
def HDGBasisData.IsCoupledDiscreteHDG [Fintype Elem] [Fintype Face] [DecidableEq Face]
    (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ)
    (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (f gD : Space3 → Fin 3 → ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (W : (e : Elem) → B.VolDofIdx e → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) : Prop :=
  (∀ e, B.hdgLocalMatA ω rho S τ e *ᵥ W e +
      B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ) = B.hdgLocalSource f e) ∧
  (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ W e +
      B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))) =
    ∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ B.hdgEdgeSource gD e

theorem HDGBasisData.isCoupledDiscreteHDG_def [Fintype Elem] [Fintype Face] [DecidableEq Face]
    (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ)
    (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ) (f gD : Space3 → Fin 3 → ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (W : (e : Elem) → B.VolDofIdx e → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) :
    B.IsCoupledDiscreteHDG ω rho S Z f gD τ W Λ =
      ((∀ e, B.hdgLocalMatA ω rho S τ e *ᵥ W e +
          B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ) = B.hdgLocalSource f e) ∧
      (∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ W e +
          B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))) =
        ∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ B.hdgEdgeSource gD e) := by rfl

/-- Element static-condensation Schur-complement matrix
$\mathbb{K}^e := -\mathbb{B}^e (\mathbb{A}^e)^{-1} \mathbb{D}^e + \mathbb{L}^e$. -/
noncomputable def HDGBasisData.hdgCondMatElem (ω : ℂ) (rho : Space3 → ℂ)
    (S : Space3 → FourthOrderGen ℂ) (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    Matrix (B.LocalEdgeDofIdx e) (B.LocalEdgeDofIdx e) ℂ :=
  -(B.hdgEdgeMatB τ e * (B.hdgLocalMatA ω rho S τ e)⁻¹ * B.hdgLocalMatD τ e) +
    B.hdgEdgeMatL ω Z τ e

theorem HDGBasisData.hdgCondMatElem_def (ω : ℂ) (rho : Space3 → ℂ)
    (S : Space3 → FourthOrderGen ℂ) (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    B.hdgCondMatElem ω rho S Z τ e = -(B.hdgEdgeMatB τ e *
      (B.hdgLocalMatA ω rho S τ e)⁻¹ * B.hdgLocalMatD τ e) + B.hdgEdgeMatL ω Z τ e := by rfl

/-- Global statically condensed skeleton matrix
$\mathbb{K} := \sum_e \mathcal{R}_e^t \mathbb{K}^e \mathcal{R}_e$. -/
noncomputable def HDGBasisData.hdgGlobalMatK [Fintype Elem] [DecidableEq Face]
    (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ)
    (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix B.GlobalEdgeDofIdx B.GlobalEdgeDofIdx ℂ :=
  ∑ e : Elem, (B.hdgRestrictionMat e)ᵀ * B.hdgCondMatElem ω rho S Z τ e * B.hdgRestrictionMat e

theorem HDGBasisData.hdgGlobalMatK_def [Fintype Elem] [DecidableEq Face]
    (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ)
    (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) :
    B.hdgGlobalMatK ω rho S Z τ = ∑ e : Elem, (B.hdgRestrictionMat e)ᵀ *
      B.hdgCondMatElem ω rho S Z τ e * B.hdgRestrictionMat e := by rfl

/-- Global statically condensed right-hand side vector
$\mathcal{S} := \sum_e \mathcal{R}_e^t (\boldsymbol{\mathfrak{s}}^e - \mathbb{B}^e
(\mathbb{A}^e)^{-1} \boldsymbol{\mathsf{S}}^e)$. -/
noncomputable def HDGBasisData.hdgGlobalRHS [Fintype Elem] [DecidableEq Face]
    (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ) (f gD : Space3 → Fin 3 → ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) :
    B.GlobalEdgeDofIdx → ℂ :=
  ∑ e : Elem, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeSource gD e -
    B.hdgEdgeMatB τ e *ᵥ ((B.hdgLocalMatA ω rho S τ e)⁻¹ *ᵥ B.hdgLocalSource f e))

theorem HDGBasisData.hdgGlobalRHS_def [Fintype Elem] [DecidableEq Face]
    (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ) (f gD : Space3 → Fin 3 → ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) :
    B.hdgGlobalRHS ω rho S f gD τ = ∑ e : Elem, (B.hdgRestrictionMat e)ᵀ *ᵥ
      (B.hdgEdgeSource gD e - B.hdgEdgeMatB τ e *ᵥ
        ((B.hdgLocalMatA ω rho S τ e)⁻¹ *ᵥ B.hdgLocalSource f e)) := by rfl

private theorem matrix_mulVec_eq_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) (x b : n → ℂ) : A *ᵥ x = b ↔ x = A⁻¹ *ᵥ b := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨fun hx ↦ by rw [← hx, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec],
    fun hx ↦ by rw [hx, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]⟩

/-- Two-stage static condensation equivalence: when every local operator $\mathbb{A}^e$ is
invertible, the coupled discrete HDG system is equivalent to the condensed global skeleton equation
$\mathbb{K}\boldsymbol{\Lambda} = \mathcal{S}$ together with element-wise reconstruction
$\boldsymbol{\mathsf{W}}^e = (\mathbb{A}^e)^{-1} (-\mathbb{D}^e \mathcal{R}_e
\boldsymbol{\Lambda} + \boldsymbol{\mathsf{S}}^e)$. -/
theorem HDGBasisData.coupledDiscreteHDG_iff_condensed [Fintype Elem] [Fintype Face]
    [DecidableEq Face] {ω : ℂ} {rho : Space3 → ℂ} {S : Space3 → FourthOrderGen ℂ}
    {Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ} {f gD : Space3 → Fin 3 → ℂ}
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ e, IsUnit (B.hdgLocalMatA ω rho S τ e))
    (W : (e : Elem) → B.VolDofIdx e → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) :
    B.IsCoupledDiscreteHDG ω rho S Z f gD τ W Λ ↔
      (B.hdgGlobalMatK ω rho S Z τ *ᵥ Λ = B.hdgGlobalRHS ω rho S f gD τ ∧
        ∀ e, W e = (B.hdgLocalMatA ω rho S τ e)⁻¹ *ᵥ
          (-(B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) + B.hdgLocalSource f e)) := by
  have hloc : ∀ e, (B.hdgLocalMatA ω rho S τ e *ᵥ W e +
      B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ) = B.hdgLocalSource f e) ↔
      W e = (B.hdgLocalMatA ω rho S τ e)⁻¹ *ᵥ
        (-(B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) + B.hdgLocalSource f e) := fun e ↦ by
    rw [← eq_sub_iff_add_eq, sub_eq_neg_add, matrix_mulVec_eq_iff_of_isUnit (hA e)]
  have hsubst : (∀ e, W e = (B.hdgLocalMatA ω rho S τ e)⁻¹ *ᵥ
      (-(B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) + B.hdgLocalSource f e)) →
      ((∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ W e +
          B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ))) =
        ∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ B.hdgEdgeSource gD e ↔
      B.hdgGlobalMatK ω rho S Z τ *ᵥ Λ = B.hdgGlobalRHS ω rho S f gD τ) := fun hW ↦ by
    have hK : B.hdgGlobalMatK ω rho S Z τ *ᵥ Λ = ∑ e, (B.hdgRestrictionMat e)ᵀ *ᵥ
        (B.hdgCondMatElem ω rho S Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) := by
      rw [HDGBasisData.hdgGlobalMatK_def, Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hterm : ∀ e, (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ W e +
          B.hdgEdgeMatL ω Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) =
        (B.hdgRestrictionMat e)ᵀ *ᵥ
            (B.hdgCondMatElem ω rho S Z τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) +
          (B.hdgRestrictionMat e)ᵀ *ᵥ (B.hdgEdgeMatB τ e *ᵥ
            ((B.hdgLocalMatA ω rho S τ e)⁻¹ *ᵥ B.hdgLocalSource f e)) := fun e ↦ by
      simp only [hW e, mulVec_add, mulVec_neg, HDGBasisData.hdgCondMatElem_def,
        add_mulVec, neg_mulVec]
      simp_rw [← Matrix.mulVec_mulVec]; abel
    simp_rw [hterm, Finset.sum_add_distrib, ← hK]
    rw [eq_sub_iff_add_eq.symm]
    simp only [HDGBasisData.hdgGlobalRHS_def, ← Finset.sum_sub_distrib, ← mulVec_sub]
  rw [HDGBasisData.isCoupledDiscreteHDG_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ let hW := fun e ↦ (hloc e).mp (h1 e); ⟨(hsubst hW).mp h2, hW⟩,
    fun ⟨hK, hW⟩ ↦ ⟨fun e ↦ (hloc e).mpr (hW e), (hsubst hW).mpr hK⟩⟩

/-- Existence and uniqueness of the discrete HDG solution $(\boldsymbol{\mathsf{W}},
\boldsymbol{\Lambda})$ whenever every local matrix $\mathbb{A}^e$ and the condensed global matrix
$\mathbb{K}$ are invertible. -/
theorem HDGBasisData.existsUnique_coupledDiscreteHDG [Fintype Elem] [Fintype Face]
    [DecidableEq Face] {ω : ℂ} {rho : Space3 → ℂ} {S : Space3 → FourthOrderGen ℂ}
    {Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ} {f gD : Space3 → Fin 3 → ℂ}
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ e, IsUnit (B.hdgLocalMatA ω rho S τ e))
    (hK : IsUnit (B.hdgGlobalMatK ω rho S Z τ)) :
    ∃! p : ((e : Elem) → B.VolDofIdx e → ℂ) × (B.GlobalEdgeDofIdx → ℂ),
      B.IsCoupledDiscreteHDG ω rho S Z f gD τ p.1 p.2 := by
  let Λ₀ := (B.hdgGlobalMatK ω rho S Z τ)⁻¹ *ᵥ B.hdgGlobalRHS ω rho S f gD τ
  let W₀ := fun e ↦ (B.hdgLocalMatA ω rho S τ e)⁻¹ *ᵥ
    (-(B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ₀)) + B.hdgLocalSource f e)
  refine ⟨(W₀, Λ₀), ?_, ?_⟩
  · dsimp only; rw [B.coupledDiscreteHDG_iff_condensed hA]
    exact ⟨(matrix_mulVec_eq_iff_of_isUnit hK Λ₀ _).mpr rfl, fun _ ↦ rfl⟩
  · rintro ⟨W, Λ⟩ hsol
    dsimp only at hsol; rw [B.coupledDiscreteHDG_iff_condensed hA] at hsol
    have hΛ : Λ = Λ₀ := (matrix_mulVec_eq_iff_of_isUnit hK Λ _).mp hsol.1
    exact Prod.ext (funext fun e ↦ by dsimp only; rw [hsol.2 e, hΛ]) hΛ

/-- Equivalence of the coupled discrete system `IsCoupledDiscreteHDG` with the combined local
and global weak variational equations on basis test functions. -/
theorem HDGBasisData.isCoupledDiscreteHDG_iff_weak [Fintype Elem] [Fintype Face] [DecidableEq Face]
    {ω : ℂ} {rho : Space3 → ℂ} (hrho : Continuous rho)
    {S : Space3 → FourthOrderGen ℂ} (hS_cont : Continuous S) (hS : ∀ x, IsElasticSymm (S x))
    {Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ} (hZ : Continuous Z)
    (f : Space3 → Fin 3 → ℂ) {gD : Space3 → Fin 3 → ℂ} (hgD : Continuous gD)
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hdofU : ∀ e, 0 < B.dofU e) (hdofSigma : ∀ e, 0 < B.dofSigma e)
    (hτ : ∀ e ℓ, Continuous (τ e ℓ)) (hν : ∀ e ℓ, Continuous (M.outwardNormal e ℓ))
    (hphi : ∀ e j, Continuous (B.phi e j)) (hpsi : ∀ e j, ContDiff ℝ 1 (B.psi e j))
    (hxi : ∀ k j, Continuous (B.xi k j))
    (W : (e : Elem) → B.VolDofIdx e → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) :
    B.IsCoupledDiscreteHDG ω rho S Z f gD τ W Λ ↔
      (∀ (e : Elem) (I : Fin 3) (i : Fin (B.dofU e)) (J : Fin 6) (i' : Fin (B.dofSigma e)),
        IsWeakLocalHDGSolution M ω rho S f τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
          (B.traceFieldOfVec Λ) e (fun x ↦ B.phi e i x • Pi.single I 1)
          (fun x ↦ B.psi e i' x • symBasisMat (R := ℂ) J)) ∧
      (∀ (k : Face) (I : Fin 3) (i : Fin (B.dofFace k)),
        IsWeakGlobalHDGSolution M ω Z gD τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
          (B.traceFieldOfVec Λ) (fun k' x ↦ if k' = k then B.xi k i x • Pi.single I 1 else 0)) := by
  rw [HDGBasisData.isCoupledDiscreteHDG_def]
  refine and_congr ?_ (B.hdgEdgeProblem_iff_weakGlobal hZ hgD hτ hν hphi
    (fun e j ↦ (hpsi e j).continuous) hxi W Λ)
  exact forall_congr' fun e ↦ B.hdgLocalProblem_iff_weakLocal hrho hS_cont hS f e (hdofU e)
    (hdofSigma e) (hτ e) (hν e) (hphi e) (hpsi e) hxi W Λ

private theorem cons_val_five {α : Type*} (x : α) (u : Fin 5 → α) : vecCons x u 5 = u 4 := rfl

private def liftMat6 {n : ℕ} (M : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin 6 × Fin n) (Fin 6 × Fin n) ℂ := Matrix.of fun p q ↦ M p.1 q.1

private theorem liftMat6_mul {n : ℕ} (hn : n = 1) (A B : Matrix (Fin 6) (Fin 6) ℂ) :
    liftMat6 (n := n) A * liftMat6 (n := n) B = liftMat6 (n := n) (A * B) := by
  ext ⟨J, i⟩ ⟨J', j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [liftMat6, of_apply]
  simp_rw [sum_of_card_one hn]; rfl

private theorem liftMat6_one {n : ℕ} (hn : n = 1) : liftMat6 (n := n) 1 = 1 := by
  ext ⟨J, i⟩ ⟨J', j⟩
  rw [fin_eq_zero_of_eq_one hn i, fin_eq_zero_of_eq_one hn j]; simp [liftMat6, Matrix.one_apply]

private theorem liftMat6_mulVec {n : ℕ} (hn : n = 1) (A : Matrix (Fin 6) (Fin 6) ℂ)
    (v : Fin 6 × Fin n → ℂ) (w : Fin 6 → ℂ) (hw : ∀ J, v (J, ⟨0, by omega⟩) = w J)
    (J : Fin 6) (i : Fin n) : (liftMat6 A *ᵥ v) (J, i) = (A *ᵥ w) J := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J' _ ↦ ?_; rw [sum_of_card_one hn]; simp [liftMat6, hw J']

private theorem voigtDoubleDagger_twoBoxIsoCompliance_mul_stiffness :
    let S0 := voigtDoubleDagger (twoBoxIsoCompliance 0)
    let C0 : Matrix (Fin 6) (Fin 6) ℂ :=
      (voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal
    S0 * C0 = 1 ∧ C0 * S0 = 1 := by
  let S_real : FourthOrderGen ℝ :=
    voigtToTensorGen (isoComplianceVoigt (youngModulus 1 1) (poissonRatio 1 1) 1)
  let D := voigtDaggerDiag ℝ
  let Dinv : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![1, 1, 1, 2⁻¹, 2⁻¹, 2⁻¹]
  have hDDinv : D * Dinv = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [D, Dinv, voigtDaggerDiag_def]
  have hmul_raw := isoComplianceVoigt_mul_voigtDoubleDagger (lam := 1) (mu := 1) one_pos
    (by norm_num)
  have hmul_real : voigtDoubleDagger S_real * voigtTensorMat (isoStiffnessTensor 1 1) = 1 := by
    have h1 : voigtTensorMat S_real * voigtDoubleDagger (isoStiffnessTensor 1 1) = 1 := by
      simpa [S_real] using hmul_raw
    calc voigtDoubleDagger S_real * voigtTensorMat (isoStiffnessTensor 1 1)
        = D * (voigtTensorMat S_real * voigtDoubleDagger (isoStiffnessTensor 1 1)) * Dinv := by
          simp only [voigtDoubleDagger_def, D, Matrix.mul_assoc, hDDinv, Matrix.mul_one]
      _ = 1 := by rw [h1, Matrix.mul_one, hDDinv]
  have hS0_map : voigtDoubleDagger (twoBoxIsoCompliance 0) =
      (voigtDoubleDagger S_real).map Complex.ofRealHom := by
    have hdiag : voigtDaggerDiag ℂ = (voigtDaggerDiag ℝ).map Complex.ofRealHom := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [voigtDaggerDiag_def]
    have hmat : voigtTensorMat (twoBoxIsoCompliance 0) =
        (voigtTensorMat S_real).map Complex.ofRealHom := by
      ext a b; simp [twoBoxIsoCompliance_def, S_real]
    rw [voigtDoubleDagger_def, voigtDoubleDagger_def, hdiag, hmat, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul]
  have h1 : voigtDoubleDagger (twoBoxIsoCompliance 0) *
      (voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal = 1 := by
    change _ * (voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofRealHom = 1
    rw [hS0_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hmul_real,
      map_one]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

private theorem twoBoxP0_hdgLocalMatA_eq (e : Fin 2) :
    twoBoxP0Basis.hdgLocalMatA 0 (fun _ ↦ 1) twoBoxIsoCompliance (fun _ _ _ ↦ 1) e =
      Matrix.fromBlocks
        (6 • (1 : Matrix (twoBoxP0Basis.DispDofIdx e) (twoBoxP0Basis.DispDofIdx e) ℂ)) 0 0
        (-liftMat6 (voigtDoubleDagger (twoBoxIsoCompliance 0))) := by
  have hmassB : twoBoxP0Basis.hdgMassBdry (fun _ _ _ ↦ 1) e =
      6 • (1 : Matrix (twoBoxP0Basis.DispDofIdx e) (twoBoxP0Basis.DispDofIdx e) ℂ) := by
    ext ⟨I, i⟩ ⟨J, j⟩
    rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofU e) i,
      fin_eq_zero_of_eq_one (twoBoxP0Basis_dofU e) j]
    simp [HDGBasisData.hdgMassBdry_def, Matrix.one_apply]
  have hpsi_grad : ∀ (j : Fin (twoBoxP0Basis.dofSigma e)) x,
      scalarGrad (twoBoxP0Basis.psi e j) x = 0 := fun _ x ↦ by
    change scalarGrad (fun _ : Space3 ↦ (1 : ℂ)) x = 0; exact scalarGrad_const 1 x
  have hA0 : voigtMatADagger (0 : Fin 3 → ℂ) = 0 := by
    rw [voigtMatADagger_explicit]; ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hstiffS : twoBoxP0Basis.hdgStiffStress e = 0 := by
    ext ⟨I, i⟩ ⟨J, j⟩; simp [HDGBasisData.hdgStiffStress_def, hpsi_grad, hA0]
  have hstiffD : twoBoxP0Basis.hdgStiffDisp e = 0 := by
    ext ⟨I_v, i⟩ ⟨J, j⟩; simp [HDGBasisData.hdgStiffDisp_def, hpsi_grad, hA0]
  have hmassS : twoBoxP0Basis.hdgMassStress twoBoxIsoCompliance e =
      liftMat6 (voigtDoubleDagger (twoBoxIsoCompliance 0)) := by
    ext ⟨J, i⟩ ⟨J', j⟩
    simp only [HDGBasisData.hdgMassStress_def, liftMat6, of_apply, twoBoxP0Basis_psi, star_one,
      one_mul]
    rw [setIntegral_congr_fun (twoBoxMesh.measurableSet_elem e)
      (g := fun _ ↦ voigtDoubleDagger (twoBoxIsoCompliance 0) J J') fun x _ ↦ by
        simp [twoBoxIsoCompliance_def],
      MeasureTheory.setIntegral_const, twoBoxMesh_elemReal e, one_smul]
  rw [HDGBasisData.hdgLocalMatA_def, sq, zero_mul, neg_zero, zero_smul, zero_add,
    hmassB, hstiffS, hstiffD, hmassS]; simp only [neg_zero]

private theorem twoBoxP0_hdgLocalMatA_mul_inv (e : Fin 2) :
    let A := twoBoxP0Basis.hdgLocalMatA 0 (fun _ ↦ 1) twoBoxIsoCompliance (fun _ _ _ ↦ 1) e
    let B := Matrix.fromBlocks
      ((6⁻¹ : ℂ) • (1 : Matrix (twoBoxP0Basis.DispDofIdx e) (twoBoxP0Basis.DispDofIdx e) ℂ))
      0 0 (-liftMat6 ((voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal))
    A * B = 1 ∧ B * A = 1 := by
  intro A B
  obtain ⟨hmul1, -⟩ := voigtDoubleDagger_twoBoxIsoCompliance_mul_stiffness
  have h11 : (6 • (1 : Matrix (twoBoxP0Basis.DispDofIdx e) (twoBoxP0Basis.DispDofIdx e) ℂ)) *
      ((6⁻¹ : ℂ) • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, ← Nat.cast_smul_eq_nsmul ℂ 6, smul_smul]
    norm_num
  have h22 : (-liftMat6 (n := twoBoxP0Basis.dofSigma e)
      (voigtDoubleDagger (twoBoxIsoCompliance 0))) *
      (-liftMat6 ((voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal)) = 1 := by
    rw [neg_mul_neg, liftMat6_mul (twoBoxP0Basis_dofSigma e), hmul1,
      liftMat6_one (twoBoxP0Basis_dofSigma e)]
  have hR : A * B = 1 := by
    rw [show A = _ from twoBoxP0_hdgLocalMatA_eq e, Matrix.fromBlocks_multiply, h11, h22]
    simp [Matrix.fromBlocks_one]
  exact ⟨hR, mul_eq_one_comm.mp hR⟩

/-- Invertibility of every element local volume matrix $\mathbb{A}^e$ on `twoBoxMesh` for the
$P^0$ discretization `twoBoxP0Basis` at $\omega = 0$, $\rho = 1$, $\boldsymbol{\tau} = \mathbb{Id}$,
and isotropic unit-Lamé compliance `twoBoxIsoCompliance`. -/
theorem twoBoxP0_isUnit_hdgLocalMatA :
    ∀ e : Fin 2, IsUnit
      (twoBoxP0Basis.hdgLocalMatA 0 (fun _ ↦ 1) twoBoxIsoCompliance (fun _ _ _ ↦ 1) e) :=
  fun e ↦ let ⟨hR, hL⟩ := twoBoxP0_hdgLocalMatA_mul_inv e; ⟨⟨_, _, hR, hL⟩, rfl⟩

private theorem twoBoxP0_hdgLocalMatA_inv_eq (e : Fin 2) :
    (twoBoxP0Basis.hdgLocalMatA 0 (fun _ ↦ 1) twoBoxIsoCompliance (fun _ _ _ ↦ 1) e)⁻¹ =
      Matrix.fromBlocks
        ((6⁻¹ : ℂ) • (1 : Matrix (twoBoxP0Basis.DispDofIdx e) (twoBoxP0Basis.DispDofIdx e) ℂ))
        0 0 (-liftMat6 ((voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal)) := by
  obtain ⟨hR, -⟩ := twoBoxP0_hdgLocalMatA_mul_inv e
  have hdet : IsUnit (twoBoxP0Basis.hdgLocalMatA 0 (fun _ ↦ 1) twoBoxIsoCompliance
      (fun _ _ _ ↦ 1) e).det := (Matrix.isUnit_iff_isUnit_det _).mp (twoBoxP0_isUnit_hdgLocalMatA e)
  calc _ = _ * (_ * _) := by rw [hR, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private theorem twoBox_face_integral_ADagger (e : Fin 2) (ℓ : Fin (twoBoxMesh.numLocalFaces e))
    (I : Fin 3) (J : Fin 6) :
    ∫ x in twoBoxMesh.faceSet (twoBoxMesh.localFace e ℓ),
        voigtMatADagger (realVecToComplex (twoBoxMesh.outwardNormal e ℓ x)) I J
      ∂(twoBoxMesh.faceMeasure (twoBoxMesh.localFace e ℓ)) =
      voigtMatADagger (realVecToComplex (twoBoxMesh.outwardNormal e ℓ 0)) I J := by
  obtain ⟨ν₀, hν₀⟩ := twoBoxMesh_outwardNormal_const e ℓ
  rw [setIntegral_congr_fun (twoBoxMesh.measurableSet_face _) fun x _ ↦ by rw [hν₀ x],
    twoBox_face_integral_const e ℓ _, hν₀ 0]

private theorem twoBoxP0_hdgEdgeMatL_mulVec (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (e : Fin 2) (v : twoBoxP0Basis.LocalEdgeDofIdx e → ℂ)
    (ℓ : Fin (twoBoxMesh.numLocalFaces e)) (I : Fin 3)
    (i : Fin (twoBoxP0Basis.dofLocalFace e ℓ)) :
    (twoBoxP0Basis.hdgEdgeMatL 0 Z (fun _ _ _ ↦ 1) e *ᵥ v) ⟨ℓ, (I, i)⟩ = v ⟨ℓ, (I, i)⟩ := by
  have hi := fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace e ℓ) i; subst hi
  have hL_entry : ∀ J : Fin 3, twoBoxP0Basis.hdgEdgeMatLBlock 0 Z (fun _ _ _ ↦ 1) e ℓ
      (I, ⟨0, by simp⟩) (J, ⟨0, by simp⟩) = if I = J then 1 else 0 := fun J ↦ by
    rw [HDGBasisData.hdgEdgeMatLBlock_def, of_apply]
    by_cases hIJ : I = J
    · subst hIJ; cases twoBoxMesh.faceKind (twoBoxMesh.localFace e ℓ) <;>
        simp [twoBox_face_integral_const e ℓ 1]
    · cases twoBoxMesh.faceKind (twoBoxMesh.localFace e ℓ) <;> simp [hIJ]
  rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single I]
    · rw [sum_of_card_one (twoBoxP0Basis_dofLocalFace e ℓ)]
      simp [HDGBasisData.hdgEdgeMatL_def, hL_entry]
    · intro J _ hJI; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace e ℓ) j]
        simp [HDGBasisData.hdgEdgeMatL_def, hL_entry, hJI.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ I))
  · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by
      simp [HDGBasisData.hdgEdgeMatL_def, blockDiagonal'_apply_ne _ _ _ hne.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ ℓ))

private theorem twoBoxP0_hdgEdgeMatB_mulVec (e : Fin 2)
    (ℓ : Fin (twoBoxMesh.numLocalFaces e))
    (hndℓ : twoBoxMesh.faceKind (twoBoxMesh.localFace e ℓ) ≠ .dirichlet)
    (x : twoBoxP0Basis.VolDofIdx e → ℂ) (I : Fin 3) :
    (twoBoxP0Basis.hdgEdgeMatB (fun _ _ _ ↦ 1) e *ᵥ x) ⟨ℓ, (I, ⟨0, by simp⟩)⟩ =
      -x (Sum.inl (I, ⟨0, by simp⟩)) +
        ∑ J : Fin 6, voigtMatADagger (realVecToComplex (twoBoxMesh.outwardNormal e ℓ 0)) I J *
          x (Sum.inr (J, ⟨0, by simp⟩)) := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]; congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single I]
    · rw [sum_of_card_one (twoBoxP0Basis_dofU e)]
      simp only [HDGBasisData.hdgEdgeMatB_def, of_apply, HDGBasisData.hdgEdgeMatBu_def, hndℓ,
        ↓reduceIte, Matrix.one_apply_eq, HDGBasisData.xiLocal_apply, twoBoxP0Basis_xi, star_one,
        twoBoxP0Basis_phi, mul_one, twoBox_face_integral_const e ℓ 1, neg_one_mul]
    · intro J _ hJI; exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [HDGBasisData.hdgEdgeMatB_def, of_apply, HDGBasisData.hdgEdgeMatBu_def, hndℓ,
          ↓reduceIte, Matrix.one_apply_ne hJI.symm, zero_mul, integral_zero, neg_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ I))
  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [sum_of_card_one (twoBoxP0Basis_dofSigma e)]
    simp only [HDGBasisData.hdgEdgeMatB_def, of_apply, HDGBasisData.hdgEdgeMatBsigma_def, hndℓ,
      ↓reduceIte, HDGBasisData.xiLocal_apply, twoBoxP0Basis_xi, star_one, twoBoxP0Basis_psi,
      one_mul, twoBox_face_integral_ADagger e ℓ I J, mul_comm]

private theorem twoBoxP0_condEnergy_lower_bound (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (e : Fin 2) (S : Finset (Fin (twoBoxMesh.numLocalFaces e)))
    (v : twoBoxP0Basis.LocalEdgeDofIdx e → ℂ)
    (hv_zero : ∀ ℓ ∉ S, ∀ p, v ⟨ℓ, p⟩ = 0)
    (hnd : ∀ ℓ ∈ S, twoBoxMesh.faceKind (twoBoxMesh.localFace e ℓ) ≠ .dirichlet) :
    (1 - (S.card : ℝ) / 6) *
        ∑ I : Fin 3, ∑ ℓ ∈ S, ‖v ⟨ℓ, (I, ⟨0, by simp⟩)⟩‖ ^ 2 ≤
      (star v ⬝ᵥ (twoBoxP0Basis.hdgCondMatElem 0 (fun _ ↦ 1) twoBoxIsoCompliance Z
        (fun _ _ _ ↦ 1) e *ᵥ v)).re := by
  let D := twoBoxP0Basis.hdgLocalMatD (fun _ _ _ ↦ 1) e
  let B := twoBoxP0Basis.hdgEdgeMatB (fun _ _ _ ↦ 1) e
  let Ainv := (twoBoxP0Basis.hdgLocalMatA 0 (fun _ ↦ 1) twoBoxIsoCompliance (fun _ _ _ ↦ 1) e)⁻¹
  let L := twoBoxP0Basis.hdgEdgeMatL 0 Z (fun _ _ _ ↦ 1) e
  have hL_term : star v ⬝ᵥ (L *ᵥ v) =
      ∑ I : Fin 3, ∑ ℓ ∈ S, star (v ⟨ℓ, (I, ⟨0, by simp⟩)⟩) * v ⟨ℓ, (I, ⟨0, by simp⟩)⟩ := by
    rw [dotProduct, Fintype.sum_sigma]
    have hsplit : ∀ ℓ : Fin (twoBoxMesh.numLocalFaces e),
        (∑ p : Fin 3 × Fin (twoBoxP0Basis.dofLocalFace e ℓ), star v ⟨ℓ, p⟩ * (L *ᵥ v) ⟨ℓ, p⟩) =
        ∑ I : Fin 3, star (v ⟨ℓ, (I, ⟨0, by simp⟩)⟩) * v ⟨ℓ, (I, ⟨0, by simp⟩)⟩ := fun ℓ ↦ by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [sum_of_card_one (twoBoxP0Basis_dofLocalFace e ℓ),
        twoBoxP0_hdgEdgeMatL_mulVec Z e v ℓ I ⟨0, by simp⟩]; rfl
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ (Finset.sum_subset (Finset.subset_univ S)
      fun ℓ _ hnotS ↦ by simp [hv_zero ℓ hnotS (I, ⟨0, by simp⟩)]).symm
  let uSum : Fin 3 → ℂ := fun I ↦ ∑ ℓ ∈ S, v ⟨ℓ, (I, ⟨0, by simp⟩)⟩
  let wVec : Fin 6 → ℂ := fun J ↦ ∑ ℓ ∈ S, ∑ I : Fin 3,
    voigtMatADagger (realVecToComplex (twoBoxMesh.outwardNormal e ℓ 0)) I J *
      v ⟨ℓ, (I, ⟨0, by simp⟩)⟩
  have hD_vec : D *ᵥ v = Sum.elim (fun p ↦ -uSum p.1) (fun q ↦ wVec q.1) := by
    ext row; rcases row with ⟨I, i⟩ | ⟨J, i⟩
    · rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofU e) i, mulVec, dotProduct, Fintype.sum_sigma,
        Sum.elim_inl]
      have hterm : ∀ ℓ : Fin (twoBoxMesh.numLocalFaces e),
          (∑ p : Fin 3 × Fin (twoBoxP0Basis.dofLocalFace e ℓ),
            D (Sum.inl (I, ⟨0, by simp⟩)) ⟨ℓ, p⟩ * v ⟨ℓ, p⟩) = -v ⟨ℓ, (I, ⟨0, by simp⟩)⟩ :=
        fun ℓ ↦ by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single I]
          · rw [sum_of_card_one (twoBoxP0Basis_dofLocalFace e ℓ)]
            simp [D, HDGBasisData.hdgLocalMatD_def, HDGBasisData.hdgLocalTraceM_def]
          · intro K _ hKI; exact Finset.sum_eq_zero fun j _ ↦ by
              simp [D, HDGBasisData.hdgLocalMatD_def, HDGBasisData.hdgLocalTraceM_def, hKI.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ I))
      simp_rw [hterm, Finset.sum_neg_distrib, uSum]
      exact congrArg Neg.neg (Finset.sum_subset (Finset.subset_univ S) fun ℓ _ hnotS ↦
        hv_zero ℓ hnotS (I, ⟨0, by simp⟩)).symm
    · rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofSigma e) i, mulVec, dotProduct, Fintype.sum_sigma,
        Sum.elim_inr]
      have hterm : ∀ ℓ : Fin (twoBoxMesh.numLocalFaces e),
          (∑ p : Fin 3 × Fin (twoBoxP0Basis.dofLocalFace e ℓ),
            D (Sum.inr (J, ⟨0, by simp⟩)) ⟨ℓ, p⟩ * v ⟨ℓ, p⟩) = ∑ I : Fin 3,
              voigtMatADagger (realVecToComplex (twoBoxMesh.outwardNormal e ℓ 0)) I J *
                v ⟨ℓ, (I, ⟨0, by simp⟩)⟩ := fun ℓ ↦ by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [sum_of_card_one (twoBoxP0Basis_dofLocalFace e ℓ)]
        simp [D, HDGBasisData.hdgLocalMatD_def, HDGBasisData.hdgLocalTraceC_def,
          twoBox_face_integral_ADagger e ℓ I J]
      simp_rw [hterm, wVec]
      exact (Finset.sum_subset (Finset.subset_univ S) fun ℓ _ hnotS ↦
        Finset.sum_eq_zero fun I _ ↦ by simp [hv_zero ℓ hnotS (I, ⟨0, by simp⟩)]).symm
  have hstar_B_pair : ∀ (x : twoBoxP0Basis.VolDofIdx e → ℂ), star v ⬝ᵥ (B *ᵥ x) =
      -(∑ I : Fin 3, star (uSum I) * x (Sum.inl (I, ⟨0, by simp⟩))) +
        ∑ J : Fin 6, star (wVec J) * x (Sum.inr (J, ⟨0, by simp⟩)) := fun x ↦ by
    rw [dotProduct, Fintype.sum_sigma]
    have hcol : ∀ ℓ ∈ S, (∑ p : Fin 3 × Fin (twoBoxP0Basis.dofLocalFace e ℓ),
          star v ⟨ℓ, p⟩ * (B *ᵥ x) ⟨ℓ, p⟩) =
        -(∑ I : Fin 3, star (v ⟨ℓ, (I, ⟨0, by simp⟩)⟩) * x (Sum.inl (I, ⟨0, by simp⟩))) +
          ∑ J : Fin 6, ∑ I : Fin 3, star (voigtMatADagger
            (realVecToComplex (twoBoxMesh.outwardNormal e ℓ 0)) I J *
              v ⟨ℓ, (I, ⟨0, by simp⟩)⟩) * x (Sum.inr (J, ⟨0, by simp⟩)) := fun ℓ hℓS ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun I _ ↦ by
        rw [sum_of_card_one (twoBoxP0Basis_dofLocalFace e ℓ),
          twoBoxP0_hdgEdgeMatB_mulVec e ℓ (hnd ℓ hℓS) x I]]
      simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine congrArg₂ (· + ·) rfl
        (Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_)
      have hreal : star (voigtMatADagger (realVecToComplex
          (twoBoxMesh.outwardNormal e ℓ 0)) I J) =
          voigtMatADagger (realVecToComplex (twoBoxMesh.outwardNormal e ℓ 0)) I J := by
        rw [voigtMatADagger_explicit]; fin_cases I <;> fin_cases J <;> simp [realVecToComplex_apply]
      rw [star_mul', hreal]; simp only [Pi.star_apply, RCLike.star_def]; ring
    rw [(Finset.sum_subset (Finset.subset_univ S) fun ℓ _ hnotS ↦
        Finset.sum_eq_zero fun p _ ↦ by simp [hv_zero ℓ hnotS p]).symm,
      Finset.sum_congr rfl hcol, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 1 <;> [rw [Finset.sum_comm]; rw [Finset.sum_comm]] <;>
      simp [uSum, wVec, star_sum, Finset.sum_mul]
  have hAinv_D : Ainv *ᵥ (D *ᵥ v) = Sum.elim (fun p ↦ -(6⁻¹ : ℂ) * uSum p.1)
      (fun q ↦ -((voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal *ᵥ wVec) q.1) := by
    rw [hD_vec]; ext row; rcases row with ⟨I, i⟩ | ⟨J, i⟩
    · rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofU e) i]
      simp only [Ainv, twoBoxP0_hdgLocalMatA_inv_eq e, fromBlocks_mulVec, Sum.elim_inl,
        smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, zero_mulVec, add_zero,
        Function.comp_apply]; ring
    · simp only [Ainv, twoBoxP0_hdgLocalMatA_inv_eq e, fromBlocks_mulVec, Sum.elim_inr,
        zero_mulVec, zero_add, neg_mulVec, Pi.neg_apply, neg_inj]
      exact liftMat6_mulVec (twoBoxP0Basis_dofSigma e) _ _ wVec (fun _ ↦ rfl) J i
  have hK_quad : star v ⬝ᵥ (twoBoxP0Basis.hdgCondMatElem 0 (fun _ ↦ 1) twoBoxIsoCompliance Z
      (fun _ _ _ ↦ 1) e *ᵥ v) =
      (∑ I : Fin 3, (∑ ℓ ∈ S, star (v ⟨ℓ, (I, ⟨0, by simp⟩)⟩) * v ⟨ℓ, (I, ⟨0, by simp⟩)⟩ -
        (6⁻¹ : ℂ) * (star (uSum I) * uSum I))) +
      star wVec ⬝ᵥ ((voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal *ᵥ wVec) := by
    rw [HDGBasisData.hdgCondMatElem_def, add_mulVec, dotProduct_add, neg_mulVec, dotProduct_neg]
    change -(star v ⬝ᵥ ((B * Ainv * D) *ᵥ v)) + star v ⬝ᵥ (L *ᵥ v) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAinv_D, hstar_B_pair, hL_term]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib,
      neg_add]
    rw [show ∑ I : Fin 3, star (uSum I) * ((6⁻¹ : ℂ) * uSum I) =
        ∑ I : Fin 3, (6⁻¹ : ℂ) * (star (uSum I) * uSum I) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_sub_distrib, dotProduct]
    simp only [Pi.star_apply]; ring
  have hre_sq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hC_pos : 0 ≤ (star wVec ⬝ᵥ ((voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal *ᵥ
      wVec)).re := by
    have hexpand : (star wVec ⬝ᵥ ((voigtTensorMat (isoStiffnessTensor 1 1)).map Complex.ofReal *ᵥ
        wVec)).re = ‖wVec 0 + wVec 1 + wVec 2‖ ^ 2 +
        2 * (‖wVec 0‖ ^ 2 + ‖wVec 1‖ ^ 2 + ‖wVec 2‖ ^ 2) +
        ‖wVec 3‖ ^ 2 + ‖wVec 4‖ ^ 2 + ‖wVec 5‖ ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_six, Matrix.map_apply, isoStiffnessTensor_def,
        voigtTensorMat_voigtToTensorGen, isoStiffnessVoigt_def, of_apply, cons_val_zero,
        cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five, head_cons,
        tail_cons, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero, zero_add,
        one_mul, Complex.add_re, Complex.add_im, Complex.sq_norm, Complex.normSq_apply,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      norm_num; ring
    rw [hexpand]; positivity
  have hdisp_bound : ∀ I : Fin 3, (1 - (S.card : ℝ) / 6) * ∑ ℓ ∈ S, ‖v ⟨ℓ, (I, ⟨0, by simp⟩)⟩‖ ^ 2 ≤
      (∑ ℓ ∈ S, star (v ⟨ℓ, (I, ⟨0, by simp⟩)⟩) * v ⟨ℓ, (I, ⟨0, by simp⟩)⟩ -
        (6⁻¹ : ℂ) * (star (uSum I) * uSum I)).re := fun I ↦ by
    have hcs : ‖uSum I‖ ^ 2 ≤ (S.card : ℝ) * ∑ ℓ ∈ S, ‖v ⟨ℓ, (I, ⟨0, by simp⟩)⟩‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S _) 2).trans sq_sum_le_card_mul_sum_sq
    rw [Complex.sub_re, Complex.re_sum,
      show ((6⁻¹ : ℂ) * (star (uSum I) * uSum I)).re = 6⁻¹ * (star (uSum I) * uSum I).re from by
        rw [show (6⁻¹ : ℂ) = ((6⁻¹ : ℝ) : ℂ) from by norm_num, Complex.re_ofReal_mul]]
    simp_rw [hre_sq]; linarith
  rw [hK_quad, Complex.add_re, Complex.re_sum, Finset.mul_sum]
  linarith [Finset.sum_le_sum fun I (_ : I ∈ Finset.univ) ↦ hdisp_bound I]

private theorem eq_zero_of_sum_norm_sq_le_zero {ι : Type*} (S : Finset ι)
    (f : Fin 3 → ι → ℂ) (h : ∑ I : Fin 3, ∑ ℓ ∈ S, ‖f I ℓ‖ ^ 2 ≤ 0)
    {ℓ : ι} (hℓ : ℓ ∈ S) (I : Fin 3) : f I ℓ = 0 := by
  have hI_nonneg : ∀ I', 0 ≤ ∑ ℓ' ∈ S, ‖f I' ℓ'‖ ^ 2 := fun _ ↦ by positivity
  have hI0 : ∑ ℓ' ∈ S, ‖f I ℓ'‖ ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun I' _ ↦ hI_nonneg I') (Finset.mem_univ I)).trans h)
      (hI_nonneg I)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum
    (f := fun ℓ' ↦ ‖f I ℓ'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hℓ).trans hI0.le) (sq_nonneg _)))

private theorem twoBoxP0_ker_elem_zero (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (Λ : twoBoxP0Basis.GlobalEdgeDofIdx → ℂ) (e : Fin 2)
    (k0 : Fin (twoBoxMesh.numLocalFaces e))
    (hk0 : ∀ I : Fin 3, (twoBoxP0Basis.hdgRestrictionMat e *ᵥ Λ) ⟨k0, (I, ⟨0, by simp⟩)⟩ = 0)
    (hnd : ∀ ℓ ≠ k0, twoBoxMesh.faceKind (twoBoxMesh.localFace e ℓ) ≠ .dirichlet)
    (hle : (star (twoBoxP0Basis.hdgRestrictionMat e *ᵥ Λ) ⬝ᵥ
      (twoBoxP0Basis.hdgCondMatElem 0 (fun _ ↦ 1) twoBoxIsoCompliance Z (fun _ _ _ ↦ 1) e *ᵥ
        (twoBoxP0Basis.hdgRestrictionMat e *ᵥ Λ))).re ≤ 0) :
    ∀ ℓ (I : Fin 3), (twoBoxP0Basis.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, (I, ⟨0, by simp⟩)⟩ = 0 := by
  let S := Finset.univ.erase k0
  have hcard : S.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, twoBoxMesh_numLocalFaces]
  have hb := twoBoxP0_condEnergy_lower_bound Z e S (twoBoxP0Basis.hdgRestrictionMat e *ᵥ Λ)
    (fun ℓ hℓ ⟨I, i⟩ ↦ by
      have hℓ0 : ℓ = k0 := by
        by_contra hne; exact hℓ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      subst hℓ0; rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace e ℓ) i]; exact hk0 I)
    (fun ℓ hℓ ↦ hnd ℓ (Finset.mem_erase.mp hℓ).1)
  rw [hcard, show (1 : ℝ) - (5 : ℕ) / 6 = 1 / 6 by norm_num] at hb
  have hle0 : ∑ I : Fin 3, ∑ ℓ ∈ S,
      ‖(twoBoxP0Basis.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, (I, ⟨0, by simp⟩)⟩‖ ^ 2 ≤ 0 := by linarith
  intro ℓ I
  by_cases hℓ : ℓ = k0
  · subst hℓ; exact hk0 I
  · exact eq_zero_of_sum_norm_sq_le_zero S
      (fun I' ℓ' ↦ (twoBoxP0Basis.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ', (I', ⟨0, by simp⟩)⟩) hle0
      (Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ _⟩) I

private theorem globalEdge_sigma_eq {k₁ k₂ : Fin 11} (hk : k₁ = k₂) (I : Fin 3)
    (h₁ : 0 < twoBoxP0Basis.dofFace k₁) (h₂ : 0 < twoBoxP0Basis.dofFace k₂) :
    (⟨k₁, (I, ⟨0, h₁⟩)⟩ : twoBoxP0Basis.GlobalEdgeDofIdx) = ⟨k₂, (I, ⟨0, h₂⟩)⟩ := by
  subst hk; rfl

/-- Invertibility of the condensed global skeleton matrix $\mathbb{K}$ on `twoBoxMesh` for
`twoBoxP0Basis` at $\omega = 0$, $\rho = 1$, $\boldsymbol{\tau} = \mathbb{Id}$,
`twoBoxIsoCompliance`, and every Robin impedance matrix field $\mathcal{Z}$. -/
theorem twoBoxP0_isUnit_hdgGlobalMatK (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ) :
    IsUnit (twoBoxP0Basis.hdgGlobalMatK 0 (fun _ ↦ 1) twoBoxIsoCompliance Z (fun _ _ _ ↦ 1)) := by
  let R := twoBoxP0Basis.hdgRestrictionMat
  let cond := twoBoxP0Basis.hdgCondMatElem 0 (fun _ ↦ 1) twoBoxIsoCompliance Z (fun _ _ _ ↦ 1)
  let K := twoBoxP0Basis.hdgGlobalMatK 0 (fun _ ↦ 1) twoBoxIsoCompliance Z (fun _ _ _ ↦ 1)
  have hker : ∀ Λ : twoBoxP0Basis.GlobalEdgeDofIdx → ℂ, K *ᵥ Λ = 0 → Λ = 0 := fun Λ hKΛ ↦ by
    let dirIdx : Fin (twoBoxMesh.numLocalFaces 0) := ⟨1, by simp⟩
    have hloc01 : twoBoxMesh.localFace 0 dirIdx = 1 :=
      (twoBoxMesh_localFace_eq_one_iff 0 dirIdx).mpr ⟨rfl, rfl⟩
    have hkind01 : twoBoxMesh.faceKind (twoBoxMesh.localFace 0 dirIdx) = .dirichlet :=
      (twoBoxMesh_faceKind_eq_dirichlet_iff _).mpr hloc01
    have hΛ1 : ∀ I : Fin 3, Λ ⟨1, (I, ⟨0, by simp⟩)⟩ = 0 := fun I ↦ by
      have hcoord := congr_fun hKΛ ⟨1, (I, ⟨0, by simp⟩)⟩
      dsimp only [K] at hcoord
      rw [Pi.zero_apply, HDGBasisData.hdgGlobalMatK_def, Matrix.sum_mulVec, Finset.sum_apply,
        Fin.sum_univ_two] at hcoord
      change (((R 0)ᵀ * cond 0 * R 0) *ᵥ Λ) ⟨1, (I, ⟨0, by simp⟩)⟩ +
          (((R 1)ᵀ * cond 1 * R 1) *ᵥ Λ) ⟨1, (I, ⟨0, by simp⟩)⟩ = 0 at hcoord
      have h1 : (((R 1)ᵀ * cond 1 * R 1) *ᵥ Λ) ⟨1, (I, ⟨0, by simp⟩)⟩ = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hdgRestrictionMat_transpose_mulVec_apply]
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        split_ifs with hℓ
        · exact False.elim ((by decide : (1 : Fin 2) ≠ 0)
            ((twoBoxMesh_localFace_eq_one_iff 1 ℓ).mp hℓ).1)
        · rfl
      have h0 : (((R 0)ᵀ * cond 0 * R 0) *ᵥ Λ) ⟨1, (I, ⟨0, by simp⟩)⟩ =
          Λ ⟨1, (I, ⟨0, by simp⟩)⟩ := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hdgRestrictionMat_transpose_mulVec_apply, Finset.sum_eq_single dirIdx]
        · have hB0 : ∀ x, (twoBoxP0Basis.hdgEdgeMatB (fun _ _ _ ↦ 1) 0 *ᵥ x)
              ⟨dirIdx, (I, ⟨0, by simp⟩)⟩ = 0 := fun x ↦ by
            rw [mulVec, dotProduct, Fintype.sum_sum_type]
            simp only [HDGBasisData.hdgEdgeMatB_def, of_apply, HDGBasisData.hdgEdgeMatBu_def,
              HDGBasisData.hdgEdgeMatBsigma_def, hkind01, ↓reduceIte, neg_zero, zero_mul,
              Finset.sum_const_zero, add_zero]
          have hL0 := twoBoxP0_hdgEdgeMatL_mulVec Z 0 (R 0 *ᵥ Λ) dirIdx I ⟨0, by simp⟩
          rw [twoBoxP0Basis.hdgRestrictionMat_mulVec_apply] at hL0
          have hcast : Fin.cast (congrArg twoBoxP0Basis.dofFace hloc01.symm) ⟨0, by simp⟩ =
              (⟨0, by simp⟩ : Fin (twoBoxP0Basis.dofLocalFace 0 dirIdx)) :=
            fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace 0 dirIdx) _
          rw [dite_eq_left hloc01, hcast]; dsimp only [cond]
          rw [HDGBasisData.hdgCondMatElem_def, add_mulVec, Pi.add_apply, neg_mulVec, Pi.neg_apply,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB0, neg_zero, zero_add, hL0]
          exact congrArg Λ (globalEdge_sigma_eq hloc01 I (by simp) (by simp))
        · intro ℓ _ hne; split_ifs with hℓ
          · exact False.elim (hne (Fin.ext ((twoBoxMesh_localFace_eq_one_iff 0 ℓ).mp hℓ).2))
          · rfl
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [h0, h1, add_zero] at hcoord; exact hcoord
    have hsplit_re : (star (R 0 *ᵥ Λ) ⬝ᵥ (cond 0 *ᵥ (R 0 *ᵥ Λ))).re +
        (star (R 1 *ᵥ Λ) ⬝ᵥ (cond 1 *ᵥ (R 1 *ᵥ Λ))).re = 0 := by
      have hq : star Λ ⬝ᵥ (K *ᵥ Λ) =
          ∑ e : Fin 2, star (R e *ᵥ Λ) ⬝ᵥ (cond e *ᵥ (R e *ᵥ Λ)) := by
        dsimp only [K]; rw [HDGBasisData.hdgGlobalMatK_def, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        change star Λ ⬝ᵥ (((R e)ᵀ * cond e * R e) *ᵥ Λ) = _
        have hRreal : ∀ a b, star (R e a b) = R e a b := fun a b ↦ by
          simp only [R, HDGBasisData.hdgRestrictionMat_apply]; split_ifs <;> simp
        have hstarR : star (R e *ᵥ Λ) = R e *ᵥ star Λ := by
          ext a; simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', hRreal]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
          ← hstarR]
      have h0 : (star Λ ⬝ᵥ (K *ᵥ Λ)).re = 0 := by rw [hKΛ, dotProduct_zero, Complex.zero_re]
      rwa [hq, Complex.re_sum, Fin.sum_univ_two] at h0
    have hnd1 : ∀ ℓ : Fin (twoBoxMesh.numLocalFaces 1),
        twoBoxMesh.faceKind (twoBoxMesh.localFace 1 ℓ) ≠ .dirichlet := fun ℓ hdir ↦
      (by decide : (1 : Fin 2) ≠ 0) ((twoBoxMesh_localFace_eq_one_iff 1 ℓ).mp
        ((twoBoxMesh_faceKind_eq_dirichlet_iff _).mp hdir)).1
    have h1_nonneg : 0 ≤ (star (R 1 *ᵥ Λ) ⬝ᵥ (cond 1 *ᵥ (R 1 *ᵥ Λ))).re := by
      have hb := twoBoxP0_condEnergy_lower_bound Z 1 Finset.univ (R 1 *ᵥ Λ)
        (fun _ hℓ _ ↦ False.elim (hℓ (Finset.mem_univ _))) (fun ℓ _ ↦ hnd1 ℓ)
      have hcard : (Finset.univ : Finset (Fin (twoBoxMesh.numLocalFaces 1))).card = 6 := by simp
      rwa [hcard, show (1 : ℝ) - (6 : ℕ) / 6 = 0 by norm_num, zero_mul] at hb
    have hR0_zero := twoBoxP0_ker_elem_zero Z Λ 0 dirIdx
      (fun I ↦ by rw [twoBoxP0Basis.hdgRestrictionMat_mulVec_apply,
        congrArg Λ (globalEdge_sigma_eq hloc01 I (by simp) (by simp))]; exact hΛ1 I)
      (fun ℓ hne hdir ↦ hne (Fin.ext ((twoBoxMesh_localFace_eq_one_iff 0 ℓ).mp
        ((twoBoxMesh_faceKind_eq_dirichlet_iff _).mp hdir)).2)) (by linarith)
    have h0_zero : (star (R 0 *ᵥ Λ) ⬝ᵥ (cond 0 *ᵥ (R 0 *ᵥ Λ))).re = 0 := by
      have hR0_vec : R 0 *ᵥ Λ = 0 := by
        ext ⟨ℓ, ⟨I, i⟩⟩; rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofLocalFace 0 ℓ) i]
        exact hR0_zero ℓ I
      rw [hR0_vec, mulVec_zero, dotProduct_zero, Complex.zero_re]
    have hex_int : ∃ k₀ : Fin 11, twoBoxMesh.faceKind k₀ = .interior := by
      by_contra hno; push Not at hno
      have hinj : Function.Injective (fun p : Σ e : Fin 2, Fin (twoBoxMesh.numLocalFaces e) ↦
          twoBoxMesh.localFace p.1 p.2) := fun p₁ p₂ heq ↦ by
        obtain ⟨q, -, huniq⟩ := twoBoxMesh.boundary_incidence_unique
          (twoBoxMesh.localFace p₁.1 p₁.2) (hno _)
        exact (huniq p₁ rfl).trans (huniq p₂ heq.symm).symm
      have hcard := Fintype.card_le_of_injective _ hinj; simp [twoBoxMesh_numLocalFaces] at hcard
    obtain ⟨k₀, hk0_int⟩ := hex_int
    let kf : {k : Fin 11 // twoBoxMesh.faceKind k = .interior} := ⟨k₀, hk0_int⟩
    have hshared : ∃ (ℓ₀ : Fin (twoBoxMesh.numLocalFaces 0))
        (ℓ₁ : Fin (twoBoxMesh.numLocalFaces 1)),
        twoBoxMesh.localFace 0 ℓ₀ = k₀ ∧ twoBoxMesh.localFace 1 ℓ₁ = k₀ := by
      have hp : ∃ ℓ, twoBoxMesh.localFace (twoBoxMesh.posElem kf) ℓ = k₀ :=
        ⟨twoBoxMesh.posLocalIdx kf, twoBoxMesh.localFace_pos kf⟩
      have hq : ∃ ℓ, twoBoxMesh.localFace (twoBoxMesh.negElem kf) ℓ = k₀ :=
        ⟨twoBoxMesh.negLocalIdx kf, twoBoxMesh.localFace_neg kf⟩
      have hne := twoBoxMesh.posElem_ne_negElem kf
      generalize twoBoxMesh.posElem kf = p at hp hne; generalize twoBoxMesh.negElem kf = q at hq hne
      fin_cases p <;> fin_cases q
      · exact False.elim (hne rfl)
      · obtain ⟨ℓ₀, h0⟩ := hp; obtain ⟨ℓ₁, h1⟩ := hq; exact ⟨ℓ₀, ℓ₁, h0, h1⟩
      · obtain ⟨ℓ₀, h0⟩ := hq; obtain ⟨ℓ₁, h1⟩ := hp; exact ⟨ℓ₀, ℓ₁, h0, h1⟩
      · exact False.elim (hne rfl)
    obtain ⟨ℓ₀, ℓ₁, hℓ₀, hℓ₁⟩ := hshared
    have hR1_zero := twoBoxP0_ker_elem_zero Z Λ 1 ℓ₁
      (fun I ↦ by
        have h := hR0_zero ℓ₀ I
        rw [twoBoxP0Basis.hdgRestrictionMat_mulVec_apply] at h ⊢
        rwa [congrArg Λ (globalEdge_sigma_eq (hℓ₁.trans hℓ₀.symm) I (by simp) (by simp))])
      (fun ℓ _ ↦ hnd1 ℓ) (by linarith)
    ext ⟨k, ⟨I, i⟩⟩; rw [fin_eq_zero_of_eq_one (twoBoxP0Basis_dofFace k) i]
    obtain ⟨e, ℓ, rfl⟩ := twoBoxMesh.exists_localFace_eq k
    have hz : (R e *ᵥ Λ) ⟨ℓ, (I, ⟨0, by simp⟩)⟩ = 0 := by
      fin_cases e; exacts [hR0_zero ℓ I, hR1_zero ℓ I]
    rwa [twoBoxP0Basis.hdgRestrictionMat_mulVec_apply] at hz
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨Λ, hΛne, hKΛ⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  exact hΛne (hker Λ hKΛ)

/-- Direct non-vacuity instantiation of `HDGBasisData.existsUnique_coupledDiscreteHDG` on
`twoBoxMesh` for `twoBoxP0Basis`, verifying well-posedness of the coupled discrete system for
arbitrary body force `f`, Dirichlet datum `gD`, and Robin impedance `Z` at $\omega = 0$. -/
theorem twoBoxP0_existsUnique_coupledDiscreteHDG (Z : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (f gD : Space3 → Fin 3 → ℂ) :
    ∃! p : ((e : Fin 2) → twoBoxP0Basis.VolDofIdx e → ℂ) × (twoBoxP0Basis.GlobalEdgeDofIdx → ℂ),
      twoBoxP0Basis.IsCoupledDiscreteHDG 0 (fun _ ↦ 1) twoBoxIsoCompliance Z f gD
        (fun _ _ _ ↦ 1) p.1 p.2 :=
  twoBoxP0Basis.existsUnique_coupledDiscreteHDG twoBoxP0_isUnit_hdgLocalMatA
    (twoBoxP0_isUnit_hdgGlobalMatK Z)

end CoupledStaticCondensation

end Papers.arxiv_2403_02862
