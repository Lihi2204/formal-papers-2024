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

public import Papers.arxiv_2403_02862.HDGFormulation
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discretization of the HDG Elastodynamic Problem and Static Condensation

Subsection 3.3 of Ha Pham, Florian Faucher, and Hélène Barucq, *Numerical investigation of
stabilization in the Hybridizable Discontinuous Galerkin method for linear anisotropic elastic
equation* (`arXiv:2403.02862v1`), formalized under standard Lean axioms.

## Main declarations

- Voigt assembly identities: `matDiv_symBasisMat_sum_eq_voigt`,
  `tensorBilin_eq_voigtDoubleDagger`, `traction_dot_eq_voigtMatADagger`.
- Discrete finite element basis data, DOF indexing, reconstructed fields, and restriction matrix:
  `HDGBasisData`, `HDGBasisData.dofLocalFace`, `HDGBasisData.xiLocal`,
  `HDGBasisData.globalFaceDof`, `HDGBasisData.local_global_edge_identities`,
  `HDGBasisData.DispDofIdx`, `HDGBasisData.StressDofIdx`, `HDGBasisData.VolDofIdx`,
  `HDGBasisData.LocalEdgeDofIdx`, `HDGBasisData.GlobalEdgeDofIdx`,
  `HDGBasisData.card_globalEdgeDofIdx`, `HDGBasisData.dispFieldOfVec`,
  `HDGBasisData.stressFieldOfVec`, `HDGBasisData.isSymm_stressFieldOfVec`,
  `HDGBasisData.voigtVecGen_stressFieldOfVec`, `HDGBasisData.traceFieldOfVec`,
  `HDGBasisData.reconstructed_mem_femSpaces`, `HDGBasisData.hdgRestrictionMat`,
  `HDGBasisData.hdgRestrictionMat_mulVec_apply`.
- Discretized local problem: `HDGBasisData.hdgLocalSourceM`, `HDGBasisData.hdgLocalSource`,
  `HDGBasisData.hdgMassDisp`, `HDGBasisData.hdgMassBdry`, `HDGBasisData.hdgMassStress`,
  `HDGBasisData.hdgStiffStress`, `HDGBasisData.hdgStiffDisp`, `HDGBasisData.hdgLocalTraceM`,
  `HDGBasisData.hdgLocalTraceC`, `HDGBasisData.hdgLocalMatA`, `HDGBasisData.hdgLocalMatD`,
  `HDGBasisData.hdgLocalProblem_iff_weakLocal_split`,
  `HDGBasisData.hdgLocalProblem_iff_weakLocal`.

## Source correspondence

- `sections/04-discretization.tex`: `\label{discretization::sec}`, `\label{nu_v_tau_voigt}`.

## Formalization Notes

None in this module (the Dirichlet edge-block errata and repairs appear in `HDGCondensation`).
-/

public section
namespace Papers.arxiv_2403_02862
open Matrix Elasticity MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Elementwise

/-! ### 1. Voigt Assembly Identities -/

private theorem map_star_symBasisMat (J : Fin 6) :
    (symBasisMat ℂ J).map star = symBasisMat ℂ J := by
  have hsym1 : ((symBasisMat ℂ J).map star).IsSymm := by
    ext i j; simp [(isSymm_symBasisMat ℂ J).apply i j]
  have hvec : voigtVecGen ((symBasisMat ℂ J).map star) = voigtVecGen (symBasisMat ℂ J) := by
    ext K
    have hK := congr_fun (voigtVecGen_symBasisMat ℂ J) K
    simp only [voigtVecGen_apply, Matrix.map_apply] at hK ⊢
    rw [hK]
    by_cases hKJ : K = J
    · subst hKJ; simp
    · simp [Pi.single_eq_of_ne hKJ]
  have hmat := congrArg voigtMatGen hvec
  rwa [voigtMatGen_voigtVecGen hsym1, voigtMatGen_voigtVecGen (isSymm_symBasisMat ℂ J)] at hmat

/-- Divergence of a symmetric matrix field expanded in the Voigt basis
$\{\overset{=}{\mathbb{e}}_{\mathfrak{J}}\}_{\mathfrak{J} \in \mathcal{I}_{\mathrm{sm}}}$
expressed via $\mathbb{A}^\dagger(\nabla \sigma_{\mathfrak{J}})$. -/
theorem matDiv_symBasisMat_sum_eq_voigt {σJ : Fin 6 → Space3 → ℂ} {x : Space3}
    (hσ : ∀ J, DifferentiableAt ℝ (σJ J) x) (I : Fin 3) :
    matDiv (fun y ↦ ∑ J : Fin 6, σJ J y • symBasisMat (R := ℂ) J) x I =
      ∑ J : Fin 6, (voigtMatADagger (scalarGrad (σJ J) x) *ᵥ Pi.single J 1) I ∧
    matDiv (fun y ↦ ∑ J : Fin 6, σJ J y • symBasisMat (R := ℂ) J) x ⬝ᵥ Pi.single I 1 =
      ∑ J : Fin 6,
        Pi.single I 1 ⬝ᵥ (voigtMatADagger (scalarGrad (σJ J) x) *ᵥ Pi.single J 1) := by
  have hcomp : matDiv (fun y ↦ ∑ J : Fin 6, σJ J y • symBasisMat (R := ℂ) J) x I =
      ∑ J : Fin 6, (voigtMatADagger (scalarGrad (σJ J) x) *ᵥ Pi.single J 1) I := by
    rw [matDiv_apply]
    have hfderiv : ∀ j : Fin 3,
        fderiv ℝ (fun y ↦ (∑ J : Fin 6, σJ J y • symBasisMat ℂ J) I j) x
          (EuclideanSpace.single j 1) =
        ∑ J : Fin 6, symBasisMat ℂ J I j * scalarGrad (σJ J) x j := fun j ↦ by
      have hfn : (fun y ↦ (∑ J : Fin 6, σJ J y • symBasisMat ℂ J) I j) =
          fun y ↦ ∑ J : Fin 6, σJ J y * symBasisMat ℂ J I j := by
        ext y; simp [Matrix.sum_apply]
      rw [hfn, fderiv_fun_sum fun J _ ↦ (hσ J).mul_const _, FunLike.coe_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [fderiv_mul_const (hσ J), smul_apply, smul_eq_mul, scalarGrad_apply]
    simp_rw [hfderiv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hbasis := congr_fun (mulVec_eq_voigtMatADagger_mulVec (isSymm_symBasisMat ℂ J)
      (scalarGrad (σJ J) x)) I
    rwa [voigtVecGen_symBasisMat, mulVec, dotProduct] at hbasis
  refine ⟨hcomp, ?_⟩
  simp_rw [dotProduct_single, single_dotProduct, mul_one, one_mul]
  exact hcomp

/-- Voigt double-dagger representation of the fourth-order compliance bilinear form
$(\mathbf{S}\boldsymbol{\sigma}) : \boldsymbol{w} =
\boldsymbol{\sigma} : \mathbf{S} : \boldsymbol{w} =
\overrightarrow{\boldsymbol{w}} \cdot {}^\dagger\overset{=}{\mathbf{S}}{}^\dagger
\overrightarrow{\boldsymbol{\sigma}}$ for symmetric $3 \times 3$ matrices. -/
theorem tensorBilin_eq_voigtDoubleDagger {R : Type*} [CommRing R] {S : FourthOrderGen R}
    (hS : IsElasticSymm S) {σ w : Matrix (Fin 3) (Fin 3) R} (hσ : σ.IsSymm) (hw : w.IsSymm) :
    matContract (tensorAct S σ) w = tensorBilin σ S w ∧
      tensorBilin σ S w = voigtVecGen w ⬝ᵥ (voigtDoubleDagger S *ᵥ voigtVecGen σ) := by
  have h1 : matContract (tensorAct S σ) w = tensorBilin σ S w := by
    rw [matContract_comm, ← tensorBilin_def, tensorBilin_comm hS]
  refine ⟨h1, ?_⟩
  rw [tensorBilin_comm hS, tensorBilin_def,
    (matContract_eq_voigt hw (isSymm_tensorAct hS σ)).1, (voigtVecDagger_tensorAct hS hσ).1]

/-- Normal-traction Voigt identities $\boldsymbol{\sigma}\boldsymbol{\nu} =
\mathbb{A}^\dagger(\boldsymbol{\nu})\overrightarrow{\boldsymbol{\sigma}}$ and
$(\boldsymbol{\sigma}\boldsymbol{\nu}) \cdot \boldsymbol{w} =
\boldsymbol{w} \cdot \boldsymbol{\sigma} \cdot \boldsymbol{\nu} =
\boldsymbol{w} \cdot \mathbb{A}^\dagger(\boldsymbol{\nu})\overrightarrow{\boldsymbol{\sigma}}$
for symmetric $\boldsymbol{\sigma}$. -/
theorem traction_dot_eq_voigtMatADagger {R : Type*} [CommRing R] [Invertible (2 : R)]
    {σ : Matrix (Fin 3) (Fin 3) R} (hσ : σ.IsSymm) (ν w : Fin 3 → R) :
    σ *ᵥ ν = voigtMatADagger ν *ᵥ voigtVecGen σ ∧
      (σ *ᵥ ν) ⬝ᵥ w = vecMatVec w σ ν ∧
      vecMatVec w σ ν = w ⬝ᵥ (voigtMatADagger ν *ᵥ voigtVecGen σ) := by
  have htr := mulVec_eq_voigtMatADagger_mulVec hσ ν
  exact ⟨htr, by rw [dotProduct_comm, vecMatVec_def], by rw [vecMatVec_def, htr]⟩

/-! ### 2. Discrete Unknowns, Reconstructed Fields, and Local-to-Global Restriction Map -/

/-- Local scalar finite element basis functions and dimensions on the elements and skeleton faces
of a conforming mesh `M`. -/
structure HDGBasisData {Elem Face : Type*} (M : MeshSkeleton Elem Face) where
  /-- Number $\mathsf{n}_e$ of scalar displacement basis functions on element $K^e$. -/
  dofU : Elem → ℕ
  /-- Number $\mathsf{m}_e$ of scalar stress basis functions on element $K^e$. -/
  dofSigma : Elem → ℕ
  /-- Number $\hat{\mathrm{n}}_k$ of scalar trace basis functions on global face $\mathsf{F}^k$. -/
  dofFace : Face → ℕ
  /-- Element scalar basis functions $\phi^e_j$ for displacement components. -/
  phi : (e : Elem) → Fin (dofU e) → Space3 → ℂ
  /-- Element scalar basis functions $\psi^e_j$ for Voigt stress components. -/
  psi : (e : Elem) → Fin (dofSigma e) → Space3 → ℂ
  /-- Face scalar basis functions $\xi^k_j$ for hybrid displacement trace components. -/
  xi : (k : Face) → Fin (dofFace k) → Space3 → ℂ

section DiscreteUnknowns
variable {Elem Face : Type*} {M : MeshSkeleton Elem Face} (B : HDGBasisData M)

/-- Local face degree-of-freedom count $\hat{\mathrm{n}}_{(e,\ell)} := \hat{\mathrm{n}}_k$ for
$\mathsf{F}^{(e,\ell)} = \mathsf{F}^k$. -/
abbrev HDGBasisData.dofLocalFace (e : Elem) (ℓ : Fin (M.numLocalFaces e)) : ℕ :=
  B.dofFace (M.localFace e ℓ)

/-- Local face scalar basis functions $\xi^{(e,\ell)}_j := \xi^k_j$ for
$\mathsf{F}^{(e,\ell)} = \mathsf{F}^k$. -/
def HDGBasisData.xiLocal (e : Elem) (ℓ : Fin (M.numLocalFaces e)) :
    Fin (B.dofLocalFace e ℓ) → Space3 → ℂ :=
  B.xi (M.localFace e ℓ)

theorem HDGBasisData.xiLocal_def (e : Elem) (ℓ : Fin (M.numLocalFaces e)) :
    B.xiLocal e ℓ = B.xi (M.localFace e ℓ) := by rfl

@[simp, grind =]
theorem HDGBasisData.xiLocal_apply (e : Elem) (ℓ : Fin (M.numLocalFaces e))
    (j : Fin (B.dofLocalFace e ℓ)) (x : Space3) :
    B.xiLocal e ℓ j x = B.xi (M.localFace e ℓ) j x := by rfl

/-- Total number $\hat{\mathsf{N}} = \sum_{k=1}^{|\Sigma_h|} \hat{\mathrm{n}}_k$ of global face
degrees of freedom per spatial coordinate direction. -/
def HDGBasisData.globalFaceDof [Fintype Face] : ℕ := ∑ k : Face, B.dofFace k

theorem HDGBasisData.globalFaceDof_def [Fintype Face] :
    B.globalFaceDof = ∑ k : Face, B.dofFace k := by rfl

/-- Element displacement DOF index $(I, j) \in \{0,1,2\} \times \{0,\dots,\mathsf{n}_e - 1\}$. -/
abbrev HDGBasisData.DispDofIdx (e : Elem) : Type := Fin 3 × Fin (B.dofU e)

/-- Element Voigt stress DOF index $(\mathfrak{J}, j) \in \{0,\dots,5\} \times
\{0,\dots,\mathsf{m}_e - 1\}$. -/
abbrev HDGBasisData.StressDofIdx (e : Elem) : Type := Fin 6 × Fin (B.dofSigma e)

/-- Element combined volume DOF index $\boldsymbol{\mathsf{W}}^e =
(\boldsymbol{\mathsf{U}}^e, \boldsymbol{\mathsf{V}}^e)$. -/
abbrev HDGBasisData.VolDofIdx (e : Elem) : Type := B.DispDofIdx e ⊕ B.StressDofIdx e

/-- Local element-boundary trace DOF index $(\ell, (I, j))$ across all faces of $K^e$. -/
abbrev HDGBasisData.LocalEdgeDofIdx (e : Elem) : Type :=
  Σ ℓ : Fin (M.numLocalFaces e), Fin 3 × Fin (B.dofLocalFace e ℓ)

/-- Global skeleton trace DOF index $(k, (I, j))$ across all faces $\mathsf{F}^k \in \Sigma_h$. -/
abbrev HDGBasisData.GlobalEdgeDofIdx : Type _ := Σ k : Face, Fin 3 × Fin (B.dofFace k)

/-- Total dimension $|\boldsymbol{\Lambda}| = 3 \hat{\mathsf{N}}$ of the global hybrid trace
vector across all three spatial directions. -/
theorem HDGBasisData.card_globalEdgeDofIdx [Fintype Face] :
    Fintype.card B.GlobalEdgeDofIdx = 3 * B.globalFaceDof := by
  simp [HDGBasisData.GlobalEdgeDofIdx, HDGBasisData.globalFaceDof_def, Finset.mul_sum]

/-- Identification of face subsets, basis functions, and trace coefficients between local index
$(e, \ell)$ and global face index $k$ when $\mathsf{F}^{(e,\ell)} = \mathsf{F}^k$. -/
theorem HDGBasisData.local_global_edge_identities {e : Elem} {ℓ : Fin (M.numLocalFaces e)}
    {k : Face} (h : M.localFace e ℓ = k) (Λ : B.GlobalEdgeDofIdx → ℂ) (I : Fin 3)
    (j : Fin (B.dofFace k)) :
    M.faceSet (M.localFace e ℓ) = M.faceSet k ∧
      B.xiLocal e ℓ (j.cast (congrArg B.dofFace h.symm)) = B.xi k j ∧
      Λ ⟨M.localFace e ℓ, (I, j.cast (congrArg B.dofFace h.symm))⟩ = Λ ⟨k, (I, j)⟩ := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- Reconstructed broken displacement vector field $\mathbf{u}_h$ from volume unknown vectors
$\boldsymbol{\mathsf{W}}$. -/
def HDGBasisData.dispFieldOfVec (W : (e : Elem) → B.VolDofIdx e → ℂ) :
    Elem → Space3 → Fin 3 → ℂ :=
  fun e x I ↦ ∑ j : Fin (B.dofU e), W e (Sum.inl (I, j)) * B.phi e j x

theorem HDGBasisData.dispFieldOfVec_def (W : (e : Elem) → B.VolDofIdx e → ℂ) :
    B.dispFieldOfVec W =
      fun e x I ↦ ∑ j : Fin (B.dofU e), W e (Sum.inl (I, j)) * B.phi e j x := by rfl

@[simp, grind =]
theorem HDGBasisData.dispFieldOfVec_apply (W : (e : Elem) → B.VolDofIdx e → ℂ) (e : Elem)
    (x : Space3) (I : Fin 3) :
    B.dispFieldOfVec W e x I = ∑ j : Fin (B.dofU e), W e (Sum.inl (I, j)) * B.phi e j x := by rfl

/-- Reconstructed broken symmetric stress matrix field $\boldsymbol{\sigma}_h$ from volume
unknowns $\boldsymbol{\mathsf{W}}$ in the symmetric basis $\overset{=}{\mathbb{e}}_{\mathfrak{J}}$.
-/
noncomputable def HDGBasisData.stressFieldOfVec (W : (e : Elem) → B.VolDofIdx e → ℂ) :
    Elem → Space3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun e x ↦ ∑ J : Fin 6,
    (∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) * B.psi e j x) • symBasisMat (R := ℂ) J

theorem HDGBasisData.stressFieldOfVec_def (W : (e : Elem) → B.VolDofIdx e → ℂ) :
    B.stressFieldOfVec W = fun e x ↦ ∑ J : Fin 6,
      (∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) * B.psi e j x) • symBasisMat (R := ℂ) J := by
  rfl

@[simp, grind =]
theorem HDGBasisData.stressFieldOfVec_apply (W : (e : Elem) → B.VolDofIdx e → ℂ) (e : Elem)
    (x : Space3) :
    B.stressFieldOfVec W e x = ∑ J : Fin 6,
      (∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) * B.psi e j x) • symBasisMat (R := ℂ) J := by
  rfl

/-- Pointwise matrix symmetry of the reconstructed stress field $\boldsymbol{\sigma}_h$. -/
theorem HDGBasisData.isSymm_stressFieldOfVec (W : (e : Elem) → B.VolDofIdx e → ℂ) (e : Elem)
    (x : Space3) : (B.stressFieldOfVec W e x).IsSymm := by
  rw [← mem_symMatrix3_iff, HDGBasisData.stressFieldOfVec_apply]
  exact (SymMatrix3 ℂ).sum_mem fun J _ ↦
    (SymMatrix3 ℂ).smul_mem _ (mem_symMatrix3_iff.mpr (isSymm_symBasisMat ℂ J))

/-- Voigt 6-vector components of the reconstructed stress field $\boldsymbol{\sigma}_h$. -/
theorem HDGBasisData.voigtVecGen_stressFieldOfVec (W : (e : Elem) → B.VolDofIdx e → ℂ) (e : Elem)
    (x : Space3) (J : Fin 6) :
    voigtVecGen (B.stressFieldOfVec W e x) J =
      ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) * B.psi e j x := by
  have hlin : voigtVecGen (B.stressFieldOfVec W e x) J =
      ∑ K : Fin 6, (∑ j : Fin (B.dofSigma e), W e (Sum.inr (K, j)) * B.psi e j x) *
        voigtVecGen (symBasisMat ℂ K) J := by
    simp [HDGBasisData.stressFieldOfVec_apply, voigtVecGen_apply, Matrix.sum_apply]
  rw [hlin]
  simp_rw [voigtVecGen_symBasisMat]
  simp [Pi.single_apply]

/-- Reconstructed hybrid displacement trace field $\boldsymbol{\lambda}_h$ on $\Sigma_h$ from the
global edge vector $\boldsymbol{\Lambda}$. -/
def HDGBasisData.traceFieldOfVec (Λ : B.GlobalEdgeDofIdx → ℂ) : Face → Space3 → Fin 3 → ℂ :=
  fun k x I ↦ ∑ j : Fin (B.dofFace k), Λ ⟨k, (I, j)⟩ * B.xi k j x

theorem HDGBasisData.traceFieldOfVec_def (Λ : B.GlobalEdgeDofIdx → ℂ) :
    B.traceFieldOfVec Λ =
      fun k x I ↦ ∑ j : Fin (B.dofFace k), Λ ⟨k, (I, j)⟩ * B.xi k j x := by rfl

@[simp, grind =]
theorem HDGBasisData.traceFieldOfVec_apply (Λ : B.GlobalEdgeDofIdx → ℂ) (k : Face) (x : Space3)
    (I : Fin 3) :
    B.traceFieldOfVec Λ k x I = ∑ j : Fin (B.dofFace k), Λ ⟨k, (I, j)⟩ * B.xi k j x := by rfl

/-- Reconstructed discrete fields belong to $(U_h, V_h, M_h)$ of polynomial degree `deg` whenever
all scalar basis functions lie in the corresponding `localPolySpace _ deg`. -/
theorem HDGBasisData.reconstructed_mem_femSpaces {deg : ℕ}
    (hphi : ∀ e j, B.phi e j ∈ localPolySpace (M.elemSet e) deg)
    (hpsi : ∀ e j, B.psi e j ∈ localPolySpace (M.elemSet e) deg)
    (hxi : ∀ k j, B.xi k j ∈ localPolySpace (M.faceSet k) deg)
    (W : (e : Elem) → B.VolDofIdx e → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) :
    B.dispFieldOfVec W ∈ brokenDispSpace M deg ∧
      B.stressFieldOfVec W ∈ brokenStressSpace M deg ∧
      B.traceFieldOfVec Λ ∈ hybridTraceSpace M deg := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_brokenDispSpace_iff]
    intro e I
    have hfn : (fun x ↦ B.dispFieldOfVec W e x I) =
        ∑ j : Fin (B.dofU e), W e (Sum.inl (I, j)) • B.phi e j := by
      ext x; simp [HDGBasisData.dispFieldOfVec_apply, Finset.sum_apply]
    rw [hfn]
    exact (localPolySpace (M.elemSet e) deg).sum_mem fun j _ ↦
      (localPolySpace (M.elemSet e) deg).smul_mem _ (hphi e j)
  · rw [mem_brokenStressSpace_iff]
    intro e
    refine ⟨fun x _ ↦ B.isSymm_stressFieldOfVec W e x, fun I₁ I₂ ↦ ?_⟩
    have hfn : (fun x ↦ B.stressFieldOfVec W e x I₁ I₂) =
        ∑ J : Fin 6, symBasisMat ℂ J I₁ I₂ •
          ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) • B.psi e j := by
      ext x
      simp only [HDGBasisData.stressFieldOfVec_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hfn]
    exact (localPolySpace (M.elemSet e) deg).sum_mem fun J _ ↦
      (localPolySpace (M.elemSet e) deg).smul_mem _ <|
        (localPolySpace (M.elemSet e) deg).sum_mem fun j _ ↦
          (localPolySpace (M.elemSet e) deg).smul_mem _ (hpsi e j)
  · rw [mem_hybridTraceSpace_iff]
    intro k I
    have hfn : (fun x ↦ B.traceFieldOfVec Λ k x I) =
        ∑ j : Fin (B.dofFace k), Λ ⟨k, (I, j)⟩ • B.xi k j := by
      ext x; simp [HDGBasisData.traceFieldOfVec_apply, Finset.sum_apply]
    rw [hfn]
    exact (localPolySpace (M.faceSet k) deg).sum_mem fun j _ ↦
      (localPolySpace (M.faceSet k) deg).smul_mem _ (hxi k j)

/-- Element trace restriction matrix $\mathcal{R}_e$ mapping global skeleton DOFs
$\boldsymbol{\Lambda}$ to the local element-face DOFs $\boldsymbol{\Lambda}^e$ of $K^e$. -/
def HDGBasisData.hdgRestrictionMat [DecidableEq Face] (e : Elem) :
    Matrix (B.LocalEdgeDofIdx e) B.GlobalEdgeDofIdx ℂ :=
  Matrix.of fun p q ↦ if q = ⟨M.localFace e p.1, p.2⟩ then 1 else 0

theorem HDGBasisData.hdgRestrictionMat_def [DecidableEq Face] (e : Elem) :
    B.hdgRestrictionMat e =
      Matrix.of fun p q ↦ if q = ⟨M.localFace e p.1, p.2⟩ then 1 else 0 := by rfl

@[simp, grind =]
theorem HDGBasisData.hdgRestrictionMat_apply [DecidableEq Face] (e : Elem)
    (p : B.LocalEdgeDofIdx e) (q : B.GlobalEdgeDofIdx) :
    B.hdgRestrictionMat e p q = if q = ⟨M.localFace e p.1, p.2⟩ then 1 else 0 := by rfl

@[simp]
theorem HDGBasisData.hdgRestrictionMat_mulVec_apply [Fintype Face] [DecidableEq Face] (e : Elem)
    (Λ : B.GlobalEdgeDofIdx → ℂ) (ℓ : Fin (M.numLocalFaces e)) (I : Fin 3)
    (j : Fin (B.dofLocalFace e ℓ)) :
    (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, (I, j)⟩ = Λ ⟨M.localFace e ℓ, (I, j)⟩ := by
  rw [mulVec, dotProduct]
  let q₀ : B.GlobalEdgeDofIdx := ⟨M.localFace e ℓ, (I, j)⟩
  rw [Finset.sum_eq_single q₀]
  · simp [q₀]
  · intro q _ hq
    have hq' : q ≠ q₀ := hq
    simp [HDGBasisData.hdgRestrictionMat_apply, q₀, hq']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ q₀))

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
      · have hne : (⟨M.localFace e ℓ, (I, i)⟩ : B.GlobalEdgeDofIdx) ≠ ⟨M.localFace e ℓ, r⟩ := by
          intro heq
          have heq' : ((I, i) : Fin 3 × Fin (B.dofLocalFace e ℓ)) = r := by
            simpa using heq
          exact hr heq'.symm
        simp [hne, hr]
    simp_rw [hsing]
    rw [Finset.sum_ite_eq']
    simp
  · split_ifs
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (⟨k, (I, i)⟩ : B.GlobalEdgeDofIdx) ≠ ⟨M.localFace e ℓ, r⟩ :=
      fun heq ↦ h (congrArg Sigma.fst heq).symm
    simp [transpose_apply, HDGBasisData.hdgRestrictionMat_apply, hne]

end DiscreteUnknowns

/-! ### 3. Discretized Local Problem and Variational Equivalence -/

section DiscretizedLocal
variable {Elem Face : Type*} {M : MeshSkeleton Elem Face} (B : HDGBasisData M)

/-- Momentum volume source sub-vector $\boldsymbol{\mathsf{S}}^e_{\mathrm{m}}$ on element $K^e$. -/
noncomputable def HDGBasisData.hdgLocalSourceM (f : Space3 → Fin 3 → ℂ) (e : Elem) :
    B.DispDofIdx e → ℂ :=
  fun ⟨I, i⟩ ↦ ∫ x in M.elemSet e, f x I * star (B.phi e i x) ∂(M.elemMeasure e)

theorem HDGBasisData.hdgLocalSourceM_def (f : Space3 → Fin 3 → ℂ) (e : Elem) :
    B.hdgLocalSourceM f e =
      fun ⟨I, i⟩ ↦ ∫ x in M.elemSet e, f x I * star (B.phi e i x) ∂(M.elemMeasure e) := by rfl

/-- Full local element source vector $\boldsymbol{\mathsf{S}}^e =
(\boldsymbol{\mathsf{S}}^e_{\mathrm{m}}, \boldsymbol{0})^t$. -/
noncomputable def HDGBasisData.hdgLocalSource (f : Space3 → Fin 3 → ℂ) (e : Elem) :
    B.VolDofIdx e → ℂ :=
  Sum.elim (B.hdgLocalSourceM f e) 0

theorem HDGBasisData.hdgLocalSource_def (f : Space3 → Fin 3 → ℂ) (e : Elem) :
    B.hdgLocalSource f e = Sum.elim (B.hdgLocalSourceM f e) 0 := by rfl

/-- Element displacement mass matrix $\mathbb{M}^e_{\mathbf{u}}$. -/
noncomputable def HDGBasisData.hdgMassDisp (rho : Space3 → ℂ) (e : Elem) :
    Matrix (B.DispDofIdx e) (B.DispDofIdx e) ℂ :=
  Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
    if I = J then ∫ x in M.elemSet e, rho x * star (B.phi e i x) * B.phi e j x ∂(M.elemMeasure e)
    else 0

theorem HDGBasisData.hdgMassDisp_def (rho : Space3 → ℂ) (e : Elem) :
    B.hdgMassDisp rho e = Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
      if I = J then ∫ x in M.elemSet e, rho x * star (B.phi e i x) * B.phi e j x ∂(M.elemMeasure e)
      else 0 := by rfl

/-- Element boundary stabilization mass matrix $\mathbb{M}^e_\partial$. -/
noncomputable def HDGBasisData.hdgMassBdry
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    Matrix (B.DispDofIdx e) (B.DispDofIdx e) ℂ :=
  Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦ ∑ ℓ : Fin (M.numLocalFaces e),
    ∫ x in M.faceSet (M.localFace e ℓ),
      τ e ℓ x I J * star (B.phi e i x) * B.phi e j x ∂(M.faceMeasure (M.localFace e ℓ))

theorem HDGBasisData.hdgMassBdry_def
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    B.hdgMassBdry τ e = Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦ ∑ ℓ : Fin (M.numLocalFaces e),
      ∫ x in M.faceSet (M.localFace e ℓ),
        τ e ℓ x I J * star (B.phi e i x) * B.phi e j x ∂(M.faceMeasure (M.localFace e ℓ)) := by rfl

/-- Element compliance-weighted stress mass matrix $\mathbb{M}^e_{\boldsymbol{\sigma}}$. -/
noncomputable def HDGBasisData.hdgMassStress (S : Space3 → FourthOrderGen ℂ) (e : Elem) :
    Matrix (B.StressDofIdx e) (B.StressDofIdx e) ℂ :=
  Matrix.of fun ⟨J, i⟩ ⟨J', j⟩ ↦
    ∫ x in M.elemSet e,
      star (B.psi e i x) * B.psi e j x * voigtDoubleDagger (S x) J J' ∂(M.elemMeasure e)

theorem HDGBasisData.hdgMassStress_def (S : Space3 → FourthOrderGen ℂ) (e : Elem) :
    B.hdgMassStress S e = Matrix.of fun ⟨J, i⟩ ⟨J', j⟩ ↦
      ∫ x in M.elemSet e,
        star (B.psi e i x) * B.psi e j x * voigtDoubleDagger (S x) J J' ∂(M.elemMeasure e) := by rfl

/-- Element stress divergence stiffness matrix $\mathbb{K}^e_{\boldsymbol{\sigma}}$. -/
noncomputable def HDGBasisData.hdgStiffStress (e : Elem) :
    Matrix (B.DispDofIdx e) (B.StressDofIdx e) ℂ :=
  Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
    ∫ x in M.elemSet e,
      star (B.phi e i x) * voigtMatADagger (scalarGrad (B.psi e j) x) I J ∂(M.elemMeasure e)

theorem HDGBasisData.hdgStiffStress_def (e : Elem) :
    B.hdgStiffStress e = Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
      ∫ x in M.elemSet e,
        star (B.phi e i x) * voigtMatADagger (scalarGrad (B.psi e j) x) I J ∂(M.elemMeasure e) := by
  rfl

/-- Element displacement constitutive stiffness matrix $\mathbb{K}^e_{\mathbf{u}}$. -/
noncomputable def HDGBasisData.hdgStiffDisp (e : Elem) :
    Matrix (B.StressDofIdx e) (B.DispDofIdx e) ℂ :=
  Matrix.of fun ⟨I_v, i⟩ ⟨J, j⟩ ↦
    ∫ x in M.elemSet e,
      B.phi e j x * star (voigtMatADagger (scalarGrad (B.psi e i) x) J I_v) ∂(M.elemMeasure e)

theorem HDGBasisData.hdgStiffDisp_def (e : Elem) :
    B.hdgStiffDisp e = Matrix.of fun ⟨I_v, i⟩ ⟨J, j⟩ ↦
      ∫ x in M.elemSet e,
        B.phi e j x * star (voigtMatADagger (scalarGrad (B.psi e i) x) J I_v)
        ∂(M.elemMeasure e) := by rfl

/-- Local element-face momentum trace coupling block $\mathbb{D}^{(e,\ell)}_{\mathrm{m}}$. -/
noncomputable def HDGBasisData.hdgLocalTraceM
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) :
    Matrix (B.DispDofIdx e) (Fin 3 × Fin (B.dofLocalFace e ℓ)) ℂ :=
  Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
    ∫ x in M.faceSet (M.localFace e ℓ),
      τ e ℓ x I J * star (B.phi e i x) * B.xiLocal e ℓ j x
      ∂(M.faceMeasure (M.localFace e ℓ))

theorem HDGBasisData.hdgLocalTraceM_def
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem)
    (ℓ : Fin (M.numLocalFaces e)) :
    B.hdgLocalTraceM τ e ℓ = Matrix.of fun ⟨I, i⟩ ⟨J, j⟩ ↦
      ∫ x in M.faceSet (M.localFace e ℓ),
        τ e ℓ x I J * star (B.phi e i x) * B.xiLocal e ℓ j x
        ∂(M.faceMeasure (M.localFace e ℓ)) := by
  rfl

/-- Local element-face constitutive trace coupling block $\mathbb{D}^{(e,\ell)}_{\mathrm{c}}$. -/
noncomputable def HDGBasisData.hdgLocalTraceC (e : Elem) (ℓ : Fin (M.numLocalFaces e)) :
    Matrix (B.StressDofIdx e) (Fin 3 × Fin (B.dofLocalFace e ℓ)) ℂ :=
  Matrix.of fun ⟨I_v, i⟩ ⟨J, j⟩ ↦
    ∫ x in M.faceSet (M.localFace e ℓ),
      star (B.psi e i x) * B.xiLocal e ℓ j x *
        voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) J I_v
      ∂(M.faceMeasure (M.localFace e ℓ))

theorem HDGBasisData.hdgLocalTraceC_def (e : Elem) (ℓ : Fin (M.numLocalFaces e)) :
    B.hdgLocalTraceC e ℓ = Matrix.of fun ⟨I_v, i⟩ ⟨J, j⟩ ↦
      ∫ x in M.faceSet (M.localFace e ℓ),
        star (B.psi e i x) * B.xiLocal e ℓ j x *
          voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) J I_v
        ∂(M.faceMeasure (M.localFace e ℓ)) := by rfl

/-- Local element volume operator matrix $\mathbb{A}^e$. -/
noncomputable def HDGBasisData.hdgLocalMatA (ω : ℂ) (rho : Space3 → ℂ)
    (S : Space3 → FourthOrderGen ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    Matrix (B.VolDofIdx e) (B.VolDofIdx e) ℂ :=
  Matrix.fromBlocks (-(ω ^ 2) • B.hdgMassDisp rho e + B.hdgMassBdry τ e)
    (-B.hdgStiffStress e) (-B.hdgStiffDisp e) (-B.hdgMassStress S e)

theorem HDGBasisData.hdgLocalMatA_def (ω : ℂ) (rho : Space3 → ℂ) (S : Space3 → FourthOrderGen ℂ)
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    B.hdgLocalMatA ω rho S τ e =
      Matrix.fromBlocks (-(ω ^ 2) • B.hdgMassDisp rho e + B.hdgMassBdry τ e)
        (-B.hdgStiffStress e) (-B.hdgStiffDisp e) (-B.hdgMassStress S e) := by rfl

/-- Local element trace-to-volume operator matrix $\mathbb{D}^e$ assembling
$-\mathbb{D}^{(e,\ell)}_{\mathrm{m}}$ in the momentum block and
$\mathbb{D}^{(e,\ell)}_{\mathrm{c}}$ in the constitutive block. -/
noncomputable def HDGBasisData.hdgLocalMatD
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    Matrix (B.VolDofIdx e) (B.LocalEdgeDofIdx e) ℂ :=
  Matrix.of fun row ⟨ℓ, col⟩ ↦
    match row with
    | Sum.inl p => -B.hdgLocalTraceM τ e ℓ p col
    | Sum.inr p => B.hdgLocalTraceC e ℓ p col

theorem HDGBasisData.hdgLocalMatD_def
    (τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ) (e : Elem) :
    B.hdgLocalMatD τ e = Matrix.of fun row ⟨ℓ, col⟩ ↦
      match row with
      | Sum.inl p => -B.hdgLocalTraceM τ e ℓ p col
      | Sum.inr p => B.hdgLocalTraceC e ℓ p col := by rfl

private theorem continuous_voigtMatADagger_entry {ξ : Space3 → Fin 3 → ℂ} (hξ : Continuous ξ)
    (I : Fin 3) (J : Fin 6) : Continuous fun x ↦ voigtMatADagger (ξ x) I J := by
  have heq : ∀ x, voigtMatADagger (ξ x) I J =
      match I, J with
      | 0, 0 => ξ x 0 | 0, 4 => ξ x 2 | 0, 5 => ξ x 1
      | 1, 1 => ξ x 1 | 1, 3 => ξ x 2 | 1, 5 => ξ x 0
      | 2, 2 => ξ x 2 | 2, 3 => ξ x 1 | 2, 4 => ξ x 0
      | _, _ => 0 := fun x ↦ by
    rw [voigtMatADagger_explicit]
    fin_cases I <;> fin_cases J <;> rfl
  simp_rw [heq]
  fin_cases I <;> fin_cases J <;>
    first | exact continuous_const | exact (continuous_apply _).comp hξ

private theorem continuous_voigtDoubleDagger_entry {S : Space3 → FourthOrderGen ℂ}
    (hS : Continuous S) (J J' : Fin 6) : Continuous fun x ↦ voigtDoubleDagger (S x) J J' := by
  have heq : ∀ x, voigtDoubleDagger (S x) J J' =
      (![(1 : ℂ), 1, 1, 2, 2, 2] J) *
        (S x (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2
          (Elasticity.voigtIdx J').1 (Elasticity.voigtIdx J').2) *
        (![(1 : ℂ), 1, 1, 2, 2, 2] J') := fun x ↦ by
    simp [voigtDoubleDagger_def, voigtDaggerDiag_def, voigtTensorMat_apply]
  simp_rw [heq]
  have hs : Continuous fun x ↦ S x (Elasticity.voigtIdx J).1 (Elasticity.voigtIdx J).2
      (Elasticity.voigtIdx J').1 (Elasticity.voigtIdx J').2 :=
    (continuous_apply _).comp <| (continuous_apply _).comp <|
      (continuous_apply _).comp <| (continuous_apply _).comp hS
  exact (continuous_const.mul hs).mul continuous_const

private theorem star_voigtMatADagger (ξ : Fin 3 → ℂ) (I : Fin 3) (J : Fin 6) :
    voigtMatADagger (star ξ) I J = star (voigtMatADagger ξ I J) := by
  rw [voigtMatADagger_explicit, voigtMatADagger_explicit]
  fin_cases I <;> fin_cases J <;> simp

/-- Unconditional equivalence between the discrete local linear system on element $K^e$ and the
weak local HDG variational equations tested separately against $(\phi^e_i \hat{\mathbf{e}}_I, 0)$
and $(0, \psi^e_{i'} \overset{=}{\mathbb{e}}_{\mathfrak{J}})$. -/
theorem HDGBasisData.hdgLocalProblem_iff_weakLocal_split [Fintype Face] [DecidableEq Face]
    {ω : ℂ} {rho : Space3 → ℂ} (hrho : Continuous rho)
    {S : Space3 → FourthOrderGen ℂ} (hS_cont : Continuous S) (hS : ∀ x, IsElasticSymm (S x))
    (f : Space3 → Fin 3 → ℂ)
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (e : Elem) (hτ : ∀ ℓ, Continuous (τ e ℓ)) (hν : ∀ ℓ, Continuous (M.outwardNormal e ℓ))
    (hphi : ∀ j, Continuous (B.phi e j)) (hpsi : ∀ j, ContDiff ℝ 1 (B.psi e j))
    (hxi : ∀ k j, Continuous (B.xi k j))
    (W : (e' : Elem) → B.VolDofIdx e' → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) :
    B.hdgLocalMatA ω rho S τ e *ᵥ W e +
        B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ) = B.hdgLocalSource f e ↔
      (∀ (I : Fin 3) (i : Fin (B.dofU e)),
        IsWeakLocalHDGSolution M ω rho S f τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
          (B.traceFieldOfVec Λ) e (fun x ↦ B.phi e i x • Pi.single I 1) 0) ∧
      (∀ (J : Fin 6) (i' : Fin (B.dofSigma e)),
        IsWeakLocalHDGSolution M ω rho S f τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
          (B.traceFieldOfVec Λ) e 0 (fun x ↦ B.psi e i' x • symBasisMat (R := ℂ) J)) := by
  have hm0 : (0 : Matrix (Fin 3) (Fin 3) ℂ).map star = 0 := by ext a b; simp
  have hd0 : ∀ x, matDiv (fun _ : Space3 ↦ (0 : Matrix (Fin 3) (Fin 3) ℂ)) x = 0 := fun x ↦ by
    ext a; simp [matDiv_apply]
  have hstar_single : ∀ (c : ℂ) (I : Fin 3) (v : Fin 3 → ℂ),
      v ⬝ᵥ star (c • (Pi.single I 1 : Fin 3 → ℂ)) = star c * v I := fun c I v ↦ by
    simp only [star_smul, dotProduct_smul, smul_eq_mul]
    have hs : star (Pi.single I 1 : Fin 3 → ℂ) = Pi.single I 1 := by
      ext k; by_cases hk : k = I
      · subst hk; simp
      · simp [hk]
    rw [hs, dotProduct_single_one, mul_comm]
  have hrow_inl : ∀ (I : Fin 3) (i : Fin (B.dofU e)),
      (B.hdgLocalMatA ω rho S τ e *ᵥ W e +
          B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) (Sum.inl (I, i)) =
        B.hdgLocalSource f e (Sum.inl (I, i)) ↔
      IsWeakLocalHDGSolution M ω rho S f τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
        (B.traceFieldOfVec Λ) e (fun x ↦ B.phi e i x • Pi.single I 1) 0 := fun I i ↦ by
    rw [isWeakLocalHDGSolution_def]
    have htriv2 : (∫ x in M.elemSet e, tensorBilin (B.stressFieldOfVec W e x) (S x)
        (((0 : Space3 → Matrix (Fin 3) (Fin 3) ℂ) x).map star) ∂(M.elemMeasure e) =
      -(∫ x in M.elemSet e, B.dispFieldOfVec W e x ⬝ᵥ
          matDiv (fun y ↦ ((0 : Space3 → Matrix (Fin 3) (Fin 3) ℂ) y).map star) x
          ∂(M.elemMeasure e)) +
        ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
          vecMatVec (realVecToComplex (M.outwardNormal e ℓ x))
            (((0 : Space3 → Matrix (Fin 3) (Fin 3) ℂ) x).map star)
            (B.traceFieldOfVec Λ (M.localFace e ℓ) x)
          ∂(M.faceMeasure (M.localFace e ℓ))) := by
      simp [hd0, tensorBilin_def, tensorAct_def, matContract_def, vecMatVec_def]
    rw [and_iff_left htriv2]
    have hmass : ∫ x in M.elemSet e,
        rho x * (B.dispFieldOfVec W e x ⬝ᵥ star (B.phi e i x • Pi.single I 1))
        ∂(M.elemMeasure e) =
        (B.hdgMassDisp rho e *ᵥ fun p ↦ W e (Sum.inl p)) (I, i) := by
      have hpt : ∀ x, rho x * (B.dispFieldOfVec W e x ⬝ᵥ star (B.phi e i x • Pi.single I 1)) =
          ∑ j : Fin (B.dofU e), W e (Sum.inl (I, j)) *
            (rho x * star (B.phi e i x) * B.phi e j x) := fun x ↦ by
        rw [hstar_single, HDGBasisData.dispFieldOfVec_apply, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hpt]
      have hint : ∀ j, IntegrableOn (fun x ↦ W e (Sum.inl (I, j)) *
          (rho x * star (B.phi e i x) * B.phi e j x))
          (M.elemSet e) (M.elemMeasure e) := fun j ↦
        Integrable.const_mul (M.integrableOn_elem e (((hrho.mul
          (continuous_star.comp (hphi i))).mul (hphi j)).continuousOn)) _
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint j]
      simp_rw [integral_const_mul]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp [HDGBasisData.hdgMassDisp_def, mul_comm]
    have hdiv : ∫ x in M.elemSet e,
        matDiv (B.stressFieldOfVec W e) x ⬝ᵥ star (B.phi e i x • Pi.single I 1)
        ∂(M.elemMeasure e) =
        (B.hdgStiffStress e *ᵥ fun q ↦ W e (Sum.inr q)) (I, i) := by
      have hpt : ∀ x, matDiv (B.stressFieldOfVec W e) x ⬝ᵥ star (B.phi e i x • Pi.single I 1) =
          ∑ J : Fin 6, ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) *
            (star (B.phi e i x) * voigtMatADagger (scalarGrad (B.psi e j) x) I J) := fun x ↦ by
        have hdiff : ∀ J, DifferentiableAt ℝ
            (fun y ↦ ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) * B.psi e j y) x := fun J ↦
          DifferentiableAt.fun_sum fun j _ ↦
            ((hpsi j).differentiable one_ne_zero x).const_mul _
        have hm := (matDiv_symBasisMat_sum_eq_voigt hdiff I).1
        rw [hstar_single, HDGBasisData.stressFieldOfVec_def, hm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        have hsg : scalarGrad
            (fun y ↦ ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) * B.psi e j y) x =
            ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) • scalarGrad (B.psi e j) x := by
          rw [scalarGrad_sum _ _ x fun j _ ↦
            ((hpsi j).differentiable one_ne_zero x).const_mul _]
          exact Finset.sum_congr rfl fun j _ ↦ scalarGrad_const_smul _ _ x
        have had : (voigtMatADagger
            (∑ j : Fin (B.dofSigma e), W e (Sum.inr (J, j)) • scalarGrad (B.psi e j) x) *ᵥ
            Pi.single J 1) I =
            ∑ j : Fin (B.dofSigma e),
              W e (Sum.inr (J, j)) * voigtMatADagger (scalarGrad (B.psi e j) x) I J := by
          simp only [mulVec_single_one, col_apply, voigtMatADagger_explicit, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          fin_cases I <;> fin_cases J <;> simp [Finset.sum_const_zero]
        rw [hsg, had, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hpt]
      have hintJ : ∀ J j, IntegrableOn (fun x ↦ W e (Sum.inr (J, j)) *
          (star (B.phi e i x) * voigtMatADagger (scalarGrad (B.psi e j) x) I J))
          (M.elemSet e) (M.elemMeasure e) := fun J j ↦
        (M.integrableOn_elem e (((continuous_star.comp (hphi i)).mul
          (continuous_voigtMatADagger_entry (continuous_scalarGrad (hpsi j)) I J)).continuousOn)
        ).const_mul _
      rw [MeasureTheory.integral_finsetSum _ fun J _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hintJ J j]
      simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hintJ _ j, integral_const_mul]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [HDGBasisData.hdgStiffStress_def, mul_comm]
    have hbdry : (∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (star (B.phi e i x • Pi.single I 1)) (τ e ℓ x)
          (B.dispFieldOfVec W e x - B.traceFieldOfVec Λ (M.localFace e ℓ) x)
        ∂(M.faceMeasure (M.localFace e ℓ))) =
        (B.hdgMassBdry τ e *ᵥ fun p ↦ W e (Sum.inl p)) (I, i) -
          ∑ ℓ, (B.hdgLocalTraceM τ e ℓ *ᵥ fun q ↦
            (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (I, i) := by
      have hterm : ∀ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
          vecMatVec (star (B.phi e i x • Pi.single I 1)) (τ e ℓ x)
            (B.dispFieldOfVec W e x - B.traceFieldOfVec Λ (M.localFace e ℓ) x)
          ∂(M.faceMeasure (M.localFace e ℓ)) =
          (∑ J : Fin 3, ∑ j : Fin (B.dofU e), W e (Sum.inl (J, j)) *
            ∫ x in M.faceSet (M.localFace e ℓ),
              τ e ℓ x I J * star (B.phi e i x) * B.phi e j x
              ∂(M.faceMeasure (M.localFace e ℓ))) -
          (∑ J : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), Λ ⟨M.localFace e ℓ, (J, j)⟩ *
            ∫ x in M.faceSet (M.localFace e ℓ),
              τ e ℓ x I J * star (B.phi e i x) * B.xiLocal e ℓ j x
              ∂(M.faceMeasure (M.localFace e ℓ))) := fun ℓ ↦ by
        have hintU : ∀ J j, IntegrableOn (fun x ↦ W e (Sum.inl (J, j)) *
            (τ e ℓ x I J * star (B.phi e i x) * B.phi e j x))
            (M.faceSet (M.localFace e ℓ)) (M.faceMeasure (M.localFace e ℓ)) := fun J j ↦
          (M.integrableOn_face _ (((((continuous_apply J).comp ((continuous_apply I).comp (hτ ℓ)))
            ).mul (continuous_star.comp (hphi i))).mul (hphi j)).continuousOn).const_mul _
        have hintL : ∀ J (j : Fin (B.dofLocalFace e ℓ)), IntegrableOn
            (fun x ↦ Λ ⟨M.localFace e ℓ, (J, j)⟩ *
              (τ e ℓ x I J * star (B.phi e i x) * B.xiLocal e ℓ j x))
            (M.faceSet (M.localFace e ℓ)) (M.faceMeasure (M.localFace e ℓ)) := fun J j ↦
          (M.integrableOn_face _ (((((continuous_apply J).comp ((continuous_apply I).comp (hτ ℓ)))
            ).mul (continuous_star.comp (hphi i))).mul (hxi _ j)).continuousOn).const_mul _
        have hsplit : ∀ x, vecMatVec (star (B.phi e i x • Pi.single I 1)) (τ e ℓ x)
            (B.dispFieldOfVec W e x - B.traceFieldOfVec Λ (M.localFace e ℓ) x) =
            (∑ J : Fin 3, ∑ j : Fin (B.dofU e), W e (Sum.inl (J, j)) *
              (τ e ℓ x I J * star (B.phi e i x) * B.phi e j x)) -
            (∑ J : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), Λ ⟨M.localFace e ℓ, (J, j)⟩ *
              (τ e ℓ x I J * star (B.phi e i x) * B.xiLocal e ℓ j x)) := fun x ↦ by
          have hvec : ∀ v : Fin 3 → ℂ,
              vecMatVec (star (B.phi e i x • Pi.single I 1)) (τ e ℓ x) v =
                ∑ J : Fin 3, τ e ℓ x I J * star (B.phi e i x) * v J := fun v ↦ by
            rw [vecMatVec_def, dotProduct_comm, hstar_single, mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun J _ ↦ by ring
          rw [hvec]
          simp only [Pi.sub_apply, HDGBasisData.dispFieldOfVec_apply,
            HDGBasisData.traceFieldOfVec_apply, HDGBasisData.xiLocal_apply, mul_sub,
            Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hsplit]
        rw [integral_sub
          (MeasureTheory.integrable_finsetSum _ fun J _ ↦
            MeasureTheory.integrable_finsetSum _ fun j _ ↦ hintU J j)
          (MeasureTheory.integrable_finsetSum _ fun J _ ↦
            MeasureTheory.integrable_finsetSum _ fun j _ ↦ hintL J j)]
        congr 1
        · rw [MeasureTheory.integral_finsetSum _ fun J _ ↦
            MeasureTheory.integrable_finsetSum _ fun j _ ↦ hintU J j]
          exact Finset.sum_congr rfl fun J _ ↦ by
            rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hintU J j]
            exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        · rw [MeasureTheory.integral_finsetSum _ fun J _ ↦
            MeasureTheory.integrable_finsetSum _ fun j _ ↦ hintL J j]
          exact Finset.sum_congr rfl fun J _ ↦ by
            rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hintL J j]
            exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [HDGBasisData.hdgMassBdry_def, Finset.mul_sum, mul_comm]
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mulVec, dotProduct, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [HDGBasisData.hdgLocalTraceM_def, mul_comm]
    have hrhs : ∫ x in M.elemSet e, f x ⬝ᵥ star (B.phi e i x • Pi.single I 1) ∂(M.elemMeasure e) =
        B.hdgLocalSourceM f e (I, i) := by
      simp_rw [hstar_single, mul_comm (star (B.phi e i _))]
      rfl
    have hlhs_mat : (B.hdgLocalMatA ω rho S τ e *ᵥ W e +
        B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) (Sum.inl (I, i)) =
        -(ω ^ 2) * (B.hdgMassDisp rho e *ᵥ fun p ↦ W e (Sum.inl p)) (I, i) +
          (B.hdgMassBdry τ e *ᵥ fun p ↦ W e (Sum.inl p)) (I, i) -
          (B.hdgStiffStress e *ᵥ fun q ↦ W e (Sum.inr q)) (I, i) -
          ∑ ℓ, (B.hdgLocalTraceM τ e ℓ *ᵥ fun q ↦
            (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (I, i) := by
      have hD : (B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) (Sum.inl (I, i)) =
          -(∑ ℓ, (B.hdgLocalTraceM τ e ℓ *ᵥ fun q ↦
            (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (I, i)) := by
        simp [HDGBasisData.hdgLocalMatD_def, mulVec, dotProduct, Fintype.sum_sigma,
          Finset.sum_neg_distrib]
      simp only [Pi.add_apply, HDGBasisData.hdgLocalMatA_def, fromBlocks_mulVec, Sum.elim_inl,
        add_mulVec, smul_mulVec, neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hD]
      change (-(ω ^ 2) * (B.hdgMassDisp rho e *ᵥ fun p ↦ W e (Sum.inl p)) (I, i) +
          (B.hdgMassBdry τ e *ᵥ fun p ↦ W e (Sum.inl p)) (I, i)) -
        (B.hdgStiffStress e *ᵥ fun q ↦ W e (Sum.inr q)) (I, i) -
        ∑ ℓ, (B.hdgLocalTraceM τ e ℓ *ᵥ fun q ↦ (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (I, i) = _
      ring
    rw [hlhs_mat, HDGBasisData.hdgLocalSource_def, Sum.elim_inl, hmass, hdiv, hbdry, hrhs]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have hrow_inr : ∀ (J : Fin 6) (i' : Fin (B.dofSigma e)),
      (B.hdgLocalMatA ω rho S τ e *ᵥ W e +
          B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) (Sum.inr (J, i')) =
        B.hdgLocalSource f e (Sum.inr (J, i')) ↔
      IsWeakLocalHDGSolution M ω rho S f τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
        (B.traceFieldOfVec Λ) e 0 (fun x ↦ B.psi e i' x • symBasisMat (R := ℂ) J) := fun J i' ↦ by
    rw [isWeakLocalHDGSolution_def]
    have htriv1 : (-(ω ^ 2) * ∫ x in M.elemSet e,
          rho x * (B.dispFieldOfVec W e x ⬝ᵥ star ((0 : Space3 → Fin 3 → ℂ) x))
            ∂(M.elemMeasure e) -
        ∫ x in M.elemSet e, matDiv (B.stressFieldOfVec W e) x ⬝ᵥ
            star ((0 : Space3 → Fin 3 → ℂ) x) ∂(M.elemMeasure e) +
        ∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
          vecMatVec (star ((0 : Space3 → Fin 3 → ℂ) x)) (τ e ℓ x)
            (B.dispFieldOfVec W e x - B.traceFieldOfVec Λ (M.localFace e ℓ) x)
          ∂(M.faceMeasure (M.localFace e ℓ)) =
      ∫ x in M.elemSet e, f x ⬝ᵥ star ((0 : Space3 → Fin 3 → ℂ) x) ∂(M.elemMeasure e)) := by
      simp [vecMatVec_def]
    rw [and_iff_right htriv1]
    have hmap : ∀ y, (B.psi e i' y • symBasisMat (R := ℂ) J).map star =
        star (B.psi e i' y) • symBasisMat (R := ℂ) J := fun y ↦ by
      have hm := map_star_symBasisMat J
      ext a b
      simpa [Matrix.map_apply, Matrix.smul_apply] using congr_arg (star (B.psi e i' y) * ·)
        (congr_fun (congr_fun hm a) b)
    simp_rw [hmap]
    have hmstress : ∫ x in M.elemSet e, tensorBilin (B.stressFieldOfVec W e x) (S x)
        (star (B.psi e i' x) • symBasisMat (R := ℂ) J) ∂(M.elemMeasure e) =
        (B.hdgMassStress S e *ᵥ fun q ↦ W e (Sum.inr q)) (J, i') := by
      have hpt : ∀ x, tensorBilin (B.stressFieldOfVec W e x) (S x)
          (star (B.psi e i' x) • symBasisMat (R := ℂ) J) =
          ∑ J' : Fin 6, ∑ j : Fin (B.dofSigma e), W e (Sum.inr (J', j)) *
            (star (B.psi e i' x) * B.psi e j x * voigtDoubleDagger (S x) J J') := fun x ↦ by
        rw [(tensorBilin_eq_voigtDoubleDagger (hS x) (B.isSymm_stressFieldOfVec W e x)
          ((isSymm_symBasisMat ℂ J).smul _)).2]
        have hv : voigtVecGen (star (B.psi e i' x) • symBasisMat (R := ℂ) J) =
            star (B.psi e i' x) • Pi.single J 1 := by
          rw [← voigtVecGen_symBasisMat ℂ J]
          ext K; simp only [voigtVecGen_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [hv, smul_dotProduct, single_dotProduct, one_mul, mulVec, dotProduct]
        simp_rw [B.voigtVecGen_stressFieldOfVec, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun J' _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hpt]
      have hint : ∀ J' j, IntegrableOn (fun x ↦ W e (Sum.inr (J', j)) *
          (star (B.psi e i' x) * B.psi e j x * voigtDoubleDagger (S x) J J'))
          (M.elemSet e) (M.elemMeasure e) := fun J' j ↦
        (M.integrableOn_elem e ((((continuous_star.comp (hpsi i').continuous).mul
          (hpsi j).continuous).mul (continuous_voigtDoubleDagger_entry hS_cont J J')
          ).continuousOn)).const_mul _
      rw [MeasureTheory.integral_finsetSum _ fun J' _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint J' j]
      simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun J' _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [HDGBasisData.hdgMassStress_def, mul_comm]
    have hstiffu : ∫ x in M.elemSet e, B.dispFieldOfVec W e x ⬝ᵥ
        matDiv (fun y ↦ star (B.psi e i' y) • symBasisMat (R := ℂ) J) x ∂(M.elemMeasure e) =
        (B.hdgStiffDisp e *ᵥ fun p ↦ W e (Sum.inl p)) (J, i') := by
      have h0A : voigtMatADagger (0 : Fin 3 → ℂ) = 0 := by
        rw [voigtMatADagger_explicit]; ext a b; fin_cases a <;> fin_cases b <;> rfl
      have hpt : ∀ x, B.dispFieldOfVec W e x ⬝ᵥ
          matDiv (fun y ↦ star (B.psi e i' y) • symBasisMat (R := ℂ) J) x =
          ∑ K : Fin 3, ∑ j : Fin (B.dofU e), W e (Sum.inl (K, j)) *
            (B.phi e j x * star (voigtMatADagger (scalarGrad (B.psi e i') x) K J)) := fun x ↦ by
        let coeff : Fin 6 → Space3 → ℂ := fun J₀ y ↦ if J₀ = J then star (B.psi e i' y) else 0
        have hsum_eq : (fun y ↦ star (B.psi e i' y) • symBasisMat (R := ℂ) J) =
            fun y ↦ ∑ J₀ : Fin 6, coeff J₀ y • symBasisMat (R := ℂ) J₀ := by
          ext y a b
          rw [Matrix.sum_apply, Finset.sum_eq_single J]
          · simp [coeff]
          · intro J₀ _ hne; simp [coeff, hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ J))
        have hdiff_c : ∀ J₀, DifferentiableAt ℝ (coeff J₀) x := fun J₀ ↦ by
          dsimp only [coeff]; split_ifs
          · exact Complex.conjCLE.differentiableAt.comp x
              ((hpsi i').differentiable one_ne_zero x)
          · exact differentiableAt_const 0
        rw [hsum_eq, dotProduct]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [(matDiv_symBasisMat_sum_eq_voigt hdiff_c K).1]
        have hsingle_sum : (∑ J₀ : Fin 6,
            (voigtMatADagger (scalarGrad (coeff J₀) x) *ᵥ Pi.single J₀ 1) K) =
            star (voigtMatADagger (scalarGrad (B.psi e i') x) K J) := by
          rw [Finset.sum_eq_single J]
          · dsimp only [coeff]
            simp only [↓reduceIte, mulVec_single_one, col_apply, scalarGrad_star,
              star_voigtMatADagger]
          · intro J₀ _ hne
            have hc0 : coeff J₀ = fun _ ↦ 0 := by ext y; simp [coeff, hne]
            rw [hc0, scalarGrad_const, h0A, zero_mulVec, Pi.zero_apply]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ J))
        rw [hsingle_sum, HDGBasisData.dispFieldOfVec_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hpt]
      have hint : ∀ K j, IntegrableOn (fun x ↦ W e (Sum.inl (K, j)) *
          (B.phi e j x * star (voigtMatADagger (scalarGrad (B.psi e i') x) K J)))
          (M.elemSet e) (M.elemMeasure e) := fun K j ↦
        (M.integrableOn_elem e (((hphi j).mul (continuous_star.comp
          (continuous_voigtMatADagger_entry (continuous_scalarGrad (hpsi i')) K J))
          ).continuousOn)).const_mul _
      rw [MeasureTheory.integral_finsetSum _ fun K _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint K j]
      simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [HDGBasisData.hdgStiffDisp_def, mul_comm]
    have htracec : (∑ ℓ, ∫ x in M.faceSet (M.localFace e ℓ),
        vecMatVec (realVecToComplex (M.outwardNormal e ℓ x))
          (star (B.psi e i' x) • symBasisMat (R := ℂ) J)
          (B.traceFieldOfVec Λ (M.localFace e ℓ) x)
        ∂(M.faceMeasure (M.localFace e ℓ))) =
        ∑ ℓ, (B.hdgLocalTraceC e ℓ *ᵥ fun q ↦
          (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (J, i') := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hpt : ∀ x, vecMatVec (realVecToComplex (M.outwardNormal e ℓ x))
          (star (B.psi e i' x) • symBasisMat (R := ℂ) J)
          (B.traceFieldOfVec Λ (M.localFace e ℓ) x) =
          ∑ K : Fin 3, ∑ j : Fin (B.dofLocalFace e ℓ), Λ ⟨M.localFace e ℓ, (K, j)⟩ *
            (star (B.psi e i' x) * B.xiLocal e ℓ j x *
              voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) K J) := fun x ↦ by
        rw [vecMatVec_symm_swap ((isSymm_symBasisMat ℂ J).smul _),
          mulVec_eq_voigtMatADagger_mulVec ((isSymm_symBasisMat ℂ J).smul _)]
        have hv : voigtVecGen (star (B.psi e i' x) • symBasisMat (R := ℂ) J) =
            star (B.psi e i' x) • Pi.single J 1 := by
          rw [← voigtVecGen_symBasisMat ℂ J]
          ext K; simp only [voigtVecGen_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [hv, mulVec_smul, mulVec_single_one, dotProduct]
        simp_rw [HDGBasisData.traceFieldOfVec_apply, HDGBasisData.xiLocal_apply, Pi.smul_apply,
          col_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hpt]
      have hint : ∀ K (j : Fin (B.dofLocalFace e ℓ)), IntegrableOn
          (fun x ↦ Λ ⟨M.localFace e ℓ, (K, j)⟩ *
            (star (B.psi e i' x) * B.xiLocal e ℓ j x *
              voigtMatADagger (realVecToComplex (M.outwardNormal e ℓ x)) K J))
          (M.faceSet (M.localFace e ℓ)) (M.faceMeasure (M.localFace e ℓ)) := fun K j ↦
        (M.integrableOn_face _ ((((continuous_star.comp (hpsi i').continuous).mul (hxi _ j)).mul
          (continuous_voigtMatADagger_entry (continuous_realVecToComplex.comp (hν ℓ)) K J)
          ).continuousOn)).const_mul _
      rw [MeasureTheory.integral_finsetSum _ fun K _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint K j]
      simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [HDGBasisData.hdgLocalTraceC_def, mul_comm]
    have hlhs_mat : (B.hdgLocalMatA ω rho S τ e *ᵥ W e +
        B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) (Sum.inr (J, i')) =
        -(B.hdgStiffDisp e *ᵥ fun p ↦ W e (Sum.inl p)) (J, i') -
          (B.hdgMassStress S e *ᵥ fun q ↦ W e (Sum.inr q)) (J, i') +
          ∑ ℓ, (B.hdgLocalTraceC e ℓ *ᵥ fun q ↦
            (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (J, i') := by
      have hD : (B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ)) (Sum.inr (J, i')) =
          ∑ ℓ, (B.hdgLocalTraceC e ℓ *ᵥ fun q ↦
            (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (J, i') := by
        simp [HDGBasisData.hdgLocalMatD_def, mulVec, dotProduct, Fintype.sum_sigma]
      simp only [Pi.add_apply, HDGBasisData.hdgLocalMatA_def, fromBlocks_mulVec, Sum.elim_inr,
        neg_mulVec, Pi.neg_apply, hD]
      change -(B.hdgStiffDisp e *ᵥ fun p ↦ W e (Sum.inl p)) (J, i') +
          -(B.hdgMassStress S e *ᵥ fun q ↦ W e (Sum.inr q)) (J, i') +
          ∑ ℓ, (B.hdgLocalTraceC e ℓ *ᵥ fun q ↦ (B.hdgRestrictionMat e *ᵥ Λ) ⟨ℓ, q⟩) (J, i') = _
      ring
    rw [hlhs_mat, HDGBasisData.hdgLocalSource_def, Sum.elim_inr, Pi.zero_apply, hmstress,
      hstiffu, htracec]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  constructor
  · intro heq
    exact ⟨fun I i ↦ (hrow_inl I i).mp (congr_fun heq (Sum.inl (I, i))),
      fun J i' ↦ (hrow_inr J i').mp (congr_fun heq (Sum.inr (J, i')))⟩
  · rintro ⟨h1, h2⟩
    ext row
    rcases row with ⟨I, i⟩ | ⟨J, i'⟩
    · exact (hrow_inl I i).mpr (h1 I i)
    · exact (hrow_inr J i').mpr (h2 J i')

/-- Equivalence between the discrete local linear system
$\mathbb{A}^e \boldsymbol{\mathsf{W}}^e + \mathbb{D}^e \mathcal{R}_e \boldsymbol{\Lambda} =
\boldsymbol{\mathsf{S}}^e$ and `IsWeakLocalHDGSolution` across all displacement and stress basis
pairs when both local basis spaces on $K^e$ are non-empty ($\mathsf{n}_e > 0$ and
$\mathsf{m}_e > 0$). -/
theorem HDGBasisData.hdgLocalProblem_iff_weakLocal [Fintype Face] [DecidableEq Face]
    {ω : ℂ} {rho : Space3 → ℂ} (hrho : Continuous rho)
    {S : Space3 → FourthOrderGen ℂ} (hS_cont : Continuous S) (hS : ∀ x, IsElasticSymm (S x))
    (f : Space3 → Fin 3 → ℂ)
    {τ : (e : Elem) → Fin (M.numLocalFaces e) → Space3 → Matrix (Fin 3) (Fin 3) ℂ}
    (e : Elem) (hdofU : 0 < B.dofU e) (hdofSigma : 0 < B.dofSigma e)
    (hτ : ∀ ℓ, Continuous (τ e ℓ)) (hν : ∀ ℓ, Continuous (M.outwardNormal e ℓ))
    (hphi : ∀ j, Continuous (B.phi e j)) (hpsi : ∀ j, ContDiff ℝ 1 (B.psi e j))
    (hxi : ∀ k j, Continuous (B.xi k j))
    (W : (e' : Elem) → B.VolDofIdx e' → ℂ) (Λ : B.GlobalEdgeDofIdx → ℂ) :
    B.hdgLocalMatA ω rho S τ e *ᵥ W e +
        B.hdgLocalMatD τ e *ᵥ (B.hdgRestrictionMat e *ᵥ Λ) = B.hdgLocalSource f e ↔
      ∀ (I : Fin 3) (i : Fin (B.dofU e)) (J : Fin 6) (i' : Fin (B.dofSigma e)),
        IsWeakLocalHDGSolution M ω rho S f τ (B.dispFieldOfVec W) (B.stressFieldOfVec W)
          (B.traceFieldOfVec Λ) e (fun x ↦ B.phi e i x • Pi.single I 1)
          (fun x ↦ B.psi e i' x • symBasisMat (R := ℂ) J) := by
  rw [B.hdgLocalProblem_iff_weakLocal_split hrho hS_cont hS f e hτ hν hphi hpsi hxi W Λ]
  let i₀ : Fin (B.dofU e) := ⟨0, hdofU⟩
  let i'₀ : Fin (B.dofSigma e) := ⟨0, hdofSigma⟩
  constructor
  · rintro ⟨h1, h2⟩ I i J i'
    have h1' := (isWeakLocalHDGSolution_def M ω rho S f τ (B.dispFieldOfVec W)
      (B.stressFieldOfVec W) (B.traceFieldOfVec Λ) e (fun x ↦ B.phi e i x • Pi.single I 1) 0).mp
      (h1 I i)
    have h2' := (isWeakLocalHDGSolution_def M ω rho S f τ (B.dispFieldOfVec W)
      (B.stressFieldOfVec W) (B.traceFieldOfVec Λ) e 0
      (fun x ↦ B.psi e i' x • symBasisMat (R := ℂ) J)).mp (h2 J i')
    rw [isWeakLocalHDGSolution_def]
    exact ⟨h1'.1, h2'.2⟩
  · intro h
    have hd0 : ∀ x, matDiv (fun _ : Space3 ↦ (0 : Matrix (Fin 3) (Fin 3) ℂ)) x = 0 :=
      fun x ↦ by ext a; simp [matDiv_apply]
    refine ⟨fun I i ↦ ?_, fun J i' ↦ ?_⟩
    · have hi := (isWeakLocalHDGSolution_def M ω rho S f τ (B.dispFieldOfVec W)
        (B.stressFieldOfVec W) (B.traceFieldOfVec Λ) e (fun x ↦ B.phi e i x • Pi.single I 1)
        (fun x ↦ B.psi e i'₀ x • symBasisMat (R := ℂ) 0)).mp (h I i 0 i'₀)
      rw [isWeakLocalHDGSolution_def]
      refine ⟨hi.1, ?_⟩
      simp [hd0, tensorBilin_def, tensorAct_def, matContract_def, vecMatVec_def]
    · have hi' := (isWeakLocalHDGSolution_def M ω rho S f τ (B.dispFieldOfVec W)
        (B.stressFieldOfVec W) (B.traceFieldOfVec Λ) e (fun x ↦ B.phi e i₀ x • Pi.single 0 1)
        (fun x ↦ B.psi e i' x • symBasisMat (R := ℂ) J)).mp (h 0 i₀ J i')
      rw [isWeakLocalHDGSolution_def]
      refine ⟨?_, hi'.2⟩
      simp [vecMatVec_def]

end DiscretizedLocal

end Papers.arxiv_2403_02862
