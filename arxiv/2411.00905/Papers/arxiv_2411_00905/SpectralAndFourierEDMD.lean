module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Harder, Feliks Nüske, Friedrich M.
   Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz, "Group-Convolutional Extended
   Dynamic Mode Decomposition", arXiv:2411.00905v3, https://arxiv.org/abs/2411.00905, DOI:
   https://doi.org/10.1016/j.physd.2025.134725. Original paper copyright (c) 2024-2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00905.EquivariantEDMD
public import Papers.arxiv_2411_00905.GroupFourierTransform

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectral Decomposition of Group Convolutions and Fourier-Space EDMD Training

Formalization of the spectral decomposition of group-convolution operators (Section 2.3,
`\label{thr:eigenvalues}`, Åhlander and Munthe-Kaas, 2006, Proposition 2), the explicit Fourier
eigenvector construction (`\label{sec:convolutions-and-fourier-transform}`), the Fourier-transformed
symmetric spring system and its eight closed-form eigenvalues, and the block-decoupled Fourier
training problem (`\eqref{eq:convolution-separated-optimization-problem}` in
`\label{sec:equivariance-edmd}`) of Harder, Nüske, Philipp, Schaller, Worthmann, and Peitz,
*Group-Convolutional Extended Dynamic Mode Decomposition* (`arXiv:2411.00905v3`).

## Main declarations

1. **Vector and kernel inverse GFT isomorphisms**: `igftVec`, `igftVec_gftVec`,
   `gftVecEquiv`, `gftVec_igftVec`, `igftKernel`, `igftKernel_gftKernel`,
   `gftKernelEquiv`, and `gftKernel_igftKernel`.
2. **Eigenvalues and eigenvectors of group convolutions (`\label{thr:eigenvalues}`)**:
   `convKernelActLinearMap`, `fourierPadMat`, `fourierPadVec`, `gftVec_fourierPadVec`,
   `convKernelAct_fourierPadVec`, `linearIndependent_fourierPadVec`, `eigenspaceConvEquiv`,
   `finrank_eigenspace_convKernelAct_eq_sum`, `hasEigenvalue_convKernelAct_iff`, and
   `finrank_eigenspace_convKernelAct_ge_deg`.
3. **Symmetric spring system Fourier blocks and closed-form eigenvalues**: `zmod2Irrep`,
   `zmod2CompleteIrrepFamily`, `isUnitary_zmod2CompleteIrrepFamily`, `gftVec_zmod2Irrep_zero`,
   `gftVec_zmod2Irrep_one`, `springFourierKernelZero`, `springFourierKernelOne`,
   `gftKernel_springKernelℂ_zero`, `gftKernel_springKernelℂ_one`,
   `det_sub_springFourierKernelZero_eq`, `det_sub_springFourierKernelOne_eq`,
   `springFourierKernelZero_eigenvalues_det_eq_zero`, and
   `springFourierKernelOne_eigenvalues_det_eq_zero`.
4. **Decoupled Fourier-space EDMD training
   (`\eqref{eq:convolution-separated-optimization-problem}`)**: `convKernelLoss`,
   `fourierBlockLoss`, `convKernelLoss_eq_fourier`, and `isConvKernelMinimizer_igftKernel`.

## Source correspondence

- `convolutional_edmd.tex` (`arXiv:2411.00905v3`):
  - `\label{thr:eigenvalues}` & eigenvector construction in
    `\label{sec:convolutions-and-fourier-transform}`: `igftVec`, `gftVecEquiv`,
    `convKernelActLinearMap`, `fourierPadMat`, `fourierPadVec`, `convKernelAct_fourierPadVec`,
    `linearIndependent_fourierPadVec`, `eigenspaceConvEquiv`,
    `finrank_eigenspace_convKernelAct_eq_sum`, `hasEigenvalue_convKernelAct_iff`,
    `finrank_eigenspace_convKernelAct_ge_deg`.
  - Symmetric spring system Fourier transform & eigenvalues in
    `\label{sec:convolutions-and-fourier-transform}`: `zmod2Irrep`, `zmod2CompleteIrrepFamily`,
    `isUnitary_zmod2CompleteIrrepFamily`, `gftVec_zmod2Irrep_zero`, `gftVec_zmod2Irrep_one`,
    `springFourierKernelZero`, `springFourierKernelOne`,
    `gftKernel_springKernelℂ_zero`, `gftKernel_springKernelℂ_one`,
    `det_sub_springFourierKernelZero_eq`, `det_sub_springFourierKernelOne_eq`,
    `springFourierKernelZero_eigenvalues_det_eq_zero`,
    `springFourierKernelOne_eigenvalues_det_eq_zero`.
  - `\label{eq:convolution-separated-optimization-problem}` in `\label{sec:equivariance-edmd}`:
    `igftKernel`, `gftKernelEquiv`, `convKernelLoss`, `fourierBlockLoss`,
    `convKernelLoss_eq_fourier`, `isConvKernelMinimizer_igftKernel`.

-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_00905

attribute [local instance] CompleteIrrepFamily.fintype_ι

/-! ### 1. Vector and kernel inverse generalized Fourier transform isomorphisms -/

section VectorAndKernelGFTIso

/-- Inverse generalized Fourier transform `igftVec F uHat : G → S → ℂ` for vector-valued Fourier
coefficients `uHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ`. -/
noncomputable def igftVec {G S : Type*} [Group G] [Fintype G] (F : CompleteIrrepFamily G)
    (uHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ) (g : G) (s : S) : ℂ :=
  igftScalar F (fun i ↦ Matrix.of fun a b ↦ uHat i (s, a) b) g

theorem igftVec_def {G S : Type*} [Group G] [Fintype G] (F : CompleteIrrepFamily G)
    (uHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ) (g : G) (s : S) :
    igftVec F uHat g s = igftScalar F (fun i ↦ Matrix.of fun a b ↦ uHat i (s, a) b) g := rfl

/-- Left inverse property `igftVec F (fun i ↦ gftVec (F.ρ i) u) = u`. -/
theorem igftVec_gftVec {G S : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (u : G → S → ℂ) :
    igftVec F (fun i ↦ gftVec (F.ρ i) u) = u := by
  ext g s
  exact congrFun (igftScalar_gftScalar F (fun h ↦ u h s)) g

/-- `ℂ`-linear isomorphism `(G → S → ℂ) ≃ₗ[ℂ] (∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ)`
induced by the generalized Fourier transform across a complete irreducible family `F`. -/
noncomputable def gftVecEquiv {G : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (S : Type*) [Finite S] :
    (G → S → ℂ) ≃ₗ[ℂ] (∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ) :=
  let lin : (G → S → ℂ) →ₗ[ℂ]
      (∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ) :=
    { toFun := fun u i ↦ gftVec (F.ρ i) u
      map_add' := fun u v ↦ funext fun i ↦ gftVec_add (F.ρ i) u v
      map_smul' := fun c u ↦ funext fun i ↦ gftVec_smul (F.ρ i) c u }
  have hinj : Function.Injective lin := fun u v h ↦ by
    have h1 := congrArg (igftVec F) h
    simpa only [lin, LinearMap.coe_mk, AddHom.coe_mk, igftVec_gftVec] using h1
  have hfin : Module.finrank ℂ (G → S → ℂ) =
      Module.finrank ℂ (∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ) := by
    cases nonempty_fintype S
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, Module.finrank_matrix, Fintype.card_prod, Fintype.card_fin]
    calc
      Fintype.card G * Fintype.card S
          = Fintype.card S * ∑ i : F.ι, F.d i ^ 2 := by rw [F.sum_deg_sq, mul_comm]
      _ = ∑ i : F.ι, Fintype.card S * F.d i * F.d i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  LinearEquiv.ofBijective lin
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

@[simp, grind =] theorem gftVecEquiv_apply {G : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (S : Type*) [Finite S] (u : G → S → ℂ) (i : F.ι) :
    gftVecEquiv F S u i = gftVec (F.ρ i) u := rfl

/-- Right inverse property `gftVec (F.ρ i) (igftVec F uHat) = uHat i`. -/
@[simp, grind =] theorem gftVec_igftVec {G S : Type*} [Group G] [Fintype G] [Finite S]
    (F : CompleteIrrepFamily G)
    (uHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (Fin (F.d i)) ℂ) (i : F.ι) :
    gftVec (F.ρ i) (igftVec F uHat) = uHat i := by
  obtain ⟨u, rfl⟩ := (gftVecEquiv F S).surjective uHat
  change gftVec (F.ρ i) (igftVec F (fun i' ↦ gftVec (F.ρ i') u)) = gftVec (F.ρ i) u
  rw [igftVec_gftVec]

/-- Inverse generalized Fourier transform `igftKernel F AHat : G → Matrix S S ℂ` for matrix-valued
Fourier blocks `AHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ`. -/
noncomputable def igftKernel {G S : Type*} [Group G] [Fintype G] (F : CompleteIrrepFamily G)
    (AHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ) (g : G) : Matrix S S ℂ :=
  Matrix.of fun s s' ↦ igftScalar F (fun i ↦ Matrix.of fun a b ↦ AHat i (s, a) (s', b)) g

theorem igftKernel_def {G S : Type*} [Group G] [Fintype G] (F : CompleteIrrepFamily G)
    (AHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ) (g : G) :
    igftKernel F AHat g =
      Matrix.of fun s s' ↦ igftScalar F (fun i ↦ Matrix.of fun a b ↦ AHat i (s, a) (s', b)) g :=
  rfl

/-- Left inverse property `igftKernel F (fun i ↦ gftKernel (F.ρ i) A) = A`. -/
theorem igftKernel_gftKernel {G S : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (A : G → Matrix S S ℂ) :
    igftKernel F (fun i ↦ gftKernel (F.ρ i) A) = A := by
  ext g s s'
  exact congrFun (igftScalar_gftScalar F (fun h ↦ A h s s')) g

/-- `ℂ`-linear isomorphism between convolution kernels `G → Matrix S S ℂ` and families of
Fourier-transformed block matrices `∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ`. -/
noncomputable def gftKernelEquiv {G : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (S : Type*) [Finite S] :
    (G → Matrix S S ℂ) ≃ₗ[ℂ] (∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ) :=
  let lin : (G → Matrix S S ℂ) →ₗ[ℂ]
      (∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ) :=
    { toFun := fun A i ↦ gftKernel (F.ρ i) A
      map_add' := fun A B ↦ funext fun i ↦ gftKernel_add (F.ρ i) A B
      map_smul' := fun c A ↦ funext fun i ↦ gftKernel_smul (F.ρ i) c A }
  have hinj : Function.Injective lin := fun A B h ↦ by
    have h1 := congrArg (igftKernel F) h
    simpa only [lin, LinearMap.coe_mk, AddHom.coe_mk, igftKernel_gftKernel] using h1
  have hfin : Module.finrank ℂ (G → Matrix S S ℂ) =
      Module.finrank ℂ (∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ) := by
    cases nonempty_fintype S
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    calc
      Fintype.card G * (Fintype.card S * Fintype.card S)
          = (Fintype.card S * Fintype.card S) * ∑ i : F.ι, F.d i ^ 2 := by
            rw [F.sum_deg_sq, mul_comm]
      _ = ∑ i : F.ι, Fintype.card S * F.d i * (Fintype.card S * F.d i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  LinearEquiv.ofBijective lin
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

@[simp, grind =] theorem gftKernelEquiv_apply {G : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (S : Type*) [Finite S] (A : G → Matrix S S ℂ) (i : F.ι) :
    gftKernelEquiv F S A i = gftKernel (F.ρ i) A := rfl

/-- Right inverse property `gftKernel (F.ρ i) (igftKernel F AHat) = AHat i`. -/
@[simp, grind =] theorem gftKernel_igftKernel {G S : Type*} [Group G] [Fintype G] [Finite S]
    (F : CompleteIrrepFamily G)
    (AHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ) (i : F.ι) :
    gftKernel (F.ρ i) (igftKernel F AHat) = AHat i := by
  obtain ⟨A, rfl⟩ := (gftKernelEquiv F S).surjective AHat
  change gftKernel (F.ρ i) (igftKernel F (fun i' ↦ gftKernel (F.ρ i') A)) = gftKernel (F.ρ i) A
  rw [igftKernel_gftKernel]

end VectorAndKernelGFTIso

/-! ### 2. Eigenvalues and eigenvectors of group convolutions (`\label{thr:eigenvalues}`) -/

section ConvolutionSpectralDecomposition

/-- Bundled `ℂ`-linear convolution operator `u ↦ convKernelAct A u` on `G → S → ℂ`. -/
def convKernelActLinearMap {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (A : G → Matrix S S ℂ) : (G → S → ℂ) →ₗ[ℂ] (G → S → ℂ) where
  toFun u := convKernelAct A u
  map_add' u v := by
    ext g s
    simp [convKernelAct_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext g s
    simp [convKernelAct_apply, Matrix.mulVec_smul, Finset.mul_sum]

@[simp, grind =] theorem convKernelActLinearMap_apply {G S : Type*} [Group G] [Fintype G]
    [Fintype S] (A : G → Matrix S S ℂ) (u : G → S → ℂ) :
    convKernelActLinearMap A u = convKernelAct A u := rfl

/-- Zero-padded Fourier-space matrix placing `ξ : S × Fin (F.d i) → ℂ` in column `j` of block `i`
and zero everywhere else. -/
noncomputable def fourierPadMat {G S : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (i : F.ι) (j : Fin (F.d i))
    (ξ : S × Fin (F.d i) → ℂ) (i' : F.ι) : Matrix (S × Fin (F.d i')) (Fin (F.d i')) ℂ := by
  classical
  exact if h : i' = i then
    Matrix.of fun p l ↦ if l = h ▸ j then (h ▸ ξ) p else 0
  else 0

@[simp] theorem fourierPadMat_self {G S : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (i : F.ι) (j : Fin (F.d i)) (ξ : S × Fin (F.d i) → ℂ) :
    fourierPadMat F i j ξ i = Matrix.of fun p l ↦ if l = j then ξ p else 0 := by
  simp [fourierPadMat]

theorem fourierPadMat_of_ne {G S : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) {i i' : F.ι} (hne : i' ≠ i) (j : Fin (F.d i))
    (ξ : S × Fin (F.d i) → ℂ) :
    fourierPadMat F i j ξ i' = 0 := by
  simp [fourierPadMat, hne]

/-- Physical-space signal `fourierPadVec F i j ξ : G → S → ℂ` obtained by inverse GFT from the
zero-padded Fourier matrix `fourierPadMat F i j ξ`. -/
noncomputable def fourierPadVec {G S : Type*} [Group G] [Fintype G]
    (F : CompleteIrrepFamily G) (i : F.ι) (j : Fin (F.d i))
    (ξ : S × Fin (F.d i) → ℂ) : G → S → ℂ :=
  igftVec F (fourierPadMat F i j ξ)

@[simp, grind =] theorem gftVec_fourierPadVec {G S : Type*} [Group G] [Fintype G] [Finite S]
    (F : CompleteIrrepFamily G) (i : F.ι) (j : Fin (F.d i))
    (ξ : S × Fin (F.d i) → ℂ) (i' : F.ι) :
    gftVec (F.ρ i') (fourierPadVec F i j ξ) = fourierPadMat F i j ξ i' :=
  gftVec_igftVec F (fourierPadMat F i j ξ) i'

/-- Eigenvector lifting (`\label{sec:convolutions-and-fourier-transform}`): if
`gftKernel (F.ρ i) A *ᵥ ξ = μ • ξ`, then `v := fourierPadVec F i j ξ` satisfies
`convKernelAct A v = μ • v` for every column index `j : Fin (F.d i)`. -/
theorem convKernelAct_fourierPadVec {G S : Type*} [Group G] [Fintype G] [Fintype S]
    (F : CompleteIrrepFamily G) (A : G → Matrix S S ℂ)
    (i : F.ι) (j : Fin (F.d i)) {ξ : S × Fin (F.d i) → ℂ} {μ : ℂ}
    (hξ : gftKernel (F.ρ i) A *ᵥ ξ = μ • ξ) :
    convKernelAct A (fourierPadVec F i j ξ) = μ • fourierPadVec F i j ξ := by
  classical
  apply (gftVecEquiv F S).injective
  ext i' p l
  simp only [gftVecEquiv_apply, gftVec_convKernelAct, gftVec_smul, gftVec_fourierPadVec]
  by_cases hi : i' = i
  · subst hi
    simp only [fourierPadMat_self, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs with hl
    · exact congrFun hξ p
    · simp
  · simp [fourierPadMat_of_ne F hi]

/-- For any nonzero eigenvector `ξ ≠ 0` of `gftKernel (F.ρ i) A`, the `F.d i` lifted vectors
`j ↦ fourierPadVec F i j ξ` (`j : Fin (F.d i)`) are `ℂ`-linearly independent. -/
theorem linearIndependent_fourierPadVec {G S : Type*} [Group G] [Fintype G] [Finite S]
    (F : CompleteIrrepFamily G) (i : F.ι)
    {ξ : S × Fin (F.d i) → ℂ} (hξ : ξ ≠ 0) :
    LinearIndependent ℂ (fun j : Fin (F.d i) ↦ fourierPadVec F i j ξ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcol : gftVec (F.ρ i) (∑ k : Fin (F.d i), c k • fourierPadVec F i k ξ) = 0 := by
    rw [hc, gftVec_zero]
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hξ
  have hentry := congrFun (congrFun hcol p) j
  have hlin : gftVec (F.ρ i) (∑ k : Fin (F.d i), c k • fourierPadVec F i k ξ) =
      ∑ k : Fin (F.d i), c k • fourierPadMat F i k ξ i := by
    change gftVecEquiv F S (∑ k : Fin (F.d i), c k • fourierPadVec F i k ξ) i = _
    rw [map_sum]
    simp [gftVecEquiv_apply, gftVec_fourierPadVec]
  rw [hlin, Matrix.sum_apply] at hentry
  simp only [fourierPadMat_self, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at hentry
  exact (mul_eq_zero.mp hentry).resolve_right hp

/-- `ℂ`-linear isomorphism between the `μ`-eigenspace of `convKernelActLinearMap A` and the
product across `i : F.ι` of `F.d i` copies of the `μ`-eigenspace of
`Matrix.toLin' (gftKernel (F.ρ i) A)`. -/
noncomputable def eigenspaceConvEquiv {G S : Type*} [Group G] [Fintype G] [Fintype S]
    [DecidableEq S] (F : CompleteIrrepFamily G) (A : G → Matrix S S ℂ) (μ : ℂ) :
    Module.End.eigenspace (convKernelActLinearMap A) μ ≃ₗ[ℂ]
      ∀ i : F.ι, Fin (F.d i) → Module.End.eigenspace (Matrix.toLin' (gftKernel (F.ρ i) A)) μ where
  toFun u i j :=
    ⟨fun p ↦ gftVec (F.ρ i) u.1 p j, by
      rw [Module.End.mem_eigenspace_iff]
      have hu := Module.End.mem_eigenspace_iff.mp u.2
      have hg := congrArg (gftVec (F.ρ i)) hu
      rw [convKernelActLinearMap_apply, gftVec_convKernelAct, gftVec_smul] at hg
      ext p
      have hp := congrFun (congrFun hg p) j
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hp⟩
  invFun w :=
    ⟨igftVec F (fun i ↦ Matrix.of fun p j ↦ (w i j).1 p), by
      rw [Module.End.mem_eigenspace_iff]
      apply (gftVecEquiv F S).injective
      ext i p j
      simp only [gftVecEquiv_apply, convKernelActLinearMap_apply, gftVec_convKernelAct,
        gftVec_smul, gftVec_igftVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hw := Module.End.mem_eigenspace_iff.mp (w i j).2
      have hwp := congrFun hw p
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hwp⟩
  map_add' u v := by
    ext i j p
    exact congrFun (congrFun (gftVec_add (F.ρ i) u.1 v.1) p) j
  map_smul' c u := by
    ext i j p
    exact congrFun (congrFun (gftVec_smul (F.ρ i) c u.1) p) j
  left_inv u := by
    apply Subtype.ext
    have heq : (fun i ↦ Matrix.of fun p j ↦ gftVec (F.ρ i) u.1 p j) =
        fun i ↦ gftVec (F.ρ i) u.1 := by
      ext i p j
      rfl
    simp only [heq, igftVec_gftVec]
  right_inv w := by
    ext i j p
    simp only [gftVec_igftVec, Matrix.of_apply]

/-- Exact geometric-multiplicity decomposition (`\label{thr:eigenvalues}`): the dimension of the
`μ`-eigenspace of `u ↦ A * u` equals `∑ i, d_i * dim ker(Â(ρ_i) - μ I)`. -/
theorem finrank_eigenspace_convKernelAct_eq_sum {G S : Type*} [Group G] [Fintype G] [Fintype S]
    [DecidableEq S] (F : CompleteIrrepFamily G) (A : G → Matrix S S ℂ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (convKernelActLinearMap A) μ) =
      ∑ i : F.ι, F.d i *
        Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (gftKernel (F.ρ i) A)) μ) := by
  rw [(eigenspaceConvEquiv F A μ).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Proposition 1(1) (`\label{thr:eigenvalues}`, Åhlander and Munthe-Kaas, 2006, Proposition 2)**:
`μ` is an eigenvalue of `u ↦ convKernelAct A u` if and only if there exists `i : F.ι` such that
`μ` is an eigenvalue of `gftKernel (F.ρ i) A`. -/
theorem hasEigenvalue_convKernelAct_iff {G S : Type*} [Group G] [Fintype G] [Fintype S]
    [DecidableEq S] (F : CompleteIrrepFamily G) (A : G → Matrix S S ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (convKernelActLinearMap A) μ ↔
      ∃ i : F.ι, Module.End.HasEigenvalue (Matrix.toLin' (gftKernel (F.ρ i) A)) μ := by
  rw [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℂ),
    finrank_eigenspace_convKernelAct_eq_sum F A μ, Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, _, hpos⟩
    refine ⟨i, Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff (R := ℂ).mp ?_)⟩
    exact Nat.pos_of_mul_pos_left hpos
  · rintro ⟨i, hμ⟩
    have hd : 0 < F.d i := by
      simpa [Module.finrank_fin_fun] using (F.isIrreducible i).finrank_pos
    have hpos :
        0 < Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (gftKernel (F.ρ i) A)) μ) :=
      Module.finrank_pos_iff (R := ℂ).mpr (Submodule.nontrivial_iff_ne_bot.mpr hμ)
    exact ⟨i, Finset.mem_univ i, Nat.mul_pos hd hpos⟩

/-- **Proposition 1(2) (`\label{thr:eigenvalues}`, Åhlander and Munthe-Kaas, 2006, Proposition 2)**:
if `μ` is an eigenvalue of `gftKernel (F.ρ i) A` for some `i : F.ι`, then the geometric
multiplicity of `μ` as an eigenvalue of `u ↦ convKernelAct A u` is at least `F.d i` (`d_ρ`). -/
theorem finrank_eigenspace_convKernelAct_ge_deg {G S : Type*} [Group G] [Fintype G] [Fintype S]
    [DecidableEq S] (F : CompleteIrrepFamily G) (A : G → Matrix S S ℂ) (i : F.ι) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (gftKernel (F.ρ i) A)) μ) :
    F.d i ≤ Module.finrank ℂ (Module.End.eigenspace (convKernelActLinearMap A) μ) := by
  have hpos :
      0 < Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (gftKernel (F.ρ i) A)) μ) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hμ)
  have hle_sum :
      F.d i * Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (gftKernel (F.ρ i) A)) μ) ≤
        ∑ i' : F.ι, F.d i' *
          Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (gftKernel (F.ρ i') A)) μ) :=
    Finset.single_le_sum
      (f := fun i' ↦ F.d i' *
        Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (gftKernel (F.ρ i') A)) μ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [finrank_eigenspace_convKernelAct_eq_sum F A μ]
  exact (Nat.le_mul_of_pos_right (F.d i) hpos).trans hle_sum

end ConvolutionSpectralDecomposition

/-! ### 3. Symmetric spring system: Fourier transform and eight closed-form eigenvalues -/

section SpringSystemFourierExample

/-- Sign factor `(-1)^{j \cdot g} ∈ {-1, 1}` for 1D characters of `Multiplicative (ZMod 2)`. -/
def zmod2Sign (j : ZMod 2) (g : Multiplicative (ZMod 2)) : ℤ :=
  if j.val = 1 ∧ g.toAdd.val = 1 then -1 else 1

private lemma zmod2Sign_one (j : ZMod 2) : zmod2Sign j 1 = 1 := by revert j; decide

private lemma zmod2Sign_mul (j : ZMod 2) (g h : Multiplicative (ZMod 2)) :
    zmod2Sign j (g * h) = zmod2Sign j g * zmod2Sign j h := by revert j g h; decide

private lemma zmod2Sign_zero (g : Multiplicative (ZMod 2)) : zmod2Sign 0 g = 1 := by
  revert g; decide

private lemma zmod2Sign_one_one : zmod2Sign 1 (1 : Multiplicative (ZMod 2)) = 1 := by decide

private lemma zmod2Sign_one_ofAdd_one :
    zmod2Sign 1 (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by decide

private lemma zmod2Sign_ne_of_ne {j k : ZMod 2} (hjk : j ≠ k) :
    zmod2Sign j (Multiplicative.ofAdd 1) ≠ zmod2Sign k (Multiplicative.ofAdd 1) := by
  revert j k; decide

/-- Irreducible 1D complex characters `ρ_0, ρ_1` of `Multiplicative (ZMod 2)` (`j : ZMod 2`). -/
def zmod2Irrep (j : ZMod 2) :
    Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.of fun _ _ ↦ (zmod2Sign j g : ℂ)
  map_one' := by
    ext i k; fin_cases i; fin_cases k
    simp [zmod2Sign_one]
  map_mul' g h := by
    ext i k; fin_cases i; fin_cases k
    simp [Matrix.mul_apply, zmod2Sign_mul]

@[simp, grind =] theorem zmod2Irrep_zero_apply (g : Multiplicative (ZMod 2)) (i k : Fin 1) :
    zmod2Irrep 0 g i k = 1 := by fin_cases i; fin_cases k; simp [zmod2Irrep, zmod2Sign_zero]

@[simp, grind =] theorem zmod2Irrep_one_one (i k : Fin 1) :
    zmod2Irrep 1 (1 : Multiplicative (ZMod 2)) i k = 1 := by
  fin_cases i; fin_cases k; simp [zmod2Irrep, zmod2Sign_one_one]

@[simp, grind =] theorem zmod2Irrep_one_ofAdd_one (i k : Fin 1) :
    zmod2Irrep 1 (Multiplicative.ofAdd (1 : ZMod 2)) i k = -1 := by
  fin_cases i; fin_cases k; simp [zmod2Irrep, zmod2Sign_one_ofAdd_one]

private lemma zmod2_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide

private lemma univ_zmod2 :
    (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
  ext g; simp [zmod2_cases g]

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M) :
    ∑ g : Multiplicative (ZMod 2), f g = f 1 + f (Multiplicative.ofAdd 1) := by
  rw [univ_zmod2, Finset.sum_pair (by decide)]

/-- Complete unitary irreducible family `{ρ_0, ρ_1}` for `Multiplicative (ZMod 2)`. -/
noncomputable def zmod2CompleteIrrepFamily : CompleteIrrepFamily (Multiplicative (ZMod 2)) where
  ι := ZMod 2
  d _ := 1
  ρ := zmod2Irrep
  isIrreducible j := Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun ℂ)
  pairwise_inequiv := by
    intro j k hjk
    refine ⟨fun e ↦ ?_⟩
    have hc := congrFun (Representation.char_iso e) (Multiplicative.ofAdd (1 : ZMod 2))
    let b1 := Pi.basisFun ℂ (Fin 1)
    unfold Representation.character at hc
    rw [LinearMap.trace_eq_matrix_trace ℂ b1, LinearMap.trace_eq_matrix_trace ℂ b1,
      toMatrix_toLinRep, toMatrix_toLinRep] at hc
    simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, zmod2Irrep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
      Int.cast_inj] at hc
    exact zmod2Sign_ne_of_ne hjk hc
  sum_deg_sq := by decide

@[simp] theorem zmod2CompleteIrrepFamily_ι :
    zmod2CompleteIrrepFamily.ι = ZMod 2 := rfl

@[simp] theorem zmod2CompleteIrrepFamily_d (j : ZMod 2) :
    zmod2CompleteIrrepFamily.d j = 1 := rfl

@[simp] theorem zmod2CompleteIrrepFamily_ρ (j : ZMod 2) :
    zmod2CompleteIrrepFamily.ρ j = zmod2Irrep j := rfl

/-- Unitarity of `zmod2CompleteIrrepFamily`. -/
theorem isUnitary_zmod2CompleteIrrepFamily : zmod2CompleteIrrepFamily.IsUnitary := by
  intro j g
  change (zmod2Irrep j g)ᴴ * zmod2Irrep j g = 1
  ext i k; fin_cases i; fin_cases k
  have hsq : zmod2Sign j g * zmod2Sign j g = 1 := by revert j g; decide
  have hcast : ((zmod2Sign j g : ℂ) * (zmod2Sign j g : ℂ)) = 1 := by
    exact_mod_cast hsq
  simpa [zmod2Irrep, Matrix.mul_apply, Matrix.conjTranspose_apply] using hcast

/-- For `ρ_0`, `gftVec (zmod2Irrep 0) u (s, 0) 0 = u 1 s + u a s`. -/
theorem gftVec_zmod2Irrep_zero {S : Type*} (u : Multiplicative (ZMod 2) → S → ℂ) (s : S) :
    gftVec (zmod2Irrep 0) u (s, 0) 0 = u 1 s + u (Multiplicative.ofAdd 1) s := by
  simp [gftVec_apply, gftScalar_apply, sum_zmod2]

/-- For `ρ_1`, `gftVec (zmod2Irrep 1) u (s, 0) 0 = u 1 s - u a s`. -/
theorem gftVec_zmod2Irrep_one {S : Type*} (u : Multiplicative (ZMod 2) → S → ℂ) (s : S) :
    gftVec (zmod2Irrep 1) u (s, 0) 0 = u 1 s - u (Multiplicative.ofAdd 1) s := by
  simp [gftVec_apply, gftScalar_apply, sum_zmod2, sub_eq_add_neg]

/-- Complexified `4 × 4` Fourier block `Â(ρ_0)` of the symmetric spring system. -/
noncomputable def springFourierKernelZero (k m : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 | 1, 3 => 1
    | 2, 0 => -2 * k / m
    | 2, 1 | 3, 0 => k / m
    | 3, 1 => -k / m
    | _, _ => 0

/-- Complexified `4 × 4` Fourier block `Â(ρ_1)` of the symmetric spring system. -/
noncomputable def springFourierKernelOne (k m : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 | 1, 3 => 1
    | 2, 0 => -2 * k / m
    | 2, 1 | 3, 0 => k / m
    | 3, 1 => -3 * k / m
    | _, _ => 0

/-- Complexified `4 × 4` convolution kernel of the symmetric spring system over
`Multiplicative (ZMod 2)`. -/
noncomputable def springKernelℂ (k m : ℂ) :
    Multiplicative (ZMod 2) → Matrix (Fin 4) (Fin 4) ℂ :=
  fun g ↦ if g = 1 then
    Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 2 | 1, 3 => 1 | 2, 0 | 3, 1 => -2 * k / m | 2, 1 | 3, 0 => k / m | _, _ => 0
  else
    Matrix.of fun i j ↦ match i.val, j.val with | 3, 1 => k / m | _, _ => 0

/-- At `ρ_0`, `gftKernel (zmod2Irrep 0) (springKernelℂ k m)` matches
`springFourierKernelZero k m`. -/
theorem gftKernel_springKernelℂ_zero (k m : ℂ) (i j : Fin 4) :
    gftKernel (zmod2Irrep 0) (springKernelℂ k m) (i, 0) (j, 0) =
      springFourierKernelZero k m i j := by
  simp only [gftKernel_apply, gftScalar_apply, sum_zmod2, zmod2Irrep_zero_apply, mul_one,
    springKernelℂ]
  fin_cases i <;> fin_cases j <;> simp [springFourierKernelZero]; ring

/-- At `ρ_1`, `gftKernel (zmod2Irrep 1) (springKernelℂ k m)` matches
`springFourierKernelOne k m`. -/
theorem gftKernel_springKernelℂ_one (k m : ℂ) (i j : Fin 4) :
    gftKernel (zmod2Irrep 1) (springKernelℂ k m) (i, 0) (j, 0) =
      springFourierKernelOne k m i j := by
  simp only [gftKernel_apply, gftScalar_apply, sum_zmod2, zmod2Irrep_one_one,
    zmod2Irrep_one_ofAdd_one, mul_one, mul_neg, springKernelℂ]
  fin_cases i <;> fin_cases j <;> simp [springFourierKernelOne]; ring

/-- Characteristic polynomial `det(μ I - Â(ρ_0)) = μ⁴ + 3(k/m)μ² + (k/m)²`. -/
theorem det_sub_springFourierKernelZero_eq (k m μ : ℂ) :
    (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - springFourierKernelZero k m).det =
      μ ^ 4 + 3 * (k / m) * μ ^ 2 + (k / m) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, springFourierKernelZero, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  norm_num
  ring

/-- Characteristic polynomial `det(μ I - Â(ρ_1)) = μ⁴ + 5(k/m)μ² + 5(k/m)²`. -/
theorem det_sub_springFourierKernelOne_eq (k m μ : ℂ) :
    (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - springFourierKernelOne k m).det =
      μ ^ 4 + 5 * (k / m) * μ ^ 2 + 5 * (k / m) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, springFourierKernelOne, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  norm_num
  ring

/-- All four purely imaginary closed-form eigenvalues `± i √(k/(2m)) √(3 + √5)` and
`± i √(k/(2m)) √(3 - √5)` (where `√(-3 + √5) = i √(3 - √5)` since `√5 < 3`) of `Â(ρ_0)` are
roots of `det(μ I - Â(ρ_0)) = 0` whenever `0 < k` and `0 < m`. -/
theorem springFourierKernelZero_eigenvalues_det_eq_zero {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    let r : ℂ := Real.sqrt (k / (2 * m))
    let a : ℂ := Real.sqrt (3 + Real.sqrt 5)
    let b : ℂ := Real.sqrt (3 - Real.sqrt 5)
    (∀ s : ℂ, s ^ 2 = 1 →
      (s * Complex.I * r * a) ^ 4 + 3 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * a) ^ 2 +
        ((k : ℂ) / (m : ℂ)) ^ 2 = 0) ∧
    (∀ s : ℂ, s ^ 2 = 1 →
      (s * Complex.I * r * b) ^ 4 + 3 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * b) ^ 2 +
        ((k : ℂ) / (m : ℂ)) ^ 2 = 0) := by
  intro r a b
  have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))
    push_cast at h
    exact h
  have hr : r ^ 2 = (k : ℂ) / (2 * (m : ℂ)) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by positivity : 0 ≤ k / (2 * m)))
    push_cast at h
    exact h
  have ha : a ^ 2 = 3 + (Real.sqrt 5 : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by positivity : 0 ≤ 3 + Real.sqrt 5))
    push_cast at h
    exact h
  have hb : b ^ 2 = 3 - (Real.sqrt 5 : ℂ) := by
    have hlt3 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ 3 - Real.sqrt 5))
    push_cast at h
    exact h
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hμ2 : (s * Complex.I * r * a) ^ 2 = -(r ^ 2 * a ^ 2) := by
      calc
        (s * Complex.I * r * a) ^ 2 = s ^ 2 * Complex.I ^ 2 * r ^ 2 * a ^ 2 := by ring
        _ = 1 * (-1) * r ^ 2 * a ^ 2 := by rw [hs, Complex.I_sq]
        _ = -(r ^ 2 * a ^ 2) := by ring
    calc
      (s * Complex.I * r * a) ^ 4 + 3 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * a) ^ 2 +
          ((k : ℂ) / (m : ℂ)) ^ 2
        = ((s * Complex.I * r * a) ^ 2) ^ 2 +
            3 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * a) ^ 2 +
            ((k : ℂ) / (m : ℂ)) ^ 2 := by ring
      _ = (-(r ^ 2 * a ^ 2)) ^ 2 + 3 * ((k : ℂ) / (m : ℂ)) * (-(r ^ 2 * a ^ 2)) +
            ((k : ℂ) / (m : ℂ)) ^ 2 := by rw [hμ2]
      _ = 0 := by rw [hr, ha]; linear_combination ((k : ℂ) / (m : ℂ)) ^ 2 / 4 * h5
  · have hμ2 : (s * Complex.I * r * b) ^ 2 = -(r ^ 2 * b ^ 2) := by
      calc
        (s * Complex.I * r * b) ^ 2 = s ^ 2 * Complex.I ^ 2 * r ^ 2 * b ^ 2 := by ring
        _ = 1 * (-1) * r ^ 2 * b ^ 2 := by rw [hs, Complex.I_sq]
        _ = -(r ^ 2 * b ^ 2) := by ring
    calc
      (s * Complex.I * r * b) ^ 4 + 3 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * b) ^ 2 +
          ((k : ℂ) / (m : ℂ)) ^ 2
        = ((s * Complex.I * r * b) ^ 2) ^ 2 +
            3 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * b) ^ 2 +
            ((k : ℂ) / (m : ℂ)) ^ 2 := by ring
      _ = (-(r ^ 2 * b ^ 2)) ^ 2 + 3 * ((k : ℂ) / (m : ℂ)) * (-(r ^ 2 * b ^ 2)) +
            ((k : ℂ) / (m : ℂ)) ^ 2 := by rw [hμ2]
      _ = 0 := by rw [hr, hb]; linear_combination ((k : ℂ) / (m : ℂ)) ^ 2 / 4 * h5

/-- All four purely imaginary closed-form eigenvalues `± i √(k/(2m)) √(5 + √5)` and
`± i √(k/(2m)) √(5 - √5)` (where `√(-5 + √5) = i √(5 - √5)` since `√5 < 5`) of `Â(ρ_1)` are
roots of `det(μ I - Â(ρ_1)) = 0` whenever `0 < k` and `0 < m`. -/
theorem springFourierKernelOne_eigenvalues_det_eq_zero {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    let r : ℂ := Real.sqrt (k / (2 * m))
    let a : ℂ := Real.sqrt (5 + Real.sqrt 5)
    let b : ℂ := Real.sqrt (5 - Real.sqrt 5)
    (∀ s : ℂ, s ^ 2 = 1 →
      (s * Complex.I * r * a) ^ 4 + 5 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * a) ^ 2 +
        5 * ((k : ℂ) / (m : ℂ)) ^ 2 = 0) ∧
    (∀ s : ℂ, s ^ 2 = 1 →
      (s * Complex.I * r * b) ^ 4 + 5 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * b) ^ 2 +
        5 * ((k : ℂ) / (m : ℂ)) ^ 2 = 0) := by
  intro r a b
  have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))
    push_cast at h
    exact h
  have hr : r ^ 2 = (k : ℂ) / (2 * (m : ℂ)) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by positivity : 0 ≤ k / (2 * m)))
    push_cast at h
    exact h
  have ha : a ^ 2 = 5 + (Real.sqrt 5 : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by positivity : 0 ≤ 5 + Real.sqrt 5))
    push_cast at h
    exact h
  have hb : b ^ 2 = 5 - (Real.sqrt 5 : ℂ) := by
    have hlt5 : Real.sqrt 5 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ 5 - Real.sqrt 5))
    push_cast at h
    exact h
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hμ2 : (s * Complex.I * r * a) ^ 2 = -(r ^ 2 * a ^ 2) := by
      calc
        (s * Complex.I * r * a) ^ 2 = s ^ 2 * Complex.I ^ 2 * r ^ 2 * a ^ 2 := by ring
        _ = 1 * (-1) * r ^ 2 * a ^ 2 := by rw [hs, Complex.I_sq]
        _ = -(r ^ 2 * a ^ 2) := by ring
    calc
      (s * Complex.I * r * a) ^ 4 + 5 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * a) ^ 2 +
          5 * ((k : ℂ) / (m : ℂ)) ^ 2
        = ((s * Complex.I * r * a) ^ 2) ^ 2 +
            5 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * a) ^ 2 +
            5 * ((k : ℂ) / (m : ℂ)) ^ 2 := by ring
      _ = (-(r ^ 2 * a ^ 2)) ^ 2 + 5 * ((k : ℂ) / (m : ℂ)) * (-(r ^ 2 * a ^ 2)) +
            5 * ((k : ℂ) / (m : ℂ)) ^ 2 := by rw [hμ2]
      _ = 0 := by rw [hr, ha]; linear_combination ((k : ℂ) / (m : ℂ)) ^ 2 / 4 * h5
  · have hμ2 : (s * Complex.I * r * b) ^ 2 = -(r ^ 2 * b ^ 2) := by
      calc
        (s * Complex.I * r * b) ^ 2 = s ^ 2 * Complex.I ^ 2 * r ^ 2 * b ^ 2 := by ring
        _ = 1 * (-1) * r ^ 2 * b ^ 2 := by rw [hs, Complex.I_sq]
        _ = -(r ^ 2 * b ^ 2) := by ring
    calc
      (s * Complex.I * r * b) ^ 4 + 5 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * b) ^ 2 +
          5 * ((k : ℂ) / (m : ℂ)) ^ 2
        = ((s * Complex.I * r * b) ^ 2) ^ 2 +
            5 * ((k : ℂ) / (m : ℂ)) * (s * Complex.I * r * b) ^ 2 +
            5 * ((k : ℂ) / (m : ℂ)) ^ 2 := by ring
      _ = (-(r ^ 2 * b ^ 2)) ^ 2 + 5 * ((k : ℂ) / (m : ℂ)) * (-(r ^ 2 * b ^ 2)) +
            5 * ((k : ℂ) / (m : ℂ)) ^ 2 := by rw [hμ2]
      _ = 0 := by rw [hr, hb]; linear_combination ((k : ℂ) / (m : ℂ)) ^ 2 / 4 * h5

end SpringSystemFourierExample

/-! ### 4. Fourier-space EDMD training (`\eqref{eq:convolution-separated-optimization-problem}`) -/

section FourierEDMDTraining

/-- Group-convolutional least-squares loss `𝔼_{y ~ P}[‖A * u(y) - u⁺(y)‖²]`. -/
noncomputable def convKernelLoss {G Y S : Type*} [Group G] [Fintype G] [Fintype S]
    [MeasurableSpace Y] (P : MeasureTheory.Measure Y)
    (u uPlus : Y → G → S → ℂ) (A : G → Matrix S S ℂ) : ℝ :=
  ∫ y, (∑ g : G, ∑ s : S, ‖convKernelAct A (u y) g s - uPlus y g s‖ ^ 2) ∂P

theorem convKernelLoss_def {G Y S : Type*} [Group G] [Fintype G] [Fintype S]
    [MeasurableSpace Y] (P : MeasureTheory.Measure Y)
    (u uPlus : Y → G → S → ℂ) (A : G → Matrix S S ℂ) :
    convKernelLoss P u uPlus A =
      ∫ y, (∑ g : G, ∑ s : S, ‖convKernelAct A (u y) g s - uPlus y g s‖ ^ 2) ∂P := rfl

/-- Representation-block Frobenius least-squares loss `𝔼_{y ~ P}[‖B û(ρ) - û⁺(ρ)‖_F²]`
(`\eqref{eq:convolution-separated-optimization-problem}`). -/
noncomputable def fourierBlockLoss {G Y S : Type*} [Monoid G] [Fintype G] [Fintype S]
    [MeasurableSpace Y] {d : ℕ} (P : MeasureTheory.Measure Y)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u uPlus : Y → G → S → ℂ)
    (B : Matrix (S × Fin d) (S × Fin d) ℂ) : ℝ :=
  ∫ y, frobeniusNormSq (B * gftVec ρ (u y) - gftVec ρ (uPlus y)) ∂P

theorem fourierBlockLoss_def {G Y S : Type*} [Monoid G] [Fintype G] [Fintype S]
    [MeasurableSpace Y] {d : ℕ} (P : MeasureTheory.Measure Y)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u uPlus : Y → G → S → ℂ)
    (B : Matrix (S × Fin d) (S × Fin d) ℂ) :
    fourierBlockLoss P ρ u uPlus B =
      ∫ y, frobeniusNormSq (B * gftVec ρ (u y) - gftVec ρ (uPlus y)) ∂P := rfl

theorem fourierBlockLoss_nonneg {G Y S : Type*} [Monoid G] [Fintype G] [Fintype S]
    [MeasurableSpace Y] {d : ℕ} (P : MeasureTheory.Measure Y)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (u uPlus : Y → G → S → ℂ)
    (B : Matrix (S × Fin d) (S × Fin d) ℂ) :
    0 ≤ fourierBlockLoss P ρ u uPlus B :=
  MeasureTheory.integral_nonneg fun _ ↦ frobeniusNormSq_nonneg _

/-- **Plancherel-Convolution Loss Decomposition (`\label{sec:equivariance-edmd}`)**:
for any unitary complete irreducible family `F`, the group-convolutional loss splits into the
weighted sum of independent representation-block Frobenius losses in Fourier space. -/
theorem convKernelLoss_eq_fourier {G Y S : Type*} [Group G] [Fintype G] [Fintype S]
    [MeasurableSpace Y] (F : CompleteIrrepFamily G) (hunit : F.IsUnitary)
    (P : MeasureTheory.Measure Y) (u uPlus : Y → G → S → ℂ) (A : G → Matrix S S ℂ)
    (hint : ∀ i : F.ι, MeasureTheory.Integrable
      (fun y ↦ frobeniusNormSq (gftKernel (F.ρ i) A * gftVec (F.ρ i) (u y) -
        gftVec (F.ρ i) (uPlus y))) P) :
    convKernelLoss P u uPlus A = (Fintype.card G : ℝ)⁻¹ *
      ∑ i : F.ι, (F.d i : ℝ) * fourierBlockLoss P (F.ρ i) u uPlus (gftKernel (F.ρ i) A) := by
  have hpt : ∀ y : Y,
      (∑ g : G, ∑ s : S, ‖convKernelAct A (u y) g s - uPlus y g s‖ ^ 2) =
        (Fintype.card G : ℝ)⁻¹ * ∑ i : F.ι, (F.d i : ℝ) *
          frobeniusNormSq (gftKernel (F.ρ i) A * gftVec (F.ρ i) (u y) -
            gftVec (F.ρ i) (uPlus y)) := fun y ↦ by
    have hpl := plancherel_vec F hunit (convKernelAct A (u y) - uPlus y)
    simp only [Pi.sub_apply, gftVec_sub, gftVec_convKernelAct] at hpl
    exact hpl
  rw [convKernelLoss_def]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul (F.d i : ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, fourierBlockLoss_def]

/-- **Block-Decoupled Fourier Optimization
(`\eqref{eq:convolution-separated-optimization-problem}`)**: if `AHat i` minimizes
`fourierBlockLoss P (F.ρ i) u uPlus` independently for every `i : F.ι`, then reconstructing
`A := igftKernel F AHat` globally minimizes `convKernelLoss P u uPlus`. -/
theorem isConvKernelMinimizer_igftKernel {G Y S : Type*} [Group G] [Fintype G] [Fintype S]
    [MeasurableSpace Y] (F : CompleteIrrepFamily G) (hunit : F.IsUnitary)
    (P : MeasureTheory.Measure Y) (u uPlus : Y → G → S → ℂ)
    (AHat : ∀ i : F.ι, Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ)
    (hint : ∀ (A' : G → Matrix S S ℂ) (i : F.ι), MeasureTheory.Integrable
      (fun y ↦ frobeniusNormSq (gftKernel (F.ρ i) A' * gftVec (F.ρ i) (u y) -
        gftVec (F.ρ i) (uPlus y))) P)
    (hmin : ∀ (i : F.ι) (B : Matrix (S × Fin (F.d i)) (S × Fin (F.d i)) ℂ),
      fourierBlockLoss P (F.ρ i) u uPlus (AHat i) ≤
        fourierBlockLoss P (F.ρ i) u uPlus B)
    (A' : G → Matrix S S ℂ) :
    convKernelLoss P u uPlus (igftKernel F AHat) ≤ convKernelLoss P u uPlus A' := by
  rw [convKernelLoss_eq_fourier F hunit P u uPlus (igftKernel F AHat) (hint _),
    convKernelLoss_eq_fourier F hunit P u uPlus A' (hint A')]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [gftKernel_igftKernel]
  exact mul_le_mul_of_nonneg_left (hmin i (gftKernel (F.ρ i) A')) (Nat.cast_nonneg _)

end FourierEDMDTraining

end Papers.arxiv_2411_00905

end
