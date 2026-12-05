/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v1, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03086.Basic
public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.LinearAlgebra.Matrix.Pauli

import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Superoperators, Generalized Choi/GKS Isomorphism Maps, and $N = 2$ Benchmarks

Superoperator Hilbert–Schmidt structure, complete positivity, Choi / GKS /
de Pillis–Jamiołkowski / Paulsen–Shultz–Kye–Han / Frembs–Cavalcanti / open-system maps, and
$N = 2$ Pauli and transposition benchmark objects for `GCI_8.tex`
(arXiv:2408.03086).

## Main declarations

- **Superoperator adjoint, Hilbert–Schmidt pairing, and complete positivity**: `superAdjoint`,
  `superHSInner`, `tensorOpRightId`, `IsCompletelyPositive`,
  `isCompletelyPositive_iff_cstarMatrix`.
- **Isomorphism and open-system maps**: `maximallyEntangledVec`, `maximallyEntangledOp`,
  `transposeOp`, `conjOp`, `choiOp`, `choiInvOp`, `choiMatrixOfOp`, `gksFamily`, `gksMatrix`,
  `superOpMatrix`, `gksGammaTensor`, `gksGammaPrinted`, `gksMultTensor`, `dPJOp`, `psOp`,
  `pskhOp`, `fcOpOp`, `fcOp`, `openSystemEvolutionOp`.
- **$N = 2$ benchmark objects**: `transposeMat`, `transposeCounterexampleX`,
  `transposeCounterexamplePhiX`, `pauliONBMat`, `pauliChannelMat`, `stdN2Mat`,
  `transposeMatrixRep`, `pauliGKSTransposeMat`, `dPJTransposeMat`.

## Source correspondence

Cites `GCI_8.tex`:  (`superHSInner`),
 (`transposeCounterexampleX`),  (`transposeCounterexamplePhiX`),
 (`maximallyEntangledVec`),  (`choiOp`),
(`choiInvOp`),  (`choiMatrixOfOp`),  (`gksFamily`),
 (`gksMatrix`),  (`superOpMatrix`),
(`gksGammaTensor`, `gksGammaPrinted`),  (`pauliONBMat`),
 (`pauliChannelMat`),  (`stdN2Mat`),
(`transposeMatrixRep`),  (`pauliGKSTransposeMat`),  (`dPJOp`),
 (`dPJTransposeMat`),  (`psOp`),  (`pskhOp`),
 (`fcOpOp`),  (`fcOp`),  (`gksMultTensor`),
 (`openSystemEvolutionOp`).

## Formalization notes

- Equation  prints $\Gamma^{\delta\gamma\sigma\tau} =
  \mathrm{Tr}(F_\delta F_\sigma^* F_\gamma^* F_\tau)$ instead of
  $\mathrm{Tr}(F_\gamma F_\tau^* F_\delta^* F_\sigma)$; both `gksGammaTensor` (repaired) and
  `gksGammaPrinted` (printed) are provided.
- Equation  omits $L(\cdot)$ on both factors of the codomain; `psOp` uses the
  repaired codomain $(H_1 \to_{\mathbb{C}} H_1) \otimes_{\mathbb{C}} (H_2 \to_{\mathbb{C}} H_2)$.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Kronecker Matrix
  MatrixOrder TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 3. Superoperator Hilbert–Schmidt structure and complete positivity -/

section Superoperators
variable {H H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [FiniteDimensional ℂ H₃]

private lemma hsInner_superAdjoint_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) (X : H₁ →ₗ[ℂ] H₁) (Y : H₂ →ₗ[ℂ] H₂) :
    hsInner X (∑ i, ∑ j, hsInner (ℰ (matrixUnitOp b i j)) Y • matrixUnitOp b i j) =
      hsInner (ℰ X) Y := by
  classical
  have hF : IsHSOrthonormalBasis (fun p : ι × ι ↦ matrixUnitOp b p.1 p.2) :=
    isHSOrthonormalBasis_matrixUnitOp b
  have hX : X = ∑ i, ∑ j, hsInner (matrixUnitOp b i j) X • matrixUnitOp b i j := by
    simpa [Fintype.sum_prod_type] using (hs_sum_repr hF X).symm
  have hLHS :
      hsInner X (∑ i, ∑ j, hsInner (ℰ (matrixUnitOp b i j)) Y • matrixUnitOp b i j) =
        ∑ i, ∑ j, star (hsInner (matrixUnitOp b i j) X) *
          hsInner (ℰ (matrixUnitOp b i j)) Y := by
    conv_lhs => rw [hX]
    simp only [hsInner_sum_left, hsInner_sum_right, hsInner_smul_left, hsInner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro l _ hlj; simp [hlj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by
        by_cases hjl : j = l <;> simp [hjl, b.inner_eq_ite, hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hLHS]; conv_rhs => rw [hX]
  simp only [map_sum, map_smul, hsInner_sum_left, hsInner_smul_left]

/-- Hilbert–Schmidt adjoint $\mathcal{E}^* : L(\mathcal{H}_2) \to L(\mathcal{H}_1)$ of a
superoperator $\mathcal{E} : L(\mathcal{H}_1) \to L(\mathcal{H}_2)$. -/
def superAdjoint :
    ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ⋆[ℂ] ((H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁)) :=
  let sa₁ (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : (H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁) :=
    let b := (exists_orthonormalBasis ℂ H₁).choose_spec.choose
    { toFun Y := ∑ i, ∑ j, hsInner (ℰ (matrixUnitOp b i j)) Y • matrixUnitOp b i j
      map_add' _ _ := by simp only [hsInner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [hsInner_smul_right, RingHom.id_apply, ← smul_smul, Finset.smul_sum] }
  let sa₂ (ℱ : (H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁)) : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂) :=
    let b := (exists_orthonormalBasis ℂ H₂).choose_spec.choose
    { toFun X := ∑ i, ∑ j, hsInner (ℱ (matrixUnitOp b i j)) X • matrixUnitOp b i j
      map_add' _ _ := by simp only [hsInner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [hsInner_smul_right, RingHom.id_apply, ← smul_smul, Finset.smul_sum] }
  { toFun := sa₁
    invFun := sa₂
    map_add' ℰ₁ ℰ₂ := by
      have hsa₁ (ℰ) (X) (Y) : hsInner X (sa₁ ℰ Y) = hsInner (ℰ X) Y :=
        hsInner_superAdjoint_basis _ ℰ X Y
      refine LinearMap.ext fun Y ↦ hsInner_ext_left fun X ↦ ?_
      change hsInner X (sa₁ (ℰ₁ + ℰ₂) Y) = hsInner X (sa₁ ℰ₁ Y + sa₁ ℰ₂ Y)
      rw [hsInner_add_right, hsa₁, hsa₁, hsa₁, LinearMap.add_apply, hsInner_add_left]
    map_smul' c ℰ := by
      have hsa₁ (ℰ) (X) (Y) : hsInner X (sa₁ ℰ Y) = hsInner (ℰ X) Y :=
        hsInner_superAdjoint_basis _ ℰ X Y
      refine LinearMap.ext fun Y ↦ hsInner_ext_left fun X ↦ ?_
      change hsInner X (sa₁ (c • ℰ) Y) = hsInner X (star c • sa₁ ℰ Y)
      rw [hsInner_smul_right, hsa₁, hsa₁, LinearMap.smul_apply, hsInner_smul_left]
    left_inv ℰ := by
      have hsa₁ (ℰ) (X) (Y) : hsInner X (sa₁ ℰ Y) = hsInner (ℰ X) Y :=
        hsInner_superAdjoint_basis _ ℰ X Y
      have hsa₂ (ℱ) (Y) (X) : hsInner Y (sa₂ ℱ X) = hsInner (ℱ Y) X :=
        hsInner_superAdjoint_basis _ ℱ Y X
      refine LinearMap.ext fun X ↦ hsInner_ext_left fun Y ↦ ?_
      change hsInner Y (sa₂ (sa₁ ℰ) X) = hsInner Y (ℰ X)
      rw [hsa₂, ← hsInner_conj_symm, hsa₁, hsInner_conj_symm]
    right_inv ℱ := by
      have hsa₁ (ℰ) (X) (Y) : hsInner X (sa₁ ℰ Y) = hsInner (ℰ X) Y :=
        hsInner_superAdjoint_basis _ ℰ X Y
      have hsa₂ (ℱ) (Y) (X) : hsInner Y (sa₂ ℱ X) = hsInner (ℱ Y) X :=
        hsInner_superAdjoint_basis _ ℱ Y X
      refine LinearMap.ext fun Y ↦ hsInner_ext_left fun X ↦ ?_
      rw [hsa₁, ← hsInner_conj_symm, hsa₂, hsInner_conj_symm] }
theorem superAdjoint_def (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) (Y : H₂ →ₗ[ℂ] H₂) :
    superAdjoint ℰ Y =
      ∑ i, ∑ j, hsInner (ℰ (matrixUnitOp (exists_orthonormalBasis ℂ H₁).choose_spec.choose i j))
        Y • matrixUnitOp (exists_orthonormalBasis ℂ H₁).choose_spec.choose i j := rfl
/-- Right adjointness: $\langle X \mid \mathcal{E}^*(Y) \rangle =
\langle \mathcal{E}(X) \mid Y \rangle$. -/
theorem hsInner_superAdjoint_right (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂))
    (X : H₁ →ₗ[ℂ] H₁) (Y : H₂ →ₗ[ℂ] H₂) :
    hsInner X (superAdjoint ℰ Y) = hsInner (ℰ X) Y := by
  rw [superAdjoint_def]
  exact hsInner_superAdjoint_basis (exists_orthonormalBasis ℂ H₁).choose_spec.choose ℰ X Y
/-- Left adjointness: $\langle \mathcal{E}^*(Y) \mid X \rangle =
\langle Y \mid \mathcal{E}(X) \rangle$. -/
theorem hsInner_superAdjoint_left (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂))
    (X : H₁ →ₗ[ℂ] H₁) (Y : H₂ →ₗ[ℂ] H₂) :
    hsInner (superAdjoint ℰ Y) X = hsInner Y (ℰ X) := by
  rw [← hsInner_conj_symm X, hsInner_superAdjoint_right, hsInner_conj_symm]
/-- Uniqueness characterization of `superAdjoint`. -/
theorem eq_superAdjoint_iff (ℱ : (H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁))
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    ℱ = superAdjoint ℰ ↔ ∀ X Y, hsInner X (ℱ Y) = hsInner (ℰ X) Y := by
  refine ⟨fun h X Y ↦ h ▸ hsInner_superAdjoint_right ℰ X Y, fun h ↦ ?_⟩
  refine LinearMap.ext fun Y ↦ hsInner_ext_left fun X ↦ ?_
  exact (h X Y).trans (hsInner_superAdjoint_right ℰ X Y).symm
@[simp] theorem superAdjoint_superAdjoint (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superAdjoint (superAdjoint ℰ) = ℰ := by
  symm; rw [eq_superAdjoint_iff]; intro X Y; exact (hsInner_superAdjoint_left ℰ Y X).symm
@[simp] theorem superAdjoint_id :
    superAdjoint (LinearMap.id : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) = LinearMap.id := by
  symm; rw [eq_superAdjoint_iff]; intro X Y; rfl
@[simp] theorem superAdjoint_comp (ℰ₂ : (H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] (H₃ →ₗ[ℂ] H₃))
    (ℰ₁ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superAdjoint (ℰ₂ ∘ₗ ℰ₁) = superAdjoint ℰ₁ ∘ₗ superAdjoint ℰ₂ := by
  symm; rw [eq_superAdjoint_iff]; intro X Y; simp [hsInner_superAdjoint_right]
/-- A superoperator is trace-preserving iff its Hilbert–Schmidt adjoint fixes the identity. -/
theorem isTracePreservingOp_iff_superAdjoint_one (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsTracePreservingOp ℰ ↔ superAdjoint ℰ 1 = 1 := by
  rw [isTracePreservingOp_iff]
  refine ⟨fun h ↦ hsInner_ext_right fun X ↦ ?_, fun h X ↦ ?_⟩
  · rw [hsInner_superAdjoint_left, hsInner_one_left, hsInner_one_left, h X]
  · rw [← hsInner_one_left (ℰ X), ← hsInner_superAdjoint_left, h, hsInner_one_left]
/-- The Hilbert–Schmidt inner product on superoperators
$\langle \mathcal{E}_1 \mid \mathcal{E}_2 \rangle = \mathrm{Tr}(\mathcal{E}_1^* \mathcal{E}_2)$. -/
def superHSInner (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : ℂ :=
  ((superAdjoint ℰ₁) ∘ₗ ℰ₂).trace ℂ (H₁ →ₗ[ℂ] H₁)
theorem superHSInner_def (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superHSInner ℰ₁ ℰ₂ = ((superAdjoint ℰ₁) ∘ₗ ℰ₂).trace ℂ (H₁ →ₗ[ℂ] H₁) := rfl
/-- Expansion of `superHSInner` in any Hilbert–Schmidt orthonormal basis of $L(\mathcal{H}_1)$. -/
theorem superHSInner_eq_sum_hsInner {ι : Type*} [Fintype ι] {F : ι → H₁ →ₗ[ℂ] H₁}
    (hF : IsHSOrthonormalBasis F) (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superHSInner ℰ₁ ℰ₂ = ∑ α, hsInner (ℰ₁ (F α)) (ℰ₂ (F α)) := by
  rw [superHSInner_def, trace_eq_sum_hsInner hF]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [LinearMap.comp_apply, hsInner_superAdjoint_right]
@[simp, grind =] theorem superHSInner_add_left (ℰ₁ ℰ₂ ℰ₃ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superHSInner (ℰ₁ + ℰ₂) ℰ₃ = superHSInner ℰ₁ ℰ₃ + superHSInner ℰ₂ ℰ₃ := by
  simp [superHSInner_def, LinearMap.add_comp]
@[simp, grind =] theorem superHSInner_add_right (ℰ₁ ℰ₂ ℰ₃ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superHSInner ℰ₁ (ℰ₂ + ℰ₃) = superHSInner ℰ₁ ℰ₂ + superHSInner ℰ₁ ℰ₃ := by
  simp [superHSInner_def, LinearMap.comp_add]
@[simp, grind =] theorem superHSInner_smul_left (c : ℂ)
    (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superHSInner (c • ℰ₁) ℰ₂ = star c * superHSInner ℰ₁ ℰ₂ := by
  simp [superHSInner_def, map_smulₛₗ, LinearMap.smul_comp]
@[simp, grind =] theorem superHSInner_smul_right (c : ℂ)
    (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superHSInner ℰ₁ (c • ℰ₂) = c * superHSInner ℰ₁ ℰ₂ := by
  simp [superHSInner_def, LinearMap.comp_smul]
/-- Conjugate symmetry of `superHSInner`. -/
theorem superHSInner_conj_symm (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    star (superHSInner ℰ₁ ℰ₂) = superHSInner ℰ₂ ℰ₁ := by
  let b := stdOrthonormalBasis ℂ H₁; have hF := isHSOrthonormalBasis_matrixUnitOp b
  rw [superHSInner_eq_sum_hsInner hF, superHSInner_eq_sum_hsInner hF, star_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hsInner_conj_symm _ _
/-- Nonnegativity of the real part of $\langle \mathcal{E} \mid \mathcal{E} \rangle$. -/
theorem superHSInner_self_re_nonneg (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    0 ≤ (superHSInner ℰ ℰ).re := by
  let b := stdOrthonormalBasis ℂ H₁
  rw [superHSInner_eq_sum_hsInner (isHSOrthonormalBasis_matrixUnitOp b), Complex.re_sum]
  exact Finset.sum_nonneg fun p _ ↦ hsInner_self_re_nonneg _
@[simp] theorem superHSInner_self_eq_zero_iff (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    superHSInner ℰ ℰ = 0 ↔ ℰ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp [superHSInner_def]⟩
  let b := stdOrthonormalBasis ℂ H₁
  rw [superHSInner_eq_sum_hsInner (isHSOrthonormalBasis_matrixUnitOp b)] at h
  have hre : ∑ p : _ × _, (hsInner (ℰ (matrixUnitOp b p.1 p.2))
      (ℰ (matrixUnitOp b p.1 p.2))).re = 0 := by
    simpa [Complex.re_sum] using congrArg Complex.re h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hsInner_self_re_nonneg _] at hre
  have hbasis (i j) : ℰ (matrixUnitOp b i j) = 0 := by
    rw [← hsInner_self_eq_zero_iff]
    exact Complex.ext (hre (i, j) (Finset.mem_univ _)) (hsInner_self_im _)
  ext X; rw [op_eq_sum_matrixUnitOp b X]
  simp only [map_sum, map_smul, hbasis, smul_zero, Finset.sum_const_zero, LinearMap.zero_apply]
/-- Amplification $\mathcal{E} \otimes \mathrm{id}_k$ on
$L(\mathcal{H}_1 \otimes \mathbb{C}^k) \to L(\mathcal{H}_2 \otimes \mathbb{C}^k)$. -/
def tensorOpRightId (k : ℕ) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    ((H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k))) →ₗ[ℂ]
      ((H₂ ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H₂ ⊗[ℂ] EuclideanSpace ℂ (Fin k))) :=
  (tensorOpEquiv H₂ (EuclideanSpace ℂ (Fin k))).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ
    (ℰ.rTensor (EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k))) ∘ₗ
    (tensorOpEquiv H₁ (EuclideanSpace ℂ (Fin k))).symm.toAlgEquiv.toLinearEquiv.toLinearMap
theorem tensorOpRightId_def (k : ℕ) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂))
    (X : (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k))) :
    tensorOpRightId k ℰ X = tensorOpEquiv H₂ (EuclideanSpace ℂ (Fin k))
      ((ℰ.rTensor _) ((tensorOpEquiv H₁ (EuclideanSpace ℂ (Fin k))).symm X)) := rfl
@[simp, grind =] theorem tensorOpRightId_tensorMap (k : ℕ)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) (A : H₁ →ₗ[ℂ] H₁)
    (M : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k)) :
    tensorOpRightId k ℰ (TensorProduct.map A M) = TensorProduct.map (ℰ A) M := by
  simp [tensorOpRightId_def]
/-- A linear superoperator $\mathcal{E} : L(\mathcal{H}_1) \to L(\mathcal{H}_2)$ is completely
positive if every amplification $\mathcal{E} \otimes \mathrm{id}_k$ preserves positivity. -/
def IsCompletelyPositive (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∀ (k : ℕ)
    (X : (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k))),
    X.IsPositive → (tensorOpRightId k ℰ X).IsPositive
theorem isCompletelyPositive_def (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCompletelyPositive ℰ =
      ∀ (k : ℕ)
        (X : (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k))),
        X.IsPositive → (tensorOpRightId k ℰ X).IsPositive := rfl
@[simp, grind =] theorem isCompletelyPositive_iff (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCompletelyPositive ℰ ↔
      ∀ (k : ℕ)
        (X : (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k))),
        X.IsPositive → (tensorOpRightId k ℰ X).IsPositive := Iff.rfl
private lemma cstarMatrix_reindex_nonneg_iff {m n : Type*} [Fintype m] [Fintype n]
    (σ : m ≃ n) (A : CStarMatrix m m ℂ) : 0 ≤ CStarMatrix.reindexₐ ℂ ℂ σ A ↔ 0 ≤ A := by
  classical
  rw [CStarMatrix.nonneg_iff_posSemidef, CStarMatrix.nonneg_iff_posSemidef]
  change (Matrix.reindex σ σ (CStarMatrix.ofMatrix.symm A)).PosSemidef ↔
    (CStarMatrix.ofMatrix.symm A).PosSemidef
  rw [Matrix.reindex_apply]; exact Matrix.posSemidef_submatrix_equiv σ.symm
private def cstarAmplifyEquiv (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) :
    ((H ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin k))) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) (CStarMatrix ι ι ℂ) :=
  ((opToCStarMatrix (e.tensorProduct (EuclideanSpace.basisFun (Fin k) ℂ))).trans
    (CStarMatrix.reindexₐ ℂ ℂ (Equiv.prodComm ι (Fin k)))).trans
    CStarMatrix.blockNonUnitalStarAlgEquiv.symm
private lemma cstarAmplifyEquiv_nonneg_iff (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H)
    (X : (H ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ (Fin k))) :
    0 ≤ cstarAmplifyEquiv k e X ↔ X.IsPositive := by
  rw [cstarAmplifyEquiv, StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply,
    CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff, cstarMatrix_reindex_nonneg_iff,
    nonneg_opToCStarMatrix_iff]
private lemma cstarAmplifyEquiv_tmul (k : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H)
    (M : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k)) (p q : Fin k) :
    cstarAmplifyEquiv k e (TensorProduct.map A M) p q =
      (opToCStarMatrix (EuclideanSpace.basisFun (Fin k) ℂ) M p q) • opToCStarMatrix e A := by
  ext r s; dsimp only [cstarAmplifyEquiv]
  rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply,
    CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply, CStarMatrix.reindexₐ_apply]
  change opToCStarMatrix (e.tensorProduct (EuclideanSpace.basisFun (Fin k) ℂ))
    (TensorProduct.map A M) (r, p) (s, q) =
    (opToCStarMatrix (EuclideanSpace.basisFun (Fin k) ℂ) M p q • opToCStarMatrix e A) r s
  simp only [opToCStarMatrix_apply, OrthonormalBasis.tensorProduct_apply, TensorProduct.map_tmul,
    TensorProduct.inner_tmul, CStarMatrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _
private lemma cstarAmplifyEquiv_tensorOpRightId (k : ℕ) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e₁ : OrthonormalBasis ι₁ ℂ H₁) (e₂ : OrthonormalBasis ι₂ ℂ H₂)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂))
    (X : (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] (H₁ ⊗[ℂ] EuclideanSpace ℂ (Fin k))) :
    cstarAmplifyEquiv k e₂ (tensorOpRightId k ℰ X) =
      (cstarAmplifyEquiv k e₁ X).map
        ((opToCStarMatrix e₂).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
          (opToCStarMatrix e₁).symm.toAlgEquiv.toLinearEquiv.toLinearMap) := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A M =>
    rw [tensorOpRightId_tensorMap]; ext p q r s
    rw [CStarMatrix.map_apply, cstarAmplifyEquiv_tmul, cstarAmplifyEquiv_tmul]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
      map_smul, StarAlgEquiv.symm_apply_apply]
  | hadd X Y h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]; ext p q i j
    simp only [CStarMatrix.add_apply, CStarMatrix.map_apply, map_add]
/-- Characterization of complete positivity in terms of `CStarMatrix` amplifications. -/
theorem isCompletelyPositive_iff_cstarMatrix {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e₁ : OrthonormalBasis ι₁ ℂ H₁) (e₂ : OrthonormalBasis ι₂ ℂ H₂)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCompletelyPositive ℰ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix ι₁ ι₁ ℂ)),
        0 ≤ M → 0 ≤ M.map
          ((opToCStarMatrix e₂).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
            (opToCStarMatrix e₁).symm.toAlgEquiv.toLinearEquiv.toLinearMap) := by
  constructor
  · intro hℰ k M hM
    let X := (cstarAmplifyEquiv k e₁).symm M
    have hX : X.IsPositive := by rw [← cstarAmplifyEquiv_nonneg_iff k e₁ X]; simpa [X] using hM
    have hpos := hℰ k X hX
    rw [← cstarAmplifyEquiv_nonneg_iff k e₂, cstarAmplifyEquiv_tensorOpRightId k e₁ e₂] at hpos
    simpa [X] using hpos
  · intro h k X hX
    rw [← cstarAmplifyEquiv_nonneg_iff k e₂, cstarAmplifyEquiv_tensorOpRightId k e₁ e₂]
    exact h k _ ((cstarAmplifyEquiv_nonneg_iff k e₁ X).mpr hX)
/-- Characterization of complete positivity via positivity of `CStarMatrix.choiMatrix`. -/
theorem isCompletelyPositive_iff_choiMatrix_nonneg {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e₁ : OrthonormalBasis ι₁ ℂ H₁) (e₂ : OrthonormalBasis ι₂ ℂ H₂)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCompletelyPositive ℰ ↔
      0 ≤ CStarMatrix.choiMatrix
        ((opToCStarMatrix e₂).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
          (opToCStarMatrix e₁).symm.toAlgEquiv.toLinearEquiv.toLinearMap) :=
  (isCompletelyPositive_iff_cstarMatrix e₁ e₂ ℰ).trans
    (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg _)
/-- Characterization of complete positivity via bundled `CompletelyPositiveMap`. -/
theorem isCompletelyPositive_iff_exists_completelyPositiveMap {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e₁ : OrthonormalBasis ι₁ ℂ H₁) (e₂ : OrthonormalBasis ι₂ ℂ H₂)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCompletelyPositive ℰ ↔
      ∃ φ : CStarMatrix ι₁ ι₁ ℂ →CP CStarMatrix ι₂ ι₂ ℂ,
        φ.toLinearMap =
          (opToCStarMatrix e₂).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
            (opToCStarMatrix e₁).symm.toAlgEquiv.toLinearEquiv.toLinearMap :=
  (isCompletelyPositive_iff_choiMatrix_nonneg e₁ e₂ ℰ).trans
    (CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg _).symm
/-- Every completely positive map preserves operator positivity. -/
theorem IsCompletelyPositive.isPositive {ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)}
    (hℰ : IsCompletelyPositive ℰ) {X : H₁ →ₗ[ℂ] H₁} (hX : X.IsPositive) : (ℰ X).IsPositive := by
  let e₁ := stdOrthonormalBasis ℂ H₁; let e₂ := stdOrthonormalBasis ℂ H₂
  let u₁ : Fin 1 × Fin (Module.finrank ℂ H₁) ≃ Fin (Module.finrank ℂ H₁) := Equiv.uniqueProd _ _
  let u₂ : Fin 1 × Fin (Module.finrank ℂ H₂) ≃ Fin (Module.finrank ℂ H₂) := Equiv.uniqueProd _ _
  let M : CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin (Module.finrank ℂ H₁))
      (Fin (Module.finrank ℂ H₁)) ℂ) :=
    CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ opToCStarMatrix e₁ X)
  have hMblock : CStarMatrix.blockNonUnitalStarAlgEquiv M =
      CStarMatrix.reindexₐ ℂ ℂ u₁.symm (opToCStarMatrix e₁ X) := by ext ⟨_, i⟩ ⟨_, j⟩; rfl
  have hM : 0 ≤ M := by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, hMblock,
      cstarMatrix_reindex_nonneg_iff, nonneg_opToCStarMatrix_iff]; exact hX
  have hcp := (isCompletelyPositive_iff_cstarMatrix e₁ e₂ ℰ).mp hℰ 1 M hM
  have hmapblock : CStarMatrix.blockNonUnitalStarAlgEquiv (M.map
      ((opToCStarMatrix e₂).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
        (opToCStarMatrix e₁).symm.toAlgEquiv.toLinearEquiv.toLinearMap)) =
      CStarMatrix.reindexₐ ℂ ℂ u₂.symm (opToCStarMatrix e₂ (ℰ X)) := by
    ext ⟨_, i⟩ ⟨_, j⟩
    simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
      LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv, M,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, StarAlgEquiv.symm_apply_apply,
      CStarMatrix.reindexₐ_apply]; rfl
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, hmapblock,
    cstarMatrix_reindex_nonneg_iff, nonneg_opToCStarMatrix_iff] at hcp; exact hcp
end Superoperators

/-! ### 4. Choi, GKS, de Pillis–Jamiołkowski, PS, PSKH, and Frembs–Cavalcanti maps -/

section TranspositionAndConjugation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Basis-dependent operator transposition $A \mapsto A^\top$ with respect to an orthonormal
basis $e$ of $\mathcal{H}$. -/
def transposeOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun A :=
    { toFun v := e.conjugation (star A (e.conjugation v))
      map_add' x y := by simp
      map_smul' c x := by simp [map_smulₛₗ] }
  map_add' A B := by ext v; simp
  map_smul' c A := by ext v; simp [star_smul, map_smulₛₗ]
theorem transposeOp_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (A : H →ₗ[ℂ] H) (v : H) : transposeOp e A v = e.conjugation (star A (e.conjugation v)) := rfl
@[simp, grind =] theorem transposeOp_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) (v : H) :
    transposeOp e A v = e.conjugation (star A (e.conjugation v)) := rfl
@[simp] theorem opToMatrix_transposeOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) :
    opToMatrix e (transposeOp e A) = (opToMatrix e A)ᵀ := by
  ext i j
  simp only [opToMatrix_apply, transposeOp_apply, Matrix.transpose_apply,
    OrthonormalBasis.conjugation_basis, OrthonormalBasis.inner_conjugation,
    LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _
@[simp] theorem transposeOp_matrixUnitOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (i j : ι) : transposeOp e (matrixUnitOp e i j) = matrixUnitOp e j i := by
  ext v; simp [map_smulₛₗ]
@[simp] theorem transposeOp_comp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (A B : H →ₗ[ℂ] H) : transposeOp e (A ∘ₗ B) = transposeOp e B ∘ₗ transposeOp e A := by
  ext v
  change e.conjugation ((star (A * B)) (e.conjugation v)) =
    e.conjugation (star B (e.conjugation (e.conjugation (star A (e.conjugation v)))))
  rw [star_mul, OrthonormalBasis.conjugation_conjugation]; rfl
@[simp] theorem transposeOp_transposeOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (A : H →ₗ[ℂ] H) : transposeOp e (transposeOp e A) = A := by
  classical
  refine (opToMatrix e).injective ?_
  change opToMatrix e (transposeOp e (transposeOp e A)) = opToMatrix e A
  rw [opToMatrix_transposeOp, opToMatrix_transposeOp, Matrix.transpose_transpose]
@[simp] theorem transposeOp_star {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (A : H →ₗ[ℂ] H) : transposeOp e (star A) = star (transposeOp e A) := by
  classical
  refine (opToMatrix e).injective ?_
  change opToMatrix e (transposeOp e (star A)) = opToMatrix e (star (transposeOp e A))
  rw [opToMatrix_transposeOp, map_star, map_star, opToMatrix_transposeOp]; ext i j; simp
/-- Operator transposition as a $\star$-algebra isomorphism
$L(\mathcal{H})^{\mathrm{op}} \simeq_\star L(\mathcal{H})$ with respect to $e$. -/
def transposeOpStarAlgEquiv {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    (H →ₗ[ℂ] H)ᵐᵒᵖ ≃⋆ₐ[ℂ] (H →ₗ[ℂ] H) where
  toFun x := transposeOp e x.unop
  invFun A := MulOpposite.op (transposeOp e A)
  left_inv x := by simp
  right_inv A := by simp
  map_mul' x y := by simp only [MulOpposite.unop_mul]; exact transposeOp_comp e y.unop x.unop
  map_add' x y := by simp
  map_smul' c x := by simp
  map_star' x := by simp [transposeOp_star]
@[simp, grind =] theorem transposeOpStarAlgEquiv_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (x : (H →ₗ[ℂ] H)ᵐᵒᵖ) :
    transposeOpStarAlgEquiv e x = transposeOp e x.unop := rfl
@[simp, grind =] theorem transposeOpStarAlgEquiv_symm_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) :
    (transposeOpStarAlgEquiv e).symm A = MulOpposite.op (transposeOp e A) := rfl
/-- Basis-dependent entrywise complex conjugation $\overline{A} = (A^*)^\top$ with respect to
an orthonormal basis $e$. -/
def conjOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    (H →ₗ[ℂ] H) →ₗ⋆[ℂ] (H →ₗ[ℂ] H) where
  toFun A := transposeOp e (star A); map_add' A B := by simp [star_add]
  map_smul' c A := by simp [star_smul]
theorem conjOp_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) :
    conjOp e A = transposeOp e (star A) := rfl
@[simp, grind =] theorem conjOp_apply {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (A : H →ₗ[ℂ] H) (v : H) : conjOp e A v = e.conjugation (A (e.conjugation v)) := by
  rw [conjOp_def, transposeOp_apply, star_star]
@[simp] theorem opToMatrix_conjOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) :
    opToMatrix e (conjOp e A) = (opToMatrix e A).map star := by
  ext i j; rw [conjOp_def, opToMatrix_transposeOp, Matrix.transpose_apply, map_star,
    Matrix.map_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
end TranspositionAndConjugation

section IsomorphismMaps
variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The unnormalized maximally entangled state vector
$|\Phi\rangle = \sum_i |i\rangle \otimes |i\rangle \in \mathcal{H} \otimes \mathcal{H}$. -/
def maximallyEntangledVec {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) : H ⊗[ℂ] H :=
  ∑ i, e i ⊗ₜ[ℂ] e i
theorem maximallyEntangledVec_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    maximallyEntangledVec e = ∑ i, e i ⊗ₜ[ℂ] e i := rfl
/-- The rank-one operator $|\Phi\rangle\langle\Phi|$ on $\mathcal{H} \otimes \mathcal{H}$. -/
def maximallyEntangledOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    (H ⊗[ℂ] H) →ₗ[ℂ] (H ⊗[ℂ] H) :=
  (InnerProductSpace.rankOne ℂ (maximallyEntangledVec e) (maximallyEntangledVec e)).toLinearMap
theorem maximallyEntangledOp_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    maximallyEntangledOp e =
      (InnerProductSpace.rankOne ℂ
        (maximallyEntangledVec e) (maximallyEntangledVec e)).toLinearMap := rfl
/-- Expansion $|\Phi\rangle\langle\Phi| = \sum_{i,j} |i\rangle\langle j| \otimes
|i\rangle\langle j|$. -/
theorem maximallyEntangledOp_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H) :
    maximallyEntangledOp e =
      ∑ i, ∑ j, TensorProduct.map (matrixUnitOp e i j) (matrixUnitOp e i j) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  have h1 : ⟪maximallyEntangledVec e, a ⊗ₜ[ℂ] b⟫_ℂ = ∑ i, ⟪e i, a⟫_ℂ * ⟪e i, b⟫_ℂ := by
    simp [maximallyEntangledVec_def]
  change ⟪maximallyEntangledVec e, a ⊗ₜ[ℂ] b⟫_ℂ • maximallyEntangledVec e = _
  rw [h1, maximallyEntangledVec_def, Finset.sum_smul, Finset.sum_comm]
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, matrixUnitOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]

section ChoiAndGKS
variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]

/-- The Choi isomorphism $C(\mathcal{E}) = (\mathbbm{1} \otimes \mathcal{E})(|\Phi\rangle
\langle\Phi|)$ with respect to an orthonormal basis $e$. -/
def choiOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂) :=
  tensorOpEquiv H₁ H₂
    ((ℰ.lTensor (H₁ →ₗ[ℂ] H₁)) ((tensorOpEquiv H₁ H₁).symm (maximallyEntangledOp e)))
theorem choiOp_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    choiOp e ℰ = tensorOpEquiv H₁ H₂
      ((ℰ.lTensor (H₁ →ₗ[ℂ] H₁)) ((tensorOpEquiv H₁ H₁).symm (maximallyEntangledOp e))) := rfl
/-- Expansion $C(\mathcal{E}) = \sum_{i,j} |i\rangle\langle j| \otimes
\mathcal{E}(|i\rangle\langle j|)$. -/
theorem choiOp_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    choiOp e ℰ = ∑ i, ∑ j, TensorProduct.map (matrixUnitOp e i j) (ℰ (matrixUnitOp e i j)) := by
  rw [choiOp_def, maximallyEntangledOp_eq_sum]
  simp only [map_sum, LinearMap.lTensor_tmul, tensorOpEquiv_symm_tensorMap, tensorOpEquiv_tmul]
/-- The inverse Choi map $C^{-1}(\mathcal{X})(a) = \mathrm{Tr}_1(\mathcal{X}(a^\top \otimes
\mathbbm{1}))$ with respect to an orthonormal basis $e$. -/
def choiInvOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (𝒳 : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂) where
  toFun a := partialTraceOne (𝒳 ∘ₗ TensorProduct.map (transposeOp e a) 1)
  map_add' _ _ := by simp [map_add, TensorProduct.map_add_left, LinearMap.comp_add]
  map_smul' _ _ := by simp [map_smul, TensorProduct.map_smul_left, LinearMap.comp_smul]
theorem choiInvOp_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (𝒳 : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) (a : H₁ →ₗ[ℂ] H₁) :
    choiInvOp e 𝒳 a = partialTraceOne (𝒳 ∘ₗ TensorProduct.map (transposeOp e a) 1) := rfl
@[simp, grind =] theorem choiInvOp_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (𝒳 : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) (a : H₁ →ₗ[ℂ] H₁) :
    choiInvOp e 𝒳 a = partialTraceOne (𝒳 ∘ₗ TensorProduct.map (transposeOp e a) 1) := rfl
/-- The Choi matrix $c(\mathcal{E})$ representing $C(\mathcal{E})$ in the product basis. -/
def choiMatrixOfOp {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ H)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) : Matrix (ι × ι) (ι × ι) ℂ :=
  opToMatrix (e.tensorProduct e) (choiOp e ℰ)
theorem choiMatrixOfOp_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    choiMatrixOfOp e ℰ = opToMatrix (e.tensorProduct e) (choiOp e ℰ) := rfl
@[simp, grind =] theorem choiMatrixOfOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (i k j l : ι) :
    choiMatrixOfOp e ℰ (i, k) (j, l) = ⟪e k, ℰ (matrixUnitOp e i j) (e l)⟫_ℂ := by
  rw [choiMatrixOfOp_def, choiOp_eq_sum, map_sum, Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [e.inner_eq_ite, hbj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro a _ hai; rw [map_sum, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
/-- Entrywise bridge between `choiMatrixOfOp` and `CStarMatrix.choiMatrix`. -/
theorem choiMatrixOfOp_eq_cstarChoiMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    CStarMatrix.ofMatrix (choiMatrixOfOp e ℰ) =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix
          ((opToCStarMatrix e).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
            (opToCStarMatrix e).symm.toAlgEquiv.toLinearEquiv.toLinearMap)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [CStarMatrix.ofMatrix_apply, choiMatrixOfOp_apply,
    CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
    opToCStarMatrix_apply]
  rw [← opToCStarMatrix_matrixUnitOp e i j, StarAlgEquiv.symm_apply_apply]
/-- The GKS superoperator family $\mathcal{F}_{\alpha\beta}(X) = F_\alpha X F_\beta^*$. -/
def gksFamily {α : Type*} (F : α → H →ₗ[ℂ] H) (a b : α) : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun X := F a ∘ₗ X ∘ₗ star (F b)
  map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp]
theorem gksFamily_def {α : Type*} (F : α → H →ₗ[ℂ] H) (a b : α) (X : H →ₗ[ℂ] H) :
    gksFamily F a b X = F a ∘ₗ X ∘ₗ star (F b) := rfl
@[simp, grind =] theorem gksFamily_apply {α : Type*} (F : α → H →ₗ[ℂ] H)
    (a b : α) (X : H →ₗ[ℂ] H) : gksFamily F a b X = F a ∘ₗ X ∘ₗ star (F b) := rfl
/-- Hilbert–Schmidt adjoint of `gksFamily F a b`: $Y \mapsto F_a^* Y F_b$. -/
theorem superAdjoint_gksFamily {α : Type*} (F : α → H →ₗ[ℂ] H) (a b : α) (Y : H →ₗ[ℂ] H) :
    superAdjoint (gksFamily F a b) Y = star (F a) ∘ₗ Y ∘ₗ F b := by
  have h : superAdjoint (gksFamily F a b) =
      { toFun Z := star (F a) ∘ₗ Z ∘ₗ F b
        map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp]
        map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp] } := by
    symm; rw [eq_superAdjoint_iff]; intro X Z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, gksFamily_apply]
    rw [hsInner_comp_left, hsInner_comp_right, star_star, LinearMap.comp_assoc]
  exact congrArg (fun T : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) ↦ T Y) h
/-- The GKS matrix $G(\mathcal{E})$ of $\mathcal{E}$ with entries
$(G(\mathcal{E}))_{\alpha\beta} = \langle \mathcal{F}_{\alpha\beta} \mid \mathcal{E} \rangle$. -/
def gksMatrix {α : Type*} (F : α → H →ₗ[ℂ] H)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) : Matrix α α ℂ :=
  Matrix.of fun a b ↦ superHSInner (gksFamily F a b) ℰ
theorem gksMatrix_def {α : Type*} (F : α → H →ₗ[ℂ] H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    gksMatrix F ℰ = Matrix.of fun a b ↦ superHSInner (gksFamily F a b) ℰ := rfl
@[simp, grind =] theorem gksMatrix_apply {α : Type*} (F : α → H →ₗ[ℂ] H)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (a b : α) :
    gksMatrix F ℰ a b = superHSInner (gksFamily F a b) ℰ := rfl
/-- The superoperator matrix $M(\mathcal{E})$ with entries
$M_{\beta\alpha} = \langle F_\beta \mid \mathcal{E}(F_\alpha) \rangle$. -/
def superOpMatrix {α : Type*} (F : α → H →ₗ[ℂ] H)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) : Matrix α α ℂ :=
  Matrix.of fun b a ↦ hsInner (F b) (ℰ (F a))
theorem superOpMatrix_def {α : Type*} (F : α → H →ₗ[ℂ] H)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    superOpMatrix F ℰ = Matrix.of fun b a ↦ hsInner (F b) (ℰ (F a)) := rfl
@[simp, grind =] theorem superOpMatrix_apply {α : Type*} (F : α → H →ₗ[ℂ] H)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (b a : α) :
    superOpMatrix F ℰ b a = hsInner (F b) (ℰ (F a)) := rfl
/-- Repaired GKS conversion tensor
$\Gamma^{\delta\gamma\sigma\tau} = \mathrm{Tr}(F_\gamma F_\tau^* F_\delta^* F_\sigma)$. -/
def gksGammaTensor {α : Type*} (F : α → H →ₗ[ℂ] H) (δ γ σ τ : α) : ℂ :=
  (F γ ∘ₗ star (F τ) ∘ₗ star (F δ) ∘ₗ F σ).trace ℂ H
theorem gksGammaTensor_def {α : Type*} (F : α → H →ₗ[ℂ] H) (δ γ σ τ : α) :
    gksGammaTensor F δ γ σ τ = (F γ ∘ₗ star (F τ) ∘ₗ star (F δ) ∘ₗ F σ).trace ℂ H := rfl
/-- Printed GKS conversion tensor $\mathrm{Tr}(F_\delta F_\sigma^* F_\gamma^* F_\tau)$ from the
source text. -/
def gksGammaPrinted {α : Type*} (F : α → H →ₗ[ℂ] H) (δ γ σ τ : α) : ℂ :=
  (F δ ∘ₗ star (F σ) ∘ₗ star (F γ) ∘ₗ F τ).trace ℂ H
theorem gksGammaPrinted_def {α : Type*} (F : α → H →ₗ[ℂ] H) (δ γ σ τ : α) :
    gksGammaPrinted F δ γ σ τ = (F δ ∘ₗ star (F σ) ∘ₗ star (F γ) ∘ₗ F τ).trace ℂ H := rfl
/-- Structure constants $\Pi^\lambda_{\gamma\alpha} = \langle F_\lambda \mid F_\gamma F_\alpha
\rangle$ of operator multiplication in a family $F$. -/
def gksMultTensor {α : Type*} (F : α → H →ₗ[ℂ] H) (lam γ α' : α) : ℂ :=
  hsInner (F lam) (F γ ∘ₗ F α')
theorem gksMultTensor_def {α : Type*} (F : α → H →ₗ[ℂ] H) (lam γ α' : α) :
    gksMultTensor F lam γ α' = hsInner (F lam) (F γ ∘ₗ F α') := rfl
end ChoiAndGKS
end IsomorphismMaps

section TensorIsomorphismMaps
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The de Pillis–Jamiołkowski map $J(\mathcal{E}) = \sum_\alpha F_\alpha^* \otimes
\mathcal{E}(F_\alpha)$. -/
def dPJOp [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α] (F : α → H₁ →ₗ[ℂ] H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂) :=
  ∑ a, star (F a) ⊗ₜ[ℂ] ℰ (F a)
theorem dPJOp_def [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α] (F : α → H₁ →ₗ[ℂ] H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    dPJOp F ℰ = ∑ a, star (F a) ⊗ₜ[ℂ] ℰ (F a) := rfl
/-- The Paulsen–Shultz map $\mathrm{PS}(\mathcal{E}) = \sum_\alpha F_\alpha \otimes
\mathcal{E}(F_\alpha)$ into $L(\mathcal{H}_1) \otimes_{\mathbb{C}} L(\mathcal{H}_2)$. -/
def psOp {α : Type*} [Fintype α] (F : α → H₁ →ₗ[ℂ] H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂) :=
  ∑ a, F a ⊗ₜ[ℂ] ℰ (F a)
theorem psOp_def {α : Type*} [Fintype α] (F : α → H₁ →ₗ[ℂ] H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : psOp F ℰ = ∑ a, F a ⊗ₜ[ℂ] ℰ (F a) := rfl
/-- The Paulsen–Shultz–Kye–Han map
$C_\phi^\sigma = \sum_{i,j} e_{i,j} \otimes \phi(\sigma(e_{i,j}))$ with $\sigma(A) = s A s^*$. -/
def pskhOp [FiniteDimensional ℂ H₁] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (s : H₁ →ₗ[ℂ] H₁) (φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂) :=
  ∑ i, ∑ j, matrixUnitOp e i j ⊗ₜ[ℂ] φ (s ∘ₗ matrixUnitOp e i j ∘ₗ star s)
theorem pskhOp_def [FiniteDimensional ℂ H₁] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (s : H₁ →ₗ[ℂ] H₁) (φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    pskhOp e s φ = ∑ i, ∑ j, matrixUnitOp e i j ⊗ₜ[ℂ] φ (s ∘ₗ matrixUnitOp e i j ∘ₗ star s) := rfl
/-- The opposite-algebra Frembs–Cavalcanti operator
$\rho = \sum_\alpha F_\alpha^* \otimes \Phi^*(F_\alpha) \in
L(\mathcal{H}_1)^{\mathrm{op}} \otimes_{\mathbb{C}} L(\mathcal{H}_2)$. -/
def fcOpOp [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α] (F : α → H₁ →ₗ[ℂ] H₁)
    (Φstar : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂) :=
  ∑ a, MulOpposite.op (star (F a)) ⊗ₜ[ℂ] Φstar (F a)
theorem fcOpOp_def [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α] (F : α → H₁ →ₗ[ℂ] H₁)
    (Φstar : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    fcOpOp F Φstar = ∑ a, MulOpposite.op (star (F a)) ⊗ₜ[ℂ] Φstar (F a) := rfl
/-- The Frembs–Cavalcanti matrix-conjugate isomorphism
$\rho(\Phi) = \sum_\alpha \overline{F_\alpha} \otimes \Phi(F_\alpha)$ relative to $e$. -/
def fcOp [FiniteDimensional ℂ H₁] {α ι : Type*} [Fintype α] [Fintype ι]
    (F : α → H₁ →ₗ[ℂ] H₁) (e : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂) :=
  ∑ a, conjOp e (F a) ⊗ₜ[ℂ] Φ (F a)
theorem fcOp_def [FiniteDimensional ℂ H₁] {α ι : Type*} [Fintype α] [Fintype ι]
    (F : α → H₁ →ₗ[ℂ] H₁) (e : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    fcOp F e Φ = ∑ a, conjOp e (F a) ⊗ₜ[ℂ] Φ (F a) := rfl
end TensorIsomorphismMaps

section OpenSystemEvolution
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- The reduced open-system evolution superoperator
$\mathcal{V}_{U,\rho_E}(\rho_0) = \mathrm{Tr}_E(U (\rho_0 \otimes \rho_E) U^*)$ induced by an
operator $U$ on $\mathcal{H} \otimes \mathcal{H}_E$ and an environment operator $\rho_E$ on
$\mathcal{H}_E$. -/
def openSystemEvolutionOp (U : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) (ρE : H₂ →ₗ[ℂ] H₂) :
    (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁) where
  toFun ρ₀ := partialTraceTwo (U ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star U)
  map_add' _ _ := by
    simp [TensorProduct.map_add_left, LinearMap.comp_add, LinearMap.add_comp]
  map_smul' _ _ := by
    simp [TensorProduct.map_smul_left, LinearMap.comp_smul, LinearMap.smul_comp]

theorem openSystemEvolutionOp_def (U : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂))
    (ρE : H₂ →ₗ[ℂ] H₂) (ρ₀ : H₁ →ₗ[ℂ] H₁) :
    openSystemEvolutionOp U ρE ρ₀ = partialTraceTwo (U ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star U) :=
  rfl

@[simp, grind =] theorem openSystemEvolutionOp_apply (U : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂))
    (ρE : H₂ →ₗ[ℂ] H₂) (ρ₀ : H₁ →ₗ[ℂ] H₁) :
    openSystemEvolutionOp U ρE ρ₀ = partialTraceTwo (U ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star U) :=
  rfl

end OpenSystemEvolution

/-! ### 5. $N = 2$ concrete benchmark objects -/

section BenchmarksN2

/-- Complex-linear transposition map $\tau(A) = A^\top$ on square complex matrices. -/
def transposeMat (n : Type*) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := Aᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem transposeMat_def (n : Type*) (A : Matrix n n ℂ) : transposeMat n A = Aᵀ := rfl
@[simp, grind =] theorem transposeMat_apply (n : Type*) (A : Matrix n n ℂ) :
    transposeMat n A = Aᵀ := rfl
/-- Compatibility between `transposeMat` and `CStarMatrix.transposeLinearMap`. -/
theorem ofMatrix_transposeMat (n : Type*) (A : Matrix n n ℂ) :
    CStarMatrix.ofMatrix (transposeMat n A) =
      CStarMatrix.transposeLinearMap n (CStarMatrix.ofMatrix A) := by ext i j; rfl

/-- The $N = 2$ positive semidefinite test matrix $X$ with eigenvalues $(2, 0, 0, 0)$ used to
show transposition is not $2$-positive. -/
def transposeCounterexampleX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0
theorem transposeCounterexampleX_def :
    transposeCounterexampleX =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦ if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0 := rfl
@[simp, grind =] theorem transposeCounterexampleX_apply (p q : Fin 2 × Fin 2) :
    transposeCounterexampleX p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := rfl
/-- `transposeCounterexampleX` is positive semidefinite. -/
theorem transposeCounterexampleX_posSemidef : transposeCounterexampleX.PosSemidef := by
  let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p = (0, 0) ∧ q.1 = q.2 then 1 else 0
  have hX : transposeCounterexampleX = Rᴴ * R := by
    ext p q
    simp only [transposeCounterexampleX_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, R]
    rw [Finset.sum_eq_single (0, 0)]
    · by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]
    · intro r _ hr; simp [hr]
    · intro h0; exact False.elim (h0 (Finset.mem_univ (0, 0)))
  exact hX ▸ Matrix.posSemidef_conjTranspose_mul_self R

/-- The image $(\tau \otimes \mathbbm{1}_2)(X)$ of `transposeCounterexampleX`, equal to the
swap matrix with eigenvalues $(-1, 1, 1, 1)$. -/
def transposeCounterexamplePhiX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
theorem transposeCounterexamplePhiX_def :
    transposeCounterexamplePhiX =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦ if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0 := rfl
@[simp, grind =] theorem transposeCounterexamplePhiX_apply (p q : Fin 2 × Fin 2) :
    transposeCounterexamplePhiX p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl
/-- `transposeCounterexamplePhiX` equals the flattened `CStarMatrix.swapChoi (Fin 2)`. -/
theorem transposeCounterexamplePhiX_eq_swapChoi :
    CStarMatrix.ofMatrix transposeCounterexamplePhiX =
      CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.swapChoi (Fin 2)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [CStarMatrix.swapChoi_apply, CStarMatrix.stdBasis_apply, and_comm, eq_comm]
/-- `transposeCounterexamplePhiX` is not positive semidefinite. -/
theorem not_posSemidef_transposeCounterexamplePhiX :
    ¬ transposeCounterexamplePhiX.PosSemidef := by
  intro h
  have h0 : 0 ≤ CStarMatrix.ofMatrix transposeCounterexamplePhiX :=
    CStarMatrix.nonneg_iff_posSemidef.mpr h
  rw [transposeCounterexamplePhiX_eq_swapChoi, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
    at h0
  exact CStarMatrix.not_swapChoi_nonneg h0

/-- The $N = 2$ normalized Pauli orthonormal basis $(F_0, F_1, F_2, F_3)$ with
$F_0 = I/\sqrt{2}$ and $F_j = \sigma_j/\sqrt{2}$ ($j = 1, 2, 3$). -/
def pauliONBMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 1 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0]
  | 2 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 1, 0]
  | 3 => ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 0, 1]
theorem pauliONBMat_def :
    pauliONBMat 0 = ((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      pauliONBMat 1 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0] ∧
      pauliONBMat 2 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 1, 0] ∧
      pauliONBMat 3 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 0, 1] := ⟨rfl, rfl, rfl, rfl⟩
@[simp, grind =] theorem pauliONBMat_zero :
    pauliONBMat 0 = ((Real.sqrt 2)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
@[simp, grind =] theorem pauliONBMat_one :
    pauliONBMat 1 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![1, 0, 0] := rfl
@[simp, grind =] theorem pauliONBMat_two :
    pauliONBMat 2 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 1, 0] := rfl
@[simp, grind =] theorem pauliONBMat_three :
    pauliONBMat 3 = ((Real.sqrt 2)⁻¹ : ℂ) • TauCeti.pauli ![0, 0, 1] := rfl
@[simp] theorem isHermitian_pauliONBMat (α : Fin 4) : (pauliONBMat α).IsHermitian := by
  have hreal : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
  fin_cases α
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hreal]
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul, hreal] using
      (TauCeti.isHermitian_pauli ![1, 0, 0]).eq
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul, hreal] using
      (TauCeti.isHermitian_pauli ![0, 1, 0]).eq
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul, hreal] using
      (TauCeti.isHermitian_pauli ![0, 0, 1]).eq
open scoped Matrix.Norms.Frobenius in
theorem frobenius_inner_pauliONBMat (α β : Fin 4) :
    ⟪pauliONBMat α, pauliONBMat β⟫_ℂ = if α = β then 1 else 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (isHermitian_pauliONBMat α).eq]
  have hs2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
    calc ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) =
          (((Real.sqrt 2 : ℂ) * Real.sqrt 2))⁻¹ := (mul_inv _ _).symm
      _ = ((2 : ℝ) : ℂ)⁻¹ := by norm_cast; rw [Real.mul_self_sqrt (by norm_num)]
      _ = 2⁻¹ := by norm_num
  fin_cases α <;> fin_cases β <;>
    simp [TauCeti.trace_pauli_mul_pauli, TauCeti.trace_pauli, dotProduct, Fin.sum_univ_three,
      smul_smul, hs2]

/-- The $N = 2$ single-qubit Pauli channel $\mathcal{E}(\rho) = \sum_{\alpha = 0}^3 k_\alpha
F_\alpha \rho F_\alpha$. -/
def pauliChannelMat (k : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := ∑ α : Fin 4, k α • (pauliONBMat α * ρ * pauliONBMat α)
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_comm (k _), Finset.smul_sum]
theorem pauliChannelMat_def (k : Fin 4 → ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannelMat k ρ = ∑ α : Fin 4, k α • (pauliONBMat α * ρ * pauliONBMat α) := rfl
@[simp, grind =] theorem pauliChannelMat_apply (k : Fin 4 → ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannelMat k ρ = ∑ α : Fin 4, k α • (pauliONBMat α * ρ * pauliONBMat α) := rfl

/-- The standard $N = 2$ matrix-unit basis $(E_0, E_1, E_2, E_3)$ given by
$E_{00}, E_{01}, E_{10}, E_{11}$. -/
def stdN2Mat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.single 0 0 1 | 1 => Matrix.single 0 1 1
  | 2 => Matrix.single 1 0 1 | 3 => Matrix.single 1 1 1
theorem stdN2Mat_def :
    stdN2Mat 0 = Matrix.single 0 0 1 ∧ stdN2Mat 1 = Matrix.single 0 1 1 ∧
      stdN2Mat 2 = Matrix.single 1 0 1 ∧ stdN2Mat 3 = Matrix.single 1 1 1 := ⟨rfl, rfl, rfl, rfl⟩
@[simp, grind =] theorem stdN2Mat_zero : stdN2Mat 0 = Matrix.single 0 0 1 := rfl
@[simp, grind =] theorem stdN2Mat_one : stdN2Mat 1 = Matrix.single 0 1 1 := rfl
@[simp, grind =] theorem stdN2Mat_two : stdN2Mat 2 = Matrix.single 1 0 1 := rfl
@[simp, grind =] theorem stdN2Mat_three : stdN2Mat 3 = Matrix.single 1 1 1 := rfl

/-- The matrix representation $\widetilde{\tau}$ of $2 \times 2$ transposition in the standard
basis `stdN2Mat`. -/
def transposeMatrixRep : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if i = Equiv.swap (1 : Fin 4) 2 j then 1 else 0
theorem transposeMatrixRep_def :
    transposeMatrixRep =
      Matrix.of fun i j : Fin 4 ↦ if i = Equiv.swap (1 : Fin 4) 2 j then (1 : ℂ) else 0 := rfl
@[simp, grind =] theorem transposeMatrixRep_apply (i j : Fin 4) :
    transposeMatrixRep i j = if i = Equiv.swap (1 : Fin 4) 2 j then 1 else 0 := rfl

/-- The Pauli-basis GKS matrix $\mathrm{diag}(1, 1, -1, 1)$ of $2 \times 2$ transposition. -/
def pauliGKSTransposeMat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, 1]
theorem pauliGKSTransposeMat_def : pauliGKSTransposeMat = Matrix.diagonal ![1, 1, -1, 1] := rfl
@[simp, grind =] theorem pauliGKSTransposeMat_apply (i j : Fin 4) :
    pauliGKSTransposeMat i j = Matrix.diagonal (![1, 1, -1, 1] : Fin 4 → ℂ) i j := rfl

/-- The de Pillis–Jamiołkowski matrix $J(\tau)$ of $2 \times 2$ transposition. -/
def dPJTransposeMat : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then 1 else 0
theorem dPJTransposeMat_def :
    dPJTransposeMat =
      Matrix.of fun i j : Fin 4 ↦ if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then (1 : ℂ) else 0 := rfl
@[simp, grind =] theorem dPJTransposeMat_apply (i j : Fin 4) :
    dPJTransposeMat i j = if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then 1 else 0 := rfl

end BenchmarksN2

end Papers.arxiv_2408_03086
