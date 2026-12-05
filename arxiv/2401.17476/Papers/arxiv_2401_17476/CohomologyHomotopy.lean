module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Tim Sulimov, "Maurer-Cartan
   methods in perturbative quantum mechanics", arXiv:2401.17476 (v1),
   https://arxiv.org/abs/2401.17476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17476.Superspace
public import PaperLib.Algebra.DifferentialGraded.FilteredLie
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import Mathlib.Analysis.PSeries

/-!
# Kernel, Cohomology, and Homotopy of the Twisted Differential

This module formalizes Sections 2.3 and 2.4 of Losev--Sulimov (`arXiv:2401.17476v1`):

1. **Twisted differential and self-adjointness**: `twistedDiff` (`Q̃`) for `(H, ψ, E)`,
   realness of eigenvalues (`eig_real_of_isSelfAdjoint`), and `isSelfAdjoint_sub_smul`.
2. **Kernel, range, and cohomology**: `mem_ker_twistedDiff_iff`, `mem_range_twistedDiff_iff`,
   and `twistedCohomologyEquiv` (`H(ℋ̂, Q̃) ≃ₗ[ℂ] ℂ[c] ⊗ ker (H - E • 1)`).
3. **Closed-range counterexample**: `erratum2Op` on `ℓ²(ℕ, ℂ)` with non-degenerate eigenvalue `0`
   and non-closed range, refuting the naive cohomology isomorphism
   (`isEmpty_twistedCohomologyEquiv_erratum2`) and bounded generalized/Moore--Penrose inverses
   (`not_exists_bounded_generalizedInverse_erratum2`, `not_exists_bounded_moorePenrose_erratum2`).
4. **Contracting homotopy**: `eigensystemHomotopy` using `dGhost`, `dThetaToGhost`,
   `eigensystemGreen`, and `innerSL ℂ ψ`, with `Y_comp_G_eq_zero`, `eigensystemHomotopy_sq_zero`,
   and `eigensystemHomotopy_anticomm` (`[Q̃, h]_+ = 1 - Π_{H_{Q̃}}`).

## Main declarations

* `twistedDiff`, `twistedDiff_mkEigensystem`, `isDGLieAlgebra_twistedDiff`
* `eig_real_of_isSelfAdjoint`, `isSelfAdjoint_sub_smul`
* `mem_ker_twistedDiff_iff`, `mem_range_twistedDiff_iff`, `twistedCohomologyEquiv`
* `erratum2Op`, `isEmpty_twistedCohomologyEquiv_erratum2`,
  `not_exists_bounded_moorePenrose_erratum2`
* `eigensystemHomotopy`, `cohomologyProj`, `eigensystemCohomologyProj`, `eigensystemGreen`,
  `Y_comp_G_eq_zero`, `eigensystemHomotopy_sq_zero`, `eigensystemHomotopy_anticomm`

## Source correspondence and errata

* `main.tex`: Section 2.3 (`\label{sub:kernel_and_cohomology}`, Corollary 3) and Section 2.4
  (`\label{sub:homotopy}`, Remark 2, Lemma 1).
* Corollary 3 (`main.tex:502-527`) and `\label{eq:G}` (`main.tex:541-544`) require closed range
  of `H - E • 1`; see `erratum2Op` and `README.md#formalization-notes`.
-/

public section

open scoped ENNReal InnerProduct InnerProductSpace TensorProduct lp

namespace Papers.arxiv_2401_17476

/-! ### Twisted differential `Q̃` and self-adjointness of `H - E • 1` -/

section TwistedDifferential

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℂ ℋ]

/-- The twisted differential `Q̃ = Q + {θ ψ + c E, ·}` associated to `H`, `ψ`, and `E`. -/
noncomputable def twistedDiff (H : ℋ →L[ℂ] ℋ) (ψ : ℋ) (E : ℂ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ :=
  TauCeti.shiftedTwistDiff (eigensystemBracket ℋ) (eigensystemDiff (H : ℋ →ₗ[ℂ] ℋ))
    (mkEigensystem 0 ψ 0 0 0 E)

/-- Definitional unfolding of `twistedDiff`. -/
theorem twistedDiff_def (H : ℋ →L[ℂ] ℋ) (ψ : ℋ) (E : ℂ) :
    twistedDiff H ψ E = TauCeti.shiftedTwistDiff (eigensystemBracket ℋ)
      (eigensystemDiff (H : ℋ →ₗ[ℂ] ℋ)) (mkEigensystem 0 ψ 0 0 0 E) := by rfl

/-- Explicit six-component formula for `twistedDiff H ψ E` on `ℋ̂`. -/
@[simp] theorem twistedDiff_mkEigensystem (H : ℋ →L[ℂ] ℋ) (ψ : ℋ) (E : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    twistedDiff H ψ E (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem 0 (E₁ • ψ) ((H - E • (1 : ℋ →L[ℂ] ℋ)) ψ₁)
        ((H - E • (1 : ℋ →L[ℂ] ℋ)) ψ₂ - E₂ • ψ) 0 0 := by
  rw [twistedDiff_def, TauCeti.shiftedTwistDiff_apply, eigensystemDiff_mkEigensystem,
    eigensystemBracket_mkEigensystem, mkEigensystem_add]
  simp only [sub_apply, smul_apply, one_apply_eq_self, smul_zero, zero_smul, sub_zero, zero_sub,
    add_zero, zero_add]
  rw [mkEigensystem_inj]
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> [simp [sub_eq_add_neg]; (simp [sub_eq_add_neg]; abel)]

/-- The eigensystem `mkEigensystem 0 ψ 0 0 0 E` is shifted Maurer--Cartan when `H ψ = E • ψ`. -/
theorem isShiftedMaurerCartan_eigensystem (H : ℋ →L[ℂ] ℋ) (ψ : ℋ) (E : ℂ) (hψeig : H ψ = E • ψ) :
    let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
    TauCeti.IsShiftedMaurerCartan (eigensystemGrading ℋ) 0 (eigensystemBracket ℋ)
      (eigensystemDiff (H : ℋ →ₗ[ℂ] ℋ)) (mkEigensystem 0 ψ 0 0 0 E) := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  refine ⟨by simp, ?_⟩
  rw [TauCeti.shiftedMCCurvature_def, eigensystemDiff_mkEigensystem,
    eigensystemBracket_mkEigensystem, ContinuousLinearMap.coe_coe, hψeig]
  simp only [zero_smul, smul_zero, sub_self, add_zero, sub_zero, zero_sub, mkEigensystem_smul,
    mkEigensystem_add, ← mkEigensystem_zero, mkEigensystem_inj, map_zero, true_and]
  norm_num; module

/-- Twisting `ℋ̂` by `mkEigensystem 0 ψ 0 0 0 E` yields a DG Lie algebra when `H ψ = E • ψ`. -/
theorem isDGLieAlgebra_twistedDiff (H : ℋ →L[ℂ] ℋ) (ψ : ℋ) (E : ℂ) (hψeig : H ψ = E • ψ) :
    TauCeti.IsDGLieAlgebra (eigensystemGrading ℋ) 0 (eigensystemBracket ℋ)
      (twistedDiff H ψ E) := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  rw [twistedDiff_def]
  exact (isShiftedMaurerCartan_eigensystem H ψ E hψeig).isDGLieAlgebra_twisted
    (isDGLieAlgebra_eigensystem (H : ℋ →ₗ[ℂ] ℋ))

/-- Elements `(a + c b + c θ d, 0)` with `a ∈ ker (H - E • 1)` are `Q̃`-cycles. -/
theorem mem_cycles_mkEigensystem_ghost {H : ℋ →L[ℂ] ℋ} {ψ : ℋ} {E : ℂ} (hψeig : H ψ = E • ψ)
    (a b d : ℋ) (ha : a ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).ker) :
    mkEigensystem a 0 b d 0 0 ∈ (isDGLieAlgebra_twistedDiff H ψ E hψeig).cycles := by
  rw [(isDGLieAlgebra_twistedDiff H ψ E hψeig).mem_cycles, twistedDiff_mkEigensystem]
  have ha0 : (H - E • (1 : ℋ →L[ℂ] ℋ)) a = 0 := by
    simpa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using ha
  simp [ha0]

/-- General characterization of `range Q̃` without closed-range or non-degeneracy assumptions. -/
theorem mem_range_twistedDiff_iff_general {H : ℋ →L[ℂ] ℋ} {ψ : ℋ} {E : ℂ}
    {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ LinearMap.range (twistedDiff H ψ E) ↔
      comp1 Ψ = 0 ∧ compTheta Ψ ∈ Submodule.span ℂ {ψ} ∧
      compGhost Ψ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).range ∧
      compGhostTheta Ψ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).range ⊔ Submodule.span ℂ {ψ} ∧
      compScalar0 Ψ = 0 ∧ compScalarGhost Ψ = 0 := by
  constructor
  · rintro ⟨Φ, rfl⟩; rw [eigensystem_decompose Φ, twistedDiff_mkEigensystem]
    simp only [comp1_mkEigensystem, compTheta_mkEigensystem, compGhost_mkEigensystem,
      compGhostTheta_mkEigensystem, compScalar0_mkEigensystem, compScalarGhost_mkEigensystem]
    exact ⟨trivial, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ⟨comp1 Φ, rfl⟩,
      Submodule.sub_mem _ (Submodule.mem_sup_left ⟨compTheta Φ, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))),
      trivial, trivial⟩
  · rintro ⟨h1, h2, ⟨ψ₁, hψ₁⟩, h4, h5, h6⟩
    obtain ⟨E₁, hE₁⟩ := Submodule.mem_span_singleton.mp h2
    obtain ⟨y₂, ⟨ψ₂, hψ₂⟩, z₂, hz₂, hyz⟩ := Submodule.mem_sup.mp h4
    obtain ⟨E₂, hE₂⟩ := Submodule.mem_span_singleton.mp hz₂
    rw [ContinuousLinearMap.coe_coe] at hψ₁ hψ₂
    refine ⟨mkEigensystem ψ₁ ψ₂ 0 0 E₁ (-E₂), ?_⟩
    rw [twistedDiff_mkEigensystem, eigensystem_ext_iff]
    simp only [comp1_mkEigensystem, compTheta_mkEigensystem, compGhost_mkEigensystem,
      compGhostTheta_mkEigensystem, compScalar0_mkEigensystem, compScalarGhost_mkEigensystem,
      neg_smul, sub_neg_eq_add]
    exact ⟨h1.symm, hE₁, hψ₁, by rw [← hyz, hψ₂, hE₂], h5.symm, h6.symm⟩

end TwistedDifferential

section SelfAdjointSpectral

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Any eigenvalue `E : ℂ` of a self-adjoint operator `H` with `ψ ≠ 0` is real (`star E = E`). -/
theorem eig_real_of_isSelfAdjoint {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ) : star E = E := by
  have h1 : ⟪H ψ, ψ⟫_ℂ = ⟪ψ, H ψ⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH) ψ ψ
  rw [hψeig, inner_smul_left, inner_smul_right] at h1
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hψne) h1

/-- If `H` is self-adjoint and `star E = E`, then `H - E • 1` is self-adjoint. -/
theorem isSelfAdjoint_sub_smul {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {E : ℂ}
    (hE : star E = E) : IsSelfAdjoint (H - E • (1 : ℋ →L[ℂ] ℋ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hsym : ∀ x y : ℋ, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH
  have hE' : starRingEnd ℂ E = E := hE
  intro x y
  simp only [ContinuousLinearMap.coe_coe, sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hE', hsym x y]

/-- The image of `H - E • 1` is orthogonal to every `E`-eigenvector of self-adjoint `H`. -/
theorem inner_eigenvector_sub_smul_apply {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    {E : ℂ} (hψeig : H ψ = E • ψ) (φ : ℋ) :
    ⟪ψ, (H - E • (1 : ℋ →L[ℂ] ℋ)) φ⟫_ℂ = 0 := by
  rcases eq_or_ne ψ 0 with rfl | hψne
  · simp
  · have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_sub_smul hH (eig_real_of_isSelfAdjoint hH hψne hψeig))
    have hker : (H - E • (1 : ℋ →L[ℂ] ℋ)) ψ = 0 := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, hψeig, sub_self]
    simpa only [ContinuousLinearMap.coe_coe, hker, inner_zero_left] using (hsym ψ φ).symm

/-- If `H` is self-adjoint with `H ψ = E • ψ` (`ψ ≠ 0`) and `H - E • 1` has closed range, then
its range equals `(ker (H - E • 1))ᗮ`. -/
theorem range_sub_smul_eq_orthogonal_ker_of_isClosed {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {ψ : ℋ} (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    (H - E • (1 : ℋ →L[ℂ] ℋ)).range = (H - E • (1 : ℋ →L[ℂ] ℋ)).kerᗮ := by
  have hadj : (H - E • (1 : ℋ →L[ℂ] ℋ))† = H - E • (1 : ℋ →L[ℂ] ℋ) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (isSelfAdjoint_sub_smul hH (eig_real_of_isSelfAdjoint hH hψne hψeig))
  simpa only [hadj] using
    (H - E • (1 : ℋ →L[ℂ] ℋ)).range_adjoint_eq_orthogonal_ker_of_isClosed_range hclosed

private lemma hasOrthogonalProjection_ker (T : ℋ →L[ℂ] ℋ) : T.ker.HasOrthogonalProjection := by
  have : CompleteSpace T.ker := (isClosed_singleton.preimage T.continuous).completeSpace_coe
  infer_instance

end SelfAdjointSpectral

/-! ### Kernel, range, and cohomology of `Q̃` -/

section KernelAndCohomology

private noncomputable def prodEquivGhostTensor (N : Type*) [AddCommGroup N] [Module ℂ N] :
    (N × N) ≃ₗ[ℂ] (GhostAlg ⊗[ℂ] N) :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.mk ℂ GhostAlg N (1 : GhostAlg)).coprod
      (TensorProduct.mk ℂ GhostAlg N ghostSubGen))
    (TensorProduct.lift (ghostCoord0.smulRight (LinearMap.inl ℂ N N) +
      ghostCoord1.smulRight (LinearMap.inr ℂ N N)))
    (TensorProduct.ext' fun β u ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.add_apply,
        LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        map_add, LinearMap.coprod_apply, Prod.smul_mk, smul_zero, TensorProduct.mk_apply,
        TensorProduct.tmul_zero, add_zero, zero_add, LinearMap.id_apply]
      rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      exact (congrArg (· ⊗ₜ[ℂ] u) (ghost_expand β)).symm)
    (LinearMap.ext fun p ↦ by simp)

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Componentwise characterization of `ker Q̃` for self-adjoint `H` and `H ψ = E • ψ`. -/
theorem mem_ker_twistedDiff_iff_comp {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ) {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ LinearMap.ker (twistedDiff H ψ E) ↔
      comp1 Ψ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).ker ∧
      compTheta Ψ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).ker ∧
      compScalar0 Ψ = 0 ∧ compScalarGhost Ψ = 0 := by
  conv_lhs => rw [eigensystem_decompose Ψ]
  rw [LinearMap.mem_ker, twistedDiff_mkEigensystem, ← mkEigensystem_zero, mkEigensystem_inj]
  constructor
  · rintro ⟨-, hE1, h1, h2, -, -⟩
    have hE10 : compScalar0 Ψ = 0 := (smul_eq_zero.mp hE1).resolve_right hψne
    have hE20 : compScalarGhost Ψ = 0 := by
      have hin : ⟪ψ, (H - E • (1 : ℋ →L[ℂ] ℋ)) (compTheta Ψ) -
          compScalarGhost Ψ • ψ⟫_ℂ = 0 := by rw [h2, inner_zero_right]
      rw [inner_sub_right, inner_eigenvector_sub_smul_apply hH hψeig, zero_sub,
        inner_smul_right, neg_eq_zero, mul_eq_zero] at hin
      exact hin.resolve_right (inner_self_ne_zero.mpr hψne)
    rw [hE20, zero_smul, sub_zero] at h2
    exact ⟨h1, h2, hE10, hE20⟩
  · rintro ⟨h1, h2, hE1, hE2⟩
    refine ⟨rfl, by rw [hE1, zero_smul], h1, ?_, rfl, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at h2
    rw [h2, hE2, zero_smul, sub_zero]

/-- Characterization of `ker Q̃`: `Ψ ∈ ker Q̃` iff `Ψ = (ψ₁ + θ ψ₂ + c φ₁ + c θ φ₂, 0)` with
`ψ₁, ψ₂ ∈ ker (H - E • 1)`. -/
theorem mem_ker_twistedDiff_iff {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ) {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ LinearMap.ker (twistedDiff H ψ E) ↔
      ∃ ψ₁ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).ker, ∃ ψ₂ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).ker,
      ∃ φ₁ φ₂ : ℋ, Ψ = mkEigensystem ψ₁ ψ₂ φ₁ φ₂ 0 0 := by
  rw [mem_ker_twistedDiff_iff_comp hH hψne hψeig]
  refine ⟨fun ⟨h1, h2, hE1, hE2⟩ ↦ ⟨comp1 Ψ, h1, compTheta Ψ, h2, compGhost Ψ, compGhostTheta Ψ,
    by conv_lhs => rw [eigensystem_decompose Ψ, hE1, hE2]⟩, ?_⟩
  rintro ⟨ψ₁, h1, ψ₂, h2, φ₁, φ₂, rfl⟩; simpa using ⟨h1, h2⟩

/-- Exact characterization of `range Q̃` when `E` is non-degenerate and `H - E • 1` has closed
range. -/
theorem mem_range_twistedDiff_iff {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ LinearMap.range (twistedDiff H ψ E) ↔
      comp1 Ψ = 0 ∧ compTheta Ψ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).ker ∧
      compGhost Ψ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).range ∧
      compScalar0 Ψ = 0 ∧ compScalarGhost Ψ = 0 := by
  have hI := range_sub_smul_eq_orthogonal_ker_of_isClosed hH hψne hψeig hclosed
  have hsup : (H - E • (1 : ℋ →L[ℂ] ℋ)).range ⊔ Submodule.span ℂ {ψ} = ⊤ := by
    rw [hI, hK, sup_comm]
    exact (Submodule.span ℂ {ψ}).isCompl_orthogonal.sup_eq_top
  rw [mem_range_twistedDiff_iff_general, hK, hsup]
  simp only [Submodule.mem_top, true_and]

private noncomputable def cycToProd {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ}) :
    ↥(isDGLieAlgebra_twistedDiff H ψ E hψeig).cycles →ₗ[ℂ]
      (↥(H - E • (1 : ℋ →L[ℂ] ℋ)).ker × ↥(H - E • (1 : ℋ →L[ℂ] ℋ)).ker) where
  toFun z := (⟨comp1 (z : EigensystemSuperspace ℋ),
      ((mem_ker_twistedDiff_iff_comp hH hψne hψeig).mp z.2).1⟩,
    ⟨(Submodule.span ℂ {ψ}).starProjection (compGhost (z : EigensystemSuperspace ℋ)),
      by rw [hK]; exact Submodule.starProjection_apply_mem _ _⟩)
  map_add' x y := Prod.ext (Subtype.ext <| map_add comp1 (x : EigensystemSuperspace ℋ) y)
    (Subtype.ext <| by
      change (Submodule.span ℂ {ψ}).starProjection
          (compGhost ((x : EigensystemSuperspace ℋ) + y)) =
        (Submodule.span ℂ {ψ}).starProjection (compGhost (x : EigensystemSuperspace ℋ)) +
          (Submodule.span ℂ {ψ}).starProjection (compGhost (y : EigensystemSuperspace ℋ))
      rw [map_add, map_add])
  map_smul' c x := Prod.ext (Subtype.ext <| map_smul comp1 c (x : EigensystemSuperspace ℋ))
    (Subtype.ext <| by
      change (Submodule.span ℂ {ψ}).starProjection
          (compGhost (c • (x : EigensystemSuperspace ℋ))) =
        c • (Submodule.span ℂ {ψ}).starProjection (compGhost (x : EigensystemSuperspace ℋ))
      rw [map_smul, map_smul])

private lemma boundaries_eq_ker_cycToProd {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    (isDGLieAlgebra_twistedDiff H ψ E hψeig).boundaries =
      LinearMap.ker (cycToProd hH hψne hψeig hK) := by
  have hI := range_sub_smul_eq_orthogonal_ker_of_isClosed hH hψne hψeig hclosed
  ext z
  rw [(isDGLieAlgebra_twistedDiff H ψ E hψeig).mem_boundaries,
    mem_range_twistedDiff_iff hH hψne hψeig hK hclosed, LinearMap.mem_ker]
  have hz := (mem_ker_twistedDiff_iff_comp hH hψne hψeig).mp z.2
  refine ⟨fun h ↦ Prod.ext (Subtype.ext h.1) (Subtype.ext <|
      (Submodule.span ℂ {ψ}).starProjection_apply_eq_zero_iff.mpr
        (by rw [← hK, ← hI]; exact h.2.2.1)),
    fun h ↦ ⟨congrArg (fun p ↦ (p.1 : ℋ)) h, hz.2.1, ?_, hz.2.2.1, hz.2.2.2⟩⟩
  rw [hI, hK]
  exact (Submodule.span ℂ {ψ}).starProjection_apply_eq_zero_iff.mp
    (congrArg (fun p ↦ (p.2 : ℋ)) h)

private lemma range_cycToProd_eq_top {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ}) :
    LinearMap.range (cycToProd hH hψne hψeig hK) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨u₁, u₂⟩ -
  refine ⟨⟨mkEigensystem (u₁ : ℋ) 0 (u₂ : ℋ) 0 0 0,
    mem_cycles_mkEigensystem_ghost hψeig (u₁ : ℋ) (u₂ : ℋ) 0 u₁.2⟩,
    Prod.ext (Subtype.ext <| comp1_mkEigensystem _ _ _ _ _ _) (Subtype.ext <| ?_)⟩
  change (Submodule.span ℂ {ψ}).starProjection
    (compGhost (mkEigensystem (u₁ : ℋ) 0 (u₂ : ℋ) 0 0 0)) = u₂
  rw [compGhost_mkEigensystem]
  exact (Submodule.span ℂ {ψ}).starProjection_eq_self_iff.mpr (by rw [← hK]; exact u₂.2)

/-- The cohomology `H(ℋ̂, Q̃)` of a non-degenerate closed-range eigensystem `(H, ψ, E)` of
self-adjoint `H` is linearly isomorphic to `ℂ[c] ⊗ ker (H - E • 1)`. -/
noncomputable def twistedCohomologyEquiv {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    (isDGLieAlgebra_twistedDiff H ψ E hψeig).Cohomology ≃ₗ[ℂ]
      (GhostAlg ⊗[ℂ] ↥(H - E • (1 : ℋ →L[ℂ] ℋ)).ker) :=
  (((Submodule.quotEquivOfEq _ _ (boundaries_eq_ker_cycToProd hH hψne hψeig hK hclosed)).trans
    (cycToProd hH hψne hψeig hK).quotKerEquivRange).trans
    (LinearEquiv.ofTop _ (range_cycToProd_eq_top hH hψne hψeig hK))).trans
    (prodEquivGhostTensor ↥(H - E • (1 : ℋ →L[ℂ] ℋ)).ker)

/-- Explicit action of `twistedCohomologyEquiv` on a cohomology class `[z]`. -/
theorem twistedCohomologyEquiv_cohomologyMk {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {ψ : ℋ} (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (z : (isDGLieAlgebra_twistedDiff H ψ E hψeig).cycles) :
    twistedCohomologyEquiv hH hψne hψeig hK hclosed
        ((isDGLieAlgebra_twistedDiff H ψ E hψeig).cohomologyMk z) =
      (1 : GhostAlg) ⊗ₜ[ℂ] ⟨comp1 (z : EigensystemSuperspace ℋ),
          ((mem_ker_twistedDiff_iff_comp hH hψne hψeig).mp z.2).1⟩ +
        ghostSubGen ⊗ₜ[ℂ] ⟨(Submodule.span ℂ {ψ}).starProjection
            (compGhost (z : EigensystemSuperspace ℋ)),
          by rw [hK]; exact Submodule.starProjection_apply_mem _ _⟩ := by rfl

/-- Explicit action of `twistedCohomologyEquiv.symm` on pure tensors `β ⊗ₜ u`. -/
theorem twistedCohomologyEquiv_symm_tmul {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {ψ : ℋ} (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (β : GhostAlg) (u : ↥(H - E • (1 : ℋ →L[ℂ] ℋ)).ker) :
    (twistedCohomologyEquiv hH hψne hψeig hK hclosed).symm (β ⊗ₜ[ℂ] u) =
      (isDGLieAlgebra_twistedDiff H ψ E hψeig).cohomologyMk
        ⟨mkEigensystem (ghostCoord0 β • (u : ℋ)) 0 (ghostCoord1 β • (u : ℋ)) 0 0 0,
          mem_cycles_mkEigensystem_ghost hψeig (ghostCoord0 β • (u : ℋ))
            (ghostCoord1 β • (u : ℋ)) 0 (Submodule.smul_mem _ _ u.2)⟩ := by
  apply (twistedCohomologyEquiv hH hψne hψeig hK hclosed).injective
  rw [LinearEquiv.apply_symm_apply, twistedCohomologyEquiv_cohomologyMk]
  have hu : (Submodule.span ℂ {ψ}).starProjection (ghostCoord1 β • (u : ℋ)) =
      ghostCoord1 β • (u : ℋ) := (Submodule.span ℂ {ψ}).starProjection_eq_self_iff.mpr
    (by rw [← hK]; exact Submodule.smul_mem _ _ u.2)
  have hmem2 := hK.symm.le ((Submodule.span ℂ {ψ}).starProjection_apply_mem
    (compGhost (mkEigensystem (ghostCoord0 β • (u : ℋ)) 0 (ghostCoord1 β • (u : ℋ)) 0 0 0)))
  have h1 : (⟨comp1 (mkEigensystem (ghostCoord0 β • (u : ℋ)) 0 (ghostCoord1 β • (u : ℋ)) 0 0 0),
        ((mem_ker_twistedDiff_iff_comp hH hψne hψeig).mp
          (mem_cycles_mkEigensystem_ghost hψeig _ _ _ (Submodule.smul_mem _ _ u.2))).1⟩ :
      ↥(H - E • (1 : ℋ →L[ℂ] ℋ)).ker) = ghostCoord0 β • u :=
    Subtype.ext (comp1_mkEigensystem _ _ _ _ _ _)
  have h2 : (⟨_, hmem2⟩ : ↥(H - E • (1 : ℋ →L[ℂ] ℋ)).ker) = ghostCoord1 β • u := by
    apply Subtype.ext
    change (Submodule.span ℂ {ψ}).starProjection (compGhost _) = ghostCoord1 β • (u : ℋ)
    rw [compGhost_mkEigensystem, hu]
  rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
  exact congrArg (· ⊗ₜ[ℂ] u) (ghost_expand β)

end KernelAndCohomology

/-! ### Closed-range counterexample on `ℓ²(ℕ, ℂ)` -/

section ClosedRangeCounterexample

private noncomputable def erratum2Scalar : ℕ → ℂ | 0 => 0 | k + 1 => ((k + 1 : ℂ)⁻¹)

private noncomputable def erratum2Diag : ℓ^∞(ℕ, ℂ) :=
  ⟨erratum2Scalar, memℓp_infty ⟨1, by
    rintro _ ⟨_ | k, rfl⟩
    · simp [erratum2Scalar]
    · simp only [erratum2Scalar, norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      rw [show (k + 1 : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_pos k⟩⟩

/-- Diagonal self-adjoint operator on `ℓ²(ℕ, ℂ)`: `x 0 ↦ 0`, `x (n + 1) ↦ x (n + 1) / (n + 1)`. -/
noncomputable def erratum2Op : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM (p := 2) erratum2Diag

@[simp] theorem erratum2Op_apply_zero (x : ℓ²(ℕ, ℂ)) : erratum2Op x 0 = 0 := by
  simp [erratum2Op, erratum2Diag, erratum2Scalar]

@[simp] theorem erratum2Op_apply_succ (x : ℓ²(ℕ, ℂ)) (k : ℕ) :
    erratum2Op x (k + 1) = ((k + 1 : ℂ)⁻¹) * x (k + 1) := by
  simp [erratum2Op, erratum2Diag, erratum2Scalar]

/-- `erratum2Op` is bounded and self-adjoint on `ℓ²(ℕ, ℂ)`. -/
theorem isSelfAdjoint_erratum2Op : IsSelfAdjoint erratum2Op := by
  rw [erratum2Op, lp.isSelfAdjoint_diagonalCLM_iff]
  rintro (_ | k) <;> simp [erratum2Diag, erratum2Scalar]

/-- Ground-state unit eigenvector `e₀ = lp.single 2 0 1` of `erratum2Op` at eigenvalue `0`. -/
noncomputable def erratum2Psi : ℓ²(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)

theorem erratum2Psi_ne_zero : erratum2Psi ≠ 0 := fun h ↦ by
  simpa [erratum2Psi] using congrArg (fun x : ℓ²(ℕ, ℂ) ↦ x 0) h

@[simp] theorem norm_erratum2Psi : ‖erratum2Psi‖ = 1 := by simp [erratum2Psi, lp.norm_single]

theorem erratum2Op_erratum2Psi : erratum2Op erratum2Psi = (0 : ℂ) • erratum2Psi := by
  rw [zero_smul]; ext (_ | k) <;> simp [erratum2Psi]

/-- The eigenspace `ker (erratum2Op - 0 • 1)` is non-degenerate (`span {e₀}`). -/
theorem ker_erratum2Op_eq_span :
    (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).ker =
      Submodule.span ℂ {erratum2Psi} := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, zero_smul,
    sub_zero, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext (_ | k)
    · simp [erratum2Psi]
    · have hk := congrArg (fun y : ℓ²(ℕ, ℂ) ↦ y (k + 1)) hx
      rw [erratum2Op_apply_succ, lp.coeFn_zero, Pi.zero_apply, mul_eq_zero] at hk
      simp [erratum2Psi, hk.resolve_left (inv_ne_zero (Nat.cast_add_one_ne_zero k))]
  · rw [← hc, map_smul, show erratum2Op erratum2Psi = 0 by simpa using erratum2Op_erratum2Psi,
      smul_zero]

/-- The `ℓ²`-sequence `(0, 1, 1/2, ...)` orthogonal to `e₀` lying outside `range erratum2Op`. -/
noncomputable def erratum2Witness : ℓ²(ℕ, ℂ) :=
  ⟨erratum2Scalar, memℓp_gen <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun
    | 0 => by simp [erratum2Scalar]
    | k + 1 => by
      have hk : ‖(k + 1 : ℂ)⁻¹‖ = ((k : ℝ) + 1)⁻¹ := by
        rw [norm_inv, show (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [erratum2Scalar, hk, ENNReal.toReal_ofNat, one_div]; push_cast; norm_num)
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))⟩

@[simp] theorem erratum2Witness_apply_zero : erratum2Witness 0 = 0 := by
  simp [erratum2Witness, erratum2Scalar]

@[simp] theorem erratum2Witness_apply_succ (k : ℕ) : erratum2Witness (k + 1) = (k + 1 : ℂ)⁻¹ := by
  simp [erratum2Witness, erratum2Scalar]

theorem erratum2Witness_mem_ker_orthogonal :
    erratum2Witness ∈ (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).kerᗮ := by
  rw [ker_erratum2Op_eq_span, Submodule.mem_orthogonal_singleton_iff_inner_right, erratum2Psi,
    lp.inner_single_left]; simp

theorem erratum2Witness_not_mem_range :
    erratum2Witness ∉ (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).range := by
  rintro ⟨x, hx⟩
  rw [ContinuousLinearMap.coe_coe, sub_apply, smul_apply, zero_smul, sub_zero] at hx
  have hx1 : ∀ k : ℕ, x (k + 1) = 1 := fun k ↦ by
    have hk := congrArg (fun y : ℓ²(ℕ, ℂ) ↦ y (k + 1)) hx
    rw [erratum2Op_apply_succ, erratum2Witness_apply_succ] at hk
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_add_one_ne_zero k)) (by simpa using hk)
  have htend1 : Filter.Tendsto (fun k : ℕ ↦ ‖x (k + 1)‖ ^ (2 : ℝ≥0∞).toReal)
      Filter.atTop (nhds 0) :=
    ((lp.memℓp x).summable (by norm_num)).tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have hconst : (fun k : ℕ ↦ ‖x (k + 1)‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ (1 : ℝ) := by
    ext k; simp [hx1 k]
  exact one_ne_zero (tendsto_const_nhds_iff.mp (hconst ▸ htend1))

/-- Finitely supported sequences orthogonal to `ker erratum2Op` lie in `range erratum2Op`. -/
theorem finiteSupportL2_inter_ker_orthogonal_le_range_erratum2Op :
    TauCeti.finiteSupportL2 ℂ ⊓
        (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).kerᗮ ≤
      (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).range := by
  intro x ⟨hxfin, hxort⟩
  change x ∈ TauCeti.finiteSupportL2 ℂ at hxfin
  change x ∈ (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).kerᗮ at hxort
  rw [TauCeti.mem_finiteSupportL2_iff] at hxfin
  rw [ker_erratum2Op_eq_span, Submodule.mem_orthogonal_singleton_iff_inner_right,
    erratum2Psi, lp.inner_single_left] at hxort
  let pre : ℕ → ℂ := fun | 0 => 0 | k + 1 => (k + 1 : ℂ) * x (k + 1)
  have hpre_fin : (Function.support pre).Finite := hxfin.subset fun
    | 0, hn => by simp [pre] at hn
    | k + 1, hn => by
      simp only [Function.mem_support, pre, ne_eq, mul_eq_zero, not_or] at hn ⊢; exact hn.2
  refine ⟨⟨pre, (memℓp_zero hpre_fin).of_exponent_ge zero_le⟩, ?_⟩
  rw [ContinuousLinearMap.coe_coe, sub_apply, smul_apply, zero_smul, sub_zero]
  ext (_ | k)
  · simp [show x 0 = 0 by simpa using hxort]
  · rw [erratum2Op_apply_succ]
    change ((k + 1 : ℂ)⁻¹) * ((k + 1 : ℂ) * x (k + 1)) = x (k + 1)
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k), one_mul]

/-- The range of `erratum2Op` is not closed in `ℓ²(ℕ, ℂ)`. -/
theorem not_isClosed_range_erratum2Op :
    ¬ IsClosed ((erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).range : Set ℓ²(ℕ, ℂ)) :=
  fun hclosed ↦ erratum2Witness_not_mem_range
    (range_sub_smul_eq_orthogonal_ker_of_isClosed isSelfAdjoint_erratum2Op
      erratum2Psi_ne_zero erratum2Op_erratum2Psi hclosed ▸ erratum2Witness_mem_ker_orthogonal)

private noncomputable def erratum2KerEquiv :
    ↥(erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).ker ≃ₗ[ℂ] ℂ :=
  have hkPsi : erratum2Psi ∈ (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).ker := by
    rw [ker_erratum2Op_eq_span]; exact Submodule.subset_span rfl
  LinearEquiv.ofLinearMap
    { toFun := fun u ↦ (u : ℓ²(ℕ, ℂ)) 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun c ↦ ⟨c • erratum2Psi, Submodule.smul_mem _ c hkPsi⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ erratum2Psi)
      map_smul' := fun c₁ c₂ ↦ Subtype.ext (mul_smul c₁ c₂ erratum2Psi) }
    (LinearMap.ext fun c ↦ by change (c • erratum2Psi) 0 = c; simp [erratum2Psi])
    (LinearMap.ext fun u ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show (u : ℓ²(ℕ, ℂ)) ∈ Submodule.span ℂ {erratum2Psi} by
          rw [← ker_erratum2Op_eq_span]; exact u.2)
      have hc0 : (u : ℓ²(ℕ, ℂ)) 0 = c := by
        simpa [erratum2Psi] using (congrArg (fun x : ℓ²(ℕ, ℂ) ↦ x 0) hc).symm
      change ((u : ℓ²(ℕ, ℂ)) 0) • erratum2Psi = (u : ℓ²(ℕ, ℂ)); rw [hc0, hc])

/-- Without closed range, `H(ℋ̂, Q̃)` fails to be isomorphic to `ℂ[c] ⊗ ker(H)`. -/
theorem isEmpty_twistedCohomologyEquiv_erratum2 :
    IsEmpty
      ((isDGLieAlgebra_twistedDiff erratum2Op erratum2Psi 0 erratum2Op_erratum2Psi).Cohomology
        ≃ₗ[ℂ] (GhostAlg ⊗[ℂ]
          ↥(erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).ker)) := by
  refine ⟨fun e ↦ ?_⟩
  let hTw := isDGLieAlgebra_twistedDiff erratum2Op erratum2Psi 0 erratum2Op_erratum2Psi
  let K := (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).ker
  have hkPsi : erratum2Psi ∈ K := by
    change erratum2Psi ∈ (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).ker
    rw [ker_erratum2Op_eq_span]; exact Submodule.subset_span rfl
  let f : hTw.Cohomology ≃ₗ[ℂ] (ℂ × ℂ) :=
    (e.trans (prodEquivGhostTensor ↥K).symm).trans (erratum2KerEquiv.prodCongr erratum2KerEquiv)
  let mkCyc (a b d : ℓ²(ℕ, ℂ)) (ha : a ∈ K) : hTw.cycles :=
    ⟨mkEigensystem a 0 b d 0 0, mem_cycles_mkEigensystem_ghost erratum2Op_erratum2Psi a b d ha⟩
  let v : Fin 3 → hTw.Cohomology :=
    ![hTw.cohomologyMk (mkCyc erratum2Psi 0 0 hkPsi),
      hTw.cohomologyMk (mkCyc 0 erratum2Psi 0 (Submodule.zero_mem K)),
      hTw.cohomologyMk (mkCyc 0 0 erratum2Witness (Submodule.zero_mem K))]
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    change hTw.cohomologyMk (g 0 • mkCyc erratum2Psi 0 0 hkPsi +
        g 1 • mkCyc 0 erratum2Psi 0 (Submodule.zero_mem K) +
        g 2 • mkCyc 0 0 erratum2Witness (Submodule.zero_mem K)) = 0 at hg
    rw [hTw.cohomologyMk_eq_zero_iff, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, Submodule.coe_smul] at hg
    simp only [mkCyc, mkEigensystem_smul, mkEigensystem_add, smul_zero, add_zero, zero_add] at hg
    rw [mem_range_twistedDiff_iff_general] at hg
    simp only [comp1_mkEigensystem, compGhost_mkEigensystem, compGhostTheta_mkEigensystem] at hg
    have ha : g 0 = 0 := (smul_eq_zero.mp hg.1).resolve_right erratum2Psi_ne_zero
    have hb : g 1 = 0 := by
      obtain ⟨ψ₁, hψ₁⟩ := hg.2.2.1
      have hin : ⟪erratum2Psi, g 1 • erratum2Psi⟫_ℂ = 0 := by
        rw [← hψ₁, ContinuousLinearMap.coe_coe]
        exact inner_eigenvector_sub_smul_apply isSelfAdjoint_erratum2Op erratum2Op_erratum2Psi ψ₁
      rw [inner_smul_right, mul_eq_zero] at hin
      exact hin.resolve_right (inner_self_ne_zero.mpr erratum2Psi_ne_zero)
    have hc : g 2 = 0 := by
      obtain ⟨y₂, ⟨ψ₂, hψ₂⟩, z₂, hz₂, hyz⟩ := Submodule.mem_sup.mp hg.2.2.2.1
      obtain ⟨E₂, hE₂⟩ := Submodule.mem_span_singleton.mp hz₂
      have hy₂0 : y₂ 0 = 0 := by
        rw [← hψ₂, ContinuousLinearMap.coe_coe, sub_apply, smul_apply, zero_smul, sub_zero,
          erratum2Op_apply_zero]
      have hz₂0 : z₂ 0 = E₂ := by simp [← hE₂, erratum2Psi]
      have h0 : E₂ = 0 := by simpa [hy₂0, hz₂0] using congrArg (fun w : ℓ²(ℕ, ℂ) ↦ w 0) hyz
      rw [show z₂ = 0 by rw [← hE₂, h0, zero_smul], add_zero, ← hψ₂] at hyz
      by_contra hne
      refine erratum2Witness_not_mem_range ⟨(g 2)⁻¹ • ψ₂, ?_⟩
      rw [map_smul, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.coe_coe, hyz,
        smul_smul, inv_mul_cancel₀ hne, one_smul]
    intro i; fin_cases i <;> assumption
  have hle := (hv.map' f.toLinearMap f.ker).fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at hle; omega

/-- No bounded `G` on `ℓ²(ℕ, ℂ)` satisfies `erratum2Op ∘L G ∘L erratum2Op = erratum2Op`. -/
theorem not_exists_bounded_generalizedInverse_erratum2 :
    ¬ ∃ G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), erratum2Op ∘L G ∘L erratum2Op = erratum2Op := by
  rintro ⟨G, hG⟩; apply not_isClosed_range_erratum2Op
  have hsub : erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) = erratum2Op := by ext x; simp
  have hEq : ((erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).range : Set ℓ²(ℕ, ℂ)) =
      ((ContinuousLinearMap.id ℂ _ - erratum2Op ∘L G).ker : Set ℓ²(ℕ, ℂ)) := by
    rw [hsub]; ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ by
        have hGx : erratum2Op (G (erratum2Op x)) = erratum2Op x := by
          simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hG x
        rw [← hx, hGx, sub_self],
      fun hy ↦ ⟨G y, (sub_eq_zero.mp hy).symm⟩⟩
  rw [hEq]
  exact isClosed_singleton.preimage (ContinuousLinearMap.id ℂ _ - erratum2Op ∘L G).continuous

/-- No bounded `G` on `ℓ²(ℕ, ℂ)` is a right inverse of `erratum2Op` on `(ker erratum2Op)ᗮ`. -/
theorem not_exists_bounded_rightInverse_orthogonal_erratum2 :
    ¬ ∃ G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
      ∀ y ∈ (erratum2Op - (0 : ℂ) • (1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))).kerᗮ,
        erratum2Op (G y) = y := fun ⟨G, hG⟩ ↦
  erratum2Witness_not_mem_range
    ⟨G erratum2Witness, by simpa using hG erratum2Witness erratum2Witness_mem_ker_orthogonal⟩

/-- No bounded operator `G` on `ℓ²(ℕ, ℂ)` is a Moore--Penrose inverse of `erratum2Op`. -/
theorem not_exists_bounded_moorePenrose_erratum2 :
    ¬ ∃ G : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
      LinearMap.IsMoorePenroseInverse (erratum2Op : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ))
        (G : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)) := fun ⟨G, hG⟩ ↦
  not_exists_bounded_generalizedInverse_erratum2 ⟨G, ContinuousLinearMap.coe_injective
    (by simpa [ContinuousLinearMap.coe_comp] using hG.comp_comp_self)⟩

end ClosedRangeCounterexample

/-! ### Homotopy `h` and contracting homotopy identity `[Q̃, h]_+ = 1 - Π_{H_{Q̃}}` -/

section HomotopyAlgebraic

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

private lemma mkEigensystem_fst (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂).1 = (1 : GrassmannAlg) ⊗ₜ[ℂ] ψ₁ + thetaGen ⊗ₜ[ℂ] ψ₂ +
      ghostGen ⊗ₜ[ℂ] ψ₃ + ghostTheta ⊗ₜ[ℂ] ψ₄ := by rfl

private lemma mkEigensystem_snd (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂).2 = E₁ • (1 : GhostAlg) + E₂ • ghostSubGen := by rfl

/-- The contracting homotopy `h = (∂_c G, 0; ∂_θ Y, 0)` on `ℋ̂` associated to `G` and `Y`. -/
noncomputable def eigensystemHomotopy (G : ℋ →ₗ[ℂ] ℋ) (Y : ℋ →ₗ[ℂ] ℂ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ :=
  ((TensorProduct.map dGhost G).prod
    ((TensorProduct.rid ℂ GhostAlg).toLinearMap.comp (TensorProduct.map dThetaToGhost Y))).comp
    (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)

/-- Definitional unfolding of `eigensystemHomotopy`. -/
theorem eigensystemHomotopy_def (G : ℋ →ₗ[ℂ] ℋ) (Y : ℋ →ₗ[ℂ] ℂ) :
    eigensystemHomotopy G Y = ((TensorProduct.map dGhost G).prod
      ((TensorProduct.rid ℂ GhostAlg).toLinearMap.comp (TensorProduct.map dThetaToGhost Y))).comp
      (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg) := by rfl

/-- Explicit six-component formula for `eigensystemHomotopy G Y`. -/
@[simp] theorem eigensystemHomotopy_mkEigensystem (G : ℋ →ₗ[ℂ] ℋ) (Y : ℋ →ₗ[ℂ] ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    eigensystemHomotopy G Y (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem (G ψ₃) (G ψ₄) 0 0 (Y ψ₂) (-(Y ψ₄)) := by
  rw [eigensystemHomotopy_def]; apply Prod.ext
  · change TensorProduct.map dGhost G (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂).1 = _
    rw [mkEigensystem_fst, mkEigensystem_fst]
    simp [dGhost_one, dGhost_thetaGen, dGhost_ghostGen, dGhost_ghostTheta]
  · change TensorProduct.rid ℂ GhostAlg
        (TensorProduct.map dThetaToGhost Y (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂).1) = _
    rw [mkEigensystem_fst, mkEigensystem_snd]
    simp [dThetaToGhost_one, dThetaToGhost_thetaGen, dThetaToGhost_ghostGen,
      dThetaToGhost_ghostTheta]

/-- Any homotopy `eigensystemHomotopy G Y` with `Y ∘ G = 0` squares to zero. -/
theorem eigensystemHomotopy_sq_zero_of_comp {G : ℋ →ₗ[ℂ] ℋ} {Y : ℋ →ₗ[ℂ] ℂ}
    (hYG : ∀ φ : ℋ, Y (G φ) = 0) (Ψ : EigensystemSuperspace ℋ) :
    eigensystemHomotopy G Y (eigensystemHomotopy G Y Ψ) = 0 := by
  conv_lhs => rw [eigensystem_decompose Ψ]; simp [hYG]

end HomotopyAlgebraic

section Homotopy

/-- Orthogonal projection `Π_{K + c K} = (∂_θ θ Π_K, 0; 0, 0)` onto `(K + c K, 0) ⊆ ℋ̂`. -/
noncomputable def cohomologyProj {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (K : Submodule ℂ ℋ) [K.HasOrthogonalProjection] :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ :=
  ((TensorProduct.map (dTheta.comp mulTheta) (K.starProjection : ℋ →ₗ[ℂ] ℋ)).comp
    (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)).prod 0

/-- Definitional unfolding of `cohomologyProj`. -/
theorem cohomologyProj_def {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (K : Submodule ℂ ℋ) [K.HasOrthogonalProjection] :
    cohomologyProj K =
      ((TensorProduct.map (dTheta.comp mulTheta) (K.starProjection : ℋ →ₗ[ℂ] ℋ)).comp
        (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)).prod 0 := by rfl

/-- Explicit six-component formula for `cohomologyProj K`. -/
@[simp] theorem cohomologyProj_mkEigensystem {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (K : Submodule ℂ ℋ) [K.HasOrthogonalProjection]
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    cohomologyProj K (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem (K.starProjection ψ₁) 0 (K.starProjection ψ₃) 0 0 0 := by
  rw [cohomologyProj_def]; apply Prod.ext
  · change TensorProduct.map (dTheta.comp mulTheta) (K.starProjection : ℋ →ₗ[ℂ] ℋ)
        (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂).1 = _
    rw [mkEigensystem_fst, mkEigensystem_fst]
    simp [mulTheta_apply, dTheta_thetaGen, thetaGen_mul_self, thetaGen_mul_ghostGen,
      dTheta_ghostTheta, thetaGen_mul_ghostTheta]
  · change (0 : GhostAlg) = (mkEigensystem (K.starProjection ψ₁) 0 (K.starProjection ψ₃) 0 0 0).2
    rw [mkEigensystem_snd]; simp

/-- `cohomologyProj K` is idempotent. -/
theorem cohomologyProj_isIdempotentElem {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (K : Submodule ℂ ℋ) [K.HasOrthogonalProjection] :
    IsIdempotentElem (cohomologyProj K) := LinearMap.ext fun Ψ ↦ by
  change cohomologyProj K (cohomologyProj K Ψ) = cohomologyProj K Ψ
  conv_lhs => rw [eigensystem_decompose Ψ]
  conv_rhs => rw [eigensystem_decompose Ψ]
  simp [Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _)]

/-- If `comp1 Ψ ∈ Kᗮ` and `compGhost Ψ ∈ Kᗮ`, then `cohomologyProj K Ψ = 0`. -/
theorem cohomologyProj_eq_zero_of_orthogonal {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (K : Submodule ℂ ℋ) [K.HasOrthogonalProjection]
    {Ψ : EigensystemSuperspace ℋ} (h1 : comp1 Ψ ∈ Kᗮ) (h3 : compGhost Ψ ∈ Kᗮ) :
    cohomologyProj K Ψ = 0 := by
  conv_lhs => rw [eigensystem_decompose Ψ]
  rw [cohomologyProj_mkEigensystem, K.starProjection_apply_eq_zero_iff.mpr h1,
    K.starProjection_apply_eq_zero_iff.mpr h3, mkEigensystem_zero]

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Orthogonal projection onto `(ker (H - E • 1) + c ker (H - E • 1), 0)`. -/
noncomputable def eigensystemCohomologyProj (H : ℋ →L[ℂ] ℋ) (E : ℂ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ :=
  let _ := hasOrthogonalProjection_ker (H - E • (1 : ℋ →L[ℂ] ℋ))
  cohomologyProj (H - E • (1 : ℋ →L[ℂ] ℋ)).ker

/-- Agreement of `eigensystemCohomologyProj H E` with `cohomologyProj K` when `ker = K`. -/
theorem eigensystemCohomologyProj_eq_cohomologyProj (H : ℋ →L[ℂ] ℋ) (E : ℂ)
    (K : Submodule ℂ ℋ) [K.HasOrthogonalProjection]
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = K) :
    eigensystemCohomologyProj H E = cohomologyProj K := by rw [eigensystemCohomologyProj]; congr!

/-- Six-component formula for `eigensystemCohomologyProj H E` when `ker = span {ψ}`, `‖ψ‖ = 1`. -/
theorem eigensystemCohomologyProj_mkEigensystem (H : ℋ →L[ℂ] ℋ) (E : ℂ) {ψ : ℋ}
    (hψnorm : ‖ψ‖ = 1) (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    eigensystemCohomologyProj H E (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem (⟪ψ, ψ₁⟫_ℂ • ψ) 0 (⟪ψ, ψ₃⟫_ℂ • ψ) 0 0 0 := by
  rw [eigensystemCohomologyProj_eq_cohomologyProj H E (Submodule.span ℂ {ψ}) hK,
    cohomologyProj_mkEigensystem, Submodule.starProjection_unit_singleton ℂ hψnorm,
    Submodule.starProjection_unit_singleton ℂ hψnorm]

/-- If `comp1 Ψ` and `compGhost Ψ` are orthogonal to `ψ` and `ker = span {ψ}`, then `Π Ψ = 0`. -/
theorem eigensystemCohomologyProj_eq_zero_of_inner_eq_zero (H : ℋ →L[ℂ] ℋ) (E : ℂ) {ψ : ℋ}
    (hψnorm : ‖ψ‖ = 1) (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    {Ψ : EigensystemSuperspace ℋ} (h1 : ⟪ψ, comp1 Ψ⟫_ℂ = 0) (h3 : ⟪ψ, compGhost Ψ⟫_ℂ = 0) :
    eigensystemCohomologyProj H E Ψ = 0 := by
  conv_lhs => rw [eigensystem_decompose Ψ]
  rw [eigensystemCohomologyProj_mkEigensystem H E hψnorm hK, h1, h3, zero_smul,
    mkEigensystem_zero]

/-- The bounded pseudoinverse Green operator `G = (H - E • 1)⁺` under closed range. -/
noncomputable def eigensystemGreen (H : ℋ →L[ℂ] ℋ) (E : ℂ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) : ℋ →L[ℂ] ℋ :=
  (H - E • (1 : ℋ →L[ℂ] ℋ)).moorePenrose hclosed

/-- Definitional unfolding of `eigensystemGreen`. -/
theorem eigensystemGreen_def (H : ℋ →L[ℂ] ℋ) (E : ℂ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    eigensystemGreen H E hclosed = (H - E • (1 : ℋ →L[ℂ] ℋ)).moorePenrose hclosed := by rfl

/-- The evaluation functional `Y = ⟪ψ, ·⟫` vanishes on the image of `G`: `Y ∘L G = 0`. -/
theorem Y_comp_G_eq_zero (H : ℋ →L[ℂ] ℋ) {ψ : ℋ} {E : ℂ} (hψeig : H ψ = E • ψ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    (innerSL ℂ ψ).comp (eigensystemGreen H E hclosed) = 0 := by
  ext φ
  simp only [ContinuousLinearMap.comp_apply, coe_innerSL_apply, zero_apply, eigensystemGreen_def]
  have hker : ψ ∈ (H - E • (1 : ℋ →L[ℂ] ℋ)).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      one_apply_eq_self, hψeig, sub_self]
  exact (Submodule.mem_orthogonal _ _).mp
    ((H - E • (1 : ℋ →L[ℂ] ℋ)).moorePenrose_apply_mem_ker_orthogonal hclosed φ) ψ hker

/-- Pointwise form of `Y ∘L G = 0`. -/
@[simp] theorem innerSL_eigensystemGreen_apply (H : ℋ →L[ℂ] ℋ) {ψ : ℋ} {E : ℂ}
    (hψeig : H ψ = E • ψ) (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (φ : ℋ) : innerSL ℂ ψ (eigensystemGreen H E hclosed φ) = 0 :=
  DFunLike.congr_fun (Y_comp_G_eq_zero H hψeig hclosed) φ

/-- The Green operator `G` annihilates `ψ`. -/
@[simp] theorem eigensystemGreen_apply_eigenvector {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {ψ : ℋ} {E : ℂ} (hψeig : H ψ = E • ψ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    eigensystemGreen H E hclosed ψ = 0 := by
  rcases eq_or_ne ψ 0 with rfl | hψne
  · simp
  · rw [eigensystemGreen_def]
    refine (H - E • (1 : ℋ →L[ℂ] ℋ)).moorePenrose_apply_of_mem_orthogonal_range hclosed ?_
    rw [range_sub_smul_eq_orthogonal_ker_of_isClosed hH hψne hψeig hclosed]
    refine Submodule.le_orthogonal_orthogonal _ ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      one_apply_eq_self, hψeig, sub_self]

/-- The homotopy `h` built from `G = (H - E • 1)⁺` and `Y = innerSL ℂ ψ` squares to zero. -/
theorem eigensystemHomotopy_sq_zero (H : ℋ →L[ℂ] ℋ) {ψ : ℋ} {E : ℂ} (hψeig : H ψ = E • ψ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (Ψ : EigensystemSuperspace ℋ) :
    eigensystemHomotopy (eigensystemGreen H E hclosed : ℋ →ₗ[ℂ] ℋ) (innerSL ℂ ψ : ℋ →ₗ[ℂ] ℂ)
      (eigensystemHomotopy (eigensystemGreen H E hclosed : ℋ →ₗ[ℂ] ℋ)
        (innerSL ℂ ψ : ℋ →ₗ[ℂ] ℂ) Ψ) = 0 :=
  eigensystemHomotopy_sq_zero_of_comp (fun φ ↦ innerSL_eigensystemGreen_apply H hψeig hclosed φ) Ψ

private lemma sub_smul_comp_eigensystemGreen {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {ψ : ℋ} (hψne : ψ ≠ 0) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (φ : ℋ) :
    let _ := hasOrthogonalProjection_ker (H - E • (1 : ℋ →L[ℂ] ℋ))
    (H - E • (1 : ℋ →L[ℂ] ℋ)) (eigensystemGreen H E hclosed φ) =
      φ - (H - E • (1 : ℋ →L[ℂ] ℋ)).ker.starProjection φ := by
  let _ := hasOrthogonalProjection_ker (H - E • (1 : ℋ →L[ℂ] ℋ))
  have : CompleteSpace (H - E • (1 : ℋ →L[ℂ] ℋ)).range := hclosed.completeSpace_coe
  have hI := range_sub_smul_eq_orthogonal_ker_of_isClosed hH hψne hψeig hclosed
  rw [eigensystemGreen_def,
    (H - E • (1 : ℋ →L[ℂ] ℋ)).apply_moorePenrose_eq_starProjection hclosed]
  have hproj : (H - E • (1 : ℋ →L[ℂ] ℋ)).range.starProjection φ =
      (H - E • (1 : ℋ →L[ℂ] ℋ)).kerᗮ.starProjection φ := by congr!
  rw [hproj, Submodule.starProjection_orthogonal_val]

private lemma eigensystemGreen_comp_sub_smul (H : ℋ →L[ℂ] ℋ) (E : ℂ)
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) (φ : ℋ) :
    let _ := hasOrthogonalProjection_ker (H - E • (1 : ℋ →L[ℂ] ℋ))
    eigensystemGreen H E hclosed ((H - E • (1 : ℋ →L[ℂ] ℋ)) φ) =
      φ - (H - E • (1 : ℋ →L[ℂ] ℋ)).ker.starProjection φ := by
  let _ := hasOrthogonalProjection_ker (H - E • (1 : ℋ →L[ℂ] ℋ))
  rw [eigensystemGreen_def]
  have hcomp := DFunLike.congr_fun
    ((H - E • (1 : ℋ →L[ℂ] ℋ)).moorePenrose_comp_eq_starProjection_ker_orthogonal hclosed) φ
  rwa [ContinuousLinearMap.comp_apply, Submodule.starProjection_orthogonal_val] at hcomp

/-- Pointwise anticommutation `[Q̃, h]_+ Ψ = (1 - Π_{H_{Q̃}}) Ψ` under non-degeneracy (`‖ψ‖ = 1`)
and closed range of `H - E • 1`. -/
theorem eigensystemHomotopy_anticomm_apply {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψnorm : ‖ψ‖ = 1) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ))
    (Ψ : EigensystemSuperspace ℋ) :
    let h := eigensystemHomotopy (eigensystemGreen H E hclosed : ℋ →ₗ[ℂ] ℋ)
      (innerSL ℂ ψ : ℋ →ₗ[ℂ] ℂ)
    twistedDiff H ψ E (h Ψ) + h (twistedDiff H ψ E Ψ) =
      Ψ - eigensystemCohomologyProj H E Ψ := by
  dsimp only
  have hψne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψnorm; exact zero_ne_one hψnorm
  let _ := hasOrthogonalProjection_ker (H - E • (1 : ℋ →L[ℂ] ℋ))
  have hproj : ∀ φ : ℋ, (H - E • (1 : ℋ →L[ℂ] ℋ)).ker.starProjection φ = ⟪ψ, φ⟫_ℂ • ψ :=
    fun φ ↦ by
      have hp : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker.starProjection φ =
          (Submodule.span ℂ {ψ}).starProjection φ := by congr!
      rw [hp, Submodule.starProjection_unit_singleton ℂ hψnorm]
  have hYψ : innerSL ℂ ψ ψ = 1 := by simp [coe_innerSL_apply, inner_self_eq_norm_sq_to_K, hψnorm]
  conv_lhs => rw [eigensystem_decompose Ψ]
  conv_rhs => rw [eigensystem_decompose Ψ]
  simp only [eigensystemHomotopy_mkEigensystem, twistedDiff_mkEigensystem,
    ContinuousLinearMap.coe_coe, mkEigensystem_add,
    eigensystemCohomologyProj_mkEigensystem H E hψnorm hK, mkEigensystem_sub,
    zero_add, add_zero, sub_zero, mkEigensystem_inj]
  have hGH2 : eigensystemGreen H E hclosed
      ((H - E • (1 : ℋ →L[ℂ] ℋ)) (compTheta Ψ) - compScalarGhost Ψ • ψ) =
      compTheta Ψ - (H - E • (1 : ℋ →L[ℂ] ℋ)).ker.starProjection (compTheta Ψ) := by
    rw [map_sub, map_smul, eigensystemGreen_apply_eigenvector hH hψeig hclosed, smul_zero,
      sub_zero, eigensystemGreen_comp_sub_smul H E hclosed (compTheta Ψ)]
  refine ⟨?_, ?_, ?_, ?_, by rw [map_smul, hYψ, smul_eq_mul, mul_one], ?_⟩
  · rw [eigensystemGreen_comp_sub_smul H E hclosed (comp1 Ψ), hproj]
  · rw [hGH2, hproj, innerSL_apply_apply, add_sub_cancel]
  · rw [sub_smul_comp_eigensystemGreen hH hψne hψeig hclosed (compGhost Ψ), hproj]
  · rw [sub_smul_comp_eigensystemGreen hH hψne hψeig hclosed (compGhostTheta Ψ), hproj,
      innerSL_apply_apply, neg_smul, sub_neg_eq_add, sub_add_cancel]
  · rw [map_sub, innerSL_apply_apply, inner_eigenvector_sub_smul_apply hH hψeig, zero_sub,
      map_smul, hYψ, smul_eq_mul, mul_one, neg_neg]

/-- Operator anticommutation identity `[Q̃, h]_+ = 1 - Π_{H_{Q̃}}` on `ℋ̂`. -/
theorem eigensystemHomotopy_anticomm {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H) {ψ : ℋ}
    (hψnorm : ‖ψ‖ = 1) {E : ℂ} (hψeig : H ψ = E • ψ)
    (hK : (H - E • (1 : ℋ →L[ℂ] ℋ)).ker = Submodule.span ℂ {ψ})
    (hclosed : IsClosed ((H - E • (1 : ℋ →L[ℂ] ℋ)).range : Set ℋ)) :
    (twistedDiff H ψ E).comp
        (eigensystemHomotopy (eigensystemGreen H E hclosed : ℋ →ₗ[ℂ] ℋ)
          (innerSL ℂ ψ : ℋ →ₗ[ℂ] ℂ)) +
      (eigensystemHomotopy (eigensystemGreen H E hclosed : ℋ →ₗ[ℂ] ℋ)
        (innerSL ℂ ψ : ℋ →ₗ[ℂ] ℂ)).comp (twistedDiff H ψ E) =
      LinearMap.id - eigensystemCohomologyProj H E :=
  LinearMap.ext fun Ψ ↦ eigensystemHomotopy_anticomm_apply hH hψnorm hψeig hK hclosed Ψ

end Homotopy

end Papers.arxiv_2401_17476
