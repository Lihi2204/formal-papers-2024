module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junfeng Liu, "On Invariant subspace for
   hyponormal operators", arXiv:2401.16201, https://arxiv.org/abs/2401.16201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Papers.arxiv_2401_16201.Counterexample1
public import Papers.arxiv_2401_16201.Defs

/-!
# Queries 1, Counterexample 2, and Normal Single-Point Spectrum Theorem (Refuting Case 2)

This module formalizes Section 2 (Queries 1, Counterexample 2, and the normal singleton-spectrum
remark, `main.tex:573-634`) of Junfeng Liu, *On Invariant subspace for hyponormal operators*
(`arXiv:2401.16201`), refuting the claim in Case 2 of Theorem 3.8 of Mecheri
(2022) that a bounded operator with a single-point spectrum must be a scalar multiple of the
identity.

## Main declarations

* `Papers.arxiv_2401_16201.spectrum_smul_one_eq_singleton`: Forward direction
  (`main.tex:578-583`): on any nontrivial complex Banach space `X`, `σ(α I) = {α}` for every
  `α : ℂ`.
* `Papers.arxiv_2401_16201.nilpotentShift01Op`: Counterexample 2 operator `T₁₁` on `SeqL2`
  (`main.tex:591-626`) mapping `x = (x₁, x₂, x₃, ...)` to `(0, x₁, 0, ...)`.
* `Papers.arxiv_2401_16201.spectrum_nilpotentShift01Op`: `σ(T₁₁) = {0}` (`main.tex:627-628`).
* `Papers.arxiv_2401_16201.not_isScalarOperator_nilpotentShift01Op`: `T₁₁` is not a scalar
  multiple of the identity on `SeqL2` (`main.tex:628-629`).
* `Papers.arxiv_2401_16201.not_isMHyponormal_nilpotentShift01Op`: `T₁₁` is not `M`-hyponormal
  (`main.tex:633-634`).
* `Papers.arxiv_2401_16201.eq_smul_one_of_isStarNormal_of_spectrum_eq_singleton`: Positive
  converse for normal operators (`main.tex:631-632`): any normal bounded operator on a complex
  Hilbert space whose spectrum is a singleton `{α}` equals `α I`.

## Source correspondence

* `main.tex:573-588` (Queries 1 and spectrum of `α I`).
* `main.tex:591-630` (Counterexample 2 on `ℓ²`).
* `main.tex:631-634` (Normal operator remark and conclusion).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_16201

open _root_.ContinuousLinearMap
open scoped InnerProductSpace ENNReal

section ScalarSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]

/-- Forward direction in Queries 1 (`main.tex:578-583`): on any nontrivial complex Banach space
`X`, the spectrum of `α I` is `{α}`. -/
theorem spectrum_smul_one_eq_singleton (α : ℂ) :
    spectrum ℂ (α • (1 : X →L[ℂ] X)) = {α} := by
  ext z
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hne
    have hinv_sub : z - α ≠ 0 := sub_ne_zero.mpr hne
    let A : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) z - α • (1 : X →L[ℂ] X)
    let R : X →L[ℂ] X := (z - α)⁻¹ • (1 : X →L[ℂ] X)
    have hAR : A * R = 1 := by
      ext x
      change z • ((z - α)⁻¹ • x) - α • ((z - α)⁻¹ • x) = x
      rw [← sub_smul, smul_smul, mul_inv_cancel₀ hinv_sub, one_smul]
    have hRA : R * A = 1 := by
      ext x
      change (z - α)⁻¹ • (z • x - α • x) = x
      rw [← sub_smul, smul_smul, inv_mul_cancel₀ hinv_sub, one_smul]
    exact hz ⟨⟨A, R, hAR, hRA⟩, rfl⟩
  · rintro rfl
    rw [spectrum.mem_iff]
    rintro ⟨U, hU⟩
    obtain ⟨x, hx0⟩ := exists_ne (0 : X)
    have hUx : (U : X →L[ℂ] X) x = 0 := by
      rw [hU]
      change (z • (1 : X →L[ℂ] X) - z • (1 : X →L[ℂ] X)) x = 0
      simp
    have hx_eq : x = 0 := by
      calc
        x = ((U⁻¹ * U : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) x := by simp
        _ = (↑U⁻¹ : X →L[ℂ] X) ((U : X →L[ℂ] X) x) := rfl
        _ = 0 := by simp [hUx]
    exact hx0 hx_eq

/-- Every scalar operator on a nontrivial complex Banach space has a single-point spectrum. -/
theorem ContinuousLinearMap.IsScalarOperator.exists_spectrum_eq_singleton {T : X →L[ℂ] X}
    (hT : T.IsScalarOperator) : ∃ α : ℂ, spectrum ℂ T = {α} := by
  rcases hT with ⟨α, rfl⟩
  exact ⟨α, spectrum_smul_one_eq_singleton α⟩

end ScalarSpectrum

section Counterexample2

/-- The operator `T₁₁` on `SeqL2` from Counterexample 2 (`main.tex:591-626`), mapping
`x = (x₁, x₂, x₃, ...)` to `(0, x₁, 0, ...)`. -/
@[expose] noncomputable def nilpotentShift01Op : SeqL2 →L[ℂ] SeqL2 :=
  rankOneOp seqBasis0 seqBasis1

/-- Unfolding lemma for `nilpotentShift01Op`. -/
theorem nilpotentShift01Op_def :
    nilpotentShift01Op = rankOneOp seqBasis0 seqBasis1 :=
  rfl

/-- Pointwise evaluation of `nilpotentShift01Op` (`main.tex:603-626`). -/
@[simp, grind =]
theorem nilpotentShift01Op_apply (x : SeqL2) :
    nilpotentShift01Op x = (x 0) • seqBasis1 := by
  simp [nilpotentShift01Op]

/-- `nilpotentShift01Op` squares to zero (`nilpotentShift01Op ^ 2 = 0`). -/
theorem nilpotentShift01Op_sq : nilpotentShift01Op ^ 2 = 0 :=
  rankOneOp_sq_of_inner_eq_zero inner_seqBasis0_seqBasis1

/-- `nilpotentShift01Op` is nilpotent of index `2`. -/
theorem isNilpotentOfIndexTwo_nilpotentShift01Op : nilpotentShift01Op.IsNilpotentOfIndexTwo := by
  rw [isNilpotentOfIndexTwo_iff_ne_zero_and_sq_eq_zero]
  refine ⟨?_, nilpotentShift01Op_sq⟩
  intro h0
  have hval : nilpotentShift01Op seqBasis0 = 0 :=
    congrArg (fun f : SeqL2 →L[ℂ] SeqL2 ↦ f seqBasis0) h0
  rw [nilpotentShift01Op_apply, seqBasis0_apply_zero, one_smul] at hval
  exact seqBasis1_ne_zero hval

/-- Counterexample 2 (`main.tex:627-628`): the spectrum of `nilpotentShift01Op` consists of only
one point, namely `σ(T₁₁) = {0}`. -/
theorem spectrum_nilpotentShift01Op : spectrum ℂ nilpotentShift01Op = {0} :=
  spectrum_rankOneOp_of_inner_eq_zero seqBasis0_ne_zero inner_seqBasis0_seqBasis1

/-- Counterexample 2 (`main.tex:628-629`): `nilpotentShift01Op` is not a scalar multiple of the
identity operator on `SeqL2`. -/
theorem not_isScalarOperator_nilpotentShift01Op : ¬ nilpotentShift01Op.IsScalarOperator :=
  not_isScalarOperator_rankOneOp_of_inner_eq_zero
    seqBasis0_ne_zero seqBasis1_ne_zero inner_seqBasis0_seqBasis1

/-- Counterexample 2 (`main.tex:633-634`): `nilpotentShift01Op` is not `M`-hyponormal, since
`seqBasis1 ∈ ker T₁₁` whereas `T₁₁* seqBasis1 = seqBasis0 ≠ 0`. -/
theorem not_isMHyponormal_nilpotentShift01Op : ¬ IsMHyponormal nilpotentShift01Op := by
  intro hM
  have hadj : nilpotentShift01Op.adjoint seqBasis1 = seqBasis0 := by
    rw [nilpotentShift01Op, adjoint_rankOneOp, rankOneOp_apply, inner_seqBasis1_self, one_smul]
  have hker : seqBasis1 ∈ LinearMap.ker (nilpotentShift01Op : SeqL2 →ₗ[ℂ] SeqL2) := by
    rw [LinearMap.mem_ker]
    change nilpotentShift01Op seqBasis1 = 0
    rw [nilpotentShift01Op_apply, seqBasis1_apply_zero, zero_smul]
  have hker_adj :
      seqBasis1 ∈ LinearMap.ker (nilpotentShift01Op.adjoint : SeqL2 →ₗ[ℂ] SeqL2) :=
    hM.ker_le_ker_adjoint hker
  rw [LinearMap.mem_ker] at hker_adj
  change nilpotentShift01Op.adjoint seqBasis1 = 0 at hker_adj
  rw [hadj] at hker_adj
  exact seqBasis0_ne_zero hker_adj

end Counterexample2

section NormalSinglePointSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Remark at `main.tex:631-632`: if a bounded operator `A` on a complex Hilbert space is normal
(`IsStarNormal A`) and its spectrum `σ(A)` consists of a single point `{α}`, then `A = α I`. -/
theorem eq_smul_one_of_isStarNormal_of_spectrum_eq_singleton {A : H →L[ℂ] H}
    (hA : IsStarNormal A) {α : ℂ} (hspec : spectrum ℂ A = {α}) :
    A = α • (1 : H →L[ℂ] H) := by
  let B : H →L[ℂ] H := A - α • (1 : H →L[ℂ] H)
  have hB_norm : IsStarNormal B := by
    refine ⟨?_⟩
    change Commute (star (A - α • (1 : H →L[ℂ] H))) (A - α • (1 : H →L[ℂ] H))
    simp only [Commute, SemiconjBy, star_sub, star_smul, star_one, sub_mul, mul_sub, one_mul,
      mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      mul_comm (star α) α, hA.star_comm_self.eq]
    abel
  have hB_spec : spectrum ℂ B = {0} := by
    ext z
    simp only [Set.mem_singleton_iff, spectrum.mem_iff]
    have hshift :
        algebraMap ℂ (H →L[ℂ] H) z - B = algebraMap ℂ (H →L[ℂ] H) (z + α) - A := by
      simp only [B, map_add, Algebra.algebraMap_eq_smul_one]
      abel
    rw [hshift]
    have hmem : ¬ IsUnit (algebraMap ℂ (H →L[ℂ] H) (z + α) - A) ↔ z + α ∈ spectrum ℂ A :=
      Iff.rfl
    rw [hmem, hspec, Set.mem_singleton_iff, add_eq_right]
  have hrad : spectralRadius ℂ B = 0 := by
    rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, hB_spec]
    simp
  have hB_normaloid : B.IsNormaloid := hB_norm.isSubnormal.isNormaloid
  have hnn_coe : (‖B‖₊ : ℝ≥0∞) = 0 := by
    rw [← (isNormaloid_iff_spectralRadius_eq_nnnorm B).mp hB_normaloid, hrad]
  have hB0 : B = 0 := nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hnn_coe)
  exact sub_eq_zero.mp hB0

end NormalSinglePointSpectrum

end Papers.arxiv_2401_16201
