module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Discrete Linear
   Canonical Transform on Graphs: Uncertainty Principle and Sampling", arXiv:2403.19660 (v1),
   https://arxiv.org/abs/2403.19660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2403_19660.GLCT

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sampling Theory and Perfect Recovery in the Graph Linear Canonical Domain

Sampling, bandlimitation, Moore–Penrose pseudoinverse recovery, cardinality obstructions, and
dual-domain graph shift operators for discrete graph linear canonical transform (GLCT) signals on
`EuclideanSpace ℂ ι`, proved under standard Lean axioms.

## Main declarations

- **Bandlimited subspace (`iglctSubmatrix`, `glctSubmatrix`, `bandlimitedSubspace`)**:
  orthonormal-column and spectral-projector factorizations, spectral support characterization,
  preprocessing filter membership, closedness, and `finrank_bandlimitedSubspace`.
- **Projection criterion & operator-norm inversion**: `range_and_idempotent_iff_interpRecovery`,
  `range_and_idempotent_iff_interpRecovery_samplingMatrix`,
  `isUnit_one_sub_compl_vertexProj_mul_spectralProj`, and
  `inv_one_sub_compl_mul_spectralProj_vertexProj_eq_self`.
- **Moore–Penrose pseudoinverse recovery (`IsQualifiedSampling`, `recoveryPinv`,
  `recoveryMatrix`)**: `pinv_mul_spectralProj_eq_recoveryMatrix`, `recoveryPinv_mul_self_eq_one`,
  `range_recoveryMatrix_eq_bandlimitedSubspace`, `recoveryMatrix_mul_idempotent`,
  `interpRecovery_recoveryMatrix_eq_self`, `not_perfectRecovery_of_card_lt`, and
  `exists_injective_isQualifiedSampling`.
- **Sampled shift operator (`glctShiftMatrix`, `sampledShiftMatrix`)**:
  `glctShiftMatrix_eq_adj_of_eigendecomp`, `glctShiftMatrix_mem_bandlimitedSubspace`,
  `recoveryPinv_sampledSignal_eq_glctSubmatrix`, `sampledSignal_eq_inv_recoveryPinv`,
  `sampledShiftMatrix_eq_inv_mul_diagonal_mul`, `sampledShiftMatrix_sampledSignal_eq`, and
  `sampledSignal_sub_sampledShiftMatrix_eq`.

## Source correspondence

Corresponds to `elsarticle-template.tex` (`arXiv:2403.19660v1`),
Section `\label{4}` (Sampling Theory of the GLCT, `L405–523`):
- Subsection 4.1 (`M`-Bandlimited Graph Signals, `L414–431`, Eq. (23), Definition 2):
  `iglctSubmatrix`, `glctSubmatrix`, `bandlimitedSubspace`,
  `iglctTransform_spectralDiag_glctTransform_eq_spectralProj`,
  `spectralProj_mem_bandlimitedSubspace`, `mem_bandlimitedSubspace_iff`,
  `mem_bandlimitedSubspace_iff_glctTransform`, `bandlimitedSubspace_eq_range_iglctSubmatrix`,
  `isClosed_bandlimitedSubspace`, `finrank_bandlimitedSubspace`.
- Subsection 4.2 (Sampling and Perfect Recovery, `L433–484`, Theorem 2 `\label{thm2}`, Eq. (24)
  `\label{recovery}`, Theorem 3 `\label{thm3}`, Eq. (25), Remark 3):
  `range_and_idempotent_iff_interpRecovery`,
  `range_and_idempotent_iff_interpRecovery_samplingMatrix`,
  `sub_compl_mul_spectralProj_eq_vertexProj`, `vertexProj_eq_vertexProj_mul_spectralProj`,
  `isUnit_one_sub_compl_vertexProj_mul_spectralProj`,
  `inv_one_sub_compl_mul_spectralProj_vertexProj_eq_self`, `IsQualifiedSampling`, `recoveryPinv`,
  `recoveryMatrix`, `pinv_mul_spectralProj_eq_recoveryMatrix`, `pinv_mul_glct_spectralDiag_eq`,
  `recoveryPinv_mul_self_eq_one`, `rank_recoveryPinv_of_isQualifiedSampling`,
  `range_recoveryMatrix_eq_bandlimitedSubspace`, `recoveryMatrix_mul_idempotent`,
  `interpRecovery_recoveryMatrix_eq_self`, `rank_recoveryPinv_mul_le_and_le_card`,
  `recoveryPinv_mul_ne_one_of_card_lt`, `not_perfectRecovery_of_card_lt`,
  `isUnit_mul_iglctSubmatrix_of_isQualifiedSampling`,
  `recoveryPinv_eq_inv_of_isQualifiedSampling`, `exists_injective_isQualifiedSampling`.
- Subsection 4.3 (Qualified Sampling Operator, `L486–522`, Eq. (26), Theorem 4 `\label{thm4}`,
  Eq. (27)): `glctShiftMatrix`, `glctShiftMatrix_eq_adj_of_eigendecomp`,
  `glctShiftMatrix_mem_bandlimitedSubspace`, `recoveryPinv_sampledSignal_eq_glctSubmatrix`,
  `sampledSignal_eq_inv_recoveryPinv`, `isUnit_recoveryPinv_of_isQualifiedSampling`,
  `sampledShiftMatrix`, `sampledShiftMatrix_eq_inv_mul_diagonal_mul`,
  `sampledShiftMatrix_sampledSignal_eq`, `sampledSignal_sub_sampledShiftMatrix_eq_factorized`,
  `sampledSignal_sub_sampledShiftMatrix_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2403_19660

section InternalHelpers

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul 2 2 2]; rfl

private lemma toEuclideanLin_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℂ n) : (1 : Matrix n n ℂ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_apply_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (i : m) :
    A.toEuclideanLin x i = (A *ᵥ x.ofLp) i := rfl

private lemma toEuclideanLin_injective {m n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (Matrix.toEuclideanLin : Matrix m n ℂ →
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m) := by
  intro A B hAB; ext i j
  have hcol := congrArg (fun v : EuclideanSpace ℂ m ↦ v i)
    (LinearMap.congr_fun hAB (PiLp.single 2 j (1 : ℂ)))
  simpa [toEuclideanLin_apply_coord, PiLp.single_apply, Matrix.mulVec, dotProduct] using hcol

end InternalHelpers

/-! ### 1. Bandlimited Graph Signals and Spectral Submatrices -/

section BandlimitedSignals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Column submatrix `O^{-M}_F : Matrix ι F ℂ` of `(O : Matrix ι ι ℂ)ᴴ` on `F : Finset ι`. -/
def iglctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) : Matrix ι F ℂ :=
  ((O : Matrix ι ι ℂ)ᴴ).submatrix id Subtype.val
theorem iglctSubmatrix_def (O : unitaryGroup ι ℂ) (F : Finset ι) :
    iglctSubmatrix O F = ((O : Matrix ι ι ℂ)ᴴ).submatrix id Subtype.val := by rfl
@[simp] theorem iglctSubmatrix_apply (O : unitaryGroup ι ℂ) (F : Finset ι) (i : ι) (j : F) :
    iglctSubmatrix O F i j = star ((O : Matrix ι ι ℂ) j.1 i) := by simp [iglctSubmatrix_def]

/-- Row submatrix `O^M_F : Matrix F ι ℂ` of `(O : Matrix ι ι ℂ)` on `F : Finset ι`. -/
def glctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) : Matrix F ι ℂ :=
  (O : Matrix ι ι ℂ).submatrix Subtype.val id
theorem glctSubmatrix_def (O : unitaryGroup ι ℂ) (F : Finset ι) :
    glctSubmatrix O F = (O : Matrix ι ι ℂ).submatrix Subtype.val id := by rfl
@[simp] theorem glctSubmatrix_apply (O : unitaryGroup ι ℂ) (F : Finset ι) (i : F) (j : ι) :
    glctSubmatrix O F i j = (O : Matrix ι ι ℂ) i.1 j := by rfl
/-- `glctSubmatrix O F` equals `(iglctSubmatrix O F)ᴴ`. -/
theorem glctSubmatrix_eq_conjTranspose_iglctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) :
    glctSubmatrix O F = (iglctSubmatrix O F)ᴴ := by
  rw [iglctSubmatrix_def, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
    glctSubmatrix_def]
@[simp] theorem glctSubmatrix_toEuclideanLin_apply (O : unitaryGroup ι ℂ) (F : Finset ι)
    (x : EuclideanSpace ℂ ι) (i : F) :
    (glctSubmatrix O F).toEuclideanLin x i = glctTransform O x i.1 := by
  rw [glctTransform_def, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  simp [glctSubmatrix_apply]

/-- The columns of `iglctSubmatrix O F` are orthonormal: `(O^{-M}_F)ᴴ * O^{-M}_F = 1`. -/
@[simp] theorem iglctSubmatrix_conjTranspose_mul_self (O : unitaryGroup ι ℂ) (F : Finset ι) :
    (iglctSubmatrix O F)ᴴ * iglctSubmatrix O F = 1 := by
  have hO : (O : Matrix ι ι ℂ) * (O : Matrix ι ι ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp O.2
  rw [← glctSubmatrix_eq_conjTranspose_iglctSubmatrix]; ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M : Matrix ι ι ℂ ↦ M i.1 j.1) hO
@[simp] theorem glctSubmatrix_mul_iglctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) :
    glctSubmatrix O F * iglctSubmatrix O F = 1 := by
  rw [glctSubmatrix_eq_conjTranspose_iglctSubmatrix, iglctSubmatrix_conjTranspose_mul_self]
/-- Outer-product identity `iglctSubmatrix O F * (iglctSubmatrix O F)ᴴ = spectralProj O F`. -/
theorem iglctSubmatrix_mul_conjTranspose (O : unitaryGroup ι ℂ) (F : Finset ι) :
    iglctSubmatrix O F * (iglctSubmatrix O F)ᴴ = spectralProj O F := by
  rw [← glctSubmatrix_eq_conjTranspose_iglctSubmatrix, spectralProj_def, spectralDiag_def]
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [iglctSubmatrix_apply, glctSubmatrix_apply, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilter : Finset.filter (fun k : ι ↦ k ∈ F) Finset.univ = F := by ext k; simp
  rw [hfilter, ← Finset.sum_coe_sort F]
/-- Product identity `iglctSubmatrix O F * glctSubmatrix O F = spectralProj O F`. -/
theorem iglctSubmatrix_mul_glctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) :
    iglctSubmatrix O F * glctSubmatrix O F = spectralProj O F := by
  rw [glctSubmatrix_eq_conjTranspose_iglctSubmatrix, iglctSubmatrix_mul_conjTranspose]

/-- Isometric embedding property: `iglctSubmatrix O F` preserves the Euclidean norm on `ℂ^F`. -/
@[simp] theorem norm_iglctSubmatrix_toEuclideanLin (O : unitaryGroup ι ℂ) (F : Finset ι)
    (c : EuclideanSpace ℂ F) : ‖(iglctSubmatrix O F).toEuclideanLin c‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hinner := (iglctSubmatrix O F).inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℂ) c
  rw [toEuclideanLin_one_apply, Matrix.mul_one, iglctSubmatrix_conjTranspose_mul_self,
    toEuclideanLin_one_apply] at hinner
  rw [hinner]
/-- Under `Matrix.Norms.L2Operator`, `‖iglctSubmatrix O F‖ ≤ 1`. -/
theorem l2_opNorm_iglctSubmatrix_le_one (O : unitaryGroup ι ℂ) (F : Finset ι) :
    ‖iglctSubmatrix O F‖ ≤ 1 := by
  have hsq : ‖iglctSubmatrix O F‖ * ‖iglctSubmatrix O F‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (iglctSubmatrix O F),
      iglctSubmatrix_conjTranspose_mul_self]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (iglctSubmatrix O F)]
/-- Exact column rank `(iglctSubmatrix O F).rank = Fintype.card F`. -/
@[simp] theorem rank_iglctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) :
    (iglctSubmatrix O F).rank = Fintype.card F :=
  (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (iglctSubmatrix O F)).mp (by simp)

/-- Closed subspace of GLCT-bandlimited graph signals supported on `F : Finset ι`. -/
def bandlimitedSubspace (O : unitaryGroup ι ℂ) (F : Finset ι) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  LinearMap.range (spectralProj O F).toEuclideanLin
theorem bandlimitedSubspace_def (O : unitaryGroup ι ℂ) (F : Finset ι) :
    bandlimitedSubspace O F = LinearMap.range (spectralProj O F).toEuclideanLin := by rfl
/-- Three-stage bandlimiting filter identity: forward GLCT, masking by `spectralDiag F`, and
inverse GLCT equals `(spectralProj O F).toEuclideanLin`. -/
theorem iglctTransform_spectralDiag_glctTransform_eq_spectralProj (O : unitaryGroup ι ℂ)
    (F : Finset ι) (y : EuclideanSpace ℂ ι) :
    iglctTransform O ((spectralDiag F).toEuclideanLin (glctTransform O y)) =
      (spectralProj O F).toEuclideanLin y := by
  rw [iglctTransform_def, glctTransform_def, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, ← spectralProj_def]
/-- Bandlimiting preprocessing produces a signal in `bandlimitedSubspace O F`. -/
theorem spectralProj_mem_bandlimitedSubspace (O : unitaryGroup ι ℂ) (F : Finset ι)
    (y : EuclideanSpace ℂ ι) : (spectralProj O F).toEuclideanLin y ∈ bandlimitedSubspace O F :=
  ⟨y, rfl⟩
/-- Fixed-point characterization of `bandlimitedSubspace O F` via spectral localization. -/
@[simp] theorem mem_bandlimitedSubspace_iff {O : unitaryGroup ι ℂ} {F : Finset ι}
    {x : EuclideanSpace ℂ ι} :
    x ∈ bandlimitedSubspace O F ↔ (spectralProj O F).toEuclideanLin x = x := by
  rw [bandlimitedSubspace_def, LinearMap.mem_range]; refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
  rintro ⟨y, rfl⟩; rw [← toEuclideanLin_mul_apply, spectralProj_mul_self]

/-- Spectral-coefficient characterization: `x ∈ bandlimitedSubspace O F` if and only if all GLCT
coefficients outside `F` vanish. -/
theorem mem_bandlimitedSubspace_iff_glctTransform (O : unitaryGroup ι ℂ) (F : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    x ∈ bandlimitedSubspace O F ↔ ∀ i ∉ F, glctTransform O x i = 0 := by
  rw [mem_bandlimitedSubspace_iff, ← iglctTransform_spectralDiag_glctTransform_eq_spectralProj]
  refine ⟨fun hx i hiF ↦ ?_, fun h ↦ ?_⟩
  · have hhat : (spectralDiag F).toEuclideanLin (glctTransform O x) = glctTransform O x := by
      simpa only [glctTransform_iglctTransform] using congrArg (glctTransform O) hx
    simpa [spectralDiag_def, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal, hiF] using
      (congrArg (fun v : EuclideanSpace ℂ ι ↦ v i) hhat).symm
  · have hhat : (spectralDiag F).toEuclideanLin (glctTransform O x) = glctTransform O x := by
      ext i; rw [spectralDiag_def, toEuclideanLin_apply_coord, Matrix.mulVec_diagonal]
      by_cases hiF : i ∈ F <;> simp [hiF, h]
    rw [hhat, iglctTransform_glctTransform]

/-- `bandlimitedSubspace O F` equals the range of `(iglctSubmatrix O F).toEuclideanLin`. -/
theorem bandlimitedSubspace_eq_range_iglctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) :
    bandlimitedSubspace O F = LinearMap.range (iglctSubmatrix O F).toEuclideanLin := by
  ext x; rw [mem_bandlimitedSubspace_iff, LinearMap.mem_range]
  refine ⟨fun hx ↦ ⟨(glctSubmatrix O F).toEuclideanLin x, ?_⟩, ?_⟩
  · rw [← toEuclideanLin_mul_apply, iglctSubmatrix_mul_glctSubmatrix, hx]
  · rintro ⟨c, rfl⟩
    rw [← iglctSubmatrix_mul_conjTranspose, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
      iglctSubmatrix_conjTranspose_mul_self, Matrix.mul_one]
/-- Synthesis of `x ∈ bandlimitedSubspace O F` from `(glctSubmatrix O F).toEuclideanLin x`. -/
theorem iglctSubmatrix_glctSubmatrix_eq_self_of_mem (O : unitaryGroup ι ℂ) (F : Finset ι)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    (iglctSubmatrix O F).toEuclideanLin ((glctSubmatrix O F).toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul_apply, iglctSubmatrix_mul_glctSubmatrix,
    mem_bandlimitedSubspace_iff.mp hx]
/-- `bandlimitedSubspace O F` is a closed subspace of `EuclideanSpace ℂ ι`. -/
theorem isClosed_bandlimitedSubspace (O : unitaryGroup ι ℂ) (F : Finset ι) :
    IsClosed (bandlimitedSubspace O F : Set (EuclideanSpace ℂ ι)) :=
  (bandlimitedSubspace O F).isClosed_of_finiteDimensional
/-- Exact dimension formula `Module.finrank ℂ (bandlimitedSubspace O F) = Fintype.card F`. -/
@[simp] theorem finrank_bandlimitedSubspace (O : unitaryGroup ι ℂ) (F : Finset ι) :
    Module.finrank ℂ (bandlimitedSubspace O F) = Fintype.card F := by
  rw [bandlimitedSubspace_eq_range_iglctSubmatrix, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    rank_iglctSubmatrix]

end BandlimitedSignals

/-! ### 2. Projection Recovery Characterization and Vertex-Projector Inversion -/

section SamplingSurjective
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
/-- For injective `s : κ → ι`, `(samplingMatrix s).toEuclideanLin` is surjective. -/
theorem surjective_samplingMatrix_toEuclideanLin {s : κ → ι} (hs : Function.Injective s) :
    Function.Surjective (samplingMatrix s).toEuclideanLin := by
  classical
  cases nonempty_fintype κ; intro z; refine ⟨((samplingMatrix s)ᴴ).toEuclideanLin z, ?_⟩
  rw [← toEuclideanLin_mul_apply, samplingMatrix_mul_conjTranspose hs, toEuclideanLin_one_apply]
end SamplingSurjective

section ProjectionAndVertexRecovery
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Projection characterization of perfect linear recovery: for surjective `D.toEuclideanLin` and
`R : Matrix ι κ ℂ`, `R` spans `bandlimitedSubspace O F` with idempotent `R * D` if and only if `R`
maps into `bandlimitedSubspace O F` and `interpRecovery R D` fixes `bandlimitedSubspace O F`. -/
theorem range_and_idempotent_iff_interpRecovery (O : unitaryGroup ι ℂ) (F : Finset ι)
    {D : Matrix κ ι ℂ} (hD : Function.Surjective D.toEuclideanLin) (R : Matrix ι κ ℂ) :
    (LinearMap.range R.toEuclideanLin = bandlimitedSubspace O F ∧ (R * D) * (R * D) = R * D) ↔
      (LinearMap.range R.toEuclideanLin ≤ bandlimitedSubspace O F ∧
        ∀ x ∈ bandlimitedSubspace O F, interpRecovery R D x = x) := by
  refine ⟨fun ⟨hrange, hidem⟩ ↦ ⟨hrange.le, fun x hx ↦ ?_⟩, fun ⟨hle, hrec⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← hrange, LinearMap.mem_range] at hx; obtain ⟨z, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hD z
    rw [interpRecovery_eq_mul, ← toEuclideanLin_mul_apply R D y,
      ← toEuclideanLin_mul_apply (R * D) (R * D) y, hidem]
  · refine le_antisymm hle fun x hx ↦ ?_
    rw [← hrec x hx, interpRecovery_def]; exact ⟨sampledSignal D x, rfl⟩
  · refine toEuclideanLin_injective (LinearMap.ext fun y ↦ ?_)
    have hmem : (R * D).toEuclideanLin y ∈ bandlimitedSubspace O F := by
      rw [toEuclideanLin_mul_apply]; exact hle ⟨D.toEuclideanLin y, rfl⟩
    rw [toEuclideanLin_mul_apply, ← interpRecovery_eq_mul, hrec _ hmem]
/-- Specialization of `range_and_idempotent_iff_interpRecovery` to `samplingMatrix s`. -/
theorem range_and_idempotent_iff_interpRecovery_samplingMatrix (O : unitaryGroup ι ℂ)
    (F : Finset ι) {s : κ → ι} (hs : Function.Injective s) (R : Matrix ι κ ℂ) :
    (LinearMap.range R.toEuclideanLin = bandlimitedSubspace O F ∧
        (R * samplingMatrix s) * (R * samplingMatrix s) = R * samplingMatrix s) ↔
      (LinearMap.range R.toEuclideanLin ≤ bandlimitedSubspace O F ∧
        ∀ x ∈ bandlimitedSubspace O F, interpRecovery R (samplingMatrix s) x = x) :=
  range_and_idempotent_iff_interpRecovery O F (surjective_samplingMatrix_toEuclideanLin hs) R
end ProjectionAndVertexRecovery

section VertexProjectorInversion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- On `bandlimitedSubspace O F`, `1 - vertexProj Sᶜ * spectralProj O F` equals `vertexProj S`. -/
theorem sub_compl_mul_spectralProj_eq_vertexProj (O : unitaryGroup ι ℂ) (S F : Finset ι)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    (1 - vertexProj Sᶜ * spectralProj O F).toEuclideanLin x =
      (vertexProj S).toEuclideanLin x := by
  have hS : 1 - vertexProj Sᶜ = vertexProj S := (eq_sub_of_add_eq (vertexProj_add_compl S)).symm
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, mem_bandlimitedSubspace_iff.mp hx,
    ← LinearMap.sub_apply, ← map_sub, hS]
/-- On `bandlimitedSubspace O F`, `vertexProj S` acts as `vertexProj S * spectralProj O F`. -/
theorem vertexProj_eq_vertexProj_mul_spectralProj (O : unitaryGroup ι ℂ) (S F : Finset ι)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    (vertexProj S).toEuclideanLin x = (vertexProj S * spectralProj O F).toEuclideanLin x := by
  rw [toEuclideanLin_mul_apply, mem_bandlimitedSubspace_iff.mp hx]
/-- When `‖vertexProj Sᶜ * spectralProj O F‖ < 1`, `1 - vertexProj Sᶜ * spectralProj O F` is
invertible. -/
theorem isUnit_one_sub_compl_vertexProj_mul_spectralProj {O : unitaryGroup ι ℂ} {S F : Finset ι}
    (h : ‖vertexProj Sᶜ * spectralProj O F‖ < 1) :
    IsUnit (1 - vertexProj Sᶜ * spectralProj O F) := by
  refine Matrix.isUnit_of_l2_opNorm_sub_one_lt_one ?_
  have hsub : (1 - vertexProj Sᶜ * spectralProj O F) - 1 =
      -(vertexProj Sᶜ * spectralProj O F) := by abel
  rwa [hsub, norm_neg]
/-- Exact recovery via `(1 - vertexProj Sᶜ * spectralProj O F)⁻¹` when
`‖vertexProj Sᶜ * spectralProj O F‖ < 1` and `x ∈ bandlimitedSubspace O F`. -/
theorem inv_one_sub_compl_mul_spectralProj_vertexProj_eq_self {O : unitaryGroup ι ℂ}
    {S F : Finset ι} (h : ‖vertexProj Sᶜ * spectralProj O F‖ < 1) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ bandlimitedSubspace O F) :
    ((1 - vertexProj Sᶜ * spectralProj O F)⁻¹).toEuclideanLin ((vertexProj S).toEuclideanLin x) =
      x := by
  let M : Matrix ι ι ℂ := 1 - vertexProj Sᶜ * spectralProj O F
  have hdet : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isUnit_one_sub_compl_vertexProj_mul_spectralProj h)
  rw [← sub_compl_mul_spectralProj_eq_vertexProj O S F hx, ← toEuclideanLin_mul_apply,
    M.nonsing_inv_mul hdet, toEuclideanLin_one_apply]
end VertexProjectorInversion

/-! ### 3. Moore–Penrose Pseudoinverse Factorization and Qualified Sampling -/

section PseudoinverseDefs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
/-- Qualification predicate: `D * iglctSubmatrix O F` has full column rank `Fintype.card F`. -/
def IsQualifiedSampling (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : Prop :=
  (D * iglctSubmatrix O F).rank = Fintype.card F
theorem isQualifiedSampling_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    IsQualifiedSampling D O F ↔ (D * iglctSubmatrix O F).rank = Fintype.card F := Iff.rfl
@[simp] theorem isQualifiedSampling_iff {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι} :
    IsQualifiedSampling D O F ↔ (D * iglctSubmatrix O F).rank = Fintype.card F := Iff.rfl
/-- Under `IsQualifiedSampling D O F`, `(D * iglctSubmatrix O F).mulVec` is injective. -/
theorem IsQualifiedSampling.mulVec_injective {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) :
    Function.Injective (D * iglctSubmatrix O F).mulVec :=
  (Matrix.rank_eq_card_iff_mulVec_injective (D * iglctSubmatrix O F)).mp hD

variable [Fintype κ]
/-- Spectral-domain pseudoinverse `P = (D * iglctSubmatrix O F).pinv : Matrix F κ ℂ`. -/
def recoveryPinv (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : Matrix F κ ℂ :=
  (D * iglctSubmatrix O F).pinv
theorem recoveryPinv_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    recoveryPinv D O F = (D * iglctSubmatrix O F).pinv := by rfl
/-- Canonical GLCT interpolation matrix `R = iglctSubmatrix O F * recoveryPinv D O F`. -/
def recoveryMatrix (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) : Matrix ι κ ℂ :=
  iglctSubmatrix O F * recoveryPinv D O F
theorem recoveryMatrix_def (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    recoveryMatrix D O F = iglctSubmatrix O F * recoveryPinv D O F := by rfl
/-- Moore–Penrose factorization `(D * spectralProj O F).pinv = recoveryMatrix D O F`. -/
theorem pinv_mul_spectralProj_eq_recoveryMatrix (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) : (D * spectralProj O F).pinv = recoveryMatrix D O F := by
  let U : Matrix ι F ℂ := iglctSubmatrix O F; let C : Matrix κ F ℂ := D * U
  have hUU : Uᴴ * U = 1 := iglctSubmatrix_conjTranspose_mul_self O F
  have hA : D * spectralProj O F = C * Uᴴ := by
    rw [← iglctSubmatrix_mul_conjTranspose, ← Matrix.mul_assoc]
  have hAG : (C * Uᴴ) * (U * C.pinv) = C * C.pinv := by
    calc (C * Uᴴ) * (U * C.pinv) = C * (Uᴴ * U) * C.pinv := by simp only [Matrix.mul_assoc]
      _ = C * C.pinv := by rw [hUU, Matrix.mul_one]
  have hGA : (U * C.pinv) * (C * Uᴴ) = U * (C.pinv * C) * Uᴴ := by simp only [Matrix.mul_assoc]
  rw [hA, recoveryMatrix_def, recoveryPinv_def]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr ?_)
  refine ⟨by rw [hAG, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self], ?_,
    hAG ▸ Matrix.isHermitian_mul_pinv C,
    hGA ▸ Matrix.isHermitian_mul_mul_conjTranspose U (Matrix.isHermitian_pinv_mul C)⟩
  calc (U * C.pinv) * (C * Uᴴ) * (U * C.pinv)
      = U * (C.pinv * C) * (Uᴴ * U) * C.pinv := by rw [hGA]; simp only [Matrix.mul_assoc]
    _ = U * C.pinv := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
/-- Expanded Moore–Penrose pseudoinverse identity with explicit GLCT spectral diagonalization. -/
theorem pinv_mul_glct_spectralDiag_eq (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    (D * ((O : Matrix ι ι ℂ)ᴴ * spectralDiag F * (O : Matrix ι ι ℂ))).pinv =
      iglctSubmatrix O F * (D * iglctSubmatrix O F).pinv := by
  rw [← spectralProj_def, pinv_mul_spectralProj_eq_recoveryMatrix, recoveryMatrix_def,
    recoveryPinv_def]
/-- Left-inverse identity `P * (D * O^{-M}_F) = 1` under `IsQualifiedSampling D O F`. -/
theorem recoveryPinv_mul_self_eq_one {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) : recoveryPinv D O F * (D * iglctSubmatrix O F) = 1 := by
  let C : Matrix κ F ℂ := D * iglctSubmatrix O F
  have hdet : IsUnit (Cᴴ * C).det := (Cᴴ * C).isUnit_iff_isUnit_det.mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card C).mpr hD)
  rw [recoveryPinv_def, Matrix.pinv_eq_of_mulVec_injective hD.mulVec_injective,
    Matrix.mul_assoc, (Cᴴ * C).nonsing_inv_mul hdet]
/-- Under `IsQualifiedSampling D O F`, `recoveryPinv D O F` has full rank `Fintype.card F`. -/
theorem rank_recoveryPinv_of_isQualifiedSampling {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) :
    (recoveryPinv D O F).rank = Fintype.card F := by rw [recoveryPinv_def, Matrix.rank_pinv, hD]
/-- Under `IsQualifiedSampling D O F`, `recoveryMatrix D O F * D` is idempotent. -/
theorem recoveryMatrix_mul_idempotent {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ} {F : Finset ι}
    (hD : IsQualifiedSampling D O F) :
    (recoveryMatrix D O F * D) * (recoveryMatrix D O F * D) = recoveryMatrix D O F * D := by
  calc (recoveryMatrix D O F * D) * (recoveryMatrix D O F * D)
      = iglctSubmatrix O F * (recoveryPinv D O F * (D * iglctSubmatrix O F)) *
          recoveryPinv D O F * D := by simp only [recoveryMatrix_def, Matrix.mul_assoc]
    _ = recoveryMatrix D O F * D := by
        rw [recoveryPinv_mul_self_eq_one hD, Matrix.mul_one, ← recoveryMatrix_def]
/-- Rank upper-bound chain `(P * (D * O^{-M}_F)).rank ≤ P.rank ≤ Fintype.card κ`. -/
theorem rank_recoveryPinv_mul_le_and_le_card (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) :
    (recoveryPinv D O F * (D * iglctSubmatrix O F)).rank ≤ (recoveryPinv D O F).rank ∧
      (recoveryPinv D O F).rank ≤ Fintype.card κ :=
  ⟨Matrix.rank_mul_le_left _ _, Matrix.rank_le_card_width _⟩
/-- For `Fintype.card κ < Fintype.card F`, `recoveryPinv D O F * (D * iglctSubmatrix O F) ≠ 1`. -/
theorem recoveryPinv_mul_ne_one_of_card_lt (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ)
    (F : Finset ι) (hlt : Fintype.card κ < Fintype.card F) :
    recoveryPinv D O F * (D * iglctSubmatrix O F) ≠ 1 := by
  intro h1; have hchain := rank_recoveryPinv_mul_le_and_le_card D O F
  have hr1 : (recoveryPinv D O F * (D * iglctSubmatrix O F)).rank = Fintype.card F := by
    rw [h1, Matrix.rank_one]
  omega
end PseudoinverseDefs

section QualifiedRecovery
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Under `IsQualifiedSampling D O F`, `(recoveryPinv D O F).toEuclideanLin` is surjective. -/
theorem surjective_recoveryPinv_toEuclideanLin {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) :
    Function.Surjective (recoveryPinv D O F).toEuclideanLin := fun c ↦
  ⟨(D * iglctSubmatrix O F).toEuclideanLin c, by
    rw [← toEuclideanLin_mul_apply, recoveryPinv_mul_self_eq_one hD, toEuclideanLin_one_apply]⟩
/-- Under `IsQualifiedSampling D O F`, `(recoveryMatrix D O F).toEuclideanLin` spans
`bandlimitedSubspace O F`. -/
theorem range_recoveryMatrix_eq_bandlimitedSubspace {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) :
    LinearMap.range (recoveryMatrix D O F).toEuclideanLin = bandlimitedSubspace O F := by
  rw [bandlimitedSubspace_eq_range_iglctSubmatrix, recoveryMatrix_def]
  ext x; simp only [LinearMap.mem_range]; refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(recoveryPinv D O F).toEuclideanLin y, (toEuclideanLin_mul_apply _ _ y).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨y, hy⟩ := surjective_recoveryPinv_toEuclideanLin hD c
    exact ⟨y, by rw [toEuclideanLin_mul_apply, hy]⟩
/-- Pseudoinverse recovery on `bandlimitedSubspace O F` under `IsQualifiedSampling D O F`. -/
theorem interpRecovery_recoveryMatrix_eq_self {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ bandlimitedSubspace O F) : interpRecovery (recoveryMatrix D O F) D x = x := by
  have hprod : (recoveryMatrix D O F * D) * iglctSubmatrix O F = iglctSubmatrix O F := by
    calc (recoveryMatrix D O F * D) * iglctSubmatrix O F
        = iglctSubmatrix O F * (recoveryPinv D O F * (D * iglctSubmatrix O F)) := by
          simp only [recoveryMatrix_def, Matrix.mul_assoc]
      _ = iglctSubmatrix O F := by rw [recoveryPinv_mul_self_eq_one hD, Matrix.mul_one]
  calc interpRecovery (recoveryMatrix D O F) D x
      = (recoveryMatrix D O F * D).toEuclideanLin
          ((iglctSubmatrix O F).toEuclideanLin ((glctSubmatrix O F).toEuclideanLin x)) := by
        rw [interpRecovery_eq_mul, iglctSubmatrix_glctSubmatrix_eq_self_of_mem O F hx]
    _ = x := by
        rw [← toEuclideanLin_mul_apply, hprod, iglctSubmatrix_glctSubmatrix_eq_self_of_mem O F hx]
/-- Undersampled impossibility of exact linear recovery when `Fintype.card κ < Fintype.card F`. -/
theorem not_perfectRecovery_of_card_lt (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι)
    (hlt : Fintype.card κ < Fintype.card F) :
    ¬ ∃ R : Matrix ι κ ℂ, ∀ x ∈ bandlimitedSubspace O F, interpRecovery R D x = x := by
  rintro ⟨R, hR⟩
  have hle : bandlimitedSubspace O F ≤ LinearMap.range R.toEuclideanLin := fun x hx ↦ by
    rw [← hR x hx, interpRecovery_def]; exact ⟨sampledSignal D x, rfl⟩
  have hfin := Submodule.finrank_mono hle
  rw [finrank_bandlimitedSubspace, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hfin
  have hwidth := R.rank_le_card_width; omega
/-- Dual-domain coefficient identity `(recoveryPinv D O F) x_S = (glctSubmatrix O F) x`. -/
theorem recoveryPinv_sampledSignal_eq_glctSubmatrix {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ bandlimitedSubspace O F) :
    (recoveryPinv D O F).toEuclideanLin (sampledSignal D x) =
      (glctSubmatrix O F).toEuclideanLin x := by
  calc (recoveryPinv D O F).toEuclideanLin (sampledSignal D x)
      = (recoveryPinv D O F).toEuclideanLin (D.toEuclideanLin
          ((iglctSubmatrix O F).toEuclideanLin ((glctSubmatrix O F).toEuclideanLin x))) := by
        rw [sampledSignal_def, iglctSubmatrix_glctSubmatrix_eq_self_of_mem O F hx]
    _ = (recoveryPinv D O F * (D * iglctSubmatrix O F)).toEuclideanLin
          ((glctSubmatrix O F).toEuclideanLin x) := by
        rw [← toEuclideanLin_mul_apply D, ← toEuclideanLin_mul_apply]
    _ = (glctSubmatrix O F).toEuclideanLin x := by
        rw [recoveryPinv_mul_self_eq_one hD, toEuclideanLin_one_apply]
end QualifiedRecovery

section CriticalAndExistence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma samplingMatrix_mul_eq_submatrix {κ n : Type*} (s : κ → ι) (A : Matrix ι n ℂ) :
    samplingMatrix s * A = A.submatrix s id := by
  ext i j; simp [Matrix.mul_apply, samplingMatrix_apply]
/-- Critical-sampling invertibility: for `D : Matrix F ι ℂ`, `IsQualifiedSampling D O F` implies
`IsUnit (D * iglctSubmatrix O F)`. -/
theorem isUnit_mul_iglctSubmatrix_of_isQualifiedSampling {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (hD : IsQualifiedSampling D O F) :
    IsUnit (D * iglctSubmatrix O F) :=
  Matrix.mulVec_injective_iff_isUnit.mp hD.mulVec_injective
/-- Under critical qualified sampling `D : Matrix F ι ℂ`, `P = (D * iglctSubmatrix O F)⁻¹`. -/
theorem recoveryPinv_eq_inv_of_isQualifiedSampling {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (hD : IsQualifiedSampling D O F) :
    recoveryPinv D O F = (D * iglctSubmatrix O F)⁻¹ := by
  rw [recoveryPinv_def, (isUnit_mul_iglctSubmatrix_of_isQualifiedSampling hD).pinv_eq_inv]
/-- Existence of a qualified vertex sequence for `Fintype.card F ≤ M ≤ Fintype.card ι`. -/
theorem exists_injective_isQualifiedSampling (O : unitaryGroup ι ℂ) (F : Finset ι) {M : ℕ}
    (hFM : Fintype.card F ≤ M) (hM : M ≤ Fintype.card ι) :
    ∃ s : Fin M → ι, Function.Injective s ∧ IsQualifiedSampling (samplingMatrix s) O F := by
  have hle : Fintype.card F ≤ (iglctSubmatrix O F).rank := by rw [rank_iglctSubmatrix]
  obtain ⟨r₀, c₀, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hle
  let S₀ : Finset ι := Finset.univ.image r₀
  have hS₀ : S₀.card ≤ M := by
    rwa [Finset.card_image_of_injective _ r₀.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀ hM
  let eS : Fin M ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let s : Fin M → ι := fun i ↦ (eS i).1
  refine ⟨s, Subtype.val_injective.comp eS.injective, ?_⟩
  rw [isQualifiedSampling_iff]; refine le_antisymm (Matrix.rank_le_card_width _) ?_
  have hmem (k : Fin (Fintype.card F)) : r₀ k ∈ S :=
    hS₀S (Finset.mem_image_of_mem r₀ (Finset.mem_univ k))
  let j : Fin (Fintype.card F) → Fin M := fun k ↦ eS.symm ⟨r₀ k, hmem k⟩
  have hsj (k : Fin (Fintype.card F)) : s (j k) = r₀ k := by simp [s, j]
  have hj : Function.Injective j := fun k₁ k₂ hk ↦ r₀.injective (by rw [← hsj k₁, ← hsj k₂, hk])
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨⟨j, hj⟩, c₀, ?_⟩
  rw [samplingMatrix_mul_eq_submatrix, Matrix.submatrix_submatrix]
  have hcomp : s ∘ (⟨j, hj⟩ : Fin (Fintype.card F) ↪ Fin M) = r₀ := funext hsj
  simpa only [hcomp, Function.id_comp] using hdet
end CriticalAndExistence

/-! ### 4. GLCT-Domain Shift Operator and Sampled Shift Operator -/

section SampledShiftOperator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Adjacency / graph shift operator `A^M = O^{-M} * diagonal lamA * O^M` in the GLCT domain. -/
def glctShiftMatrix (O : unitaryGroup ι ℂ) (lamA : ι → ℂ) : Matrix ι ι ℂ :=
  (O : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lamA * (O : Matrix ι ι ℂ)
theorem glctShiftMatrix_def (O : unitaryGroup ι ℂ) (lamA : ι → ℂ) :
    glctShiftMatrix O lamA = (O : Matrix ι ι ℂ)ᴴ * Matrix.diagonal lamA * (O : Matrix ι ι ℂ) := by
  rfl
/-- GFT specialization: when `O * V = 1` and `A = V * diagonal lamA * O`, `A^M = A`. -/
theorem glctShiftMatrix_eq_adj_of_eigendecomp (O : unitaryGroup ι ℂ) (lamA : ι → ℂ)
    (A V : Matrix ι ι ℂ) (hOV : (O : Matrix ι ι ℂ) * V = 1)
    (hA : A = V * Matrix.diagonal lamA * (O : Matrix ι ι ℂ)) : glctShiftMatrix O lamA = A := by
  have hO' : (O : Matrix ι ι ℂ)ᴴ * (O : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp O.2
  have hV : (O : Matrix ι ι ℂ)ᴴ = V := by
    calc (O : Matrix ι ι ℂ)ᴴ = (O : Matrix ι ι ℂ)ᴴ * ((O : Matrix ι ι ℂ) * V) := by
          rw [hOV, Matrix.mul_one]
      _ = V := by rw [← Matrix.mul_assoc, hO', Matrix.one_mul]
  rw [glctShiftMatrix_def, hV, hA]
/-- Intertwining identity `A^M * O^{-M}_F = O^{-M}_F * diagonal (fun i : F ↦ lamA i.1)`. -/
theorem glctShiftMatrix_mul_iglctSubmatrix (O : unitaryGroup ι ℂ) (F : Finset ι) (lamA : ι → ℂ) :
    glctShiftMatrix O lamA * iglctSubmatrix O F =
      iglctSubmatrix O F * Matrix.diagonal (fun i : F ↦ lamA i.1) := by
  have hO : (O : Matrix ι ι ℂ) * (O : Matrix ι ι ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp O.2
  have hB : Matrix.diagonal lamA * ((O : Matrix ι ι ℂ) * iglctSubmatrix O F) =
      Matrix.of fun k (j : F) ↦ if k = j.1 then lamA j.1 else 0 := by
    ext k j; rw [Matrix.diagonal_mul]
    have hkj := congrArg (fun M : Matrix ι ι ℂ ↦ M k j.1) hO
    rw [Matrix.mul_apply, Matrix.one_apply] at hkj
    have hmul : ((O : Matrix ι ι ℂ) * iglctSubmatrix O F) k j =
        if k = j.1 then (1 : ℂ) else 0 := by
      simpa only [Matrix.mul_apply, iglctSubmatrix_apply, Matrix.conjTranspose_apply] using hkj
    rw [hmul, Matrix.of_apply]; split_ifs with h <;> simp [h]
  calc glctShiftMatrix O lamA * iglctSubmatrix O F
      = (O : Matrix ι ι ℂ)ᴴ *
          (Matrix.diagonal lamA * ((O : Matrix ι ι ℂ) * iglctSubmatrix O F)) := by
        simp only [glctShiftMatrix_def, Matrix.mul_assoc]
    _ = iglctSubmatrix O F * Matrix.diagonal (fun i : F ↦ lamA i.1) := by
        rw [hB]; ext i j; rw [Matrix.mul_diagonal, Matrix.mul_apply]; simp [iglctSubmatrix_apply]
/-- `bandlimitedSubspace O F` is invariant under `(glctShiftMatrix O lamA).toEuclideanLin`. -/
theorem glctShiftMatrix_mem_bandlimitedSubspace (O : unitaryGroup ι ℂ) (F : Finset ι)
    (lamA : ι → ℂ) {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    (glctShiftMatrix O lamA).toEuclideanLin x ∈ bandlimitedSubspace O F := by
  rw [bandlimitedSubspace_eq_range_iglctSubmatrix] at hx ⊢; obtain ⟨c, rfl⟩ := hx
  refine ⟨(Matrix.diagonal (fun i : F ↦ lamA i.1)).toEuclideanLin c, ?_⟩
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, glctShiftMatrix_mul_iglctSubmatrix]
/-- Under critical qualified sampling `D : Matrix F ι ℂ`, `recoveryPinv D O F` is a unit. -/
theorem isUnit_recoveryPinv_of_isQualifiedSampling {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (hD : IsQualifiedSampling D O F) : IsUnit (recoveryPinv D O F) := by
  let C : Matrix F F ℂ := D * iglctSubmatrix O F
  have hdet : IsUnit C.det :=
    C.isUnit_iff_isUnit_det.mp (isUnit_mul_iglctSubmatrix_of_isQualifiedSampling hD)
  rw [recoveryPinv_eq_inv_of_isQualifiedSampling hD]
  exact ⟨⟨C⁻¹, C, C.nonsing_inv_mul hdet, C.mul_nonsing_inv hdet⟩, rfl⟩
/-- Under critical qualified sampling `D : Matrix F ι ℂ`, `P⁻¹ = D * iglctSubmatrix O F`. -/
theorem inv_recoveryPinv_eq_of_isQualifiedSampling {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (hD : IsQualifiedSampling D O F) :
    (recoveryPinv D O F)⁻¹ = D * iglctSubmatrix O F := by
  refine ((Matrix.isInnerInverse_iff_eq_inv
    (isUnit_recoveryPinv_of_isQualifiedSampling hD)).mp ?_).symm
  rw [Matrix.isInnerInverse_iff, recoveryPinv_mul_self_eq_one hD, Matrix.one_mul]
/-- Dual-domain synthesis of `sampledSignal D x` under critical qualified sampling. -/
theorem sampledSignal_eq_inv_recoveryPinv {F : Finset ι} {D : Matrix F ι ℂ} {O : unitaryGroup ι ℂ}
    (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    sampledSignal D x =
      ((recoveryPinv D O F)⁻¹).toEuclideanLin ((glctSubmatrix O F).toEuclideanLin x) := by
  rw [inv_recoveryPinv_eq_of_isQualifiedSampling hD, toEuclideanLin_mul_apply,
    iglctSubmatrix_glctSubmatrix_eq_self_of_mem O F hx, sampledSignal_def]

/-- Sampled-domain GLCT shift / adjacency matrix on `F`:
`(D * iglctSubmatrix O F) * diagonal (fun i : F ↦ lamA i.1) * recoveryPinv D O F`. -/
def sampledShiftMatrix {F : Finset ι} (D : Matrix F ι ℂ) (O : unitaryGroup ι ℂ) (lamA : ι → ℂ) :
    Matrix F F ℂ :=
  (D * iglctSubmatrix O F) * Matrix.diagonal (fun i : F ↦ lamA i.1) * recoveryPinv D O F
theorem sampledShiftMatrix_def {F : Finset ι} (D : Matrix F ι ℂ) (O : unitaryGroup ι ℂ)
    (lamA : ι → ℂ) : sampledShiftMatrix D O lamA =
      (D * iglctSubmatrix O F) * Matrix.diagonal (fun i : F ↦ lamA i.1) * recoveryPinv D O F := by
  rfl
/-- Similarity factorization `sampledShiftMatrix D O lamA = P⁻¹ * diagonal lamA_F * P`. -/
theorem sampledShiftMatrix_eq_inv_mul_diagonal_mul {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (lamA : ι → ℂ) (hD : IsQualifiedSampling D O F) :
    sampledShiftMatrix D O lamA =
      (recoveryPinv D O F)⁻¹ * Matrix.diagonal (fun i : F ↦ lamA i.1) * recoveryPinv D O F := by
  rw [sampledShiftMatrix_def, inv_recoveryPinv_eq_of_isQualifiedSampling hD]
/-- Applying `sampledShiftMatrix D O lamA` to `sampledSignal D x` commutes with sampling
`(glctShiftMatrix O lamA).toEuclideanLin x` for `x ∈ bandlimitedSubspace O F`. -/
theorem sampledShiftMatrix_sampledSignal_eq {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (lamA : ι → ℂ) (hD : IsQualifiedSampling D O F)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x) =
      sampledSignal D ((glctShiftMatrix O lamA).toEuclideanLin x) := by
  calc (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x)
      = ((D * iglctSubmatrix O F) * Matrix.diagonal (fun i : F ↦ lamA i.1)).toEuclideanLin
          ((glctSubmatrix O F).toEuclideanLin x) := by
        rw [sampledShiftMatrix_def, toEuclideanLin_mul_apply,
          recoveryPinv_sampledSignal_eq_glctSubmatrix hD hx]
    _ = (D * glctShiftMatrix O lamA).toEuclideanLin
          ((iglctSubmatrix O F).toEuclideanLin ((glctSubmatrix O F).toEuclideanLin x)) := by
        rw [Matrix.mul_assoc D (iglctSubmatrix O F), ← glctShiftMatrix_mul_iglctSubmatrix,
          ← Matrix.mul_assoc, toEuclideanLin_mul_apply]
    _ = sampledSignal D ((glctShiftMatrix O lamA).toEuclideanLin x) := by
        rw [iglctSubmatrix_glctSubmatrix_eq_self_of_mem O F hx, toEuclideanLin_mul_apply,
          sampledSignal_def]
/-- Spectral residual factorization of `x_S - A^M_S x_S` on `bandlimitedSubspace O F`. -/
theorem sampledSignal_sub_sampledShiftMatrix_eq_factorized {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (lamA : ι → ℂ) (hD : IsQualifiedSampling D O F)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    sampledSignal D x - (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x) =
      (D * iglctSubmatrix O F * (1 - Matrix.diagonal (fun i : F ↦ lamA i.1)) *
        glctSubmatrix O F).toEuclideanLin x := by
  have h1 : sampledSignal D x =
      (D * iglctSubmatrix O F * glctSubmatrix O F).toEuclideanLin x := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      iglctSubmatrix_glctSubmatrix_eq_self_of_mem O F hx, sampledSignal_def]
  have h2 : (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x) =
      (D * iglctSubmatrix O F * Matrix.diagonal (fun i : F ↦ lamA i.1) *
        glctSubmatrix O F).toEuclideanLin x := by
    rw [sampledShiftMatrix_def, toEuclideanLin_mul_apply,
      recoveryPinv_sampledSignal_eq_glctSubmatrix hD hx, ← toEuclideanLin_mul_apply]
  rw [h2, h1, ← LinearMap.sub_apply, ← map_sub]
  congr 1; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
/-- Difference preservation `x_S - A^M_S x_S = D (x - A^M x)` on `bandlimitedSubspace O F`. -/
theorem sampledSignal_sub_sampledShiftMatrix_eq {F : Finset ι} {D : Matrix F ι ℂ}
    {O : unitaryGroup ι ℂ} (lamA : ι → ℂ) (hD : IsQualifiedSampling D O F)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ bandlimitedSubspace O F) :
    sampledSignal D x - (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x) =
      sampledSignal D (x - (glctShiftMatrix O lamA).toEuclideanLin x) := by
  rw [sampledShiftMatrix_sampledSignal_eq lamA hD hx, sampledSignal_def D x,
    sampledSignal_def D ((glctShiftMatrix O lamA).toEuclideanLin x), ← map_sub,
    ← sampledSignal_def]
end SampledShiftOperator

end Papers.arxiv_2403_19660
