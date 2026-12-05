module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A theoretical analysis of mass scaling techniques", arXiv:2410.23816 (v2),
   https://arxiv.org/abs/2410.23816. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2410_23816.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Global Mass Scaling

Formalization of Section 2.1 of Voet, Sande, and Buffa, *A theoretical analysis of mass scaling
techniques* (`arXiv:2410.23816v2`), covering symmetric-definite generalized eigenvalue problems,
Loewner-order spectral monotonicity, linear fractional transformations (LFTs) of matrix pencils,
global deflation of the upper spectrum, and common eigenvectors of chained matrix pairs.

## Main declarations

* `classical_problem_complex_eigenvalue_real_nonneg`, `classical_problem_simultaneous_diag`,
  `classical_problem_simultaneous_diag_fin`: real nonnegativity of complex generalized eigenvalues
  and simultaneous diagonalization of `(A, B) ∈ 𝒮_n × 𝒮_n⁺` (`lem: classical_problem`).
* `equivalence_conditions_tfae`, `genEigenvalues_le_of_loewnerGE`: equivalence of `E ⪰ 0`,
  `B̃ ⪰ B`, and `Λ(B, B̃) ⊆ (0, 1]` together with generalized eigenvalue monotonicity
  (`lem: equivalence_conditions`).
* `lft`, `pencilRow`, `IsNonDegenerateLFT`, `lftRat`, `isRegularPencil_lft_iff`,
  `matrix_pencil_translation_cross`, `matrix_pencil_translation_same_eigenvectors`,
  `lft_standard_eigenpair`, `lftRat_strictMono_of_det_pos`, `lftRat_strictAnti_of_det_neg`,
  `uniformMassScalingW`, `stiffnessPropScalingW`: LFTs, regularity, eigenpair translation,
  monotonicity, and specializations (`def: linear_frac_transform`,
  `lem: matrix_pencil_translation`).
* `deflationTailMatrix`, `deflatedA`, `deflatedB`, `low_rank_pert_AB_eigenvectors`,
  `low_rank_pert_AB_eigenvalues`, `low_rank_pert_AB_eigenvalues_of_mono`,
  `low_rank_pert_AB_eigenspace_counterexample`, `low_rank_pert_AB_same_eigenvectors_of_equiv`,
  `global_deflation_mass_scaling_eigenvalues`, `global_deflation_criticalTimeStep_ratio`,
  `global_deflation_stiffness_scaling_eigenvalues`: global deflation (`def: deflated_pencil`,
  `th: low_rank_pert_AB`, `eq: mass_scaling`), including a counterexample and sharp repair for
  eigenspace equality when deflation collapses distinct eigenvalues.
* `common_eigenvector`, `common_eigenvector_rayleigh`: eigenvalue product and Rayleigh-quotient
  factorization for common eigenvectors (`lem: common_eigenvector`).

## Source correspondence

Corresponds to Section 2.1 (`lem: classical_problem`, `lem: equivalence_conditions`,
`def: linear_frac_transform`, `lem: matrix_pencil_translation`, `def: deflated_pencil`,
`th: low_rank_pert_AB`, `eq: mass_scaling`, `lem: common_eigenvector`) of `arXiv:2410.23816v2`
(`main.tex`).

## Formalization notes

In `th: low_rank_pert_AB`, the claim that `(A, B)` and `(Ā, B̄)` have the exact same eigenvectors
(and eigenspaces) fails when deflation merges distinct eigenvalues into a repeated eigenvalue,
notably under the mass-scaling choice `eq: mass_scaling`. The theorem
`low_rank_pert_AB_eigenspace_counterexample` exhibits an explicit `2 × 2` counterexample, and
`low_rank_pert_AB_same_eigenvectors_of_equiv` establishes the sharp repair assuming
eigenvalue-equality preservation.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder Kronecker

namespace Papers.arxiv_2410_23816

/-! ### Section 2.1.1: Classical Symmetric-Definite Problem and Loewner Monotonicity -/

section ClassicalProblem

variable {ι : Type*} [Fintype ι]

private theorem complex_quad_re_im {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℂ) :
    (star u ⬝ᵥ (M.map Complex.ofReal) *ᵥ u).re =
        (fun i ↦ (u i).re) ⬝ᵥ M *ᵥ (fun i ↦ (u i).re) +
          (fun i ↦ (u i).im) ⬝ᵥ M *ᵥ (fun i ↦ (u i).im) ∧
      (star u ⬝ᵥ (M.map Complex.ofReal) *ᵥ u).im = 0 := by
  have hMsym : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM
  let x : ι → ℝ := fun i ↦ (u i).re
  let y : ι → ℝ := fun i ↦ (u i).im
  have hre : (star u ⬝ᵥ (M.map Complex.ofReal) *ᵥ u).re =
      x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, x, y]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have him : (star u ⬝ᵥ (M.map Complex.ofReal) *ᵥ u).im =
      x ⬝ᵥ M *ᵥ y - y ⬝ᵥ M *ᵥ x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, x, y]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hxy : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
    calc x ⬝ᵥ M *ᵥ y
        = (M *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
      _ = (Mᵀ *ᵥ y) ⬝ᵥ x := by rw [hMsym]
      _ = (y ᵥ* M) ⬝ᵥ x := by rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
      _ = y ⬝ᵥ M *ᵥ x := (Matrix.dotProduct_mulVec y M x).symm
  exact ⟨hre, by rw [him, hxy, sub_self]⟩

private theorem complex_quad_re_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {u : ι → ℂ} (hu : u ≠ 0) :
    0 < (star u ⬝ᵥ (M.map Complex.ofReal) *ᵥ u).re := by
  rw [(complex_quad_re_im hM.isHermitian u).1]
  have hx0 : 0 ≤ (fun i ↦ (u i).re) ⬝ᵥ M *ᵥ (fun i ↦ (u i).re) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (u i).re)
  have hy0 : 0 ≤ (fun i ↦ (u i).im) ⬝ᵥ M *ᵥ (fun i ↦ (u i).im) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (u i).im)
  have hor : (fun i ↦ (u i).re) ≠ 0 ∨ (fun i ↦ (u i).im) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    funext i
    exact Complex.ext (congrFun hall.1 i) (congrFun hall.2 i)
  rcases hor with hx | hy
  · have hpos : 0 < (fun i ↦ (u i).re) ⬝ᵥ M *ᵥ (fun i ↦ (u i).re) := by
      simpa using hM.dotProduct_mulVec_pos hx
    linarith
  · have hpos : 0 < (fun i ↦ (u i).im) ⬝ᵥ M *ᵥ (fun i ↦ (u i).im) := by
      simpa using hM.dotProduct_mulVec_pos hy
    linarith

/-- Every complex generalized eigenvalue of `(A, B) ∈ 𝒮_n × 𝒮_n⁺` is real and nonnegative
(`lem: classical_problem`). -/
theorem classical_problem_complex_eigenvalue_real_nonneg {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) {μ : ℂ} {u : ι → ℂ}
    (heig : IsGenEigenpair (A.map Complex.ofReal) (B.map Complex.ofReal) μ u) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  rw [isGenEigenpair_iff] at heig
  rcases heig with ⟨hu, hAu⟩
  have hquad : star u ⬝ᵥ (A.map Complex.ofReal) *ᵥ u =
      μ * (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u) := by
    rw [hAu, dotProduct_smul, smul_eq_mul]
  have hA_ri := complex_quad_re_im hA.isHermitian u
  have hB_ri := complex_quad_re_im hB.isHermitian u
  have ha_re : 0 ≤ (star u ⬝ᵥ (A.map Complex.ofReal) *ᵥ u).re := by
    rw [hA_ri.1]
    exact add_nonneg (by simpa using hA.dotProduct_mulVec_nonneg _)
      (by simpa using hA.dotProduct_mulVec_nonneg _)
  have hb_re : 0 < (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u).re := complex_quad_re_pos hB hu
  have him_eq : 0 = μ.im * (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u).re := by
    have h := congrArg Complex.im hquad
    rw [hA_ri.2, Complex.mul_im, hB_ri.2, mul_zero, zero_add] at h
    exact h
  have him : μ.im = 0 := (mul_eq_zero.mp him_eq.symm).resolve_right (ne_of_gt hb_re)
  have hre_eq : (star u ⬝ᵥ (A.map Complex.ofReal) *ᵥ u).re =
      μ.re * (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u).re := by
    have h := congrArg Complex.re hquad
    rw [Complex.mul_re, hB_ri.2, mul_zero, sub_zero] at h
    exact h
  have hre : 0 ≤ μ.re := by
    rw [hre_eq] at ha_re
    exact nonneg_of_mul_nonneg_left ha_re hb_re
  exact ⟨him, hre⟩

/-- When `A, B ∈ 𝒮_n⁺`, every complex generalized eigenvalue of `(A, B)` is real and strictly
positive. -/
theorem classical_problem_complex_eigenvalue_pos {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {μ : ℂ} {u : ι → ℂ}
    (heig : IsGenEigenpair (A.map Complex.ofReal) (B.map Complex.ofReal) μ u) :
    μ.im = 0 ∧ 0 < μ.re := by
  have hreal := classical_problem_complex_eigenvalue_real_nonneg hA.posSemidef hB heig
  rw [isGenEigenpair_iff] at heig
  rcases heig with ⟨hu, hAu⟩
  have hquad : star u ⬝ᵥ (A.map Complex.ofReal) *ᵥ u =
      μ * (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u) := by
    rw [hAu, dotProduct_smul, smul_eq_mul]
  have ha_re : 0 < (star u ⬝ᵥ (A.map Complex.ofReal) *ᵥ u).re := complex_quad_re_pos hA hu
  have hb_re : 0 < (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u).re := complex_quad_re_pos hB hu
  have hB_im : (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u).im = 0 :=
    (complex_quad_re_im hB.isHermitian u).2
  have hre_eq : (star u ⬝ᵥ (A.map Complex.ofReal) *ᵥ u).re =
      μ.re * (star u ⬝ᵥ (B.map Complex.ofReal) *ᵥ u).re := by
    have h := congrArg Complex.re hquad
    rw [Complex.mul_re, hB_im, mul_zero, sub_zero] at h
    exact h
  refine ⟨hreal.1, ?_⟩
  rw [hre_eq] at ha_re
  exact pos_of_mul_pos_left ha_re (le_of_lt hb_re)

private theorem exists_simultaneous_diag_equiv [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) (e : ι ≃ Fin (Fintype.card ι)) :
    ∃ U : Matrix ι ι ℝ, IsUnit U ∧
      Uᵀ * A * U = diagonal (fun i ↦ genEigenvalues hA.isHermitian hB (e i)) ∧
      Uᵀ * B * U = 1 ∧
      ∀ i, 0 ≤ genEigenvalues hA.isHermitian hB (e i) := by
  set S := reducedMatrix A B
  have hS : S.IsHermitian := reducedMatrix_isHermitian hA.isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let Q : Matrix ι ι ℝ :=
    Matrix.of (fun i j ↦ (hT.eigenvectorBasis finrank_euclideanSpace (e j).rev).ofLp i)
  let U : Matrix ι ι ℝ := CFC.sqrt B⁻¹ * Q
  have hQTQ : Qᵀ * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have horth := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal
    have hinner : ⟪hT.eigenvectorBasis finrank_euclideanSpace (e a).rev,
        hT.eigenvectorBasis finrank_euclideanSpace (e b).rev⟫_ℝ = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab; simp [horth.1]
      · have hrev : (e a).rev ≠ (e b).rev := fun h ↦ hab (e.injective (Fin.rev_injective h))
        simp [hab, horth.2 hrev]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hinner
  have hSQ : S * Q = Q * diagonal (fun j ↦ genEigenvalues hA.isHermitian hB (e j)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace (e j).rev
    have hval := congrFun (congrArg WithLp.ofLp heig) i
    change (S *ᵥ (hT.eigenvectorBasis finrank_euclideanSpace (e j).rev).ofLp) i =
      hS.eigenvalues₀ (e j).rev *
        (hT.eigenvectorBasis finrank_euclideanSpace (e j).rev).ofLp i at hval
    rw [Matrix.mulVec, dotProduct] at hval
    rw [hval, genEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def, mul_comm]
  have hsym : (CFC.sqrt B⁻¹)ᵀ = CFC.sqrt B⁻¹ := sqrt_inv_transpose B
  have hUTBU : Uᵀ * B * U = 1 := by
    have h1 : Uᵀ * B * U = Qᵀ * reducedMatrix B B * Q := by
      simp [U, reducedMatrix_def, Matrix.transpose_mul, hsym, Matrix.mul_assoc]
    rw [h1, reducedMatrix_self hB, Matrix.mul_one, hQTQ]
  have hUTAU : Uᵀ * A * U = diagonal (fun j ↦ genEigenvalues hA.isHermitian hB (e j)) := by
    have h1 : Uᵀ * A * U = Qᵀ * (S * Q) := by
      simp [U, S, reducedMatrix_def, Matrix.transpose_mul, hsym, Matrix.mul_assoc]
    rw [h1, hSQ, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    have hdet1 : (Uᵀ * B * U).det = 1 := by rw [hUTBU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet0, zero_mul, zero_mul] at hdet1
    exact zero_ne_one hdet1
  exact ⟨U, hU_unit, hUTAU, hUTBU, fun i ↦ genEigenvalues_nonneg hA hB (e i)⟩

/-- Simultaneous diagonalization of a symmetric-definite pair `(A, B) ∈ 𝒮_n × 𝒮_n⁺` by an
invertible congruence matrix `U` (`lem: classical_problem`). -/
theorem classical_problem_simultaneous_diag [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) :
    ∃ U : Matrix ι ι ℝ, IsUnit U ∧
      Uᵀ * A * U = diagonal (fun i ↦ genEigenvalues hA.isHermitian hB (Fintype.equivFin ι i)) ∧
      Uᵀ * B * U = 1 ∧
      ∀ i, 0 ≤ genEigenvalues hA.isHermitian hB (Fintype.equivFin ι i) :=
  exists_simultaneous_diag_equiv hA hB (Fintype.equivFin ι)

/-- Simultaneous diagonalization on `Fin n` with `Uᵀ A U = diag(λ₁, …, λₙ)` and `Uᵀ B U = I`
(`lem: classical_problem`). -/
theorem classical_problem_simultaneous_diag_fin {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, IsUnit U ∧
      Uᵀ * A * U =
        diagonal (genEigenvalues hA.isHermitian hB ∘ Fin.cast (Fintype.card_fin n).symm) ∧
      Uᵀ * B * U = 1 ∧
      ∀ i, 0 ≤ (genEigenvalues hA.isHermitian hB ∘ Fin.cast (Fintype.card_fin n).symm) i :=
  exists_simultaneous_diag_equiv hA hB (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv

/-- Simultaneous diagonalization with strictly positive diagonal entries when `A, B ∈ 𝒮_n⁺`. -/
theorem classical_problem_simultaneous_diag_posDef [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∃ U : Matrix ι ι ℝ, IsUnit U ∧
      Uᵀ * A * U = diagonal (fun i ↦ genEigenvalues hA.isHermitian hB (Fintype.equivFin ι i)) ∧
      Uᵀ * B * U = 1 ∧
      ∀ i, 0 < genEigenvalues hA.isHermitian hB (Fintype.equivFin ι i) := by
  rcases classical_problem_simultaneous_diag hA.posSemidef hB with ⟨U, hU, hUAU, hUBU, _⟩
  exact ⟨U, hU, hUAU, hUBU, fun i ↦ genEigenvalues_pos hA hB (Fintype.equivFin ι i)⟩

/-- Equivalence of `B̃ - B ⪰ 0`, `B̃ ⪰ B`, and `Λ(B, B̃) ⊆ (0, 1]` for SPD matrices `B, B̃`
(`lem: equivalence_conditions`). -/
theorem equivalence_conditions_tfae {B Btilde : Matrix ι ι ℝ}
    (hB : B.PosDef) (hBt : Btilde.PosDef) :
    List.TFAE [(Btilde - B).PosSemidef, loewnerGE Btilde B,
      genSpectrum B Btilde ⊆ Set.Ioc 0 1] := by
  classical
  tfae_have 1 ↔ 2 := loewnerGE_iff.symm
  tfae_have 2 → 3 := by
    intro hloew μ hμ
    rw [loewnerGE_iff] at hloew
    rw [mem_genSpectrum_iff] at hμ
    rcases hμ with ⟨u, hu⟩
    rw [isGenEigenpair_iff] at hu
    rcases hu with ⟨hu0, hueq⟩
    have hBu : 0 < u ⬝ᵥ B *ᵥ u := by simpa using hB.dotProduct_mulVec_pos hu0
    have hBtu : 0 < u ⬝ᵥ Btilde *ᵥ u := by simpa using hBt.dotProduct_mulVec_pos hu0
    have hquad : u ⬝ᵥ B *ᵥ u = μ * (u ⬝ᵥ Btilde *ᵥ u) := by
      rw [hueq, dotProduct_smul, smul_eq_mul]
    have hdiff : 0 ≤ u ⬝ᵥ Btilde *ᵥ u - u ⬝ᵥ B *ᵥ u := by
      have h := hloew.dotProduct_mulVec_nonneg u
      simpa [Matrix.sub_mulVec, dotProduct_sub] using h
    refine ⟨?_, ?_⟩
    · rw [hquad] at hBu
      exact pos_of_mul_pos_left hBu (le_of_lt hBtu)
    · have hle : μ * (u ⬝ᵥ Btilde *ᵥ u) ≤ 1 * (u ⬝ᵥ Btilde *ᵥ u) := by
        rw [← hquad, one_mul]; linarith
      exact le_of_mul_le_mul_right hle hBtu
  tfae_have 3 → 1 := by
    intro hspec
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hBt.isHermitian.sub hB.isHermitian, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have : Nonempty ι := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact hx (Subsingleton.elim x 0)
      set kmax : Fin (Fintype.card ι) :=
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      have hle_eig : genRayleighQuotient B Btilde x ≤
          genEigenvalues hB.isHermitian hBt kmax :=
        genRayleighQuotient_le_genEigenvalues_last hB.isHermitian hBt hx
      have heig_mem : genEigenvalues hB.isHermitian hBt kmax ∈ genSpectrum B Btilde := by
        rw [mem_genSpectrum_iff]
        exact exists_isGenEigenpair_genEigenvalues hB.isHermitian hBt kmax
      have heig_le : genEigenvalues hB.isHermitian hBt kmax ≤ 1 := (hspec heig_mem).2
      have hq_le : (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ Btilde *ᵥ x) ≤ 1 := by
        rw [← genRayleighQuotient_def]
        exact hle_eig.trans heig_le
      have hBtu : 0 < x ⬝ᵥ Btilde *ᵥ x := by simpa using hBt.dotProduct_mulVec_pos hx
      have hBx_le : x ⬝ᵥ B *ᵥ x ≤ x ⬝ᵥ Btilde *ᵥ x := by
        have := (div_le_one hBtu).mp hq_le
        exact this
      simpa [Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr hBx_le
  tfae_finish

/-- Loewner monotonicity of generalized eigenvalues: if `A ∈ 𝒮_n`, `B, B̃ ∈ 𝒮_n⁺`, and `B̃ ⪰ B`,
then `λ_k(A, B̃) ≤ λ_k(A, B)` for every `k` (`lem: equivalence_conditions`). -/
theorem genEigenvalues_le_of_loewnerGE [DecidableEq ι] {A B Btilde : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) (hBt : Btilde.PosDef)
    (hloew : loewnerGE Btilde B) (k : Fin (Fintype.card ι)) :
    genEigenvalues hA.isHermitian hBt k ≤ genEigenvalues hA.isHermitian hB k := by
  rw [genEigenvalues_eq_minMaxFunctional, genEigenvalues_eq_minMaxFunctional,
    ← Matrix.minMaxSubspaceFunctional_top, ← Matrix.minMaxSubspaceFunctional_top]
  refine Matrix.minMaxSubspaceFunctional_mono (⊤ : Submodule ℝ (ι → ℝ))
    (Nat.succ_pos k.1) ?_ ?_
    (bddBelow_genRayleighQuotient hA.isHermitian hBt ⊤)
    (bddAbove_genRayleighQuotient hA.isHermitian hB ⊤)
  · simp only [finrank_top, Module.finrank_pi]
    exact Nat.succ_le_of_lt k.isLt
  · intro x _ hx
    rw [genRayleighQuotient_def, genRayleighQuotient_def]
    have hAx : 0 ≤ x ⬝ᵥ A *ᵥ x := by simpa using hA.dotProduct_mulVec_nonneg x
    have hBx : 0 < x ⬝ᵥ B *ᵥ x := by simpa using hB.dotProduct_mulVec_pos hx
    have hle : x ⬝ᵥ B *ᵥ x ≤ x ⬝ᵥ Btilde *ᵥ x := by
      rw [loewnerGE_iff] at hloew
      have h := hloew.dotProduct_mulVec_nonneg x
      have hsub : 0 ≤ x ⬝ᵥ Btilde *ᵥ x - x ⬝ᵥ B *ᵥ x := by
        simpa [Matrix.sub_mulVec, dotProduct_sub] using h
      linarith
    exact div_le_div_of_nonneg_left hAx hBx hle

end ClassicalProblem

/-! ### Section 2.1.2: Linear Fractional Transformations -/

section LFT

variable {ι : Type*}

/-- Linear fractional transformation `L(A, B) = (w₁₁ A + w₂₁ B, w₁₂ A + w₂₂ B)` determined by
`W ∈ ℝ^{2 × 2}` (`def: linear_frac_transform`). -/
def lft (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    Matrix ι ι ℝ × Matrix ι ι ℝ :=
  (W 0 0 • A + W 1 0 • B, W 0 1 • A + W 1 1 • B)

theorem lft_def (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    lft W A B = (W 0 0 • A + W 1 0 • B, W 0 1 • A + W 1 1 • B) := by
  rfl

@[simp]
theorem lft_fst (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    (lft W A B).1 = W 0 0 • A + W 1 0 • B := by
  rfl

@[simp]
theorem lft_snd (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    (lft W A B).2 = W 0 1 • A + W 1 1 • B := by
  rfl

theorem lft_add (W : Matrix (Fin 2) (Fin 2) ℝ) (A₁ B₁ A₂ B₂ : Matrix ι ι ℝ) :
    lft W (A₁ + A₂) (B₁ + B₂) =
      ((lft W A₁ B₁).1 + (lft W A₂ B₂).1, (lft W A₁ B₁).2 + (lft W A₂ B₂).2) := by
  ext i j <;> simp [lft_def] <;> ring

theorem lft_smul (W : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (A B : Matrix ι ι ℝ) :
    lft W (c • A) (c • B) = (c • (lft W A B).1, c • (lft W A B).2) := by
  ext i j <;> simp [lft_def] <;> ring

@[simp]
theorem lft_one (A B : Matrix ι ι ℝ) : lft 1 A B = (A, B) := by
  ext i j <;> simp [lft_def]

theorem lft_comp (W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    lft W₂ (lft W₁ A B).1 (lft W₁ A B).2 = lft (W₁ * W₂) A B := by
  ext i j <;> simp [lft_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Block row matrix `(A, B) ∈ ℝ^{n × 2n}` indexed by `ι × (Fin 2 × ι)`. -/
def pencilRow (A B : Matrix ι ι ℝ) : Matrix ι (Fin 2 × ι) ℝ :=
  Matrix.of (fun i p ↦ if p.1 = 0 then A i p.2 else B i p.2)

theorem pencilRow_def (A B : Matrix ι ι ℝ) :
    pencilRow A B = Matrix.of (fun i p ↦ if p.1 = 0 then A i p.2 else B i p.2) := by
  rfl

@[simp]
theorem pencilRow_apply_zero (A B : Matrix ι ι ℝ) (i j : ι) :
    pencilRow A B i (0, j) = A i j := by
  simp [pencilRow_def]

@[simp]
theorem pencilRow_apply_one (A B : Matrix ι ι ℝ) (i j : ι) :
    pencilRow A B i (1, j) = B i j := by
  simp [pencilRow_def]

/-- Compact block-Kronecker representation `L(A, B) = (A, B) (W ⊗ I_n)`. -/
theorem lft_eq_block_kronecker [Fintype ι] [DecidableEq ι]
    (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    pencilRow (lft W A B).1 (lft W A B).2 = pencilRow A B * (W ⊗ₖ (1 : Matrix ι ι ℝ)) := by
  ext i ⟨k, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ a : Fin 2, ∑ x : ι, pencilRow A B i (a, x) *
      (W ⊗ₖ (1 : Matrix ι ι ℝ)) (a, x) (k, j) =
      pencilRow A B i (a, j) * W a k := by
    intro a
    rw [Finset.sum_eq_single j]
    · simp [Matrix.kroneckerMap_apply]
    · intro x _ hx
      simp [Matrix.kroneckerMap_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsum, Fin.sum_univ_two, pencilRow_apply_zero, pencilRow_apply_one]
  fin_cases k <;> simp [lft_def, mul_comm]

/-- A linear fractional transformation is non-degenerate when `det W ≠ 0`. -/
def IsNonDegenerateLFT (W : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  W.det ≠ 0

@[simp]
theorem isNonDegenerateLFT_iff (W : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNonDegenerateLFT W ↔ W.det ≠ 0 := by
  rfl

private theorem lft_map_fst {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜]
    (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    (lft W A B).1.map (algebraMap ℝ 𝕜) =
      algebraMap ℝ 𝕜 (W 0 0) • A.map (algebraMap ℝ 𝕜) +
        algebraMap ℝ 𝕜 (W 1 0) • B.map (algebraMap ℝ 𝕜) := by
  ext i j
  simp [lft_fst, map_add, map_mul, Algebra.smul_def]

private theorem lft_map_snd {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜]
    (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ) :
    (lft W A B).2.map (algebraMap ℝ 𝕜) =
      algebraMap ℝ 𝕜 (W 0 1) • A.map (algebraMap ℝ 𝕜) +
        algebraMap ℝ 𝕜 (W 1 1) • B.map (algebraMap ℝ 𝕜) := by
  ext i j
  simp [lft_snd, map_add, map_mul, Algebra.smul_def]

private theorem lft_regular_imp {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜] [Fintype ι] [DecidableEq ι]
    (W : Matrix (Fin 2) (Fin 2) ℝ) (A B : Matrix ι ι ℝ)
    (hreg : IsRegularPencil ((lft W A B).1.map (algebraMap ℝ 𝕜))
      ((lft W A B).2.map (algebraMap ℝ 𝕜))) :
    IsRegularPencil (A.map (algebraMap ℝ 𝕜)) (B.map (algebraMap ℝ 𝕜)) := by
  rw [isRegularPencil_iff] at hreg ⊢
  rcases hreg with ⟨α, β, hdet⟩
  let w : Fin 2 → Fin 2 → 𝕜 := fun i j ↦ algebraMap ℝ 𝕜 (W i j)
  refine ⟨α * w 1 1 - β * w 1 0, β * w 0 0 - α * w 0 1, ?_⟩
  have heq : (β * w 0 0 - α * w 0 1) • A.map (algebraMap ℝ 𝕜) -
      (α * w 1 1 - β * w 1 0) • B.map (algebraMap ℝ 𝕜) =
      β • (lft W A B).1.map (algebraMap ℝ 𝕜) - α • (lft W A B).2.map (algebraMap ℝ 𝕜) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, lft_map_fst, lft_map_snd, Matrix.add_apply,
      smul_eq_mul, w]
    ring
  rw [heq]
  exact hdet

/-- Non-degenerate LFTs preserve pencil regularity over any field extension `𝕜` of `ℝ` (including
`ℝ` and `ℂ`) (`lem: matrix_pencil_translation`). -/
theorem isRegularPencil_lft_iff {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜] [Fintype ι] [DecidableEq ι]
    {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : IsNonDegenerateLFT W) (A B : Matrix ι ι ℝ) :
    IsRegularPencil ((lft W A B).1.map (algebraMap ℝ 𝕜))
        ((lft W A B).2.map (algebraMap ℝ 𝕜)) ↔
      IsRegularPencil (A.map (algebraMap ℝ 𝕜)) (B.map (algebraMap ℝ 𝕜)) := by
  constructor
  · exact lft_regular_imp W A B
  · intro hreg
    have hunit : IsUnit W.det := isUnit_iff_ne_zero.mpr hW
    have hback : lft W⁻¹ (lft W A B).1 (lft W A B).2 = (A, B) := by
      rw [lft_comp, Matrix.mul_nonsing_inv W hunit, lft_one]
    apply lft_regular_imp W⁻¹ (lft W A B).1 (lft W A B).2
    rw [hback]
    exact hreg

/-- Cross-product eigenvalue translation under a non-degenerate LFT over any field extension `𝕜` of
`ℝ` (including `ℝ` and `ℂ`): `(ᾱ, β̄) = (α, β) W` (`lem: matrix_pencil_translation`). -/
theorem matrix_pencil_translation_cross {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜] [Fintype ι]
    {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : IsNonDegenerateLFT W)
    (A B : Matrix ι ι ℝ) (α β : 𝕜) (u : ι → 𝕜) :
    IsCrossGenEigenpair ((lft W A B).1.map (algebraMap ℝ 𝕜))
        ((lft W A B).2.map (algebraMap ℝ 𝕜))
        (α * algebraMap ℝ 𝕜 (W 0 0) + β * algebraMap ℝ 𝕜 (W 1 0))
        (α * algebraMap ℝ 𝕜 (W 0 1) + β * algebraMap ℝ 𝕜 (W 1 1)) u ↔
      IsCrossGenEigenpair (A.map (algebraMap ℝ 𝕜)) (B.map (algebraMap ℝ 𝕜)) α β u := by
  rw [isCrossGenEigenpair_iff, isCrossGenEigenpair_iff]
  let w : Fin 2 → Fin 2 → 𝕜 := fun i j ↦ algebraMap ℝ 𝕜 (W i j)
  let d : 𝕜 := algebraMap ℝ 𝕜 W.det
  have hdet : d = w 0 0 * w 1 1 - w 0 1 * w 1 0 := by
    simp only [d, w, Matrix.det_fin_two, map_sub, map_mul]
  have hdet_ne : d ≠ 0 := by
    intro h0
    exact hW ((RingHom.injective_iff_ker_eq_bot _).mp (algebraMap ℝ 𝕜).injective |> fun _ ↦
      (algebraMap ℝ 𝕜).injective (by simpa [d] using h0))
  have hnz : (α * w 0 0 + β * w 1 0 ≠ 0 ∨ α * w 0 1 + β * w 1 1 ≠ 0) ↔
      (α ≠ 0 ∨ β ≠ 0) := by
    constructor
    · intro h
      by_contra hab
      push Not at hab
      rcases hab with ⟨rfl, rfl⟩
      simp at h
    · intro h
      by_contra hab
      push Not at hab
      rcases hab with ⟨h1, h2⟩
      have hα : α * d = 0 := by
        rw [hdet]
        calc α * (w 0 0 * w 1 1 - w 0 1 * w 1 0)
            = (α * w 0 0 + β * w 1 0) * w 1 1 - (α * w 0 1 + β * w 1 1) * w 1 0 := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hβ : β * d = 0 := by
        rw [hdet]
        calc β * (w 0 0 * w 1 1 - w 0 1 * w 1 0)
            = -(α * w 0 0 + β * w 1 0) * w 0 1 + (α * w 0 1 + β * w 1 1) * w 0 0 := by ring
          _ = 0 := by rw [h1, h2]; ring
      rcases h with hα0 | hβ0
      · exact hα0 ((mul_eq_zero.mp hα).resolve_right hdet_ne)
      · exact hβ0 ((mul_eq_zero.mp hβ).resolve_right hdet_ne)
  have heq_vec : (α * w 0 1 + β * w 1 1) • ((lft W A B).1.map (algebraMap ℝ 𝕜) *ᵥ u) -
      (α * w 0 0 + β * w 1 0) • ((lft W A B).2.map (algebraMap ℝ 𝕜) *ᵥ u) =
      d • (β • (A.map (algebraMap ℝ 𝕜) *ᵥ u) - α • (B.map (algebraMap ℝ 𝕜) *ᵥ u)) := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, lft_map_fst, lft_map_snd, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, smul_eq_mul, hdet, w]
    ring
  have hrel : (α * w 0 1 + β * w 1 1) • ((lft W A B).1.map (algebraMap ℝ 𝕜) *ᵥ u) =
      (α * w 0 0 + β * w 1 0) • ((lft W A B).2.map (algebraMap ℝ 𝕜) *ᵥ u) ↔
      β • (A.map (algebraMap ℝ 𝕜) *ᵥ u) = α • (B.map (algebraMap ℝ 𝕜) *ᵥ u) := by
    rw [← sub_eq_zero, heq_vec, smul_eq_zero, or_iff_right hdet_ne, sub_eq_zero]
  exact and_congr hnz (and_congr_right fun _ ↦ hrel)

/-- A non-degenerate LFT preserves the exact set of eigenvectors over any field extension `𝕜` of
`ℝ` (including `ℝ` and `ℂ`) (`lem: matrix_pencil_translation`). -/
theorem matrix_pencil_translation_same_eigenvectors {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜]
    [Fintype ι] {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : IsNonDegenerateLFT W)
    (A B : Matrix ι ι ℝ) (u : ι → 𝕜) :
    (∃ α β : 𝕜, IsCrossGenEigenpair ((lft W A B).1.map (algebraMap ℝ 𝕜))
        ((lft W A B).2.map (algebraMap ℝ 𝕜)) α β u) ↔
      (∃ α β : 𝕜, IsCrossGenEigenpair (A.map (algebraMap ℝ 𝕜))
        (B.map (algebraMap ℝ 𝕜)) α β u) := by
  let w : Fin 2 → Fin 2 → 𝕜 := fun i j ↦ algebraMap ℝ 𝕜 (W i j)
  let d : 𝕜 := algebraMap ℝ 𝕜 W.det
  have hdet : d = w 0 0 * w 1 1 - w 0 1 * w 1 0 := by
    simp only [d, w, Matrix.det_fin_two, map_sub, map_mul]
  have hdet_ne : d ≠ 0 := by
    intro h0
    exact hW ((algebraMap ℝ 𝕜).injective (by simpa [d] using h0))
  constructor
  · rintro ⟨αbar, βbar, h⟩
    let α : 𝕜 := (w 1 1 * αbar - w 1 0 * βbar) / d
    let β : 𝕜 := (-w 0 1 * αbar + w 0 0 * βbar) / d
    have hαbar : α * w 0 0 + β * w 1 0 = αbar := by
      dsimp only [α, β]
      field_simp [hdet_ne]
      rw [hdet]
      ring
    have hβbar : α * w 0 1 + β * w 1 1 = βbar := by
      dsimp only [α, β]
      field_simp [hdet_ne]
      rw [hdet]
      ring
    refine ⟨α, β, (matrix_pencil_translation_cross hW A B α β u).mp ?_⟩
    simpa only [w, hαbar, hβbar] using h
  · rintro ⟨α, β, h⟩
    exact ⟨α * w 0 0 + β * w 1 0, α * w 0 1 + β * w 1 1,
      (matrix_pencil_translation_cross hW A B α β u).mpr h⟩

/-- The rational function `λ ↦ (w₁₁ λ + w₂₁) / (w₁₂ λ + w₂₂)` associated with an LFT matrix `W`. -/
def lftRat (W : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) : ℝ :=
  (W 0 0 * lam + W 1 0) / (W 0 1 * lam + W 1 1)

theorem lftRat_def (W : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    lftRat W lam = (W 0 0 * lam + W 1 0) / (W 0 1 * lam + W 1 1) := by
  rfl

/-- Standard-form eigenvalue transformation under an LFT over any field extension `𝕜` of `ℝ`
(including `ℝ` and `ℂ`): when `w₁₂ λ + w₂₂ ≠ 0`, an eigenpair `(λ, u)` of `(A, B)` maps to
`((w₁₁ λ + w₂₁) / (w₁₂ λ + w₂₂), u)` of `L(A, B)`. -/
theorem lft_standard_eigenpair {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜] [Fintype ι]
    (W : Matrix (Fin 2) (Fin 2) ℝ) {A B : Matrix ι ι ℝ} {lam : 𝕜} {u : ι → 𝕜}
    (heig : IsGenEigenpair (A.map (algebraMap ℝ 𝕜)) (B.map (algebraMap ℝ 𝕜)) lam u)
    (hden : algebraMap ℝ 𝕜 (W 0 1) * lam + algebraMap ℝ 𝕜 (W 1 1) ≠ 0) :
    IsGenEigenpair ((lft W A B).1.map (algebraMap ℝ 𝕜))
      ((lft W A B).2.map (algebraMap ℝ 𝕜))
      ((algebraMap ℝ 𝕜 (W 0 0) * lam + algebraMap ℝ 𝕜 (W 1 0)) /
        (algebraMap ℝ 𝕜 (W 0 1) * lam + algebraMap ℝ 𝕜 (W 1 1))) u := by
  rw [isGenEigenpair_iff] at heig ⊢
  rcases heig with ⟨hu, hAu⟩
  refine ⟨hu, ?_⟩
  let w : Fin 2 → Fin 2 → 𝕜 := fun i j ↦ algebraMap ℝ 𝕜 (W i j)
  have h1 : (lft W A B).1.map (algebraMap ℝ 𝕜) *ᵥ u =
      (w 0 0 * lam + w 1 0) • (B.map (algebraMap ℝ 𝕜) *ᵥ u) := by
    ext i
    simp only [lft_map_fst, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, congrFun hAu i, w]
    ring
  have h2 : (lft W A B).2.map (algebraMap ℝ 𝕜) *ᵥ u =
      (w 0 1 * lam + w 1 1) • (B.map (algebraMap ℝ 𝕜) *ᵥ u) := by
    ext i
    simp only [lft_map_snd, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, congrFun hAu i, w]
    ring
  rw [h1, h2, smul_smul, div_mul_cancel₀ _ hden]

private theorem lftRat_sub (W : Matrix (Fin 2) (Fin 2) ℝ) {x y : ℝ}
    (hx : W 0 1 * x + W 1 1 ≠ 0) (hy : W 0 1 * y + W 1 1 ≠ 0) :
    lftRat W y - lftRat W x =
      W.det * (y - x) / ((W 0 1 * x + W 1 1) * (W 0 1 * y + W 1 1)) := by
  rw [lftRat_def, lftRat_def, Matrix.det_fin_two, div_sub_div _ _ hy hx]
  have hden : (W 0 1 * y + W 1 1) * (W 0 1 * x + W 1 1) =
      (W 0 1 * x + W 1 1) * (W 0 1 * y + W 1 1) := mul_comm _ _
  rw [hden]
  congr 1
  ring

/-- When `det W > 0`, `lftRat W` is strictly increasing on any region where the denominator keeps
a constant sign. -/
theorem lftRat_strictMono_of_det_pos {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : 0 < W.det)
    {x y : ℝ} (hxy : x < y)
    (hden : 0 < (W 0 1 * x + W 1 1) * (W 0 1 * y + W 1 1)) :
    lftRat W x < lftRat W y := by
  have hx : W 0 1 * x + W 1 1 ≠ 0 := left_ne_zero_of_mul (ne_of_gt hden)
  have hy : W 0 1 * y + W 1 1 ≠ 0 := right_ne_zero_of_mul (ne_of_gt hden)
  rw [← sub_pos, lftRat_sub W hx hy]
  exact div_pos (mul_pos hW (sub_pos.mpr hxy)) hden

/-- When `det W < 0`, `lftRat W` is strictly decreasing on any region where the denominator keeps
a constant sign. -/
theorem lftRat_strictAnti_of_det_neg {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : W.det < 0)
    {x y : ℝ} (hxy : x < y)
    (hden : 0 < (W 0 1 * x + W 1 1) * (W 0 1 * y + W 1 1)) :
    lftRat W y < lftRat W x := by
  have hx : W 0 1 * x + W 1 1 ≠ 0 := left_ne_zero_of_mul (ne_of_gt hden)
  have hy : W 0 1 * y + W 1 1 ≠ 0 := right_ne_zero_of_mul (ne_of_gt hden)
  have hneg : lftRat W y - lftRat W x < 0 := by
    rw [lftRat_sub W hx hy]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hW (sub_pos.mpr hxy)) hden
  linarith

/-- Strict monotonicity of `lftRat W` on `{λ | w₁₂ λ + w₂₂ > 0}` when `det W > 0`. -/
theorem lftRat_strictMonoOn_pos_denom {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : 0 < W.det) :
    StrictMonoOn (lftRat W) {lam | 0 < W 0 1 * lam + W 1 1} :=
  fun _ hx _ hy hxy ↦ lftRat_strictMono_of_det_pos hW hxy (mul_pos hx hy)

/-- Strict antitonicity of `lftRat W` on `{λ | w₁₂ λ + w₂₂ > 0}` when `det W < 0`. -/
theorem lftRat_strictAntiOn_pos_denom {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : W.det < 0) :
    StrictAntiOn (lftRat W) {lam | 0 < W 0 1 * lam + W 1 1} :=
  fun _ hx _ hy hxy ↦ lftRat_strictAnti_of_det_neg hW hxy (mul_pos hx hy)

/-- LFT matrix `W = [[1, 0], [0, μ]]` for uniform mass scaling. -/
def uniformMassScalingW (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then μ else 0)

theorem uniformMassScalingW_def (μ : ℝ) :
    uniformMassScalingW μ =
      Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then μ else 0) := by
  rfl

@[simp]
theorem uniformMassScalingW_det (μ : ℝ) : (uniformMassScalingW μ).det = μ := by
  simp [uniformMassScalingW_def, Matrix.det_fin_two]

@[simp]
theorem lft_uniformMassScalingW (μ : ℝ) (A B : Matrix ι ι ℝ) :
    lft (uniformMassScalingW μ) A B = (A, μ • B) := by
  ext i j <;> simp [lft_def, uniformMassScalingW_def]

@[simp]
theorem lftRat_uniformMassScalingW (μ lam : ℝ) :
    lftRat (uniformMassScalingW μ) lam = lam / μ := by
  simp [lftRat_def, uniformMassScalingW_def]

/-- LFT matrix `W = [[1, μ], [0, 1]]` for stiffness-proportional selective mass scaling. -/
def stiffnessPropScalingW (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then μ
    else if i = 1 ∧ j = 1 then 1
    else 0)

theorem stiffnessPropScalingW_def (μ : ℝ) :
    stiffnessPropScalingW μ =
      Matrix.of (fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 1 then μ
        else if i = 1 ∧ j = 1 then 1
        else 0) := by
  rfl

@[simp]
theorem stiffnessPropScalingW_det (μ : ℝ) : (stiffnessPropScalingW μ).det = 1 := by
  simp [stiffnessPropScalingW_def, Matrix.det_fin_two]

@[simp]
theorem lft_stiffnessPropScalingW (μ : ℝ) (A B : Matrix ι ι ℝ) :
    lft (stiffnessPropScalingW μ) A B = (A, μ • A + B) := by
  ext i j <;> simp [lft_def, stiffnessPropScalingW_def]

@[simp]
theorem lftRat_stiffnessPropScalingW (μ lam : ℝ) :
    lftRat (stiffnessPropScalingW μ) lam = lam / (μ * lam + 1) := by
  simp [lftRat_def, stiffnessPropScalingW_def]

end LFT

/-! ### Section 2.1.3: Global Deflation and Common Eigenvectors -/

section GlobalDeflation

/-- The matrix `U₂ ∈ ℝ^{n × r}` consisting of the last `r` columns of `U ∈ ℝ^{n × n}`. -/
def deflationTailMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of (fun i j ↦ U i ⟨n - r + j.1, by omega⟩)

theorem deflationTailMatrix_def {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n) :
    deflationTailMatrix U r hr = Matrix.of (fun i j ↦ U i ⟨n - r + j.1, by omega⟩) := by
  rfl

@[simp]
theorem deflationTailMatrix_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hr : r ≤ n)
    (i : Fin n) (j : Fin r) :
    deflationTailMatrix U r hr i j = U i ⟨n - r + j.1, by omega⟩ := by
  rfl

/-- Deflated stiffness matrix `Ā = A + V f(D₂) Vᵀ` with `V = B U₂` (`def: deflated_pencil`). -/
def deflatedA {n : ℕ} (A B U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r : ℕ) (hr : r ≤ n) (f : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + (B * deflationTailMatrix U r hr) *
    diagonal (fun j : Fin r ↦ f (d ⟨n - r + j.1, by omega⟩)) *
    (B * deflationTailMatrix U r hr)ᵀ

theorem deflatedA_def {n : ℕ} (A B U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r : ℕ) (hr : r ≤ n) (f : ℝ → ℝ) :
    deflatedA A B U d r hr f =
      A + (B * deflationTailMatrix U r hr) *
        diagonal (fun j : Fin r ↦ f (d ⟨n - r + j.1, by omega⟩)) *
        (B * deflationTailMatrix U r hr)ᵀ := by
  rfl

/-- Deflated mass matrix `B̄ = B + V g(D₂) Vᵀ` with `V = B U₂` (`def: deflated_pencil`). -/
def deflatedB {n : ℕ} (B U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r : ℕ) (hr : r ≤ n) (g : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B + (B * deflationTailMatrix U r hr) *
    diagonal (fun j : Fin r ↦ g (d ⟨n - r + j.1, by omega⟩)) *
    (B * deflationTailMatrix U r hr)ᵀ

theorem deflatedB_def {n : ℕ} (B U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r : ℕ) (hr : r ≤ n) (g : ℝ → ℝ) :
    deflatedB B U d r hr g =
      B + (B * deflationTailMatrix U r hr) *
        diagonal (fun j : Fin r ↦ g (d ⟨n - r + j.1, by omega⟩)) *
        (B * deflationTailMatrix U r hr)ᵀ := by
  rfl

private theorem isHermitian_mul_diagonal_mul_transpose {n r : ℕ}
    (V : Matrix (Fin n) (Fin r) ℝ) (c : Fin r → ℝ) :
    (V * diagonal c * Vᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The deflated matrix `Ā` is symmetric whenever `A` is symmetric. -/
theorem deflatedA_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (B U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r : ℕ) (hr : r ≤ n) (f : ℝ → ℝ) :
    (deflatedA A B U d r hr f).IsHermitian := by
  rw [deflatedA_def]
  exact hA.add (isHermitian_mul_diagonal_mul_transpose _ _)

/-- The deflated matrix `B̄` is symmetric whenever `B` is symmetric. -/
theorem deflatedB_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (r : ℕ) (hr : r ≤ n) (g : ℝ → ℝ) :
    (deflatedB B U d r hr g).IsHermitian := by
  rw [deflatedB_def]
  exact hB.add (isHermitian_mul_diagonal_mul_transpose _ _)

private theorem tail_index_eq {n r : ℕ} {k : Fin n} (hk : ¬ k.1 < n - r) :
    (⟨n - r + (k.1 - (n - r)), by omega⟩ : Fin n) = k :=
  Fin.ext (by dsimp; omega)

private theorem isUnit_of_transpose_mul_mul_eq_one {n : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ}
    (hUBU : Uᵀ * B * U = 1) : IsUnit U := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have h1 : (Uᵀ * B * U).det = 1 := by rw [hUBU, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at h1
  exact zero_ne_one h1

private theorem mulVec_congruence {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Uᵀ *ᵥ (M *ᵥ (U *ᵥ x)) = (Uᵀ * M * U) *ᵥ x := by
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem transpose_mul_deflation_pert_mul {n r : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (hUBU : Uᵀ * B * U = 1) (hr : r ≤ n) (c : Fin r → ℝ) :
    Uᵀ * ((B * deflationTailMatrix U r hr) * diagonal c *
      (B * deflationTailMatrix U r hr)ᵀ) * U =
      diagonal (fun k : Fin n ↦ if h : k.1 < n - r then 0 else c ⟨k.1 - (n - r), by omega⟩) := by
  set U₂ := deflationTailMatrix U r hr
  have hBsym : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB
  have hUV : ∀ (a : Fin n) (j : Fin r),
      (Uᵀ * (B * U₂)) a j = if a.1 = n - r + j.1 then 1 else 0 := by
    intro a j
    have hmul : (Uᵀ * (B * U₂)) a j = (Uᵀ * B * U) a ⟨n - r + j.1, by omega⟩ := by
      rw [← Matrix.mul_assoc]
      simp only [Matrix.mul_apply, U₂, deflationTailMatrix_apply]
    rw [hmul, hUBU, Matrix.one_apply]
    simp [Fin.ext_iff]
  have hVU : (B * U₂)ᵀ * U = (Uᵀ * (B * U₂))ᵀ := by
    simp [Matrix.transpose_mul, hBsym, Matrix.mul_assoc]
  have hreassoc : Uᵀ * ((B * U₂) * diagonal c * (B * U₂)ᵀ) * U =
      (Uᵀ * (B * U₂)) * diagonal c * (Uᵀ * (B * U₂))ᵀ := by
    rw [← hVU]
    simp only [Matrix.mul_assoc]
  rw [hreassoc]
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hUV, Matrix.diagonal_apply]
  by_cases ha : a.1 < n - r
  · have hzero : ∀ j : Fin r, a.1 ≠ n - r + j.1 := fun j ↦ by omega
    simp [ha, hzero]
  · let ja : Fin r := ⟨a.1 - (n - r), by omega⟩
    rw [Finset.sum_eq_single ja]
    · have hja : a.1 = n - r + ja.1 := by dsimp only [ja]; omega
      by_cases hab : a = b
      · subst hab
        simp [hja]
      · have hne : b.1 ≠ n - r + ja.1 := by
          intro h; exact hab (Fin.ext (hja.trans h.symm))
        simp [hab, hne]
    · intro j _ hj
      have hne : a.1 ≠ n - r + j.1 := by
        intro h
        apply hj
        exact Fin.ext (by dsimp only [ja]; omega)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Congruence identity for the deflated stiffness matrix `Ā` (`th: low_rank_pert_AB`). -/
theorem deflated_congruence_A {n r : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {d : Fin n → ℝ}
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (f : ℝ → ℝ) :
    Uᵀ * deflatedA A B U d r hr f * U =
      diagonal (fun k : Fin n ↦ if k.1 < n - r then d k else d k + f (d k)) := by
  rw [deflatedA_def, Matrix.mul_add, Matrix.add_mul, hUAU,
    transpose_mul_deflation_pert_mul hB hUBU hr]
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases ha : a.1 < n - r
    · simp [ha]
    · simp [ha, tail_index_eq ha]
  · simp [hab]

/-- Congruence identity for the deflated mass matrix `B̄` (`th: low_rank_pert_AB`). -/
theorem deflated_congruence_B {n r : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (d : Fin n → ℝ)
    (hUBU : Uᵀ * B * U = 1) (hr : r ≤ n) (g : ℝ → ℝ) :
    Uᵀ * deflatedB B U d r hr g * U =
      diagonal (fun k : Fin n ↦ if k.1 < n - r then 1 else 1 + g (d k)) := by
  rw [deflatedB_def, Matrix.mul_add, Matrix.add_mul, hUBU,
    transpose_mul_deflation_pert_mul hB hUBU hr]
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases ha : a.1 < n - r
    · simp [ha]
    · simp [ha, tail_index_eq ha]
  · simp [hab]

private theorem congruence_inv_cancel {n : ℕ} {M U : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U) :
    (U⁻¹)ᴴ * (Uᵀ * M * U) * U⁻¹ = M := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  calc (U⁻¹)ᵀ * (Uᵀ * M * U) * U⁻¹
      = ((U⁻¹)ᵀ * Uᵀ) * M * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (U * U⁻¹)ᵀ * M * (U * U⁻¹) := by rw [← Matrix.transpose_mul]
    _ = M := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one]

/-- Positive definiteness of the deflated mass matrix `B̄` when `1 + g(λ_k) > 0` for all
deflated modes. -/
theorem deflatedB_posDef {n r : ℕ} {B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {d : Fin n → ℝ} (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 0 < 1 + g (d ⟨n - r + j.1, by omega⟩)) :
    (deflatedB B U d r hr g).PosDef := by
  have hU : IsUnit U := isUnit_of_transpose_mul_mul_eq_one hUBU
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hinv_inj : Function.Injective U⁻¹.mulVec := by
    intro x y hxy
    have h := congrArg (U *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hdet] using h
  have hdiag : (Uᵀ * deflatedB B U d r hr g * U).PosDef := by
    rw [deflated_congruence_B hB d hUBU hr g]
    apply Matrix.PosDef.diagonal
    intro k
    by_cases hk : k.1 < n - r
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      simpa [tail_index_eq hk] using hg ⟨k.1 - (n - r), by omega⟩
  have hconj := hdiag.conjTranspose_mul_mul_same hinv_inj
  rwa [congruence_inv_cancel hU] at hconj

/-- Positive semidefiniteness of the deflated stiffness matrix `Ā` when `d k ≥ 0` on the kept
modes and `d k + f(d k) ≥ 0` on the deflated modes. -/
theorem deflatedA_posSemidef {n r : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) {d : Fin n → ℝ}
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (f : ℝ → ℝ)
    (hf : ∀ j : Fin r,
      0 ≤ d ⟨n - r + j.1, by omega⟩ + f (d ⟨n - r + j.1, by omega⟩)) :
    (deflatedA A B U d r hr f).PosSemidef := by
  have hU : IsUnit U := isUnit_of_transpose_mul_mul_eq_one hUBU
  have hdiag : (Uᵀ * deflatedA A B U d r hr f * U).PosSemidef := by
    rw [deflated_congruence_A hB hUAU hUBU hr f]
    have hd_nonneg : ∀ k : Fin n, 0 ≤ d k := by
      intro k
      have h := (hA.conjTranspose_mul_mul_same U).dotProduct_mulVec_nonneg (Pi.single k 1)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hUAU] at h
      simpa using h
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    by_cases hk : k.1 < n - r
    · simp [hk, hd_nonneg k]
    · simp only [hk, ↓reduceIte]
      simpa [tail_index_eq hk] using hf ⟨k.1 - (n - r), by omega⟩
  have hconj := hdiag.conjTranspose_mul_mul_same U⁻¹
  rwa [congruence_inv_cancel hU] at hconj

/-- Every `B`-orthonormal eigenvector column `u_k` of `U` remains a generalized eigenvector of
`(Ā, B̄)` with eigenvalue `λ_k` for `k < n - r` and `(λ_k + f(λ_k)) / (1 + g(λ_k))` for
`k ≥ n - r` (`th: low_rank_pert_AB`). -/
theorem low_rank_pert_AB_eigenvectors {n r : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {d : Fin n → ℝ}
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (f g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 1 + g (d ⟨n - r + j.1, by omega⟩) ≠ 0) (k : Fin n) :
    IsGenEigenpair (deflatedA A B U d r hr f) (deflatedB B U d r hr g)
      (if k.1 < n - r then d k else (d k + f (d k)) / (1 + g (d k))) (fun i ↦ U i k) := by
  have hU : IsUnit U := isUnit_of_transpose_mul_mul_eq_one hUBU
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hcol : U *ᵥ Pi.single k (1 : ℝ) = fun i ↦ U i k := by
    ext i; simp [Matrix.mulVec_single]
  rw [isGenEigenpair_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 : U⁻¹ *ᵥ (U *ᵥ Pi.single k (1 : ℝ)) = 0 := by rw [hcol, h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hdet, one_mulVec] at h1
    have := congrFun h1 k
    simp at this
  · have hdetT : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
    have hUT_inj : Function.Injective Uᵀ.mulVec := by
      intro x y hxy
      have h := congrArg (Uᵀ⁻¹ *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Uᵀ hdetT] using h
    apply hUT_inj
    rw [← hcol, Matrix.mulVec_smul, mulVec_congruence, mulVec_congruence,
      deflated_congruence_A hB hUAU hUBU hr f, deflated_congruence_B hB d hUBU hr g]
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik
      by_cases hk : i.1 < n - r
      · simp [hk]
      · have hne : 1 + g (d i) ≠ 0 := by
          simpa [tail_index_eq hk] using hg ⟨i.1 - (n - r), by omega⟩
        simp only [hk, ↓reduceIte, mul_one]
        rw [div_mul_cancel₀ _ hne]
    · simp [hik]

private theorem deflated_scaled_congruence {n r : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {d : Fin n → ℝ}
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (f g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 0 < 1 + g (d ⟨n - r + j.1, by omega⟩)) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ,
      Wᵀ * deflatedA A B U d r hr f * W =
        diagonal (fun k : Fin n ↦
          if k.1 < n - r then d k else (d k + f (d k)) / (1 + g (d k))) ∧
      Wᵀ * deflatedB B U d r hr g * W = 1 := by
  let s : Fin n → ℝ := fun i ↦ if i.1 < n - r then 1 else 1 + g (d i)
  have hs_pos : ∀ i : Fin n, 0 < s i := by
    intro i
    dsimp only [s]
    by_cases hi : i.1 < n - r
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      simpa [tail_index_eq hi] using hg ⟨i.1 - (n - r), by omega⟩
  let S : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i ↦ (Real.sqrt (s i))⁻¹)
  refine ⟨U * S, ?_, ?_⟩
  · have h1 : (U * S)ᵀ * deflatedA A B U d r hr f * (U * S) =
        Sᵀ * (Uᵀ * deflatedA A B U d r hr f * U) * S := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, deflated_congruence_A hB hUAU hUBU hr f]
    ext a b
    simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      have hpos := hs_pos a
      simp only [↓reduceIte]
      have hsq : (Real.sqrt (s a))⁻¹ * (Real.sqrt (s a))⁻¹ = (s a)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
      rw [mul_comm ((Real.sqrt (s a))⁻¹), mul_assoc, hsq]
      dsimp only [s]
      by_cases ha : a.1 < n - r
      · simp [ha]
      · simp [ha, div_eq_mul_inv]
    · simp [hab]
  · have h1 : (U * S)ᵀ * deflatedB B U d r hr g * (U * S) =
        Sᵀ * (Uᵀ * deflatedB B U d r hr g * U) * S := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, deflated_congruence_B hB d hUBU hr g]
    ext a b
    simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have hpos := hs_pos a
      simp only [↓reduceIte]
      change (Real.sqrt (s a))⁻¹ * s a * (Real.sqrt (s a))⁻¹ = 1
      rw [mul_assoc, mul_comm (s a), ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    · simp [hab]

/-- Eigenvalues of the deflated pair `(Ā, B̄)` are a permutation of `λ_k` (`k < n - r`) and
`(λ_k + f(λ_k)) / (1 + g(λ_k))` (`k ≥ n - r`) (`th: low_rank_pert_AB`). -/
theorem low_rank_pert_AB_eigenvalues {n r : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {d : Fin n → ℝ}
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (f g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 0 < 1 + g (d ⟨n - r + j.1, by omega⟩)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n,
      genEigenvalues (deflatedA_isHermitian hA B U d r hr f)
          (deflatedB_posDef hB hUBU hr g hg)
          (Fin.cast (Fintype.card_fin n).symm (σ k)) =
        if k.1 < n - r then d k else (d k + f (d k)) / (1 + g (d k)) := by
  let μ : Fin n → ℝ := fun k ↦ if k.1 < n - r then d k else (d k + f (d k)) / (1 + g (d k))
  rcases deflated_scaled_congruence hB hUAU hUBU hr f g hg with ⟨W₀, hW₀A, hW₀B⟩
  let τ : Equiv.Perm (Fin n) := Tuple.sort μ
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j ↦ if i = τ j then 1 else 0)
  have hPT_diag_P : ∀ v : Fin n → ℝ, Pᵀ * diagonal v * P = diagonal (v ∘ τ) := by
    intro v
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
      Matrix.diagonal_apply, Function.comp_apply]
    rw [Finset.sum_eq_single (τ b)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : τ b ≠ τ a := fun h ↦ hab (τ.injective h.symm)
        simp [hab, hne]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hWTAW : (W₀ * P)ᵀ * deflatedA A B U d r hr f * (W₀ * P) = diagonal (μ ∘ τ) := by
    calc (W₀ * P)ᵀ * deflatedA A B U d r hr f * (W₀ * P)
        = Pᵀ * (W₀ᵀ * deflatedA A B U d r hr f * W₀) * P := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = diagonal (μ ∘ τ) := by rw [hW₀A, hPT_diag_P]
  have hWTBW : (W₀ * P)ᵀ * deflatedB B U d r hr g * (W₀ * P) = 1 := by
    calc (W₀ * P)ᵀ * deflatedB B U d r hr g * (W₀ * P)
        = Pᵀ * (W₀ᵀ * deflatedB B U d r hr g * W₀) * P := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * diagonal (fun _ : Fin n ↦ (1 : ℝ)) * P := by
            rw [hW₀B, Matrix.diagonal_one]
      _ = 1 := by rw [hPT_diag_P]; ext a b; simp [Matrix.one_apply, Matrix.diagonal_apply]
  refine ⟨τ.symm, fun k ↦ ?_⟩
  have hval := genEigenvalues_of_simultaneous_diag_mono
    (deflatedA_isHermitian hA B U d r hr f) (deflatedB_posDef hB hUBU hr g hg)
    (W₀ * P) (Fintype.card_fin n) (Tuple.monotone_sort μ) hWTAW hWTBW
    (Fin.cast (Fintype.card_fin n).symm (τ.symm k))
  have hcast : Fin.cast (Fintype.card_fin n) (Fin.cast (Fintype.card_fin n).symm (τ.symm k)) =
      τ.symm k := by ext; rfl
  rw [hval, Function.comp_apply, hcast, τ.apply_symm_apply]

/-- When the deflated eigenvalue formula is monotone, the ascending generalized eigenvalues of
`(Ā, B̄)` match it index-by-index (`th: low_rank_pert_AB`). -/
theorem low_rank_pert_AB_eigenvalues_of_mono {n r : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {d : Fin n → ℝ}
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (f g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 0 < 1 + g (d ⟨n - r + j.1, by omega⟩))
    (hmono : Monotone (fun k : Fin n ↦
      if k.1 < n - r then d k else (d k + f (d k)) / (1 + g (d k))))
    (k : Fin (Fintype.card (Fin n))) :
    genEigenvalues (deflatedA_isHermitian hA B U d r hr f)
        (deflatedB_posDef hB hUBU hr g hg) k =
      let j := Fin.cast (Fintype.card_fin n) k
      if j.1 < n - r then d j else (d j + f (d j)) / (1 + g (d j)) := by
  rcases deflated_scaled_congruence hB hUAU hUBU hr f g hg with ⟨W, hWTAW, hWTBW⟩
  exact genEigenvalues_of_simultaneous_diag_mono
    (deflatedA_isHermitian hA B U d r hr f) (deflatedB_posDef hB hUBU hr g hg)
    W (Fintype.card_fin n) hmono hWTAW hWTBW k

/-- Counterexample showing that deflation can enlarge eigenspaces when distinct eigenvalues are
collapsed to a single value (specifically under `eq: mass_scaling`), refuting the literal claim in
`th: low_rank_pert_AB` that `(A, B)` and `(Ā, B̄)` always have the exact same eigenvectors. -/
theorem low_rank_pert_AB_eigenspace_counterexample :
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun lam ↦ lam / 1 - 1
    A.PosDef ∧ B.PosDef ∧ Uᵀ * A * U = diagonal d ∧ Uᵀ * B * U = 1 ∧
      ∃ v : Fin 2 → ℝ,
        (∃ μ, IsGenEigenpair (deflatedA A B U d 1 (by omega) f)
          (deflatedB B U d 1 (by omega) g) μ v) ∧
        ¬ ∃ lam, IsGenEigenpair A B lam v := by
  intro d A B U f g
  have hA : A.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i; fin_cases i <;> simp [d]
  have hB : B.PosDef := Matrix.PosDef.one
  have hUAU : Uᵀ * A * U = diagonal d := by simp [U, A]
  have hUBU : Uᵀ * B * U = 1 := by simp [U, B]
  refine ⟨hA, hB, hUAU, hUBU, fun _ ↦ (1 : ℝ), ?_, ?_⟩
  · refine ⟨1, ?_⟩
    rw [isGenEigenpair_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      norm_num at this
    · have hAbar : deflatedA A B U d 1 (by omega) f = A := by
        have h := deflated_congruence_A hB.isHermitian hUAU hUBU (by omega : 1 ≤ 2) f
        simp only [U, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
        rw [h]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, d, f]
      have hBbar : deflatedB B U d 1 (by omega) g = A := by
        have h := deflated_congruence_B hB.isHermitian d hUBU (by omega : 1 ≤ 2) g
        simp only [U, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
        rw [h]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [A, d, g]
      rw [hAbar, hBbar, one_smul]
  · rintro ⟨lam, h⟩
    rw [isGenEigenpair_iff] at h
    have h0 := congrFun h.2 0
    have h1 := congrFun h.2 1
    simp [A, B, d, Matrix.mulVec_diagonal] at h0 h1
    linarith

/-- Sharp repair for eigenvector equality in `th: low_rank_pert_AB`: the eigenvector sets of
`(A, B)` and `(Ā, B̄)` coincide whenever deflation preserves eigenvalue equality
(`μ i = μ j ↔ d i = d j`). -/
theorem low_rank_pert_AB_same_eigenvectors_of_equiv {n r : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) {d : Fin n → ℝ}
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hr : r ≤ n) (f g : ℝ → ℝ)
    (hg : ∀ j : Fin r, 1 + g (d ⟨n - r + j.1, by omega⟩) ≠ 0)
    (hequiv : ∀ i j : Fin n,
      (if i.1 < n - r then d i else (d i + f (d i)) / (1 + g (d i))) =
        (if j.1 < n - r then d j else (d j + f (d j)) / (1 + g (d j))) ↔
      d i = d j)
    (v : Fin n → ℝ) :
    (∃ μ, IsGenEigenpair (deflatedA A B U d r hr f) (deflatedB B U d r hr g) μ v) ↔
      (∃ lam, IsGenEigenpair A B lam v) := by
  have hU : IsUnit U := isUnit_of_transpose_mul_mul_eq_one hUBU
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hdetT : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
  have hUT_inj : Function.Injective Uᵀ.mulVec := by
    intro x y hxy
    have h := congrArg (Uᵀ⁻¹ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Uᵀ hdetT] using h
  let c : Fin n → ℝ := U⁻¹ *ᵥ v
  have hUc : U *ᵥ c = v := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hdet, one_mulVec]
  have hv_ne : v ≠ 0 ↔ c ≠ 0 := by
    constructor
    · intro hv hc; apply hv; rw [← hUc, hc, Matrix.mulVec_zero]
    · intro hc hv; apply hc; simp [c, hv]
  let μ : Fin n → ℝ := fun k ↦ if k.1 < n - r then d k else (d k + f (d k)) / (1 + g (d k))
  let s : Fin n → ℝ := fun k ↦ if k.1 < n - r then 1 else 1 + g (d k)
  have hs_ne : ∀ k : Fin n, s k ≠ 0 := by
    intro k
    dsimp only [s]
    by_cases hk : k.1 < n - r
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      simpa [tail_index_eq hk] using hg ⟨k.1 - (n - r), by omega⟩
  have horig : ∀ lam : ℝ, IsGenEigenpair A B lam v ↔
      c ≠ 0 ∧ ∀ i : Fin n, c i ≠ 0 → d i = lam := by
    intro lam
    rw [isGenEigenpair_iff, hv_ne]
    refine and_congr_right fun _ ↦ ?_
    rw [← hUT_inj.eq_iff, ← hUc, Matrix.mulVec_smul, mulVec_congruence, mulVec_congruence,
      hUAU, hUBU, one_mulVec]
    constructor
    · intro h i hci
      have hi := congrFun h i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
      exact mul_right_cancel₀ hci hi
    · intro h
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hci : c i = 0
      · simp [hci]
      · rw [h i hci]
  have hdefl : ∀ lam : ℝ,
      IsGenEigenpair (deflatedA A B U d r hr f) (deflatedB B U d r hr g) lam v ↔
      c ≠ 0 ∧ ∀ i : Fin n, c i ≠ 0 → μ i = lam := by
    intro lam
    rw [isGenEigenpair_iff, hv_ne]
    refine and_congr_right fun _ ↦ ?_
    rw [← hUT_inj.eq_iff, ← hUc, Matrix.mulVec_smul, mulVec_congruence, mulVec_congruence,
      deflated_congruence_A hB hUAU hUBU hr f, deflated_congruence_B hB d hUBU hr g]
    have hnum : ∀ i : Fin n, (if i.1 < n - r then d i else d i + f (d i)) = μ i * s i := by
      intro i
      dsimp only [μ, s]
      by_cases hi : i.1 < n - r
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hne : 1 + g (d i) ≠ 0 := by
          simpa [tail_index_eq hi] using hg ⟨i.1 - (n - r), by omega⟩
        rw [div_mul_cancel₀ _ hne]
    constructor
    · intro h i hci
      have hi := congrFun h i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
      change (if i.1 < n - r then d i else d i + f (d i)) * c i = lam * (s i * c i) at hi
      rw [hnum i, mul_assoc, mul_comm (s i) (c i), ← mul_assoc] at hi
      have hsc : s i * c i ≠ 0 := mul_ne_zero (hs_ne i) hci
      have hi' : μ i * (s i * c i) = lam * (s i * c i) := by linarith
      exact mul_right_cancel₀ hsc hi'
    · intro h
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      change (if i.1 < n - r then d i else d i + f (d i)) * c i = lam * (s i * c i)
      by_cases hci : c i = 0
      · simp [hci]
      · rw [hnum i, h i hci]; ring
  simp_rw [hdefl, horig]
  constructor
  · rintro ⟨lam, hc, hμ⟩
    have hex : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨d i₀, hc, fun i hci ↦ ?_⟩
    exact (hequiv i i₀).mp ((hμ i hci).trans (hμ i₀ hi₀).symm)
  · rintro ⟨lam, hc, hd⟩
    have hex : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨μ i₀, hc, fun i hci ↦ ?_⟩
    exact (hequiv i i₀).mpr ((hd i hci).trans (hd i₀ hi₀).symm)

private theorem monotone_truncated {n r : ℕ} (hr : r < n) {d : Fin n → ℝ} (hd_mono : Monotone d) :
    Monotone (fun i : Fin n ↦ if i.1 < n - r then d i else d ⟨n - r - 1, by omega⟩) := by
  intro i j hij
  by_cases hi : i.1 < n - r
  · by_cases hj : j.1 < n - r
    · simp [hi, hj, hd_mono hij]
    · simp only [hi, hj, ↓reduceIte]
      exact hd_mono (show i ≤ ⟨n - r - 1, by omega⟩ by simp only [Fin.le_def]; omega)
  · have hj : ¬ j.1 < n - r := by
      have : i.1 ≤ j.1 := hij
      omega
    simp [hi, hj]

/-- Global deflation via mass scaling (`eq: mass_scaling`): taking `f(λ) = 0` and
`g(λ) = λ / λ_{n-r} - 1` (with 0-based cutoff index `n - r - 1`) truncates the upper `r`
eigenvalues at `λ_{n-r}` while preserving the ordering. -/
theorem global_deflation_mass_scaling_eigenvalues {n r : ℕ} (hr : r < n)
    {A B U : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {d : Fin n → ℝ} (hd_mono : Monotone d)
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (hcut_pos : 0 < d ⟨n - r - 1, by omega⟩)
    (k : Fin (Fintype.card (Fin n))) :
    let cut := d ⟨n - r - 1, by omega⟩
    let g : ℝ → ℝ := fun lam ↦ lam / cut - 1
    have hg : ∀ j : Fin r, 0 < 1 + g (d ⟨n - r + j.1, by omega⟩) := by
      intro j
      dsimp only [g]
      have hle : cut ≤ d ⟨n - r + j.1, by omega⟩ :=
        hd_mono (show (⟨n - r - 1, by omega⟩ : Fin n) ≤ ⟨n - r + j.1, by omega⟩ by
          simp only [Fin.le_def]; omega)
      have hpos : 0 < d ⟨n - r + j.1, by omega⟩ := lt_of_lt_of_le hcut_pos hle
      linarith [div_pos hpos hcut_pos]
    genEigenvalues hA (deflatedB_posDef hB hUBU (le_of_lt hr) g hg) k =
      let j := Fin.cast (Fintype.card_fin n) k
      if j.1 < n - r then d j else cut := by
  intro cut g hg
  have hAbar : deflatedA A B U d r (le_of_lt hr) (fun _ ↦ 0) = A := by
    rw [deflatedA_def]
    simp
  have hμ_eq : (fun i : Fin n ↦
      if i.1 < n - r then d i else (d i + (0 : ℝ)) / (1 + g (d i))) =
      (fun i : Fin n ↦ if i.1 < n - r then d i else cut) := by
    ext i
    by_cases hi : i.1 < n - r
    · simp [hi]
    · simp only [hi, ↓reduceIte, add_zero, g]
      have hle : cut ≤ d i :=
        hd_mono (show (⟨n - r - 1, by omega⟩ : Fin n) ≤ i by
          simp only [Fin.le_def]; omega)
      have hdi_ne : d i ≠ 0 := ne_of_gt (lt_of_lt_of_le hcut_pos hle)
      have hcut_ne : cut ≠ 0 := ne_of_gt hcut_pos
      have h1 : 1 + (d i / cut - 1) = d i / cut := by ring
      rw [h1]
      field_simp [hdi_ne, hcut_ne]
  have hmono : Monotone (fun i : Fin n ↦
      if i.1 < n - r then d i else (d i + (0 : ℝ)) / (1 + g (d i))) := by
    rw [hμ_eq]
    exact monotone_truncated hr hd_mono
  have hval := low_rank_pert_AB_eigenvalues_of_mono hA hB hUAU hUBU (le_of_lt hr)
    (fun _ ↦ 0) g hg hmono k
  have hcongr := congrFun (genEigenvalues_congr hAbar rfl
    (deflatedA_isHermitian hA B U d r (le_of_lt hr) (fun _ ↦ 0))
    (deflatedB_posDef hB hUBU (le_of_lt hr) g hg)
    hA (deflatedB_posDef hB hUBU (le_of_lt hr) g hg)) k
  rw [← hcongr, hval]
  exact congrFun hμ_eq (Fin.cast (Fintype.card_fin n) k)

/-- Critical time-step increase for global mass-scaling deflation (`eq: mass_scaling`):
`Δt̄_c / Δt_c = √(λ_n / λ_{n-r})`. -/
theorem global_deflation_criticalTimeStep_ratio {n r : ℕ} (hr : r < n)
    {A B U : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {d : Fin n → ℝ} (hd_mono : Monotone d)
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1) :
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let cut := d ⟨n - r - 1, by omega⟩
    let g : ℝ → ℝ := fun lam ↦ lam / cut - 1
    have hcut_pos : 0 < cut := by
      have h := genEigenvalues_pos hA hB ⟨n - r - 1, by rw [Fintype.card_fin]; omega⟩
      have heq := genEigenvalues_of_simultaneous_diag_mono hA.isHermitian hB U
        (Fintype.card_fin n) hd_mono hUAU hUBU ⟨n - r - 1, by rw [Fintype.card_fin]; omega⟩
      simpa [cut] using heq ▸ h
    have hg : ∀ j : Fin r, 0 < 1 + g (d ⟨n - r + j.1, by omega⟩) := by
      intro j
      dsimp only [g]
      have hle : cut ≤ d ⟨n - r + j.1, by omega⟩ :=
        hd_mono (show (⟨n - r - 1, by omega⟩ : Fin n) ≤ ⟨n - r + j.1, by omega⟩ by
          simp only [Fin.le_def]; omega)
      have hpos : 0 < d ⟨n - r + j.1, by omega⟩ := lt_of_lt_of_le hcut_pos hle
      linarith [div_pos hpos hcut_pos]
    criticalTimeStep hA.isHermitian (deflatedB_posDef hB.isHermitian hUBU (le_of_lt hr) g hg) /
      criticalTimeStep hA.isHermitian hB =
      Real.sqrt (d ⟨n - 1, by omega⟩ / cut) := by
  intro _ cut g hcut_pos hg
  set kmax : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hcast_kmax : Fin.cast (Fintype.card_fin n) kmax = ⟨n - 1, by omega⟩ := by
    ext; simp [kmax]
  have hB_eig : genEigenvalues hA.isHermitian hB kmax = d ⟨n - 1, by omega⟩ := by
    rw [genEigenvalues_of_simultaneous_diag_mono hA.isHermitian hB U
      (Fintype.card_fin n) hd_mono hUAU hUBU kmax, hcast_kmax]
  have hBbar_eig : genEigenvalues hA.isHermitian
      (deflatedB_posDef hB.isHermitian hUBU (le_of_lt hr) g hg) kmax = cut := by
    have h := global_deflation_mass_scaling_eigenvalues hr hA.isHermitian hB.isHermitian
      hd_mono hUAU hUBU hcut_pos kmax
    dsimp only at h
    rw [h, hcast_kmax]
    by_cases hr0 : r = 0
    · subst hr0
      simp [cut]
    · have hnot : ¬ n - 1 < n - r := by omega
      simp [hnot, cut]
  rw [criticalTimeStep_ratio hA hB
      (deflatedB_posDef hB.isHermitian hUBU (le_of_lt hr) g hg),
    eigenfreq_def, eigenfreq_def, hB_eig, hBbar_eig]
  have htop_nonneg : 0 ≤ d ⟨n - 1, by omega⟩ :=
    le_of_lt (lt_of_lt_of_le hcut_pos
      (hd_mono (show (⟨n - r - 1, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
        simp only [Fin.le_def]; omega)))
  rw [Real.sqrt_div htop_nonneg]

/-- Stiffness-scaling alternative for global deflation: taking `f(λ) = λ_{n-r} - λ` and `g = 0`
yields the exact same truncated eigenvalues while leaving `B` unchanged. -/
theorem global_deflation_stiffness_scaling_eigenvalues {n r : ℕ} (hr : r < n)
    {A B U : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    {d : Fin n → ℝ} (hd_mono : Monotone d)
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (k : Fin (Fintype.card (Fin n))) :
    let cut := d ⟨n - r - 1, by omega⟩
    let f : ℝ → ℝ := fun lam ↦ cut - lam
    genEigenvalues (deflatedA_isHermitian hA B U d r (le_of_lt hr) f) hB k =
      let j := Fin.cast (Fintype.card_fin n) k
      if j.1 < n - r then d j else cut := by
  intro cut f
  have hBbar : deflatedB B U d r (le_of_lt hr) (fun _ ↦ 0) = B := by
    rw [deflatedB_def]
    simp
  have hg : ∀ j : Fin r, 0 < 1 + (fun _ : ℝ ↦ (0 : ℝ)) (d ⟨n - r + j.1, by omega⟩) := by
    intro _; norm_num
  have hμ_eq : (fun i : Fin n ↦
      if i.1 < n - r then d i else (d i + f (d i)) / (1 + (0 : ℝ))) =
      (fun i : Fin n ↦ if i.1 < n - r then d i else cut) := by
    ext i
    by_cases hi : i.1 < n - r <;> simp [hi, f]
  have hmono : Monotone (fun i : Fin n ↦
      if i.1 < n - r then d i else (d i + f (d i)) / (1 + (0 : ℝ))) := by
    rw [hμ_eq]
    exact monotone_truncated hr hd_mono
  have hval := low_rank_pert_AB_eigenvalues_of_mono hA hB.isHermitian hUAU hUBU (le_of_lt hr)
    f (fun _ ↦ 0) hg hmono k
  have hcongr := congrFun (genEigenvalues_congr rfl hBbar
    (deflatedA_isHermitian hA B U d r (le_of_lt hr) f)
    (deflatedB_posDef hB.isHermitian hUBU (le_of_lt hr) (fun _ ↦ 0) hg)
    (deflatedA_isHermitian hA B U d r (le_of_lt hr) f) hB) k
  rw [← hcongr, hval]
  exact congrFun hμ_eq (Fin.cast (Fintype.card_fin n) k)

end GlobalDeflation

section CommonEigenvector

/-- If `(μ₁, u)` is a generalized eigenpair of `(A, B)` and `(μ₂, u)` is a generalized eigenpair
of `(B, C)`, then `(μ₁ * μ₂, u)` is a generalized eigenpair of `(A, C)`
(`lem: common_eigenvector`). -/
theorem common_eigenvector {ι R : Type*} [Fintype ι] [CommRing R]
    {A B C : Matrix ι ι R} {μ₁ μ₂ : R} {u : ι → R}
    (h1 : IsGenEigenpair A B μ₁ u) (h2 : IsGenEigenpair B C μ₂ u) :
    IsGenEigenpair A C (μ₁ * μ₂) u := by
  rw [isGenEigenpair_iff] at h1 h2 ⊢
  exact ⟨h1.1, by rw [h1.2, h2.2, smul_smul]⟩

/-- Rayleigh-quotient factorization for a common eigenvector `u` of `(A, B)` and `(B, C)` with
`B, C ∈ 𝒮_n⁺`: `μ₁ * μ₂ = R(u) Q(u)` (`lem: common_eigenvector`). -/
theorem common_eigenvector_rayleigh {ι : Type*} [Fintype ι]
    {A B C : Matrix ι ι ℝ} (hB : B.PosDef) (hC : C.PosDef)
    {μ₁ μ₂ : ℝ} {u : ι → ℝ}
    (h1 : IsGenEigenpair A B μ₁ u) (h2 : IsGenEigenpair B C μ₂ u) :
    μ₁ * μ₂ = genRayleighQuotient A B u * genRayleighQuotient B C u := by
  rw [isGenEigenpair_iff] at h1 h2
  have hBu : 0 < u ⬝ᵥ B *ᵥ u := by simpa using hB.dotProduct_mulVec_pos h1.1
  have hCu : 0 < u ⬝ᵥ C *ᵥ u := by simpa using hC.dotProduct_mulVec_pos h2.1
  have hR : genRayleighQuotient A B u = μ₁ := by
    rw [genRayleighQuotient_def, h1.2, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (ne_of_gt hBu)]
  have hQ : genRayleighQuotient B C u = μ₂ := by
    rw [genRayleighQuotient_def, h2.2, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (ne_of_gt hCu)]
  rw [hR, hQ]

end CommonEigenvector

end Papers.arxiv_2410_23816

end
