module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12626.Defs
public import Papers.arxiv_2401_12626.Spectra
public import Papers.arxiv_2401_12626.Determinant

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Pseudospectra of Tridiagonal $k$-Toeplitz Matrices and Exponential Decay

Formalization of Section 3 (`Pseudo_spectra.tex`, Definition 3.1, Erratum 3.1, and repaired
Theorem 3.2) of Ammari--Barandun--De Bruijn--Liu--Thalhammer, *Spectra and pseudo-spectra of
tridiagonal $k$-Toeplitz matrices and the topological origin of the non-Hermitian skin effect*
(`arXiv:2401.12626v1`):

- **Definition 3.1 equivalences**: open (`Matrix.pseudospectrum`) and closed
  (`closedPseudospectrum`) pseudospectrum characterizations via resolvent norm
  (`mem_closedPseudospectrum_iff_norm_inv_inv_le`), `ε`-pseudoeigenvectors
  (`IsPseudoeigenvector`), minimal singular vectors, and additive matrix perturbations,
  unitary conjugation invariance, and `spectrum ℂ A + closedBall 0 ε ⊆ closedPseudospectrum A ε`.
- **Erratum 3.1 (`erratum_pseudospectrum_infinite_spectrum_inclusion`)**: concrete `k = 1`
  counterexample (`a = ![0]`, `b = ![1]`, `c = ![1]`) disproving the literal `(3.3)` inclusion
  `σ(T(f)) + Δ_ε ⊆ σ_ε(A_N)` for every `N ≥ 1` and `ε > 0`, at `N = 1`, and at `λ = 2` for large
  `N` under exponentially small `ε`.
- **Repaired Theorem 3.2 (`thm_exponential_decay_tridiag_k_matrices`)**: uniform `(3.3)-(3.5)`
  bounds for all `N ≥ 1`, `k ≥ 1`, `0 < r < 1`, and `ρ > r` (with `σ(A_N)` in place of `σ(T(f))`)
  via the `2 × 2` period transfer matrix, `2 × 2` Schur triangularization, and `k`-phase
  index-reversal unitary conjugation.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2401_12626

/-! ### 1. Definition 3.1: Open and Closed $\varepsilon$-Pseudospectrum Equivalences -/

section DefPseudospectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Specialization of `Matrix.mem_pseudospectrum_iff` to `tridiagToeplitzMatrix`. -/
theorem mem_pseudospectrum_tridiagToeplitzMatrix_iff {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (N : ℕ) {ε : ℝ} {z : ℂ} :
    z ∈ (tridiagToeplitzMatrix hk a b c N).pseudospectrum ε ↔
      0 < ε ∧
        (z ∈ spectrum ℂ (tridiagToeplitzMatrix hk a b c N) ∨
          ε⁻¹ < ‖(z • 1 - tridiagToeplitzMatrix hk a b c N)⁻¹‖) :=
  Matrix.mem_pseudospectrum_iff

/-- Specialization of `Matrix.mem_pseudospectrum_iff_exists_norm_one` to
`tridiagToeplitzMatrix`. -/
theorem mem_pseudospectrum_tridiagToeplitzMatrix_iff_exists_norm_one {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (N : ℕ) {ε : ℝ} {z : ℂ} :
    z ∈ (tridiagToeplitzMatrix hk a b c N).pseudospectrum ε ↔
      0 < ε ∧
        ∃ u : EuclideanSpace ℂ (Fin N),
          ‖u‖ = 1 ∧ ‖(z • 1 - tridiagToeplitzMatrix hk a b c N).toEuclideanLin u‖ < ε :=
  Matrix.mem_pseudospectrum_iff_exists_norm_one

/-- Specialization of `Matrix.mem_pseudospectrum_iff_exists_add_spectrum` to
`tridiagToeplitzMatrix`. -/
theorem mem_pseudospectrum_tridiagToeplitzMatrix_iff_exists_add_spectrum {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (N : ℕ) {ε : ℝ} {z : ℂ} :
    z ∈ (tridiagToeplitzMatrix hk a b c N).pseudospectrum ε ↔
      ∃ E : Matrix (Fin N) (Fin N) ℂ,
        ‖E‖ < ε ∧ z ∈ spectrum ℂ (tridiagToeplitzMatrix hk a b c N + E) :=
  Matrix.mem_pseudospectrum_iff_exists_add_spectrum

private lemma exists_unit_ker_of_det_zero {M : Matrix ι ι ℂ} (hdet : M.det = 0) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ M.toEuclideanLin u = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hx₀ : x₀ ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hnorm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u : EuclideanSpace ℂ ι := (‖x₀‖ : ℂ)⁻¹ • x₀
  refine ⟨u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
      inv_mul_cancel₀ hnorm.ne']
  · have hker0 : M.toEuclideanLin x₀ = 0 :=
      WithLp.ofLp_injective 2 (by change M *ᵥ v = 0; exact hv)
    rw [map_smul, hker0, smul_zero]

private lemma det_sub_eq_zero_of_mem_spectrum {A : Matrix ι ι ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ A) : (z • (1 : Matrix ι ι ℂ) - A).det = 0 := by
  simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero] using hz

/-- Unit-vector equivalence for `closedPseudospectrum`:
`z ∈ closedPseudospectrum A ε ↔ 0 < ε ∧ ∃ u, ‖u‖ = 1 ∧ ‖(z • 1 - A).toEuclideanLin u‖ ≤ ε`. -/
theorem mem_closedPseudospectrum_iff_exists_norm_one_le {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ closedPseudospectrum A ε ↔
      0 < ε ∧ ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖(z • 1 - A).toEuclideanLin u‖ ≤ ε := by
  constructor
  · intro hz_mem
    rw [mem_closedPseudospectrum_iff] at hz_mem
    rcases hz_mem with ⟨hε, hz | hres⟩
    · obtain ⟨u, hu1, hker⟩ := exists_unit_ker_of_det_zero (det_sub_eq_zero_of_mem_spectrum hz)
      exact ⟨hε, u, hu1, by rw [hker, norm_zero]; exact hε.le⟩
    · have hinv_pos : 0 < ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
        (inv_pos.mpr hε).trans_le hres
      have hne_idx : Nonempty ι := by
        by_contra! hempty
        have : IsEmpty ι := hempty
        rw [Subsingleton.elim (z • (1 : Matrix ι ι ℂ) - A)⁻¹ 0, norm_zero] at hinv_pos
        exact lt_irrefl 0 hinv_pos
      let R : Matrix ι ι ℂ := (z • (1 : Matrix ι ι ℂ) - A)⁻¹
      obtain ⟨v, hv1, _, hvR⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self R
      have hz_notin : z ∉ spectrum ℂ A := fun hmem ↦ by
        have hR0 : R = 0 := Matrix.nonsing_inv_apply_not_isUnit _
          (by simpa [isUnit_iff_ne_zero] using det_sub_eq_zero_of_mem_spectrum hmem)
        have hRnorm0 : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ = 0 := by
          change ‖R‖ = 0; rw [hR0, norm_zero]
        rw [hRnorm0] at hinv_pos
        exact lt_irrefl 0 hinv_pos
      have hmul : (z • (1 : Matrix ι ι ℂ) - A) * R = 1 := Matrix.mul_nonsing_inv _ <| by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
          using hz_notin
      let u : EuclideanSpace ℂ ι := (‖R‖ : ℂ)⁻¹ • R.toEuclideanLin v
      refine ⟨hε, u, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hinv_pos.le, hvR,
          inv_mul_cancel₀ hinv_pos.ne']
      · have hact : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u = (‖R‖ : ℂ)⁻¹ • v := by
          apply WithLp.ofLp_injective 2
          simp only [u, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
            Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
        rw [hact, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hinv_pos.le, hv1,
          mul_one]
        exact (inv_le_iff_one_le_mul₀ hinv_pos).mpr <| by
          have hm := mul_le_mul_of_nonneg_right hres hε.le
          rwa [inv_mul_cancel₀ hε.ne', mul_comm] at hm
  · rintro ⟨hε, u, hu1, hule⟩
    exact mem_closedPseudospectrum_of_norm_mulVec_le hε hu1 hule

/-- Perturbation equivalence for `closedPseudospectrum` when `0 < ε`:
`z ∈ closedPseudospectrum A ε ↔ ∃ E, ‖E‖ ≤ ε ∧ z ∈ spectrum ℂ (A + E)`. -/
theorem mem_closedPseudospectrum_iff_exists_add_spectrum_le {A : Matrix ι ι ℂ} {ε : ℝ}
    (hε : 0 < ε) {z : ℂ} :
    z ∈ closedPseudospectrum A ε ↔
      ∃ E : Matrix ι ι ℂ, ‖E‖ ≤ ε ∧ z ∈ spectrum ℂ (A + E) := by
  constructor
  · intro hz
    rw [mem_closedPseudospectrum_iff_exists_norm_one_le] at hz
    rcases hz with ⟨_, u, hu1, hule⟩
    let r : EuclideanSpace ℂ ι := (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u
    let E : Matrix ι ι ℂ := Matrix.of fun i j ↦ r.ofLp i * star (u.ofLp j)
    refine ⟨E, ?_, ?_⟩
    · have hE_op : ‖E‖ ≤ ‖r‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r) fun y ↦ ?_
        have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) E y = ⟪u, y⟫_ℂ • r := by
          apply WithLp.ofLp_injective 2; ext i
          rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hact, norm_smul]
        calc ‖⟪u, y⟫_ℂ‖ * ‖r‖ ≤ (‖u‖ * ‖y‖) * ‖r‖ := by gcongr; exact norm_inner_le_norm u y
          _ = ‖r‖ * ‖y‖ := by rw [hu1, one_mul, mul_comm]
      exact hE_op.trans hule
    · have hEu : E.toEuclideanLin u = r := by
        apply WithLp.ofLp_injective 2; ext i
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply]
        have h1 : (∑ j, star (u.ofLp j) * u.ofLp j) = 1 := by
          have hin : ⟪u, u⟫_ℂ = (1 : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; simp [hu1]
          rw [← hin]; simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        calc (∑ j, (r.ofLp i * star (u.ofLp j)) * u.ofLp j)
            = r.ofLp i * ∑ j, star (u.ofLp j) * u.ofLp j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = r.ofLp i := by rw [h1, mul_one]
      have hzero : (z • (1 : Matrix ι ι ℂ) - (A + E)).toEuclideanLin u = 0 := by
        rw [show z • (1 : Matrix ι ι ℂ) - (A + E) = (z • 1 - A) - E by abel, map_sub,
          LinearMap.sub_apply, hEu, sub_self]
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨u.ofLp, fun h ↦ zero_ne_one <| by
        have h0 : u = 0 := WithLp.ofLp_injective 2 h
        rw [← hu1, h0, norm_zero], congrArg WithLp.ofLp hzero⟩
  · rintro ⟨E, hEle, hz⟩
    rw [mem_closedPseudospectrum_iff_exists_norm_one_le]
    obtain ⟨u, hu1, hker⟩ := exists_unit_ker_of_det_zero (det_sub_eq_zero_of_mem_spectrum hz)
    have hact : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u = E.toEuclideanLin u := by
      rw [show z • (1 : Matrix ι ι ℂ) - (A + E) = (z • 1 - A) - E by abel, map_sub,
        LinearMap.sub_apply, sub_eq_zero] at hker
      exact hker
    refine ⟨hε, u, hu1, ?_⟩
    rw [hact]
    have hle : ‖E.toEuclideanLin u‖ ≤ ‖E‖ * ‖u‖ := by
      simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℂ) E).le_opNorm u
    rw [hu1, mul_one] at hle
    exact hle.trans hEle

/-- Every `ε`-ball around `spectrum ℂ A` lies in `closedPseudospectrum A ε` for `0 < ε`. -/
theorem spectrum_add_closedBall_subset_closedPseudospectrum {A : Matrix ι ι ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    spectrum ℂ A + Metric.closedBall (0 : ℂ) ε ⊆ closedPseudospectrum A ε := by
  rintro z ⟨μ, hμ, w, hw, rfl⟩
  rw [mem_closedPseudospectrum_iff_exists_add_spectrum_le hε]
  refine ⟨w • (1 : Matrix ι ι ℂ), ?_, ?_⟩
  · have hwle : ‖w‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact (norm_smul_le w (1 : Matrix ι ι ℂ)).trans <|
      (mul_le_of_le_one_right (norm_nonneg w) Matrix.l2_opNorm_one_le).trans hwle
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
    rwa [show (μ + w) • (1 : Matrix ι ι ℂ) - (A + w • 1) = μ • 1 - A by
      simp only [add_smul]; abel]

/-- Unitary conjugation preserves `closedPseudospectrum`. -/
@[simp]
theorem closedPseudospectrum_conj_unitary (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ)
    (ε : ℝ) :
    closedPseudospectrum ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) ε =
      closedPseudospectrum A ε := by
  ext z
  simp only [mem_closedPseudospectrum_iff_exists_norm_one_le]
  refine and_congr_right fun _ ↦ ?_
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have he_apply (y : EuclideanSpace ℂ ι) : e y = (U : Matrix ι ι ℂ).toEuclideanLin y :=
    WithLp.ofLp_injective 2 <|
      congrArg WithLp.ofLp (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply U y)
  have hconj (y : EuclideanSpace ℂ ι) :
      (z • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).toEuclideanLin
          (e y) =
        e ((z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin y) := by
    rw [he_apply, he_apply]
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := U.prop.1
    congr 1
    calc (z • (1 : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) *
          (U : Matrix ι ι ℂ)
      _ = z • (U : Matrix ι ι ℂ) - (U : Matrix ι ι ℂ) * A *
            ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by simp [Matrix.sub_mul, Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (z • 1 - A) := by
          rw [hUU, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  constructor
  · rintro ⟨x, hx1, hxle⟩
    refine ⟨e.symm x, by simpa using hx1, ?_⟩
    have hnorm := hxle
    rw [← e.apply_symm_apply x, hconj, e.norm_map] at hnorm
    exact hnorm
  · rintro ⟨y, hy1, hyle⟩
    exact ⟨e y, by simpa using hy1, by rw [hconj, e.norm_map]; exact hyle⟩

/-- Resolvent-norm-inverse equivalence `(iii)` (`Pseudo_spectra.tex` Definition 3.1) for
`closedPseudospectrum`: for nonempty index type `ι` and `0 < ε`,
`z ∈ closedPseudospectrum A ε ↔ ‖(A - z • 1)⁻¹‖⁻¹ ≤ ε`. -/
theorem mem_closedPseudospectrum_iff_norm_inv_inv_le [Nonempty ι]
    {A : Matrix ι ι ℂ} {ε : ℝ} (hε : 0 < ε) {z : ℂ} :
    z ∈ closedPseudospectrum A ε ↔ ‖(A - z • 1)⁻¹‖⁻¹ ≤ ε := by
  have hnorm_eq : ‖(A - z • (1 : Matrix ι ι ℂ))⁻¹‖ = ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
    let M : Matrix ι ι ℂ := z • 1 - A
    have hsub : A - z • (1 : Matrix ι ι ℂ) = -M := by dsimp [M]; abel
    rw [hsub]
    by_cases hunit : IsUnit M
    · have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
      have hdet_neg : IsUnit (-M).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit.neg
      have hinv : (-M)⁻¹ = -M⁻¹ := calc
        (-M)⁻¹ = (-M)⁻¹ * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = ((-M)⁻¹ * (-M)) * (-M⁻¹) := by simp [Matrix.mul_assoc]
        _ = 1 * (-M⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdet_neg]
        _ = -M⁻¹ := Matrix.one_mul _
      rw [hinv, norm_neg]
    · have h1 : (-M)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _
        (fun hd ↦ hunit (neg_neg M ▸ ((Matrix.isUnit_iff_isUnit_det _).mpr hd).neg))
      have h2 : M⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _
        (fun hd ↦ hunit ((Matrix.isUnit_iff_isUnit_det _).mpr hd))
      rw [h1, h2]
  rw [hnorm_eq, mem_closedPseudospectrum_iff]
  simp only [hε, true_and]
  by_cases hz : z ∈ spectrum ℂ A
  · simp only [hz, true_or, true_iff]
    have hR0 : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by simpa [isUnit_iff_ne_zero] using det_sub_eq_zero_of_mem_spectrum hz)
    rw [hR0, norm_zero, inv_zero]
    exact hε.le
  · simp only [hz, false_or]
    have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
    have hmul : (z • (1 : Matrix ι ι ℂ) - A) * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have hR_ne : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ ≠ 0 := fun h0 ↦ by
      rw [h0, Matrix.mul_zero] at hmul
      exact one_ne_zero hmul.symm
    exact (inv_le_comm₀ (norm_pos_iff.mpr hR_ne) hε).symm

/-- A nonzero vector `u : EuclideanSpace ℂ ι` is an `ε`-pseudoeigenvector of `A` for `z : ℂ`
(`Pseudo_spectra.tex` Definition 3.1) when `‖(z • 1 - A).toEuclideanLin u‖ < ε * ‖u‖`
(equivalently, its unit normalization `‖u‖⁻¹ • u` satisfies `‖(z • 1 - A) (‖u‖⁻¹ • u)‖ < ε`). -/
def IsPseudoeigenvector (A : Matrix ι ι ℂ) (ε : ℝ) (z : ℂ) (u : EuclideanSpace ℂ ι) : Prop :=
  u ≠ 0 ∧ ‖(z • 1 - A).toEuclideanLin u‖ < ε * ‖u‖

/-- Definitional expansion of `IsPseudoeigenvector`. -/
theorem isPseudoeigenvector_def (A : Matrix ι ι ℂ) (ε : ℝ) (z : ℂ) (u : EuclideanSpace ℂ ι) :
    IsPseudoeigenvector A ε z u ↔ u ≠ 0 ∧ ‖(z • 1 - A).toEuclideanLin u‖ < ε * ‖u‖ :=
  Iff.rfl

/-- Normalization equivalence for `IsPseudoeigenvector`. -/
theorem isPseudoeigenvector_iff_norm_one (A : Matrix ι ι ℂ) (ε : ℝ) (z : ℂ)
    (u : EuclideanSpace ℂ ι) :
    IsPseudoeigenvector A ε z u ↔
      u ≠ 0 ∧ ‖(z • 1 - A).toEuclideanLin ((‖u‖ : ℂ)⁻¹ • u)‖ < ε := by
  rw [isPseudoeigenvector_def]
  refine and_congr_right fun hu ↦ ?_
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
    inv_mul_lt_iff₀ hu_pos, mul_comm]

/-- `z ∈ A.pseudospectrum ε` iff `0 < ε` and `A` admits an `ε`-pseudoeigenvector for `z`. -/
theorem mem_pseudospectrum_iff_exists_isPseudoeigenvector {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ A.pseudospectrum ε ↔ 0 < ε ∧ ∃ u : EuclideanSpace ℂ ι, IsPseudoeigenvector A ε z u := by
  rw [Matrix.mem_pseudospectrum_iff_exists_norm_one]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu1, hlt⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
    exact ⟨u, isPseudoeigenvector_def A ε z u |>.mpr ⟨hu_ne, by simpa [hu1] using hlt⟩⟩
  · rintro ⟨u, hu⟩
    obtain ⟨hu_ne, hlt⟩ := (isPseudoeigenvector_iff_norm_one A ε z u).mp hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    refine ⟨(‖u‖ : ℂ)⁻¹ • u, ?_, hlt⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
      inv_mul_cancel₀ hu_pos.ne']

end DefPseudospectrum

/-! ### 2. Erratum 3.1: Failure of Literal `(3.3)` Inclusion -/

section ErratumPseudospectrum

private lemma isHermitian_tridiagOne (N : ℕ) :
    (tridiagToeplitzMatrix Nat.one_pos (![0] : Fin 1 → ℂ) ![1] ![1] N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tridiagToeplitzMatrix_apply, tridiagCoeff_def]
  split_ifs <;> simp <;> omega

private lemma sum_fin_split_adj {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) :
    2 * ∑ i : Fin N, f i =
      f ⟨0, hN⟩ +
        (∑ m : Fin (N - 1), (f ⟨m.1, by omega⟩ + f ⟨m.1 + 1, by omega⟩)) +
        f ⟨N - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h1 : ∑ i : Fin (m + 1), f i = f ⟨0, hN⟩ + ∑ j : Fin m, f ⟨j.1 + 1, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    exact congrArg (f ⟨0, hN⟩ + ·) (Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp)))
  have h2 : ∑ i : Fin (m + 1), f i = (∑ j : Fin m, f ⟨j.1, by omega⟩) + f ⟨m, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hsub : (∑ k : Fin (m + 1 - 1), (f ⟨k.1, by omega⟩ + f ⟨k.1 + 1, by omega⟩)) =
      (∑ j : Fin m, f ⟨j.1, by omega⟩) + (∑ j : Fin m, f ⟨j.1 + 1, by omega⟩) := by
    rw [Finset.sum_add_distrib]
    congr 1
  rw [two_mul]
  nth_rw 1 [h1]
  rw [h2, hsub]
  simp only [Nat.add_sub_cancel]
  ring

private lemma sum_offdiag_succ {N : ℕ} (hN : 1 ≤ N) (g : Fin N → Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, if i.1 + 1 = j.1 then g i j else 0) =
      ∑ m : Fin (N - 1), g ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (M + 1),
      if (Fin.last M : Fin (M + 1)).1 + 1 = j.1 then g (Fin.last M) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp [Fin.last] at h; omega
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single ⟨m.1 + 1, by omega⟩]
  · simp only [Fin.val_castSucc, ↓reduceIte]; rfl
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by
      simp only [Fin.val_castSucc] at heq; exact heq.symm)) hj
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma re_inner_tridiagOne {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℂ (Fin N)) :
    Complex.re ⟪x, (tridiagToeplitzMatrix Nat.one_pos
        (![0] : Fin 1 → ℂ) ![1] ![1] N).toEuclideanLin x⟫_ℂ =
      ∑ m : Fin (N - 1),
        2 * Complex.re (star (x ⟨m.1, by omega⟩) * x ⟨m.1 + 1, by omega⟩) := by
  let A := tridiagToeplitzMatrix Nat.one_pos (![0] : Fin 1 → ℂ) ![1] ![1] N
  have hA_split (i j : Fin N) :
      A i j = (if i.1 + 1 = j.1 then (1 : ℂ) else 0) +
        (if j.1 + 1 = i.1 then (1 : ℂ) else 0) := by
    simp only [A, tridiagToeplitzMatrix_apply, tridiagCoeff_def]
    split_ifs <;> first | omega | simp
  have hs1 := sum_offdiag_succ hN (fun i j ↦ star (x i) * x j)
  have hs2 : (∑ i : Fin N, ∑ j : Fin N,
      (if j.1 + 1 = i.1 then star (x i) * x j else 0)) =
      ∑ m : Fin (N - 1), star (x ⟨m.1 + 1, by omega⟩) * x ⟨m.1, by omega⟩ := by
    rw [Finset.sum_comm]; exact sum_offdiag_succ hN (fun j i ↦ star (x i) * x j)
  have hsum_eq : ⟪x, A.toEuclideanLin x⟫_ℂ =
      ∑ m : Fin (N - 1),
        (star (x ⟨m.1, by omega⟩) * x ⟨m.1 + 1, by omega⟩ +
          star (x ⟨m.1 + 1, by omega⟩) * x ⟨m.1, by omega⟩) := by
    have hinner : ⟪x, A.toEuclideanLin x⟫_ℂ =
        ∑ i : Fin N, ∑ j : Fin N, star (x i) * (A i j * x j) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]
    have hrewrite : (∑ i : Fin N, ∑ j : Fin N, star (x i) * (A i j * x j)) =
        (∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then star (x i) * x j else 0)) +
          (∑ i : Fin N, ∑ j : Fin N, (if j.1 + 1 = i.1 then star (x i) * x j else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA_split i j]; split_ifs <;> ring
    rw [hrewrite, hs1, hs2, Finset.sum_add_distrib]
  rw [hsum_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_inner_two_pm_tridiagOne {N : ℕ} (hN : 1 ≤ N) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (x : EuclideanSpace ℂ (Fin N)) :
    Complex.re ⟪x, ((2 : ℂ) • 1 + (s : ℂ) • tridiagToeplitzMatrix Nat.one_pos
        (![0] : Fin 1 → ℂ) ![1] ![1] N).toEuclideanLin x⟫_ℂ =
      ‖x ⟨0, hN⟩‖ ^ 2 +
        (∑ m : Fin (N - 1), ‖x ⟨m.1, by omega⟩ + (s : ℂ) * x ⟨m.1 + 1, by omega⟩‖ ^ 2) +
        ‖x ⟨N - 1, by omega⟩‖ ^ 2 := by
  let A := tridiagToeplitzMatrix Nat.one_pos (![0] : Fin 1 → ℂ) ![1] ![1] N
  have hlin : ((2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • A).toEuclideanLin x =
      (2 : ℂ) • x + (s : ℂ) • A.toEuclideanLin x := by
    rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hre : Complex.re ⟪x, ((2 : ℂ) • 1 + (s : ℂ) • A).toEuclideanLin x⟫_ℂ =
      2 * ‖x‖ ^ 2 + s * Complex.re ⟪x, A.toEuclideanLin x⟫_ℂ := by
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]
  rw [hre, EuclideanSpace.norm_sq_eq, sum_fin_split_adj hN, re_inner_tridiagOne hN,
    Finset.mul_sum]
  have hsq : ∀ u v : ℂ,
      ‖u + (s : ℂ) * v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + s * (2 * Complex.re (star u * v)) := by
    intro u v
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    rcases hs with rfl | rfl <;> ring
  simp_rw [hsq, Finset.sum_add_distrib]
  ring

private lemma unit_ne_zero_of_step_norm_eq {N : ℕ} (hN : 1 ≤ N) {v : EuclideanSpace ℂ (Fin N)}
    (hv1 : ‖v‖ = 1) (hv0 : v ⟨0, hN⟩ = 0)
    (hstep : ∀ m : Fin (N - 1), ‖v ⟨m.1 + 1, by omega⟩‖ = ‖v ⟨m.1, by omega⟩‖) : False := by
  have hall : ∀ i : ℕ, (hi : i < N) → v ⟨i, hi⟩ = 0 := by
    intro i hi
    induction i with
    | zero => exact hv0
    | succ i ih => rw [← norm_eq_zero, hstep ⟨i, by omega⟩, ih (by omega), norm_zero]
  have hv_zero : v = 0 := WithLp.ofLp_injective 2 (by ext i; exact hall i.1 i.2)
  rw [hv_zero, norm_zero] at hv1
  exact zero_ne_one hv1

private lemma abs_eigenvalue_lt_two_tridiagOne {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {v : EuclideanSpace ℂ (Fin N)} (hv1 : ‖v‖ = 1) {μ : ℝ}
    (hre : Complex.re ⟪v, ((2 : ℂ) • 1 + (s : ℂ) • tridiagToeplitzMatrix Nat.one_pos
        (![0] : Fin 1 → ℂ) ![1] ![1] N).toEuclideanLin v⟫_ℂ = 2 + s * μ) :
    -(s * μ) < 2 := by
  by_contra! hle
  have hle0 : ‖v ⟨0, hN⟩‖ ^ 2 +
      (∑ m : Fin (N - 1), ‖v ⟨m.1, by omega⟩ + (s : ℂ) * v ⟨m.1 + 1, by omega⟩‖ ^ 2) +
      ‖v ⟨N - 1, by omega⟩‖ ^ 2 ≤ 0 := by
    rw [← re_inner_two_pm_tridiagOne hN s hs v, hre]; linarith
  have hs_nn : 0 ≤ ∑ m : Fin (N - 1),
      ‖v ⟨m.1, by omega⟩ + (s : ℂ) * v ⟨m.1 + 1, by omega⟩‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv0 : v ⟨0, hN⟩ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖v ⟨N - 1, by omega⟩‖]
  have hsum0 : ∑ m : Fin (N - 1),
      ‖v ⟨m.1, by omega⟩ + (s : ℂ) * v ⟨m.1 + 1, by omega⟩‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖v ⟨0, hN⟩‖, sq_nonneg ‖v ⟨N - 1, by omega⟩‖]
  refine unit_ne_zero_of_step_norm_eq hN hv1 hv0 fun m ↦ ?_
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 m
    (Finset.mem_univ m)
  have hadd0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
  have hstep_eq : v ⟨m.1 + 1, by omega⟩ = -(s : ℂ) * v ⟨m.1, by omega⟩ := by
    rcases hs with rfl | rfl
    · simpa using eq_neg_of_add_eq_zero_right (by simpa using hadd0)
    · simpa using (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hadd0)).symm
  rw [hstep_eq, norm_mul, norm_neg, Complex.norm_real]
  rcases hs with rfl | rfl <;> simp

/-- For every `N ≥ 1`, the `k = 1` tridiagonal matrix with `a = ![0]`, `b = ![1]`, `c = ![1]`
satisfies `‖A_N‖ < 2` in the Euclidean `ℓ²` operator norm. -/
theorem norm_tridiagToeplitzMatrix_one_lt_two {N : ℕ} (hN : 1 ≤ N) :
    ‖tridiagToeplitzMatrix Nat.one_pos (![0] : Fin 1 → ℂ) ![1] ![1] N‖ < 2 := by
  let A := tridiagToeplitzMatrix Nat.one_pos (![0] : Fin 1 → ℂ) ![1] ![1] N
  have hA : A.IsHermitian := isHermitian_tridiagOne N
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine (pi_norm_lt_iff zero_lt_two).mpr fun j ↦ ?_
  let v : EuclideanSpace ℂ (Fin N) := hA.eigenvectorBasis j
  have hv1 : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one j
  have heig : A.toEuclideanLin v = ((hA.eigenvalues j : ℝ) : ℂ) • v := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      hA.mulVec_eigenvectorBasis j
  have hre (s : ℝ) :
      Complex.re ⟪v, ((2 : ℂ) • 1 + (s : ℂ) • A).toEuclideanLin v⟫_ℂ =
        2 + s * hA.eigenvalues j := by
    have hlin : ((2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • A).toEuclideanLin v =
        ((2 + s * hA.eigenvalues j : ℝ) : ℂ) • v := by
      rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        heig, smul_smul]
      push_cast
      rw [add_smul, mul_comm]
    rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]; simp
  have hlt2 : hA.eigenvalues j < 2 := by
    have h := abs_eigenvalue_lt_two_tridiagOne hN (-1) (Or.inr rfl) hv1 (hre (-1))
    linarith
  have hgt_neg2 : -2 < hA.eigenvalues j := by
    have h := abs_eigenvalue_lt_two_tridiagOne hN 1 (Or.inl rfl) hv1 (hre 1)
    linarith
  rw [Real.norm_eq_abs, abs_lt]
  exact ⟨hgt_neg2, hlt2⟩

private lemma inv_sq_le_two_sub_tridiagOne_norm {N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℂ (Fin N)} (hx : ‖x‖ = 1) :
    ((N : ℝ) ^ 2)⁻¹ ≤ ‖((2 : ℂ) • 1 - tridiagToeplitzMatrix Nat.one_pos
        (![0] : Fin 1 → ℂ) ![1] ![1] N).toEuclideanLin x‖ := by
  let A := tridiagToeplitzMatrix Nat.one_pos (![0] : Fin 1 → ℂ) ![1] ![1] N
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let g : Fin M → ℝ := fun m ↦ ‖x ⟨m.1, by omega⟩ - x ⟨m.1 + 1, by omega⟩‖
  let f : Fin (M + 1) → ℝ := Fin.cons ‖x ⟨0, hN⟩‖ g
  have hf_sum : ∑ i : Fin (M + 1), f i = ‖x ⟨0, hN⟩‖ + ∑ m : Fin M, g m := by
    simp [f, Fin.sum_univ_succ]
  have hf_sq : ∑ i : Fin (M + 1), f i ^ 2 = ‖x ⟨0, hN⟩‖ ^ 2 + ∑ m : Fin M, g m ^ 2 := by
    rw [Fin.sum_univ_succ]; simp [f]
  have hcomp_le : ∀ k : Fin (M + 1), ‖x k‖ ≤ ∑ i : Fin (M + 1), f i := by
    intro k
    have htele : ∀ t : ℕ, (ht : t < M + 1) →
        ‖x ⟨t, ht⟩‖ ≤ ‖x ⟨0, hN⟩‖ +
          ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < t), g m := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : ‖x ⟨t + 1, ht⟩‖ ≤ ‖x ⟨t, by omega⟩‖ + g ⟨t, by omega⟩ := by
          have heq : x ⟨t + 1, ht⟩ = x ⟨t, by omega⟩ - (x ⟨t, by omega⟩ - x ⟨t + 1, ht⟩) := by
            ring
          calc ‖x ⟨t + 1, ht⟩‖ = ‖x ⟨t, by omega⟩ - (x ⟨t, by omega⟩ - x ⟨t + 1, ht⟩)‖ := by
                  rw [← heq]
            _ ≤ ‖x ⟨t, by omega⟩‖ + g ⟨t, by omega⟩ := norm_sub_le _ _
        have hfilt : (Finset.univ.filter fun m : Fin M ↦ m.1 < t + 1) =
            insert ⟨t, by omega⟩ (Finset.univ.filter fun m : Fin M ↦ m.1 < t) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp)]
        linarith [ih (by omega)]
    have hsub : (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < k.1), g m) ≤
        ∑ m : Fin M, g m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
    rw [hf_sum]; exact (htele k.1 k.2).trans (by linarith)
  have hsq_bound : ∀ k : Fin (M + 1),
      ‖x k‖ ^ 2 ≤ ((M + 1 : ℕ) : ℝ) * Complex.re ⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ := by
    intro k
    have hcs : (∑ i : Fin (M + 1), f i) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) * ∑ i : Fin (M + 1), f i ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (M + 1)))) (f := f)
    have hle_re : ∑ i : Fin (M + 1), f i ^ 2 ≤
        Complex.re ⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ := by
      have hsub_eq : ((2 : ℂ) • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) - A) =
          (2 : ℂ) • 1 + ((-1 : ℝ) : ℂ) • A := by simp; abel
      rw [hsub_eq, re_inner_two_pm_tridiagOne hN (-1) (Or.inr rfl) x, hf_sq]
      simp only [Nat.add_sub_cancel, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
        ← sub_eq_add_neg, g]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hcomp_le k) 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hle_re (Nat.cast_nonneg _)))
  have hnorm_sq : 1 ≤ ((M + 1 : ℕ) : ℝ) ^ 2 *
      Complex.re ⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ := by
    calc (1 : ℝ) = ‖x‖ ^ 2 := by rw [hx, one_pow]
      _ = ∑ k : Fin (M + 1), ‖x k‖ ^ 2 := EuclideanSpace.norm_sq_eq x
      _ ≤ ∑ _k : Fin (M + 1), ((M + 1 : ℕ) : ℝ) *
            Complex.re ⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ :=
          Finset.sum_le_sum fun k _ ↦ hsq_bound k
      _ = ((M + 1 : ℕ) : ℝ) ^ 2 * Complex.re ⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hre_le : Complex.re ⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ ≤
      ‖((2 : ℂ) • 1 - A).toEuclideanLin x‖ := by
    calc Complex.re ⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ
        ≤ ‖⟪x, ((2 : ℂ) • 1 - A).toEuclideanLin x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖((2 : ℂ) • 1 - A).toEuclideanLin x‖ := norm_inner_le_norm _ _
      _ = ‖((2 : ℂ) • 1 - A).toEuclideanLin x‖ := by rw [hx, one_mul]
  have hNpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) ^ 2 := by positivity
  exact (inv_le_iff_one_le_mul₀ hNpos).mpr <| by
    rw [mul_comm]; exact hnorm_sq.trans (mul_le_mul_of_nonneg_left hre_le hNpos.le)

private lemma tendsto_natCast_pow_mul_pow {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ d * ρ ^ N) atTop (𝓝 0) := by
  have hlog : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (-Real.log ρ) hlog).comp
    tendsto_natCast_atTop_atTop
  refine ht.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [Function.comp_apply, Real.rpow_natCast]
  congr 1
  rw [neg_neg, Real.exp_mul, Real.exp_log hρ0, Real.rpow_natCast]

/-- **Erratum 3.1**: for `k = 1`, `a = ![0]`, `b = ![1]`, `c = ![1]`, the boundary point `2`
belongs to `σ(T(f))`, yet `‖A_N‖ < 2` for every `N ≥ 1`, disproving the literal `(3.3)` inclusion
`σ(T(f)) + Δ_ε ⊆ σ_ε(A_N)` for all `N ≥ 1, ε > 0`, at `N = 1`, and at `λ = 2` for large `N`. -/
theorem erratum_pseudospectrum_infinite_spectrum_inclusion :
    let a : Fin 1 → ℂ := ![0]
    let b : Fin 1 → ℂ := ![1]
    let c : Fin 1 → ℂ := ![1]
    (∏ i : Fin 1, b i ≠ 0) ∧
      (∏ i : Fin 1, c i ≠ 0) ∧
      (2 : ℂ) ∈ spectrum ℂ (tridiagToeplitzOp Nat.one_pos a b c) ∧
      (∀ N ≥ 1, ‖tridiagToeplitzMatrix Nat.one_pos a b c N‖ < 2) ∧
      (∀ N ≥ 1, ∀ ε > 0,
        ((2 + (ε : ℂ)) ∈
          spectrum ℂ (tridiagToeplitzOp Nat.one_pos a b c) + Metric.closedBall (0 : ℂ) ε) ∧
        (2 + (ε : ℂ)) ∉ closedPseudospectrum (tridiagToeplitzMatrix Nat.one_pos a b c N) ε) ∧
      (∀ r ρ C₁ C₂ : ℝ, 0 < r → r < 1 → r < ρ →
        (2 + ((max C₁ C₂ : ℝ) : ℂ)) ∉
          closedPseudospectrum (tridiagToeplitzMatrix Nat.one_pos a b c 1) (max C₁ C₂)) ∧
      (∀ r ρ C₁ C₂ : ℝ, 0 < r → r < 1 → r < ρ → ρ < 1 →
        ∀ᶠ N in atTop,
          (2 : ℂ) ∉ closedPseudospectrum (tridiagToeplitzMatrix Nat.one_pos a b c N)
            (max C₁ ((N : ℝ) * C₂) * ρ ^ (N - 1))) := by
  intro a b c
  have hb : ∏ i : Fin 1, b i ≠ 0 := by simp [b]
  have hc : ∏ i : Fin 1, c i ≠ 0 := by simp [c]
  have h2spec : (2 : ℂ) ∈ spectrum ℂ (tridiagToeplitzOp Nat.one_pos a b c) := by
    refine (thm_winding_spectrum Nat.one_pos a b c).1 (Or.inl ?_)
    rw [mem_sigmaDet_iff_exists_norm_one]
    refine ⟨1, norm_one, ?_⟩
    rw [Matrix.det_fin_one]
    simp [a, b, c, tridiagSymbol_one_apply]
    norm_num
  have hnorm_lt : ∀ N ≥ 1, ‖tridiagToeplitzMatrix Nat.one_pos a b c N‖ < 2 :=
    fun N hN ↦ norm_tridiagToeplitzMatrix_one_lt_two hN
  have hnot_eps : ∀ N ≥ 1, ∀ ε > 0,
      ((2 + (ε : ℂ)) ∈
        spectrum ℂ (tridiagToeplitzOp Nat.one_pos a b c) + Metric.closedBall (0 : ℂ) ε) ∧
      (2 + (ε : ℂ)) ∉ closedPseudospectrum (tridiagToeplitzMatrix Nat.one_pos a b c N) ε := by
    intro N hN ε hε
    refine ⟨⟨2, h2spec, (ε : ℂ), by simp [Metric.mem_closedBall, abs_of_pos hε], rfl⟩, ?_⟩
    intro hmem
    rw [mem_closedPseudospectrum_iff_exists_norm_one_le] at hmem
    rcases hmem with ⟨_, u, hu1, hule⟩
    let A := tridiagToeplitzMatrix Nat.one_pos a b c N
    have htri : ‖((2 + (ε : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin u‖ -
        ‖A.toEuclideanLin u‖ ≤ ‖((2 + (ε : ℂ)) • 1 - A).toEuclideanLin u‖ := by
      rw [map_sub, LinearMap.sub_apply]; exact norm_sub_norm_le _ _
    have h1 : ‖((2 + (ε : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin u‖ = 2 + ε := by
      rw [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply, norm_smul, hu1, mul_one,
        show (2 + (ε : ℂ)) = ((2 + ε : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have h2 : ‖A.toEuclideanLin u‖ ≤ ‖A‖ := by
      simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, hu1] using
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm u
    linarith [hnorm_lt N hN]
  have hN1 : ∀ r ρ C₁ C₂ : ℝ, 0 < r → r < 1 → r < ρ →
      (2 + ((max C₁ C₂ : ℝ) : ℂ)) ∉
        closedPseudospectrum (tridiagToeplitzMatrix Nat.one_pos a b c 1) (max C₁ C₂) := by
    intro r ρ C₁ C₂ _ _ _ hmem
    by_cases hpos : 0 < max C₁ C₂
    · exact (hnot_eps 1 le_rfl (max C₁ C₂) hpos).2 hmem
    · rw [mem_closedPseudospectrum_iff] at hmem; exact hpos hmem.1
  have hlarge : ∀ r ρ C₁ C₂ : ℝ, 0 < r → r < 1 → r < ρ → ρ < 1 →
      ∀ᶠ N in atTop,
        (2 : ℂ) ∉ closedPseudospectrum (tridiagToeplitzMatrix Nat.one_pos a b c N)
          (max C₁ ((N : ℝ) * C₂) * ρ ^ (N - 1)) := by
    intro r ρ C₁ C₂ hr0 _ hrρ hρ1
    have hρ0 : 0 < ρ := hr0.trans hrρ
    have hsum_tendsto : Tendsto (fun N : ℕ ↦ ρ⁻¹ * (|C₁| * ((N : ℝ) ^ 2 * ρ ^ N) +
        |C₂| * ((N : ℝ) ^ 3 * ρ ^ N))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (tendsto_natCast_pow_mul_pow hρ0 hρ1 2)).add
          (tendsto_const_nhds.mul (tendsto_natCast_pow_mul_pow hρ0 hρ1 3))))
    filter_upwards [hsum_tendsto.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with
      N hlt hN1 hmem
    rw [mem_closedPseudospectrum_iff_exists_norm_one_le] at hmem
    rcases hmem with ⟨_, u, hu1, hule⟩
    have hlow := inv_sq_le_two_sub_tridiagOne_norm hN1 hu1
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hmul_lt : (N : ℝ) ^ 2 * (max C₁ ((N : ℝ) * C₂) * ρ ^ (N - 1)) < 1 := by
      have hmax_le : max C₁ ((N : ℝ) * C₂) ≤ |C₁| + (N : ℝ) * |C₂| := max_le
        (by linarith [le_abs_self C₁, show (0 : ℝ) ≤ (N : ℝ) * |C₂| by positivity])
        ((mul_le_mul_of_nonneg_left (le_abs_self C₂) (Nat.cast_nonneg N)).trans
          (le_add_of_nonneg_left (abs_nonneg C₁)))
      have hpow_eq : ρ ^ (N - 1) = ρ⁻¹ * ρ ^ N := by
        have hN : N = (N - 1) + 1 := by omega
        conv_rhs => rw [hN, pow_succ', ← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul]
      calc (N : ℝ) ^ 2 * (max C₁ ((N : ℝ) * C₂) * ρ ^ (N - 1))
          ≤ (N : ℝ) ^ 2 * ((|C₁| + (N : ℝ) * |C₂|) * (ρ⁻¹ * ρ ^ N)) := by
            gcongr; exact hpow_eq.le
        _ = ρ⁻¹ * (|C₁| * ((N : ℝ) ^ 2 * ρ ^ N) + |C₂| * ((N : ℝ) ^ 3 * ρ ^ N)) := by ring
        _ < 1 := hlt
    have hmul_le : 1 ≤ (N : ℝ) ^ 2 * (max C₁ ((N : ℝ) * C₂) * ρ ^ (N - 1)) := by
      calc (1 : ℝ) = (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ := (mul_inv_cancel₀ hNpos.ne').symm
        _ ≤ (N : ℝ) ^ 2 * ‖((2 : ℂ) • 1 - tridiagToeplitzMatrix Nat.one_pos
            (![0] : Fin 1 → ℂ) ![1] ![1] N).toEuclideanLin u‖ :=
            mul_le_mul_of_nonneg_left hlow hNpos.le
        _ ≤ (N : ℝ) ^ 2 * (max C₁ ((N : ℝ) * C₂) * ρ ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left hule hNpos.le
    linarith
  exact ⟨hb, hc, h2spec, hnorm_lt, hnot_eps, hN1, hlarge⟩

end ErratumPseudospectrum

end Papers.arxiv_2401_12626
end
