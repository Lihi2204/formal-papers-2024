module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2405_20124.Divergences

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Deterministic Matrix Perturbation and Divergence Bounds

Weyl eigenvalue stability, spectral-norm matrix inverse stability, deterministic perturbation
bounds for all seven covariance divergences of Table 1, the repaired Bures-Wasserstein spectral
perturbation inequality, and the explicit counterexample to the paper's un-repaired Wasserstein
denominator in Appendix C (`main.tex:1254`). All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.abs_eigAsc_sub_le_spectralNorm`,
  `Papers.arxiv_2405_20124.eigAsc_ge_half_of_spectralNorm_sub_le`,
  `Papers.arxiv_2405_20124.posDef_of_spectralNorm_sub_le`,
  `Papers.arxiv_2405_20124.frobNormSq_le_card_mul_spectralNorm_sq`,
  `Papers.arxiv_2405_20124.abs_trace_mul_le_card_mul_spectralNorm`,
  `Papers.arxiv_2405_20124.spectralNorm_inv_le_of_posDef`,
  `Papers.arxiv_2405_20124.spectralNorm_inv_sub_inv_le`:
  spectral-norm stability bounds for eigenvalues, Frobenius norms, trace products, and inverses.
- `Papers.arxiv_2405_20124.matrixDiv_symmStein_le_spectralNorm`,
  `Papers.arxiv_2405_20124.matrixDiv_kl_le_spectralNorm`,
  `Papers.arxiv_2405_20124.matrixDiv_inverseStein_le_spectralNorm`,
  `Papers.arxiv_2405_20124.matrixDiv_fisherRao_le_spectralNorm`,
  `Papers.arxiv_2405_20124.matrixDiv_quadratic_le_spectralNorm`,
  `Papers.arxiv_2405_20124.matrixDiv_weightedQuadratic_le_spectralNorm`,
  `Papers.arxiv_2405_20124.matrixDiv_wasserstein_le_spectralNorm`:
  deterministic divergence perturbation bounds for each `DivergenceKind`.
- `Papers.arxiv_2405_20124.bures_wasserstein_le`,
  `Papers.arxiv_2405_20124.erratum_wasserstein_bures_step_counterexample`:
  repaired Bures-Wasserstein bound and `1 × 1` counterexample to Appendix C.
- `Papers.arxiv_2405_20124.divBoundCoeff`,
  `Papers.arxiv_2405_20124.divBoundCoeff_def`,
  `Papers.arxiv_2405_20124.divBoundCoeff_nonneg`,
  `Papers.arxiv_2405_20124.divBoundCoeff_le`,
  `Papers.arxiv_2405_20124.matrixDiv_le_divBoundCoeff_mul_spectralNorm`:
  unified divergence prefactor and combined deterministic bound.

## Source correspondence

- `main.tex`: Appendix C, proof of
  `\label{proposition:finite-sample-guarantees}` (`main.tex:1209-1298`).

## Formalization Notes

- In Appendix C (`main.tex:1254`), the proof asserts
  `D_W(Σ₀, Σ̂ₙ) ≤ ‖Σ₀ - Σ̂ₙ‖_F² / (x̂₁,ₙ + x₁)² ≤ 4p / (9 x₁²) ‖Σ₀ - Σ̂ₙ‖²`.
  For `p = 1`, `A = 100 • 1`, `B = 81 • 1`, `x̂₁,ₙ = 81 ≥ 50 = x₁ / 2` holds, yet
  `D_W(A, B) = 1 > 361 / 181²` (`erratum_wasserstein_bures_step_counterexample`). The sharp
  repaired inequality `D_W(A, B) ≤ ‖√A - √B‖_F² ≤ ‖A - B‖_F² / (√λ₁(A) + √λ₁(B))²` holds
  (`bures_wasserstein_le`) and yields prefactor `4p / (9 λ₁)` (`divBoundCoeff`).
-/

public section

namespace Papers.arxiv_2405_20124

open Finset Filter Set Matrix
open scoped BigOperators InnerProductSpace MatrixOrder

section DeterministicBounds

/-- Weyl eigenvalue perturbation in ascending order via `Matrix.spectralNorm`. -/
theorem abs_eigAsc_sub_le_spectralNorm {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin p) :
    |eigAsc hA i - eigAsc hB i| ≤ Matrix.spectralNorm (A - B) := by
  open scoped Matrix.Norms.L2Operator in
  rw [eigAsc_def, eigAsc_def, Matrix.spectralNorm_eq_l2OpNorm]
  exact hA.abs_eigenvalues₀_sub_le_norm hB _

/-- If `A` is positive definite and `B` is symmetric within `lam1(A) / 2` in spectral norm, then
`B` is positive definite and its smallest eigenvalue is at least `lam1(A) / 2`. -/
theorem eigAsc_ge_half_of_spectralNorm_sub_le {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2) :
    eigAsc hA.1 ⟨0, hp⟩ / 2 ≤ eigAsc hB ⟨0, hp⟩ := by
  have habs := abs_eigAsc_sub_le_spectralNorm hA.1 hB ⟨0, hp⟩
  rw [Matrix.spectralNorm_sub_rev] at habs
  have h1 : eigAsc hA.1 ⟨0, hp⟩ - eigAsc hB ⟨0, hp⟩ ≤ Matrix.spectralNorm (B - A) :=
    (le_abs_self _).trans habs
  linarith

/-- Positive definiteness under spectral-norm perturbation within half the smallest eigenvalue. -/
theorem posDef_of_spectralNorm_sub_le {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2) :
    B.PosDef := by
  have hmin : 0 < eigAsc hB ⟨0, hp⟩ := by
    have hlam : 0 < eigAsc hA.1 ⟨0, hp⟩ := eigAsc_posDef_pos hA ⟨0, hp⟩
    linarith [eigAsc_ge_half_of_spectralNorm_sub_le hp hA hB hnorm]
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hB
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hD : (Matrix.diagonal (eigAsc hB)).PosDef := Matrix.PosDef.diagonal fun i ↦
    lt_of_lt_of_le hmin (monotone_eigAsc hB (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  rw [hspec]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose V hD.1
  · have hVz : Vᵀ *ᵥ z ≠ 0 := by
      intro h0; apply hz
      calc z = (V * Vᵀ) *ᵥ z := by rw [hVV, Matrix.one_mulVec]
        _ = V *ᵥ (Vᵀ *ᵥ z) := (Matrix.mulVec_mulVec z V Vᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := hD.re_dotProduct_pos hVz
    have hquad : z ⬝ᵥ (V * Matrix.diagonal (eigAsc hB) * Vᵀ) *ᵥ z =
        (Vᵀ *ᵥ z) ⬝ᵥ Matrix.diagonal (eigAsc hB) *ᵥ (Vᵀ *ᵥ z) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    simpa only [RCLike.re_to_real, star_trivial, hquad] using hpos

/-- Frobenius-norm squared is bounded by dimension times squared spectral norm. -/
theorem frobNormSq_le_card_mul_spectralNorm_sq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq M ≤ (p : ℝ) * Matrix.spectralNorm M ^ 2 := by
  have hcol : ∀ j : Fin p, ∑ i : Fin p, M i j ^ 2 ≤ Matrix.spectralNorm M ^ 2 := fun j ↦ by
    let e : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hlin := Matrix.norm_toEuclideanLin_le_spectralNorm M e
    rw [he, mul_one] at hlin
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hnorm_sq : ‖M.toEuclideanLin e‖ ^ 2 = ∑ i : Fin p, M i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e, Matrix.toLpLin_apply]
    rwa [hnorm_sq] at hsq
  calc frobNormSq M = ∑ j : Fin p, ∑ i : Fin p, M i j ^ 2 := by
        rw [frobNormSq_eq_sum_sq, Finset.sum_comm]
    _ ≤ ∑ _j : Fin p, Matrix.spectralNorm M ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (p : ℝ) * Matrix.spectralNorm M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Trace of product bound via dimension and spectral norms:
`|(M * N).trace| ≤ p * ‖M‖ * ‖N‖`. -/
theorem abs_trace_mul_le_card_mul_spectralNorm {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) :
    |(M * N).trace| ≤ (p : ℝ) * Matrix.spectralNorm M * Matrix.spectralNorm N := by
  have h1 : |(M * N).trace| ^ 2 ≤ frobNormSq M * frobNormSq N := by
    rw [sq_abs, ← frobNormSq_transpose M]
    simpa only [Matrix.transpose_transpose] using trace_transpose_mul_sq_le Mᵀ N
  have h2 : frobNormSq M * frobNormSq N ≤
      ((p : ℝ) * Matrix.spectralNorm M * Matrix.spectralNorm N) ^ 2 := by
    calc frobNormSq M * frobNormSq N
        ≤ ((p : ℝ) * Matrix.spectralNorm M ^ 2) * ((p : ℝ) * Matrix.spectralNorm N ^ 2) :=
          mul_le_mul (frobNormSq_le_card_mul_spectralNorm_sq M)
            (frobNormSq_le_card_mul_spectralNorm_sq N) (frobNormSq_nonneg N) (by positivity)
      _ = ((p : ℝ) * Matrix.spectralNorm M * Matrix.spectralNorm N) ^ 2 := by ring
  exact le_of_sq_le_sq (h1.trans h2)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (Matrix.spectralNorm_nonneg M))
      (Matrix.spectralNorm_nonneg N))

private lemma spectralNorm_conj_orthogonal {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    Matrix.spectralNorm (V * M * Vᵀ) = Matrix.spectralNorm M := by
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have horth_le : ∀ W : Matrix (Fin p) (Fin p) ℝ, Wᵀ * W = 1 →
      Matrix.spectralNorm W ≤ 1 := fun W hW ↦
    (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by
      rw [one_mul]
      have hsq : ‖W.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Real.norm_eq_abs, sq_abs]
        have heq : ∑ i : Fin p, (∑ j : Fin p, W i j * x.ofLp j) ^ 2 =
            ∑ j : Fin p, ∑ k : Fin p, (Wᵀ * W) j k * (x.ofLp j * x.ofLp k) := by
          simp_rw [sq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [heq, hW]
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, sq]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le
  have hV_le : Matrix.spectralNorm V ≤ 1 := horth_le V hVtV
  have hVt_le : Matrix.spectralNorm Vᵀ ≤ 1 := horth_le Vᵀ (by simpa [Matrix.transpose_transpose]
    using hVV)
  refine le_antisymm ?_ ?_
  · calc Matrix.spectralNorm (V * M * Vᵀ)
        ≤ Matrix.spectralNorm (V * M) * Matrix.spectralNorm Vᵀ := Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm V * Matrix.spectralNorm M) * Matrix.spectralNorm Vᵀ :=
        mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
          (Matrix.spectralNorm_nonneg _)
      _ ≤ (1 * Matrix.spectralNorm M) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hV_le (Matrix.spectralNorm_nonneg _)) hVt_le
          (Matrix.spectralNorm_nonneg _) (mul_nonneg zero_le_one (Matrix.spectralNorm_nonneg _))
      _ = Matrix.spectralNorm M := by ring
  · have hM_eq : M = Vᵀ * (V * M * Vᵀ) * V := by
      calc M = (Vᵀ * V) * M * (Vᵀ * V) := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
        _ = Vᵀ * (V * M * Vᵀ) * V := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hM_eq]
    calc Matrix.spectralNorm (Vᵀ * (V * M * Vᵀ) * V)
        ≤ Matrix.spectralNorm (Vᵀ * (V * M * Vᵀ)) * Matrix.spectralNorm V :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm Vᵀ * Matrix.spectralNorm (V * M * Vᵀ)) *
          Matrix.spectralNorm V :=
        mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
          (Matrix.spectralNorm_nonneg _)
      _ ≤ (1 * Matrix.spectralNorm (V * M * Vᵀ)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hVt_le (Matrix.spectralNorm_nonneg _)) hV_le
          (Matrix.spectralNorm_nonneg _) (mul_nonneg zero_le_one (Matrix.spectralNorm_nonneg _))
      _ = Matrix.spectralNorm (V * M * Vᵀ) := by ring

/-- Spectral norm of `A⁻¹` for a positive definite matrix `A` is bounded by `lam1(A)⁻¹`. -/
theorem spectralNorm_inv_le_of_posDef {p : ℕ} (hp : 0 < p) {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) :
    Matrix.spectralNorm A⁻¹ ≤ (eigAsc hA.1 ⟨0, hp⟩)⁻¹ := by
  have hlam_pos : 0 < eigAsc hA.1 ⟨0, hp⟩ := eigAsc_posDef_pos hA ⟨0, hp⟩
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hA.1
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have hV_inv : V⁻¹ = Vᵀ := Matrix.inv_eq_right_inv hVV
  have hVt_inv : (Vᵀ)⁻¹ = V := Matrix.inv_eq_right_inv hVtV
  have hdiag_inv : (Matrix.diagonal (eigAsc hA.1))⁻¹ =
      Matrix.diagonal (fun i ↦ (eigAsc hA.1 i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(eigAsc_posDef_pos hA i).ne']
    · simp [hij]
  have hAinv : A⁻¹ = V * Matrix.diagonal (fun i ↦ (eigAsc hA.1 i)⁻¹) * Vᵀ := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hV_inv, hVt_inv, hdiag_inv, Matrix.mul_assoc]
  rw [hAinv, spectralNorm_conj_orthogonal _ hV]
  refine (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hlam_pos.le)).mpr fun x ↦ ?_
  have hsq : ‖(Matrix.diagonal (fun i ↦ (eigAsc hA.1 i)⁻¹)).toEuclideanLin x‖ ^ 2 ≤
      ((eigAsc hA.1 ⟨0, hp⟩)⁻¹ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
    have hi_le : (eigAsc hA.1 i)⁻¹ ≤ (eigAsc hA.1 ⟨0, hp⟩)⁻¹ :=
      inv_anti₀ hlam_pos (monotone_eigAsc hA.1 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hi_nn : 0 ≤ (eigAsc hA.1 i)⁻¹ := inv_nonneg.mpr (eigAsc_posDef_pos hA i).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi_nn hi_le 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hlam_pos.le) (norm_nonneg _))).mp
    hsq

/-- Spectral norm of `A⁻¹ - B⁻¹` when `lam1(B) ≥ lam1(A) / 2`. -/
theorem spectralNorm_inv_sub_inv_le {p : ℕ} (hp : 0 < p) {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    (hmin : eigAsc hA.1 ⟨0, hp⟩ / 2 ≤ eigAsc hB.1 ⟨0, hp⟩) :
    Matrix.spectralNorm (A⁻¹ - B⁻¹) ≤ 2 / eigAsc hA.1 ⟨0, hp⟩ := by
  have hlamA : 0 < eigAsc hA.1 ⟨0, hp⟩ := eigAsc_posDef_pos hA ⟨0, hp⟩
  have hAinv_pd : A⁻¹.PosDef := hA.inv
  have hBinv_pd : B⁻¹.PosDef := hB.inv
  have hAinv_le : Matrix.spectralNorm A⁻¹ ≤ 1 / eigAsc hA.1 ⟨0, hp⟩ := by
    rw [one_div]; exact spectralNorm_inv_le_of_posDef hp hA
  have hBinv_le : Matrix.spectralNorm B⁻¹ ≤ 2 / eigAsc hA.1 ⟨0, hp⟩ := by
    have h1 := spectralNorm_inv_le_of_posDef hp hB
    have h2 : (eigAsc hB.1 ⟨0, hp⟩)⁻¹ ≤ (eigAsc hA.1 ⟨0, hp⟩ / 2)⁻¹ :=
      inv_anti₀ (by linarith) hmin
    have h3 : (eigAsc hA.1 ⟨0, hp⟩ / 2)⁻¹ = 2 / eigAsc hA.1 ⟨0, hp⟩ := by
      rw [inv_div, div_eq_mul_inv]
    exact h1.trans (h2.trans_eq h3)
  have hH : (A⁻¹ - B⁻¹).IsHermitian := hAinv_pd.1.sub hBinv_pd.1
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hH
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have heig_le : ∀ i : Fin p, |eigAsc hH i| ≤ 2 / eigAsc hA.1 ⟨0, hp⟩ := fun i ↦ by
    let e : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single i (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin p) := V.toEuclideanLin e
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        simp only [v, e, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, PiLp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        have hv0 := congrFun (congrFun hVtV i) i
        simpa [Matrix.mul_apply, sq] using hv0
      nlinarith [norm_nonneg v]
    have hquad : ⟪v, (A⁻¹ - B⁻¹).toEuclideanLin v⟫_ℝ = eigAsc hH i := by
      have hdiag : (Vᵀ * (A⁻¹ - B⁻¹) * V) = Matrix.diagonal (eigAsc hH) := by
        conv_lhs => rw [hspec]
        calc Vᵀ * (V * Matrix.diagonal (eigAsc hH) * Vᵀ) * V
            = (Vᵀ * V) * Matrix.diagonal (eigAsc hH) * (Vᵀ * V) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (eigAsc hH) := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
      have hadj : ⟪V.toEuclideanLin e, (A⁻¹ - B⁻¹).toEuclideanLin (V.toEuclideanLin e)⟫_ℝ =
          ⟪e, (Vᵀ * (A⁻¹ - B⁻¹) * V).toEuclideanLin e⟫_ℝ :=
        Matrix.inner_toEuclideanLin_toEuclideanLin V (A⁻¹ - B⁻¹) e
      rw [show v = V.toEuclideanLin e from rfl, hadj, hdiag]
      simp [e, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
    have hA_nn : 0 ≤ ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ := by
      have h := hAinv_pd.posSemidef.dotProduct_mulVec_nonneg v.ofLp
      simp only [dotProduct, star_trivial] at h
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        mul_comm] using h
    have hB_nn : 0 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
      have h := hBinv_pd.posSemidef.dotProduct_mulVec_nonneg v.ofLp
      simp only [dotProduct, star_trivial] at h
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        mul_comm] using h
    have hA_up : ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ ≤ 2 / eigAsc hA.1 ⟨0, hp⟩ := by
      have hcs := abs_real_inner_le_norm v (A⁻¹.toEuclideanLin v)
      have hlin := Matrix.norm_toEuclideanLin_le_spectralNorm A⁻¹ v
      rw [hv_norm, mul_one] at hlin
      have h12 : 1 / eigAsc hA.1 ⟨0, hp⟩ ≤ 2 / eigAsc hA.1 ⟨0, hp⟩ :=
        div_le_div_of_nonneg_right one_le_two hlamA.le
      exact (le_abs_self _).trans (hcs.trans (by
        rw [hv_norm, one_mul]; exact hlin.trans (hAinv_le.trans h12)))
    have hB_up : ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ ≤ 2 / eigAsc hA.1 ⟨0, hp⟩ := by
      have hcs := abs_real_inner_le_norm v (B⁻¹.toEuclideanLin v)
      have hlin := Matrix.norm_toEuclideanLin_le_spectralNorm B⁻¹ v
      rw [hv_norm, mul_one] at hlin
      exact (le_abs_self _).trans (hcs.trans (by
        rw [hv_norm, one_mul]; exact hlin.trans hBinv_le))
    have hdiff : ⟪v, (A⁻¹ - B⁻¹).toEuclideanLin v⟫_ℝ =
        ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ - ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    rw [← hquad, hdiff, abs_le]
    constructor <;> linarith
  rw [hspec, spectralNorm_conj_orthogonal _ hV]
  refine (Matrix.spectralNorm_le_iff (by positivity)).mpr fun x ↦ ?_
  have hsq : ‖(Matrix.diagonal (eigAsc hH)).toEuclideanLin x‖ ^ 2 ≤
      (2 / eigAsc hA.1 ⟨0, hp⟩ * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (heig_le i) 2
    rw [sq_abs] at hpow
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp hsq

/-- Deterministic bound for the symmetrized Stein divergence. -/
theorem matrixDiv_symmStein_le_spectralNorm {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2) :
    matrixDiv .symmStein A B ≤
      (((p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A) : ℝ) : WithTop ℝ) := by
  have hBpd : B.PosDef := posDef_of_spectralNorm_sub_le hp hA hB hnorm
  have hmin : eigAsc hA.1 ⟨0, hp⟩ / 2 ≤ eigAsc hB ⟨0, hp⟩ :=
    eigAsc_ge_half_of_spectralNorm_sub_le hp hA hB hnorm
  have hinv_A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hinv_B : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBpd.det_pos.ne')
  have hid : (A * B⁻¹ + B * A⁻¹).trace - 2 * (p : ℝ) = ((A⁻¹ - B⁻¹) * (B - A)).trace := by
    have hmul : (A⁻¹ - B⁻¹) * (B - A) = A⁻¹ * B - 1 - 1 + B⁻¹ * A := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hinv_A, hinv_B]
      abel
    simp only [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_mul_comm A B⁻¹, Matrix.trace_mul_comm B A⁻¹]
    ring
  rw [matrixDiv_symmStein hA hBpd, WithTop.coe_le_coe, hid]
  have htr : ((A⁻¹ - B⁻¹) * (B - A)).trace ≤
      (p : ℝ) * Matrix.spectralNorm (A⁻¹ - B⁻¹) * Matrix.spectralNorm (B - A) :=
    (le_abs_self _).trans (abs_trace_mul_le_card_mul_spectralNorm (A⁻¹ - B⁻¹) (B - A))
  have hinv_diff := spectralNorm_inv_sub_inv_le hp hA hBpd hmin
  calc (1 / 2 : ℝ) * ((A⁻¹ - B⁻¹) * (B - A)).trace
      ≤ (1 / 2 : ℝ) * ((p : ℝ) * Matrix.spectralNorm (A⁻¹ - B⁻¹) *
          Matrix.spectralNorm (B - A)) := by linarith
    _ ≤ (1 / 2 : ℝ) * ((p : ℝ) * (2 / eigAsc hA.1 ⟨0, hp⟩) *
          Matrix.spectralNorm (B - A)) := by
        gcongr
        exact Matrix.spectralNorm_nonneg _
    _ = (p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A) := by ring

/-- Deterministic bound for the KL divergence (at most `matrixDiv .symmStein A B`). -/
theorem matrixDiv_kl_le_spectralNorm {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2) :
    matrixDiv .kl A B ≤
      (((p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A) : ℝ) : WithTop ℝ) := by
  have hBpd : B.PosDef := posDef_of_spectralNorm_sub_le hp hA hB hnorm
  have hsum : matrixDiv .kl A B + matrixDiv .inverseStein A B = matrixDiv .symmStein A B := by
    rw [matrixDiv_kl hA hBpd, matrixDiv_inverseStein_of_posDef hA hBpd,
      matrixDiv_symmStein hA hBpd, ← WithTop.coe_add, WithTop.coe_eq_coe]
    rw [Matrix.trace_add, Matrix.trace_mul_comm A B⁻¹, Matrix.trace_mul_comm B A⁻¹]
    ring
  have hnn : 0 ≤ matrixDiv .inverseStein A B := matrixDiv_nonneg .inverseStein hA.posSemidef
    hBpd.posSemidef
  have hle : matrixDiv .kl A B ≤ matrixDiv .symmStein A B := by
    calc matrixDiv .kl A B ≤ matrixDiv .kl A B + matrixDiv .inverseStein A B :=
          le_add_of_nonneg_right hnn
      _ = matrixDiv .symmStein A B := hsum
  exact hle.trans (matrixDiv_symmStein_le_spectralNorm hp hA hB hnorm)

/-- Deterministic bound for the inverse Stein divergence (at most `matrixDiv .symmStein A B`). -/
theorem matrixDiv_inverseStein_le_spectralNorm {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2) :
    matrixDiv .inverseStein A B ≤
      (((p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A) : ℝ) : WithTop ℝ) := by
  have hBpd : B.PosDef := posDef_of_spectralNorm_sub_le hp hA hB hnorm
  have hsum : matrixDiv .kl A B + matrixDiv .inverseStein A B = matrixDiv .symmStein A B := by
    rw [matrixDiv_kl hA hBpd, matrixDiv_inverseStein_of_posDef hA hBpd,
      matrixDiv_symmStein hA hBpd, ← WithTop.coe_add, WithTop.coe_eq_coe]
    rw [Matrix.trace_add, Matrix.trace_mul_comm A B⁻¹, Matrix.trace_mul_comm B A⁻¹]
    ring
  have hnn : 0 ≤ matrixDiv .kl A B := matrixDiv_nonneg .kl hA.posSemidef hBpd.posSemidef
  have hle : matrixDiv .inverseStein A B ≤ matrixDiv .symmStein A B := by
    calc matrixDiv .inverseStein A B ≤ matrixDiv .kl A B + matrixDiv .inverseStein A B :=
          le_add_of_nonneg_left hnn
      _ = matrixDiv .symmStein A B := hsum
  exact hle.trans (matrixDiv_symmStein_le_spectralNorm hp hA hB hnorm)

/-- Deterministic bound for the Fisher-Rao divergence (`≤ 2 * matrixDiv .symmStein A B`). -/
theorem matrixDiv_fisherRao_le_spectralNorm {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2) :
    matrixDiv .fisherRao A B ≤
      (((2 * (p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A)) : ℝ) : WithTop ℝ) := by
  have hBpd : B.PosDef := posDef_of_spectralNorm_sub_le hp hA hB hnorm
  have hfr : Matrix.forstnerDistSq B A ≤
      (B⁻¹ * A).trace + (A⁻¹ * B).trace - 2 * (p : ℝ) := by
    have hle := Matrix.forstnerDistSq_le_re_trace_inv_mul_add hBpd hA
    simpa only [RCLike.re_to_real, Fintype.card_fin] using hle
  have hsymm := matrixDiv_symmStein_le_spectralNorm hp hA hB hnorm
  rw [matrixDiv_symmStein hA hBpd, WithTop.coe_le_coe, Matrix.trace_add,
    Matrix.trace_mul_comm A B⁻¹, Matrix.trace_mul_comm B A⁻¹] at hsymm
  rw [matrixDiv_fisherRao hA hBpd, WithTop.coe_le_coe]
  have h2 : 2 * ((p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A)) =
      2 * (p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A) := by ring
  linarith

/-- Deterministic bound for the quadratic divergence. -/
theorem matrixDiv_quadratic_le_spectralNorm {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.PosSemidef)
    (h1 : Matrix.spectralNorm (B - A) ≤ 1) :
    matrixDiv .quadratic A B ≤
      (((p : ℝ) * Matrix.spectralNorm (B - A) : ℝ) : WithTop ℝ) := by
  rw [matrixDiv_quadratic hA.posSemidef hB, WithTop.coe_le_coe]
  have hsq_eq : ((A - B) ^ 2).trace = frobNormSq (B - A) := by
    have hsym : (A - B)ᵀ = A - B := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hA.1.sub hB.1).eq
    calc ((A - B) ^ 2).trace = ((A - B) * (A - B)).trace := by rw [sq]
      _ = ((A - B)ᵀ * (A - B)).trace := by nth_rw 1 [← hsym]
      _ = frobNormSq (A - B) := (frobNormSq_def _).symm
      _ = frobNormSq (B - A) := by
          rw [← neg_sub B A, frobNormSq_def, Matrix.transpose_neg, Matrix.neg_mul,
            Matrix.mul_neg, neg_neg]
          rfl
  rw [hsq_eq]
  have hle := frobNormSq_le_card_mul_spectralNorm_sq (B - A)
  have hpow : Matrix.spectralNorm (B - A) ^ 2 ≤ Matrix.spectralNorm (B - A) := by
    rw [sq]
    exact mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) h1
  exact hle.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg p))

/-- Deterministic bound for the weighted quadratic divergence. -/
theorem matrixDiv_weightedQuadratic_le_spectralNorm {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2)
    (h1 : Matrix.spectralNorm (B - A) ≤ 1) :
    matrixDiv .weightedQuadratic A B ≤
      (((2 * (p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A)) : ℝ) : WithTop ℝ) := by
  have hBpd : B.PosDef := posDef_of_spectralNorm_sub_le hp hA hB hnorm
  have hmin : eigAsc hA.1 ⟨0, hp⟩ / 2 ≤ eigAsc hB ⟨0, hp⟩ :=
    eigAsc_ge_half_of_spectralNorm_sub_le hp hA hB hnorm
  have hlam : 0 < eigAsc hA.1 ⟨0, hp⟩ := eigAsc_posDef_pos hA ⟨0, hp⟩
  have hBinv : Matrix.spectralNorm B⁻¹ ≤ 2 / eigAsc hA.1 ⟨0, hp⟩ := by
    have hinv1 := spectralNorm_inv_le_of_posDef hp hBpd
    have hinv2 : (eigAsc hB ⟨0, hp⟩)⁻¹ ≤ (eigAsc hA.1 ⟨0, hp⟩ / 2)⁻¹ :=
      inv_anti₀ (by linarith) hmin
    have hinv3 : (eigAsc hA.1 ⟨0, hp⟩ / 2)⁻¹ = 2 / eigAsc hA.1 ⟨0, hp⟩ := by
      rw [inv_div, div_eq_mul_inv]
    exact hinv1.trans (hinv2.trans_eq hinv3)
  rw [matrixDiv_weightedQuadratic hA.posSemidef hBpd, WithTop.coe_le_coe]
  have htr : ((A - B) ^ 2 * B⁻¹).trace ≤
      (p : ℝ) * Matrix.spectralNorm ((A - B) ^ 2) * Matrix.spectralNorm B⁻¹ :=
    (le_abs_self _).trans (abs_trace_mul_le_card_mul_spectralNorm ((A - B) ^ 2) B⁻¹)
  have hsq_norm : Matrix.spectralNorm ((A - B) ^ 2) ≤ Matrix.spectralNorm (B - A) := by
    rw [sq]
    have hmul : Matrix.spectralNorm ((A - B) * (A - B)) ≤
        Matrix.spectralNorm (A - B) * Matrix.spectralNorm (A - B) := Matrix.spectralNorm_mul_le _ _
    rw [Matrix.spectralNorm_sub_rev] at hmul
    exact hmul.trans (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) h1)
  calc ((A - B) ^ 2 * B⁻¹).trace
      ≤ (p : ℝ) * Matrix.spectralNorm ((A - B) ^ 2) * Matrix.spectralNorm B⁻¹ := htr
    _ ≤ (p : ℝ) * Matrix.spectralNorm (B - A) * (2 / eigAsc hA.1 ⟨0, hp⟩) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq_norm (Nat.cast_nonneg p)) hBinv
          (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg p) (Matrix.spectralNorm_nonneg _))
    _ = 2 * (p : ℝ) / eigAsc hA.1 ⟨0, hp⟩ * Matrix.spectralNorm (B - A) := by ring

private lemma cfc_sqrt_sub_sqrt_eig_posSemidef {p : ℕ} (hp : 0 < p)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A - Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hA.1
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hU : V ∈ Matrix.unitaryGroup (Fin p) ℝ := hV
  have hsqrt_diag : (Matrix.diagonal (eigAsc hA.1)) ^ (1 / 2 : ℝ) =
      Matrix.diagonal (fun i ↦ Real.sqrt (eigAsc hA.1 i)) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, ← Real.sqrt_eq_rpow] using
      Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) (fun i ↦ (eigAsc_posDef_pos hA i).le) (1 / 2 : ℝ)
  have hsqrt_A : CFC.sqrt A = V * Matrix.diagonal (fun i ↦ Real.sqrt (eigAsc hA.1 i)) * Vᵀ := by
    conv_lhs => rw [hspec]
    have hr := (Matrix.PosSemidef.diagonal fun i ↦ (eigAsc_posDef_pos hA i).le).rpow_unitary_conj
      hU (1 / 2 : ℝ)
    rw [hsqrt_diag] at hr
    rw [CFC.sqrt_eq_rpow]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hr
  have hconst : Matrix.diagonal (fun _ : Fin p ↦ Real.sqrt (eigAsc hA.1 ⟨0, hp⟩)) =
      Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hid_eq : Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) • (1 : Matrix (Fin p) (Fin p) ℝ) =
      V * Matrix.diagonal (fun _ ↦ Real.sqrt (eigAsc hA.1 ⟨0, hp⟩)) * Vᵀ := by
    rw [hconst, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
  rw [hsqrt_A, hid_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hdiag_diff : Matrix.diagonal (fun i ↦ Real.sqrt (eigAsc hA.1 i)) -
      Matrix.diagonal (fun _ ↦ Real.sqrt (eigAsc hA.1 ⟨0, hp⟩)) =
      Matrix.diagonal (fun i ↦ Real.sqrt (eigAsc hA.1 i) - Real.sqrt (eigAsc hA.1 ⟨0, hp⟩)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag_diff]
  have hpsd_diag : (Matrix.diagonal (fun i ↦ Real.sqrt (eigAsc hA.1 i) -
      Real.sqrt (eigAsc hA.1 ⟨0, hp⟩))).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    exact sub_nonneg.mpr
      (Real.sqrt_le_sqrt (monotone_eigAsc hA.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpsd_diag.mul_mul_conjTranspose_same V

/-- **Repaired Bures-Wasserstein perturbation bound**:
`D_W(A, B) ≤ ‖√A - √B‖_F² ≤ ‖A - B‖_F² / (√lam1(A) + √lam1(B))²`. -/
theorem bures_wasserstein_le {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace ≤
        frobNormSq (CFC.sqrt A - CFC.sqrt B) ∧
      frobNormSq (CFC.sqrt A - CFC.sqrt B) ≤
        frobNormSq (A - B) /
          (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hB.1 ⟨0, hp⟩)) ^ 2 := by
  let SA := CFC.sqrt A
  let SB := CFC.sqrt B
  have hSA_psd : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSB_psd : SB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSAt : SAᵀ = SA := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSA_psd.1.eq
  have hSBt : SBᵀ = SB := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSB_psd.1.eq
  have hSAA : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSBB : SB * SB = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hpart1 : A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace ≤
      frobNormSq (SA - SB) := by
    let _ : SeminormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) :=
      Matrix.frobeniusSeminormedAddCommGroup
    let _ : NormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) :=
      Matrix.frobeniusNormedAddCommGroup
    have hpro := Matrix.frobenius_sub_mul_sq_ge SB SA (Q := 1) (by simp)
    have hBB : SB * SBᵀ = B := by rw [hSBt]; exact hSBB
    have hAA : SA * SAᵀ = A := by rw [hSAt]; exact hSAA
    have hnuc : Matrix.nuclearNorm (SBᵀ * SA) =
        (CFC.sqrt (CFC.sqrt B * A * CFC.sqrt B)).trace := by
      have h := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm SB SA
      simpa only [hBB, hAA] using h.symm
    have hnormB : ‖SB‖ ^ 2 = B.trace := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hSBt, hSBB]
    have hnormA : ‖SA‖ ^ 2 = A.trace := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hSAt, hSAA]
    have hnorm_sub : ‖SB - SA * 1‖ ^ 2 = frobNormSq (SA - SB) := by
      rw [Matrix.mul_one, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, ← frobNormSq_def]
      have hneg : SB - SA = -(SA - SB) := (neg_sub SA SB).symm
      rw [hneg, frobNormSq_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rfl
    linarith
  refine ⟨hpart1, ?_⟩
  let Δ := SA - SB
  have hΔt : Δᵀ = Δ := by rw [Matrix.transpose_sub, hSAt, hSBt]
  have hΔ2_psd : (Δ * Δ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hΔt] using
      Matrix.posSemidef_conjTranspose_mul_self Δ
  have hfrob_Δ : frobNormSq Δ = (Δ * Δ).trace := by rw [frobNormSq_def, hΔt]
  have hA_low : Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) * frobNormSq Δ ≤ (SA * (Δ * Δ)).trace := by
    have htr := trace_mul_nonneg_of_posSemidef (cfc_sqrt_sub_sqrt_eig_posSemidef hp hA) hΔ2_psd
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, ← hfrob_Δ] at htr
    linarith
  have hB_low : Real.sqrt (eigAsc hB.1 ⟨0, hp⟩) * frobNormSq Δ ≤ (SB * (Δ * Δ)).trace := by
    have htr := trace_mul_nonneg_of_posSemidef (cfc_sqrt_sub_sqrt_eig_posSemidef hp hB) hΔ2_psd
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, ← hfrob_Δ] at htr
    linarith
  have hAB_eq : SA * Δ + Δ * SB = A - B := by
    dsimp only [Δ]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hSAA, ← hSBB]
    abel
  have htr_id : (SA * (Δ * Δ)).trace + (SB * (Δ * Δ)).trace = ((A - B) * Δ).trace := by
    have hcyc : (Δ * SB * Δ).trace = (SB * (Δ * Δ)).trace := by
      rw [Matrix.trace_mul_comm (Δ * SB) Δ, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Δ * Δ) SB]
    rw [← hAB_eq, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc SA Δ Δ, hcyc]
  have hcs : ((A - B) * Δ).trace ≤
      Real.sqrt (frobNormSq (A - B)) * Real.sqrt (frobNormSq Δ) := by
    have hABt : (A - B)ᵀ = A - B := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hA.1.sub hB.1).eq
    have hsq : (((A - B) * Δ).trace) ^ 2 ≤ frobNormSq (A - B) * frobNormSq Δ := by
      conv_lhs => rw [← hABt]
      exact trace_transpose_mul_sq_le (A - B) Δ
    have hsq' : (((A - B) * Δ).trace) ^ 2 ≤
        (Real.sqrt (frobNormSq (A - B)) * Real.sqrt (frobNormSq Δ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]
      exact hsq
    exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum_pos : 0 < Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hB.1 ⟨0, hp⟩) := by
    have ha := Real.sqrt_pos.mpr (eigAsc_posDef_pos hA ⟨0, hp⟩)
    have hb := Real.sqrt_pos.mpr (eigAsc_posDef_pos hB ⟨0, hp⟩)
    linarith
  rcases eq_or_lt_of_le (frobNormSq_nonneg Δ) with h0 | hpos
  · rw [← h0]; exact div_nonneg (frobNormSq_nonneg _) (sq_nonneg _)
  · have hsqrt_pos : 0 < Real.sqrt (frobNormSq Δ) := Real.sqrt_pos.mpr hpos
    have hmain : (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hB.1 ⟨0, hp⟩)) *
        (Real.sqrt (frobNormSq Δ) * Real.sqrt (frobNormSq Δ)) ≤
        Real.sqrt (frobNormSq (A - B)) * Real.sqrt (frobNormSq Δ) := by
      rw [Real.mul_self_sqrt (frobNormSq_nonneg Δ)]
      linarith
    have hdiv : (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hB.1 ⟨0, hp⟩)) *
        Real.sqrt (frobNormSq Δ) ≤ Real.sqrt (frobNormSq (A - B)) := by
      nlinarith
    have hle_sqrt : Real.sqrt (frobNormSq Δ) ≤ Real.sqrt (frobNormSq (A - B)) /
        (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hB.1 ⟨0, hp⟩)) :=
      (le_div_iff₀ hsum_pos).mpr (by linarith)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
    rwa [Real.sq_sqrt (frobNormSq_nonneg Δ), div_pow, Real.sq_sqrt (frobNormSq_nonneg _)] at hsq

/-- Deterministic bound for the Wasserstein divergence (`4 * p / (9 * lam1)`). -/
theorem matrixDiv_wasserstein_le_spectralNorm {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2)
    (h1 : Matrix.spectralNorm (B - A) ≤ 1) :
    matrixDiv .wasserstein A B ≤
      (((4 * (p : ℝ) / (9 * eigAsc hA.1 ⟨0, hp⟩) *
        Matrix.spectralNorm (B - A)) : ℝ) : WithTop ℝ) := by
  have hBpd : B.PosDef := posDef_of_spectralNorm_sub_le hp hA hB hnorm
  have hmin : eigAsc hA.1 ⟨0, hp⟩ / 2 ≤ eigAsc hBpd.1 ⟨0, hp⟩ :=
    eigAsc_ge_half_of_spectralNorm_sub_le hp hA hB hnorm
  have hlam : 0 < eigAsc hA.1 ⟨0, hp⟩ := eigAsc_posDef_pos hA ⟨0, hp⟩
  obtain ⟨hb1, hb2⟩ := bures_wasserstein_le hp hA hBpd
  have hden : (9 / 4 : ℝ) * eigAsc hA.1 ⟨0, hp⟩ ≤
      (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hBpd.1 ⟨0, hp⟩)) ^ 2 := by
    have hs2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsB : (1 / 2 : ℝ) * Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) ≤
        Real.sqrt (eigAsc hBpd.1 ⟨0, hp⟩) := by
      have h1 := Real.sqrt_le_sqrt hmin
      rw [Real.sqrt_div hlam.le] at h1
      have h2 : (1 / 2 : ℝ) * Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) ≤
          Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) / Real.sqrt 2 := by
        have hinv : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hs2.le
        rw [div_eq_mul_inv (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩)) (Real.sqrt 2),
          mul_comm (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩)) _]
        exact mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
      exact h2.trans h1
    have hsum : (3 / 2 : ℝ) * Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) ≤
        Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hBpd.1 ⟨0, hp⟩) := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hsum 2
    rw [mul_pow, Real.sq_sqrt hlam.le] at hsq
    linarith
  have hfrob : frobNormSq (A - B) ≤ (p : ℝ) * Matrix.spectralNorm (B - A) := by
    have hsym : frobNormSq (A - B) = frobNormSq (B - A) := by
      rw [← neg_sub B A, frobNormSq_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg]
      rfl
    rw [hsym]
    have hle := frobNormSq_le_card_mul_spectralNorm_sq (B - A)
    have hpow : Matrix.spectralNorm (B - A) ^ 2 ≤ Matrix.spectralNorm (B - A) := by
      rw [sq]; exact mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) h1
    exact hle.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg p))
  rw [matrixDiv_wasserstein hA.posSemidef hBpd.posSemidef, WithTop.coe_le_coe]
  have hcomb : frobNormSq (A - B) /
      (Real.sqrt (eigAsc hA.1 ⟨0, hp⟩) + Real.sqrt (eigAsc hBpd.1 ⟨0, hp⟩)) ^ 2 ≤
      ((p : ℝ) * Matrix.spectralNorm (B - A)) / ((9 / 4 : ℝ) * eigAsc hA.1 ⟨0, hp⟩) :=
    div_le_div₀ (mul_nonneg (Nat.cast_nonneg p) (Matrix.spectralNorm_nonneg _))
      hfrob (by positivity) hden
  have heq : ((p : ℝ) * Matrix.spectralNorm (B - A)) / ((9 / 4 : ℝ) * eigAsc hA.1 ⟨0, hp⟩) =
      4 * (p : ℝ) / (9 * eigAsc hA.1 ⟨0, hp⟩) * Matrix.spectralNorm (B - A) := by ring
  exact (hb1.trans hb2).trans (hcomb.trans_eq heq)

/-- **Erratum witness for Appendix C (`main.tex:1254`)**: on `p = 1`, `A = 100 • 1`, `B = 81 • 1`,
`x₁ = 100` and `y₁ = 81 ≥ x₁ / 2`, yet `D_W(A, B) = 1 > 361 / 181² = ‖A - B‖_F² / (y₁ + x₁)²`. -/
theorem erratum_wasserstein_bures_step_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := (81 : ℝ) • 1
    ∃ (hA : A.PosDef) (hB : B.PosDef),
      eigAsc hA.1 0 = 100 ∧
      eigAsc hB.1 0 = 81 ∧
      eigAsc hA.1 0 / 2 ≤ eigAsc hB.1 0 ∧
      matrixDiv .wasserstein A B = ((1 : ℝ) : WithTop ℝ) ∧
      ((frobNormSq (A - B) / (eigAsc hB.1 0 + eigAsc hA.1 0) ^ 2 : ℝ) : WithTop ℝ) <
        matrixDiv .wasserstein A B := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := (100 : ℝ) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := (81 : ℝ) • 1
  have hAdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ (100 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [A]
  have hBdiag : B = Matrix.diagonal (fun _ : Fin 1 ↦ (81 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [B]
  have hA : A.PosDef := by rw [hAdiag]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hB : B.PosDef := by rw [hBdiag]; exact Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have heigA : eigAsc hA.1 0 = 100 := by
    have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ (100 : ℝ))).IsHermitian := by
      rw [← hAdiag]; exact hA.1
    have h := eigAsc_diagonal_of_monotone (fun i j _ ↦ le_rfl) hD
    simpa [hAdiag] using congrFun h 0
  have heigB : eigAsc hB.1 0 = 81 := by
    have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ (81 : ℝ))).IsHermitian := by
      rw [← hBdiag]; exact hB.1
    have h := eigAsc_diagonal_of_monotone (fun i j _ ↦ le_rfl) hD
    simpa [hBdiag] using congrFun h 0
  have hW : matrixDiv .wasserstein A B = ((1 : ℝ) : WithTop ℝ) := by
    rw [hAdiag, hBdiag, matrixDiv_diagonal]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      genDiv_wasserstein (by norm_num : (0 : ℝ) ≤ 100) (by norm_num : (0 : ℝ) ≤ 81)]
    have hsq : Real.sqrt (100 * 81) = 90 := by
      rw [show (100 * 81 : ℝ) = 90 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  have hfrob : frobNormSq (A - B) = 361 := by
    rw [frobNormSq_eq_sum_sq]
    simp [A, B]; norm_num
  refine ⟨hA, hB, heigA, heigB, by linarith, hW, ?_⟩
  rw [hW, heigA, heigB, hfrob, WithTop.coe_lt_coe]
  norm_num

/-- Divergence-specific linear spectral-norm prefactor `c` in `D(A, B) ≤ c · ‖B - A‖`. -/
noncomputable def divBoundCoeff (k : DivergenceKind) (lam1 : ℝ) (p : ℕ) : ℝ :=
  match k with
  | .kl => (p : ℝ) / lam1
  | .wasserstein => 4 * (p : ℝ) / (9 * lam1)
  | .fisherRao => 2 * (p : ℝ) / lam1
  | .inverseStein => (p : ℝ) / lam1
  | .symmStein => (p : ℝ) / lam1
  | .quadratic => (p : ℝ)
  | .weightedQuadratic => 2 * (p : ℝ) / lam1

theorem divBoundCoeff_def (k : DivergenceKind) (lam1 : ℝ) (p : ℕ) :
    divBoundCoeff k lam1 p =
      match k with
      | .kl => (p : ℝ) / lam1
      | .wasserstein => 4 * (p : ℝ) / (9 * lam1)
      | .fisherRao => 2 * (p : ℝ) / lam1
      | .inverseStein => (p : ℝ) / lam1
      | .symmStein => (p : ℝ) / lam1
      | .quadratic => (p : ℝ)
      | .weightedQuadratic => 2 * (p : ℝ) / lam1 := by rfl

theorem divBoundCoeff_nonneg (k : DivergenceKind) {lam1 : ℝ} (hlam : 0 ≤ lam1) (p : ℕ) :
    0 ≤ divBoundCoeff k lam1 p := by
  cases k <;> simp only [divBoundCoeff] <;> positivity

theorem divBoundCoeff_le (k : DivergenceKind) {lam1 : ℝ} (hlam : 0 < lam1) (p : ℕ) :
    divBoundCoeff k lam1 p ≤ (p : ℝ) * max 1 (2 / lam1) := by
  cases k <;> simp only [divBoundCoeff]
  · calc (p : ℝ) / lam1 = (p : ℝ) * (1 / lam1) := by ring
      _ ≤ (p : ℝ) * (2 / lam1) := by gcongr; norm_num
      _ ≤ (p : ℝ) * max 1 (2 / lam1) := by gcongr; exact le_max_right _ _
  · calc 4 * (p : ℝ) / (9 * lam1) = (p : ℝ) * (4 / 9 * (1 / lam1)) := by ring
      _ ≤ (p : ℝ) * (2 / lam1) := by
          gcongr
          rw [mul_one_div, div_le_div_iff_of_pos_right hlam]; norm_num
      _ ≤ (p : ℝ) * max 1 (2 / lam1) := by gcongr; exact le_max_right _ _
  · calc 2 * (p : ℝ) / lam1 = (p : ℝ) * (2 / lam1) := by ring
      _ ≤ (p : ℝ) * max 1 (2 / lam1) := by gcongr; exact le_max_right _ _
  · calc (p : ℝ) / lam1 = (p : ℝ) * (1 / lam1) := by ring
      _ ≤ (p : ℝ) * (2 / lam1) := by gcongr; norm_num
      _ ≤ (p : ℝ) * max 1 (2 / lam1) := by gcongr; exact le_max_right _ _
  · calc (p : ℝ) / lam1 = (p : ℝ) * (1 / lam1) := by ring
      _ ≤ (p : ℝ) * (2 / lam1) := by gcongr; norm_num
      _ ≤ (p : ℝ) * max 1 (2 / lam1) := by gcongr; exact le_max_right _ _
  · calc (p : ℝ) = (p : ℝ) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) * max 1 (2 / lam1) := by gcongr; exact le_max_left _ _
  · calc 2 * (p : ℝ) / lam1 = (p : ℝ) * (2 / lam1) := by ring
      _ ≤ (p : ℝ) * max 1 (2 / lam1) := by gcongr; exact le_max_right _ _

/-- Unified deterministic matrix divergence perturbation bound for all seven `DivergenceKind`s. -/
theorem matrixDiv_le_divBoundCoeff_mul_spectralNorm (k : DivergenceKind) {p : ℕ} (hp : 0 < p)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hnorm : Matrix.spectralNorm (B - A) ≤ eigAsc hA.1 ⟨0, hp⟩ / 2)
    (h1 : Matrix.spectralNorm (B - A) ≤ 1) :
    matrixDiv k A B ≤
      ((divBoundCoeff k (eigAsc hA.1 ⟨0, hp⟩) p * Matrix.spectralNorm (B - A) : ℝ) :
        WithTop ℝ) := by
  have hBpd : B.PosDef := posDef_of_spectralNorm_sub_le hp hA hB hnorm
  cases k <;> simp only [divBoundCoeff]
  · exact matrixDiv_kl_le_spectralNorm hp hA hB hnorm
  · exact matrixDiv_wasserstein_le_spectralNorm hp hA hB hnorm h1
  · exact matrixDiv_fisherRao_le_spectralNorm hp hA hB hnorm
  · exact matrixDiv_inverseStein_le_spectralNorm hp hA hB hnorm
  · exact matrixDiv_symmStein_le_spectralNorm hp hA hB hnorm
  · exact matrixDiv_quadratic_le_spectralNorm hA hBpd.posSemidef h1
  · exact matrixDiv_weightedQuadratic_le_spectralNorm hp hA hB hnorm h1

end DeterministicBounds

end Papers.arxiv_2405_20124
