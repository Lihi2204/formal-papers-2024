module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_18363.LeastSquaresSystem

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Semi-Normal Equations Iterative Refinement for Least-Squares Problems

Formalization of Section 3 of Carson and Daužickaitė, *A Comparison of
Mixed Precision Iterative Refinement Approaches for Least-Squares Problems* (`arXiv:2405.18363v2`):

1. **Algorithm 3.1**: exact semi-normal correction
   `semiNormalExactCorrection` and step `semiNormalExactStep` with one-step convergence to $x^*$,
   plus perturbed two-precision steps Eqs. `(15)–(17)` (`semiNormalPerturbedResidual`,
   `semiNormalPerturbedCorrection`, `semiNormalPerturbedStep`).
2. **Computed $R$-factor via Householder QR (Section 3.1, Eqs. `(4)–(10)`)**: bounds on
   $\|\widehat{R}\|_2$, Gram perturbation $F$, $\|\widehat{R}^{-1}\|_2$, $\kappa_2(\widehat{R})$,
   and $\|A \widehat{R}^{-1}\|_2$.
3. **Solution recognition at $x_i = x^*$ (Section 3.2, Eq. `(11)`)**:
   `SemiNormalRecognitionCond`, `SemiNormalUnitNormRecognitionCond`, exact-solve and
   two-triangular-solve recognition bounds, and a $3 \times 2$ separation witness
   (`semiNormalRecognition_beats_golubWilkinson_fin_three_two`) where `GolubWilkinsonCond` fails.
4. **Forward error analysis (Section 3.3, Theorem 3.1, Observation 3.2, Section 3.3.1)**:
   error recurrence Eq. `(18)`, iteration-matrix bound Eq. `(20)`, triangular backward-error bounds
   Eqs. `(22)–(25)`, Theorem 3.1 (`semiNormal_forward_error_general`,
   `semiNormal_forward_error_bound`; see `SemiNormalFL.lean` for the concrete floating-point
   Algorithm 3.1 step bridge), multi-step convergence (`semiNormal_multistep_forward_error_bound`),
   and corrected semi-normal equations (CSNE) bounds (`csne_one_step_forward_error_bound`,
   `csne_working_precision_of_cond`, `csne_uniform_precision_floor`).
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

section Helpers

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma one_toEuclideanLin_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  simpa only [show (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v
    from rfl] using M.l2_opNorm_mulVec v

private lemma l2_opNorm_transpose_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma isUnit_transpose_mul_self_of_isUnit {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R) : IsUnit (Rᵀ * R) := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  exact (Matrix.isUnit_iff_isUnit_det (Rᵀ * R)).mpr
    (by rw [Matrix.det_mul, Matrix.det_transpose]; exact hdetR.mul hdetR)

private lemma isUnit_one_add_and_inv_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : ‖M‖ < 1) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + M) ∧
      ‖((1 : Matrix (Fin n) (Fin n) ℝ) + M)⁻¹‖ ≤ 1 / (1 - ‖M‖) := by
  have hone_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)⁻¹‖ * ‖M‖ < 1 := by
    rw [inv_one]; exact (mul_le_mul_of_nonneg_right hone_le (norm_nonneg M)).trans_lt (by linarith)
  obtain ⟨hu, hle⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one h1
  refine ⟨hu, hle.trans ?_⟩
  rw [inv_one]
  have hden_pos : 0 < 1 - ‖M‖ := sub_pos.mpr hM
  have hden_le : 1 - ‖M‖ ≤ 1 - ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * ‖M‖ := by
    linarith [mul_le_mul_of_nonneg_right hone_le (norm_nonneg M)]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le).trans
    (div_le_div_of_nonneg_right hone_le hden_pos.le)

private lemma sqrt_nat_le (n : ℕ) : Real.sqrt n ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn])).trans_eq
      (Real.sqrt_sq (Nat.cast_nonneg n))

private lemma isEmpty_of_zero_mulVec_injective {m n : ℕ}
    (h : Function.Injective (0 : Matrix (Fin m) (Fin n) ℝ).mulVec) : IsEmpty (Fin n) :=
  ⟨fun j ↦ by
    have h0 : (0 : Matrix (Fin m) (Fin n) ℝ) *ᵥ (Pi.single j 1) =
        (0 : Matrix (Fin m) (Fin n) ℝ) *ᵥ 0 := by rw [Matrix.zero_mulVec, Matrix.zero_mulVec]
    simpa using congrFun (h h0) j⟩

private lemma norm_rhat_mul_of_perturbed_triangular {n : ℕ}
    {R_hat M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (hR_hat : IsUnit R_hat) {β : ℝ} (hβ : β ≤ 1 / 2)
    (hM₁ : ‖(R_hat⁻¹)ᵀ * M₁‖ ≤ β) (hM₂ : ‖M₂ * R_hat⁻¹‖ ≤ β)
    (δx rhs : EuclideanSpace ℝ (Fin n))
    (hsolve : ((R_hatᵀ + M₁) * (R_hat + M₂)).toEuclideanLin δx = rhs) :
    ‖R_hat.toEuclideanLin δx‖ ≤ (1 / (1 - β) ^ 2) * ‖(R_hat⁻¹)ᵀ.toEuclideanLin rhs‖ := by
  have hdet : IsUnit R_hat.det := (Matrix.isUnit_iff_isUnit_det R_hat).mp hR_hat
  have hdetT : IsUnit R_hatᵀ.det := by rwa [Matrix.det_transpose]
  have hβ_lt1 : β < 1 := by linarith
  have hden_pos : 0 < 1 - β := sub_pos.mpr hβ_lt1
  obtain ⟨hu₁, hinv₁⟩ := isUnit_one_add_and_inv_le (hM₁.trans_lt hβ_lt1)
  obtain ⟨hu₂, hinv₂⟩ := isUnit_one_add_and_inv_le (hM₂.trans_lt hβ_lt1)
  have hfac : R_hatᵀ * ((1 + (R_hat⁻¹)ᵀ * M₁) * ((1 + M₂ * R_hat⁻¹) * R_hat)) =
      (R_hatᵀ + M₁) * (R_hat + M₂) := by
    have hL : R_hatᵀ * (1 + (R_hat⁻¹)ᵀ * M₁) = R_hatᵀ + M₁ := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
        Matrix.mul_nonsing_inv R_hatᵀ hdetT, Matrix.one_mul]
    have hR' : (1 + M₂ * R_hat⁻¹) * R_hat = R_hat + M₂ := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul R_hat hdet,
        Matrix.mul_one]
    rw [← Matrix.mul_assoc, hL, hR']
  have h1 : (R_hatᵀ * ((1 + (R_hat⁻¹)ᵀ * M₁) * ((1 + M₂ * R_hat⁻¹) * R_hat))).toEuclideanLin δx =
      rhs := by rwa [hfac]
  rw [toEuclideanLin_mul_apply] at h1
  have h2 := congrArg (R_hat⁻¹)ᵀ.toEuclideanLin h1
  rw [← toEuclideanLin_mul_apply, Matrix.transpose_nonsing_inv,
    Matrix.nonsing_inv_mul R_hatᵀ hdetT, one_toEuclideanLin_apply, toEuclideanLin_mul_apply] at h2
  have hdet₁ : IsUnit (1 + (R_hatᵀ)⁻¹ * M₁).det := by
    rw [← Matrix.transpose_nonsing_inv]; exact (Matrix.isUnit_iff_isUnit_det _).mp hu₁
  have hdet₂ : IsUnit (1 + M₂ * R_hat⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₂
  have h3 := congrArg (1 + (R_hatᵀ)⁻¹ * M₁)⁻¹.toEuclideanLin h2
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hdet₁,
    one_toEuclideanLin_apply, toEuclideanLin_mul_apply] at h3
  have h4 := congrArg (1 + M₂ * R_hat⁻¹)⁻¹.toEuclideanLin h3
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hdet₂, one_toEuclideanLin_apply] at h4
  have hinv₁' : ‖(1 + (R_hatᵀ)⁻¹ * M₁)⁻¹‖ ≤ 1 / (1 - β) := by
    rw [← Matrix.transpose_nonsing_inv]
    exact hinv₁.trans (div_le_div_of_nonneg_left zero_le_one hden_pos (sub_le_sub_left hM₁ 1))
  have hinv₂' : ‖(1 + M₂ * R_hat⁻¹)⁻¹‖ ≤ 1 / (1 - β) :=
    hinv₂.trans (div_le_div_of_nonneg_left zero_le_one hden_pos (sub_le_sub_left hM₂ 1))
  rw [h4, sq, ← one_div_mul_one_div]
  refine (norm_toEuclideanLin_le _ _).trans ((mul_le_mul hinv₂' (norm_toEuclideanLin_le _ _)
    (norm_nonneg _) (div_nonneg zero_le_one hden_pos.le)).trans ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinv₁' (div_nonneg zero_le_one hden_pos.le))
    (norm_nonneg ((R_hatᵀ)⁻¹.toEuclideanLin rhs))).trans_eq (by rw [Matrix.transpose_nonsing_inv])

end Helpers

/-! ### 1. Exact and perturbed semi-normal equations iterative refinement (Algorithm 3.1) -/

section SemiNormalAlgorithm

/-- Exact semi-normal correction $\delta x_i = (R^T R)^{-1} A^T r_i \in \mathbb{R}^n$
solving the normal equations via the QR triangular factor $R$. -/
noncomputable def semiNormalExactCorrection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (Rᵀ * R)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (lsSystemResidual A b x_i))

@[simp, grind =] theorem semiNormalExactCorrection_zero_left {m n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalExactCorrection (0 : Matrix (Fin m) (Fin n) ℝ) R b x_i = 0 := by
  simp [semiNormalExactCorrection]

@[simp, grind =] theorem semiNormalExactCorrection_zero_right {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalExactCorrection A (0 : Matrix (Fin n) (Fin n) ℝ) b x_i = 0 := by
  simp [semiNormalExactCorrection]

/-- At $x_i = x^*$, `semiNormalExactCorrection A R b x* = 0` since $A^T r^* = 0$. -/
@[simp, grind =] theorem semiNormalExactCorrection_trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    semiNormalExactCorrection A R b (trueSol A b) = 0 := by simp [semiNormalExactCorrection]

/-- For `IsUnit R`, `semiNormalExactCorrection` satisfies $(R^T R) \delta x_i = A^T r_i$. -/
theorem transpose_mul_self_toEuclideanLin_semiNormalExactCorrection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    (Rᵀ * R).toEuclideanLin (semiNormalExactCorrection A R b x_i) =
      Aᵀ.toEuclideanLin (lsSystemResidual A b x_i) := by
  have hdet : IsUnit (Rᵀ * R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_isUnit hR)
  rw [semiNormalExactCorrection, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv (Rᵀ * R) hdet, one_toEuclideanLin_apply]

/-- When $A = Q R$ (`Q.IsUnitaryCols`, `IsUnit R`), `semiNormalExactCorrection` equals
`lsSystemExactCorrection` and hence $x^* - x_i$. -/
theorem semiNormalExactCorrection_eq_lsSystemExactCorrection {m n : ℕ}
    {A Q : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalExactCorrection A R b x_i = lsSystemExactCorrection A b x_i := by
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  have hATA : Aᵀ * A = Rᵀ * R := by
    rw [hA, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R, hQTQ, Matrix.one_mul]
  have hpinv : A.pinv = (Rᵀ * R)⁻¹ * Aᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective (hQ.mulVec_injective_of_eq_mul_of_isUnit hR hA)]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, hATA]
  rw [semiNormalExactCorrection, lsSystemExactCorrection_def, hpinv, toEuclideanLin_mul_apply]

/-- Under $A = Q R$ (`Q.IsUnitaryCols`, `IsUnit R`), `semiNormalExactCorrection A R b x_i`
equals $x^* - x_i$. -/
theorem semiNormalExactCorrection_eq_sub {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalExactCorrection A R b x_i = trueSol A b - x_i := by
  rw [semiNormalExactCorrection_eq_lsSystemExactCorrection hQ hR hA,
    lsSystemExactCorrection_eq_sub (hQ.mulVec_injective_of_eq_mul_of_isUnit hR hA)]

/-- Exact one-step iterate $x_{i+1} = x_i + \delta x_i$ in the semi-normal equations method. -/
noncomputable def semiNormalExactStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x_i + semiNormalExactCorrection A R b x_i

@[simp, grind =] theorem semiNormalExactStep_trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    semiNormalExactStep A R b (trueSol A b) = trueSol A b := by simp [semiNormalExactStep]

/-- Exact one-step convergence of the semi-normal equations method: when $A = Q R$
(`Q.IsUnitaryCols`, `IsUnit R`), `semiNormalExactStep A R b x_i = trueSol A b` from every initial
iterate $x_i$. -/
theorem semiNormalExactStep_eq_trueSol {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalExactStep A R b x_i = trueSol A b := by
  rw [semiNormalExactStep, semiNormalExactCorrection_eq_sub hQ hR hA, add_sub_cancel]

/-- Perturbed residual $\widehat{r}_i = b - A \widehat{x}_i + f$ with residual-evaluation
perturbation $f \in \mathbb{R}^m$. -/
noncomputable def semiNormalPerturbedResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  lsSystemResidual A b x_i + f

theorem semiNormalPerturbedResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin m)) :
    semiNormalPerturbedResidual A b x_i f = lsSystemResidual A b x_i + f := by rfl

@[simp, grind =] theorem semiNormalPerturbedResidual_zero_pert {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalPerturbedResidual A b x_i 0 = lsSystemResidual A b x_i := by
  simp [semiNormalPerturbedResidual]

/-- Perturbed semi-normal correction
$\delta \widehat{x}_i = (\widehat{R}^T \widehat{R})^{-1} (A^T \widehat{r}_i + k)$ with
triangular-solve perturbation $k \in \mathbb{R}^n$. -/
noncomputable def semiNormalPerturbedCorrection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R_hat : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin m))
    (k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (R_hatᵀ * R_hat)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k)

theorem semiNormalPerturbedCorrection_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R_hat : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin m)) (k : EuclideanSpace ℝ (Fin n)) :
    semiNormalPerturbedCorrection A R_hat b x_i f k =
      (R_hatᵀ * R_hat)⁻¹.toEuclideanLin
        (Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k) := by rfl

@[simp, grind =] theorem semiNormalPerturbedCorrection_zero_pert {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R_hat : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalPerturbedCorrection A R_hat b x_i 0 0 = semiNormalExactCorrection A R_hat b x_i := by
  simp [semiNormalPerturbedCorrection, semiNormalExactCorrection]

/-- For `IsUnit R_hat`, `semiNormalPerturbedCorrection` satisfies
$(\widehat{R}^T \widehat{R}) \delta \widehat{x}_i = A^T \widehat{r}_i + k$. -/
theorem transpose_mul_self_toEuclideanLin_semiNormalPerturbedCorrection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {R_hat : Matrix (Fin n) (Fin n) ℝ} (hR_hat : IsUnit R_hat)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin m)) (k : EuclideanSpace ℝ (Fin n)) :
    (R_hatᵀ * R_hat).toEuclideanLin (semiNormalPerturbedCorrection A R_hat b x_i f k) =
      Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k := by
  have hdet : IsUnit (R_hatᵀ * R_hat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_isUnit hR_hat)
  rw [semiNormalPerturbedCorrection, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv (R_hatᵀ * R_hat) hdet, one_toEuclideanLin_apply]

/-- Perturbed one-step update $\widehat{x}_{i+1} = \widehat{x}_i + \delta \widehat{x}_i + e$
with vector-addition perturbation $e \in \mathbb{R}^n$. -/
noncomputable def semiNormalPerturbedStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R_hat : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin m))
    (k e : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x_i + semiNormalPerturbedCorrection A R_hat b x_i f k + e

theorem semiNormalPerturbedStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R_hat : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin m))
    (k e : EuclideanSpace ℝ (Fin n)) :
    semiNormalPerturbedStep A R_hat b x_i f k e =
      x_i + semiNormalPerturbedCorrection A R_hat b x_i f k + e := by rfl

@[simp, grind =] theorem semiNormalPerturbedStep_zero_pert {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R_hat : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    semiNormalPerturbedStep A R_hat b x_i 0 0 0 = semiNormalExactStep A R_hat b x_i := by
  simp [semiNormalPerturbedStep, semiNormalExactStep]

end SemiNormalAlgorithm

/-! ### 2. Computed $R$-factor of $A$ via Householder QR (Section 3.1, Eqs. (4)–(10)) -/

section ComputedRFactor

/-- Spectral-norm upper bound on the computed Householder QR factor:
$\|\widehat{R}\|_2 \le (1 + \sqrt{n}\tilde{\gamma}_{mn})\|A\|_2$. -/
theorem hhqr_perturbed_r_opNorm_le {m n : ℕ} {A E Q_tilde : Matrix (Fin m) (Fin n) ℝ}
    {R_hat : Matrix (Fin n) (Fin n) ℝ} (hQ_tilde : Q_tilde.IsUnitaryCols)
    (hAE : A + E = Q_tilde * R_hat) {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)) :
    ‖R_hat‖ ≤ (1 + Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u) * ‖A‖ := by
  simpa only [Fintype.card_fin] using
    hQ_tilde.l2_opNorm_perturbed_r_le hAE (FloatingPoint.gammaTilde_nonneg hc hu hlt) hE

/-- Spectral-norm bound on the symmetric Gram perturbation $F$ in
$\widehat{R}^T \widehat{R} = R^T (I + F) R$:
$\|F\|_2 \le 2\sqrt{n}\tilde{\gamma}_{mn}\kappa_2(A) + n\tilde{\gamma}_{mn}^2\kappa_2(A)^2$. -/
theorem hhqr_qrGramPerturbation_opNorm_le {m n : ℕ} {A E Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)) :
    let γ := FloatingPoint.gammaTilde c (m * n) u
    ‖Matrix.qrGramPerturbation Q R E‖ ≤
      2 * Real.sqrt n * γ * rectCondNumber A + (n : ℝ) * γ ^ 2 * rectCondNumber A ^ 2 := by
  simpa only [Fintype.card_fin] using Matrix.l2_opNorm_qrGramPerturbation_le_rectCondNumber hQ hR hA
    (FloatingPoint.gammaTilde_nonneg hc hu hlt) hE

/-- Nonsingularity and inverse spectral-norm bound for the perturbed Householder QR factor:
when $2\alpha + \alpha^2 < 1$ for $\alpha = \sqrt{n}\tilde{\gamma}_{mn}\kappa_2(A)$,
$\widehat{R}$ is invertible and
$\|\widehat{R}^{-1}\|_2 \le (1 + 2\sqrt{n}\tilde{\gamma}_{mn}\kappa_2(A))\|R^{-1}\|_2$. -/
theorem hhqr_perturbed_r_isUnit_and_inv_opNorm_le {m n : ℕ}
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {c u : ℝ} (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1) :
    let γ := FloatingPoint.gammaTilde c (m * n) u
    IsUnit R_hat ∧ ‖R_hat⁻¹‖ ≤ (1 + 2 * Real.sqrt n * γ * rectCondNumber A) * ‖R⁻¹‖ := by
  simpa only [Fintype.card_fin, mul_assoc] using
    Matrix.l2_opNorm_inv_le_one_add_two_mul_of_perturbed_qr hQ hR hA hQ_tilde hAE
      (FloatingPoint.gammaTilde_nonneg hc hu hlt) hE (by simpa only [Fintype.card_fin] using hquad)

/-- Condition-number bound for the perturbed Householder QR factor:
$\kappa_2(\widehat{R}) \le (1 + \alpha)(1 + 2\alpha)\kappa_2(A) \le (1 + 4\alpha)\kappa_2(A)$. -/
theorem hhqr_perturbed_r_condNumber_le {m n : ℕ} {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ}
    {R R_hat : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {c u : ℝ} (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1) :
    let α := Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A
    R_hat.l2CondNumber ≤ (1 + α) * (1 + 2 * α) * rectCondNumber A ∧
      R_hat.l2CondNumber ≤ (1 + 4 * α) * rectCondNumber A := by
  have hγ := FloatingPoint.gammaTilde_nonneg hc hu hlt
  have hquad' : 2 * (Real.sqrt (Fintype.card (Fin n)) * FloatingPoint.gammaTilde c (m * n) u *
      rectCondNumber A) + (Real.sqrt (Fintype.card (Fin n)) * FloatingPoint.gammaTilde c (m * n) u *
      rectCondNumber A) ^ 2 < 1 := by simpa only [Fintype.card_fin] using hquad
  exact ⟨by simpa only [Fintype.card_fin] using
      Matrix.l2CondNumber_le_of_perturbed_qr hQ hR hA hQ_tilde hAE hγ hE hquad',
    by simpa only [Fintype.card_fin] using
      Matrix.l2CondNumber_le_one_add_four_mul_of_perturbed_qr hQ hR hA hQ_tilde hAE hγ hE hquad'⟩

/-- Spectral-norm bound for $A \widehat{R}^{-1}$:
$\|A \widehat{R}^{-1}\|_2 \le 1 + \sqrt{n}\tilde{\gamma}_{mn}\|A\|_2\|\widehat{R}^{-1}\|_2 \le
1 + \alpha(1 + 2\alpha) \le 2$. -/
theorem hhqr_mul_inv_opNorm_le {m n : ℕ} {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ}
    {R R_hat : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {c u : ℝ} (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1) :
    let γ := FloatingPoint.gammaTilde c (m * n) u
    let α := Real.sqrt n * γ * rectCondNumber A
    ‖A * R_hat⁻¹‖ ≤ 1 + Real.sqrt n * γ * ‖A‖ * ‖R_hat⁻¹‖ ∧
      ‖A * R_hat⁻¹‖ ≤ 1 + α * (1 + 2 * α) ∧ ‖A * R_hat⁻¹‖ ≤ 2 := by
  have hγ := FloatingPoint.gammaTilde_nonneg hc hu hlt
  obtain ⟨hunit, hinv_R⟩ :=
    hhqr_perturbed_r_isUnit_and_inv_opNorm_le hQ hR hA hQ_tilde hAE hc hu hlt hE hquad
  have hraw : ‖A * R_hat⁻¹‖ ≤
      1 + Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * ‖A‖ * ‖R_hat⁻¹‖ := by
    simpa only [Fintype.card_fin] using
      Matrix.l2_opNorm_mul_inv_le_of_perturbed_qr hQ_tilde hunit hAE hγ hE
  set α := Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ) (rectCondNumber_nonneg A)
  have hinv_pinv : ‖R_hat⁻¹‖ ≤ (1 + 2 * α) * ‖A.pinv‖ := by
    have h1 : ‖R_hat⁻¹‖ ≤ (1 + 2 * α) * ‖R⁻¹‖ := by simpa only [α, mul_assoc] using hinv_R
    rwa [hQ.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hR hA]
  have hstep2 : ‖A * R_hat⁻¹‖ ≤ 1 + α * (1 + 2 * α) := by
    have hmul : Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * ‖A‖ * ‖R_hat⁻¹‖ ≤
        α * (1 + 2 * α) := (mul_le_mul_of_nonneg_left hinv_pinv (by positivity)).trans_eq
      (by simp only [α, Matrix.rectCondNumber_def]; ring)
    linarith
  have hα_lt : α < 1 / 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
  exact ⟨hraw, hstep2, hstep2.trans (by nlinarith)⟩

private lemma hhqr_rhat_summary {m n : ℕ} {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ}
    {R R_hat : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) (hAne : A ≠ 0)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1) :
    IsUnit R_hat ∧ ‖R_hat⁻¹‖ ≤ 2 * (rectCondNumber A / ‖A‖) ∧
      R_hat.l2CondNumber ≤ 3 * rectCondNumber A ∧ ‖A * R_hat⁻¹‖ ≤ 2 := by
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  obtain ⟨hunit, hinv_R⟩ :=
    hhqr_perturbed_r_isUnit_and_inv_opNorm_le hQ hR hA hQ_tilde hAE hc hu hlt hE hquad
  obtain ⟨-, hcond4⟩ := hhqr_perturbed_r_condNumber_le hQ hR hA hQ_tilde hAE hc hu hlt hE hquad
  obtain ⟨-, -, hQbar⟩ := hhqr_mul_inv_opNorm_le hQ hR hA hQ_tilde hAE hc hu hlt hE hquad
  set α := Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (FloatingPoint.gammaTilde_nonneg hc hu hlt)) (rectCondNumber_nonneg A)
  have hα_lt : α < 1 / 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
  have h1 : ‖R_hat⁻¹‖ ≤ (1 + 2 * α) * (rectCondNumber A / ‖A‖) := by
    rw [Matrix.rectCondNumber_def, mul_div_cancel_left₀ _ hA_pos.ne',
      hQ.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hR hA]
    simpa only [α, mul_assoc] using hinv_R
  exact ⟨hunit, h1.trans (mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (rectCondNumber_nonneg A) (norm_nonneg A))),
    (show R_hat.l2CondNumber ≤ (1 + 4 * α) * rectCondNumber A from hcond4).trans
      (mul_le_mul_of_nonneg_right (by linarith) (rectCondNumber_nonneg A)), hQbar⟩

end ComputedRFactor

/-! ### 3. Solution recognition at $x_i = x^*$ (Section 3.2, Eq. (11)) -/

section SolutionRecognition

/-- **Semi-normal solution-recognition condition**
$\kappa_2(A)^2 \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2} < u^{-1}$. -/
def SemiNormalRecognitionCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : ℝ) : Prop :=
  rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u⁻¹

@[simp, grind =] theorem semiNormalRecognitionCond_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : ℝ} :
    SemiNormalRecognitionCond A b u ↔
      rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u⁻¹ := Iff.rfl

/-- Unit-norm (`‖A‖ = 1`) specialization of `SemiNormalRecognitionCond`:
$\kappa_2(A)^2 \frac{\|r^*\|_2}{\|x^*\|_2} < u^{-1}$. -/
def SemiNormalUnitNormRecognitionCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : ℝ) : Prop :=
  rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖trueSol A b‖) < u⁻¹

@[simp, grind =] theorem semiNormalUnitNormRecognitionCond_iff {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {u : ℝ} :
    SemiNormalUnitNormRecognitionCond A b u ↔
      rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖trueSol A b‖) < u⁻¹ := Iff.rfl

theorem semiNormalRecognitionCond_iff_unitNorm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hAnorm : ‖A‖ = 1) (b : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    SemiNormalRecognitionCond A b u ↔ SemiNormalUnitNormRecognitionCond A b u := by
  simp [SemiNormalRecognitionCond, SemiNormalUnitNormRecognitionCond, hAnorm]

theorem semiNormalRecognitionCond_of_trueResidual_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u : ℝ} (hu : 0 < u) (hr : trueResidual A b = 0) :
    SemiNormalRecognitionCond A b u := by simp [hr, inv_pos.mpr hu]

/-- When `0 < u_r ≤ u^2` and `u ≤ 1`, `SemiNormalRecognitionCond A b u` (`< u⁻¹`) implies the
weaker condition `SemiNormalRecognitionCond A b u_r` (`< u_r⁻¹`). -/
theorem semiNormalRecognitionCond_of_le_sq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {u u_r : ℝ} (hu : 0 < u) (hur : 0 < u_r)
    (hur_le : u_r ≤ u ^ 2) (hu1 : u ≤ 1) (hrec : SemiNormalRecognitionCond A b u) :
    SemiNormalRecognitionCond A b u_r :=
  (semiNormalRecognitionCond_iff.mp hrec).trans_le (inv_anti₀ hur (hur_le.trans (by nlinarith)))

private lemma rel_bound_of_semiNormalRecognitionCond {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hAne : A ≠ 0) (hx : trueSol A b ≠ 0) {u u_r C : ℝ}
    (hu : 0 < u) (hur : 0 ≤ u_r) (hur_le : u_r ≤ u ^ 2) (hC : 0 ≤ C)
    (hrec : SemiNormalRecognitionCond A b u) :
    C * u_r * rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) / ‖trueSol A b‖ ≤ C * u := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hx_ne : ‖trueSol A b‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  have hA_ne : ‖A‖ ≠ 0 := (norm_pos_iff.mpr hAne).ne'
  have hrec_mul : u_r * (rectCondNumber A ^ 2 *
      (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))) ≤ u :=
    (mul_le_mul_of_nonneg_left (semiNormalRecognitionCond_iff.mp hrec).le hur).trans
      ((mul_le_mul_of_nonneg_right hur_le (inv_nonneg.mpr hu.le)).trans_eq (by field_simp))
  exact ((mul_le_mul_of_nonneg_left hrec_mul hC).trans_eq' (by field_simp))

/-- **Exact-solve recognition bound at $x_i = x^*$**: if
$\widehat{R}^T \widehat{R} \delta \tilde{x}_i = A^T h_i$ with $\|h_i\|_2 \le u_r \|r^*\|_2$, then
$\|\delta \tilde{x}_i\|_2 \le 4 u_r \kappa_2(A)^2 (\|r^*\|_2 / \|A\|_2)$, and under
`SemiNormalRecognitionCond A b u` ($u_r \le u^2$) we obtain
$\|\delta \tilde{x}_i\|_2 / \|x^*\|_2 \le 4 u = \mathcal{O}(u)$. -/
theorem semiNormal_exact_solve_recognition_le {m n : ℕ}
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat)
    (b : EuclideanSpace ℝ (Fin m)) (h_i : EuclideanSpace ℝ (Fin m)) {c u u_r : ℝ}
    (hc : 0 ≤ c) (hu : 0 < u) (hur : 0 ≤ u_r) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hh : ‖h_i‖ ≤ u_r * ‖trueResidual A b‖) :
    let δx_tilde : EuclideanSpace ℝ (Fin n) :=
      (R_hatᵀ * R_hat)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin h_i)
    ‖δx_tilde‖ ≤ 4 * u_r * rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) ∧
      (‖A‖ = 1 → ‖δx_tilde‖ ≤ 4 * u_r * rectCondNumber A ^ 2 * ‖trueResidual A b‖) ∧
      (trueSol A b ≠ 0 → u_r ≤ u ^ 2 → SemiNormalRecognitionCond A b u →
        ‖δx_tilde‖ / ‖trueSol A b‖ ≤ 4 * u) := by
  intro δx_tilde
  rcases eq_or_ne A 0 with rfl | hAne
  · have hδ0 : δx_tilde = 0 := by simp [δx_tilde]
    simp [hδ0, hu.le]
  · have hA_ne : ‖A‖ ≠ 0 := (norm_pos_iff.mpr hAne).ne'
    have hκ_ge : 1 ≤ rectCondNumber A := Matrix.one_le_rectCondNumber_of_ne_zero hAne
    have hκ_le_sq : rectCondNumber A ≤ rectCondNumber A ^ 2 := by nlinarith
    obtain ⟨-, hinv_le, -, hQbar_le⟩ :=
      hhqr_rhat_summary hQ hR hA hQ_tilde hAE hAne hc hu.le hlt hE hquad
    have hfac : δx_tilde = (R_hat⁻¹ * (A * R_hat⁻¹)ᵀ).toEuclideanLin h_i := by
      dsimp only [δx_tilde]; rw [← toEuclideanLin_mul_apply, Matrix.mul_inv_rev]
      congr 1; rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
    have hbound1 : ‖δx_tilde‖ ≤ 4 * u_r * rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) := by
      rw [hfac]
      have h1 := (norm_toEuclideanLin_le (R_hat⁻¹ * (A * R_hat⁻¹)ᵀ) h_i).trans
        (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans_eq
          (by rw [l2_opNorm_transpose_eq])) (norm_nonneg h_i))
      have h2 : ‖R_hat⁻¹‖ * ‖A * R_hat⁻¹‖ * ‖h_i‖ ≤
          4 * u_r * rectCondNumber A * (‖trueResidual A b‖ / ‖A‖) :=
        (mul_le_mul (mul_le_mul hinv_le hQbar_le (norm_nonneg _) (by positivity)) hh
          (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
      exact (h1.trans h2).trans (by gcongr)
    exact ⟨hbound1, fun hAnorm ↦ by simpa only [hAnorm, div_one] using hbound1,
      fun hx hur_le hrec ↦ (div_le_div_of_nonneg_right hbound1 (norm_nonneg _)).trans
        (rel_bound_of_semiNormalRecognitionCond hAne hx hu hur hur_le (by norm_num) hrec)⟩

/-- **Two-triangular-solve perturbed recognition bound at $x_i = x^*$**:
when $(\widehat{R}^T + \Delta R_1)(\widehat{R} + \Delta R_2)\delta \widehat{x}_i = A^T h_i$ with
$\|\Delta R_j\|_2 \le \sqrt{n}\gamma_n \|\widehat{R}\|_2$ and
$\sqrt{n}\gamma_n \kappa_2(\widehat{R}) \le 1/2$,
$\|\delta \tilde{x}_i - \delta \widehat{x}_i\|_2 \le
120 \sqrt{n}\gamma_n u_r \kappa_2(A)^2 (\|r^*\|_2 / \|A\|_2)$, giving $\mathcal{O}(u)$
$\ell_\infty/\ell_2$ relative error under the weaker condition `SemiNormalRecognitionCond A b u_r`
($< u_r^{-1}$, without $u_r \le u^2$) and $\mathcal{O}(u^2)$ under `SemiNormalRecognitionCond A b u`
with $u_r \le u^2$. -/
theorem semiNormal_perturbed_solve_recognition_le {m n : ℕ}
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat ΔR₁ ΔR₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat)
    (b : EuclideanSpace ℝ (Fin m)) (h_i : EuclideanSpace ℝ (Fin m))
    (δx_hat : EuclideanSpace ℝ (Fin n)) {c u u_r : ℝ}
    (hc : 0 ≤ c) (hu : 0 < u) (hur : 0 ≤ u_r)
    (hlt : c * ((m * n : ℕ) : ℝ) * u < 1) (hltn : (n : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hΔR₁ : ‖ΔR₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hΔR₂ : ‖ΔR₂‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2)
    (hsolve : ((R_hatᵀ + ΔR₁) * (R_hat + ΔR₂)).toEuclideanLin δx_hat = Aᵀ.toEuclideanLin h_i)
    (hh : ‖h_i‖ ≤ u_r * ‖trueResidual A b‖) :
    let δx_tilde : EuclideanSpace ℝ (Fin n) :=
      (R_hatᵀ * R_hat)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin h_i)
    let γn := FloatingPoint.triGammaConst n u
    ‖δx_tilde - δx_hat‖ ≤
      120 * Real.sqrt n * γn * u_r * rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) ∧
      (trueSol A b ≠ 0 → u_r ≤ u ^ 2 → SemiNormalRecognitionCond A b u →
        ‖WithLp.ofLp (δx_tilde - δx_hat)‖ / ‖trueSol A b‖ ≤ ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ∧
        ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * (Real.sqrt n * γn) * u ∧
        (Real.sqrt n * γn ≤ 1 → ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * u)) ∧
      (0 < u_r → trueSol A b ≠ 0 → SemiNormalRecognitionCond A b u_r →
        ‖WithLp.ofLp (δx_tilde - δx_hat)‖ / ‖trueSol A b‖ ≤ ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ∧
        ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * (Real.sqrt n * γn) ∧
        ((n : ℝ) * u ≤ 1 / 2 →
          ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 240 * Real.sqrt n * (n : ℝ) * u)) := by
  intro δx_tilde γn
  have hγn_nn : 0 ≤ γn := FloatingPoint.triGammaConst_nonneg hu.le hltn
  rcases eq_or_ne A 0 with rfl | hAne
  · have : IsEmpty (Fin n) :=
      isEmpty_of_zero_mulVec_injective (hQ.mulVec_injective_of_eq_mul_of_isUnit hR hA)
    have hδh0 : δx_hat = 0 := Subsingleton.elim _ _
    simp [δx_tilde, hδh0, hu.le]
  · obtain ⟨hunit, hinv_le, hκ_le, hQbar_le⟩ :=
      hhqr_rhat_summary hQ hR hA hQ_tilde hAE hAne hc hu.le hlt hE hquad
    have hdet : IsUnit R_hat.det := (Matrix.isUnit_iff_isUnit_det R_hat).mp hunit
    have hdetT : IsUnit R_hatᵀ.det := by rwa [Matrix.det_transpose]
    have hTR : R_hatᵀ * (R_hat⁻¹)ᵀ = 1 := by
      rw [Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv R_hatᵀ hdetT]
    have hRT : (R_hat⁻¹)ᵀ * R_hatᵀ = 1 := by
      rw [Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul R_hatᵀ hdetT]
    have hRR : R_hat⁻¹ * R_hat = 1 := Matrix.nonsing_inv_mul R_hat hdet
    have hRinvT_norm : ‖(R_hat⁻¹)ᵀ‖ = ‖R_hat⁻¹‖ := l2_opNorm_transpose_eq R_hat⁻¹
    set β := Real.sqrt n * γn * R_hat.l2CondNumber
    have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγn_nn)
      R_hat.l2CondNumber_nonneg
    have hM₁ : ‖(R_hat⁻¹)ᵀ * ΔR₁‖ ≤ β :=
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hΔR₁ (norm_nonneg _))).trans_eq
        (by rw [hRinvT_norm]; simp only [β, Matrix.l2CondNumber_def]; ring)
    have hM₂ : ‖ΔR₂ * R_hat⁻¹‖ ≤ β :=
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hΔR₂ (norm_nonneg _))).trans_eq
        (by simp only [β, Matrix.l2CondNumber_def]; ring)
    have hRδh_norm : ‖R_hat.toEuclideanLin δx_hat‖ ≤ 8 * (u_r * ‖trueResidual A b‖) := by
      have h1 := norm_rhat_mul_of_perturbed_triangular hunit hβ hM₁ hM₂ δx_hat
        (Aᵀ.toEuclideanLin h_i) hsolve
      have hrhs : ‖(R_hat⁻¹)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin h_i)‖ ≤
          2 * (u_r * ‖trueResidual A b‖) := by
        rw [← toEuclideanLin_mul_apply, ← Matrix.transpose_mul]
        exact (norm_toEuclideanLin_le (A * R_hat⁻¹)ᵀ h_i).trans
          (mul_le_mul (l2_opNorm_transpose_eq _ ▸ hQbar_le) hh (norm_nonneg _) (by norm_num))
      have hden_ge : (1 : ℝ) / 4 ≤ (1 - β) ^ 2 := by nlinarith
      have hfac_le : 1 / (1 - β) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact h1.trans ((mul_le_mul hfac_le hrhs (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    let D : Matrix (Fin n) (Fin n) ℝ :=
      ΔR₂ * R_hat⁻¹ + (R_hat⁻¹)ᵀ * ΔR₁ + (R_hat⁻¹)ᵀ * ΔR₁ * (ΔR₂ * R_hat⁻¹)
    have hdiff_id :
        δx_tilde - δx_hat = (R_hat⁻¹ * D).toEuclideanLin (R_hat.toEuclideanLin δx_hat) := by
      have hgram_eq : (R_hatᵀ + ΔR₁) * (R_hat + ΔR₂) - R_hatᵀ * D * R_hat = R_hatᵀ * R_hat := by
        dsimp only [D]; simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
        rw [hTR, Matrix.one_mul]; simp only [Matrix.mul_assoc, hRR, Matrix.mul_one]; abel
      have h1 : (R_hatᵀ * R_hat).toEuclideanLin (δx_tilde - δx_hat) =
          (R_hatᵀ * D * R_hat).toEuclideanLin δx_hat := by
        have hδt_eq : (R_hatᵀ * R_hat).toEuclideanLin δx_tilde = Aᵀ.toEuclideanLin h_i := by
          dsimp only [δx_tilde]
          rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv (R_hatᵀ * R_hat)
            ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_isUnit hunit)),
            one_toEuclideanLin_apply]
        rw [map_sub, hδt_eq, ← hgram_eq, map_sub, LinearMap.sub_apply, hsolve]; abel
      have h2 := congrArg (R_hat⁻¹ * (R_hat⁻¹)ᵀ).toEuclideanLin h1
      rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply] at h2
      simp only [Matrix.mul_assoc] at h2
      rw [← Matrix.mul_assoc (R_hat⁻¹)ᵀ R_hatᵀ R_hat, hRT, Matrix.one_mul, hRR,
        ← Matrix.mul_assoc (R_hat⁻¹)ᵀ R_hatᵀ (D * R_hat), hRT, Matrix.one_mul,
        ← Matrix.mul_assoc R_hat⁻¹ D R_hat, toEuclideanLin_mul_apply,
        one_toEuclideanLin_apply] at h2
      exact h2
    have hD_norm : ‖D‖ ≤ (5 / 2) * β := by
      have hterm3 : ‖(R_hat⁻¹)ᵀ * ΔR₁ * (ΔR₂ * R_hat⁻¹)‖ ≤ β ^ 2 :=
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hM₁ hM₂ (norm_nonneg _) hβ_nn)).trans_eq
          (sq β).symm
      have hsum : ‖D‖ ≤ 2 * β + β ^ 2 := by
        dsimp only [D]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hterm3)).trans
          (by linarith [hM₂, hM₁])
      nlinarith
    have hdiff_bound : ‖δx_tilde - δx_hat‖ ≤
        120 * Real.sqrt n * γn * u_r * rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) := by
      rw [hdiff_id]
      have hD_step : ‖D‖ ≤ (5 / 2) * (Real.sqrt n * γn * (3 * rectCondNumber A)) :=
        hD_norm.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hκ_le (mul_nonneg (Real.sqrt_nonneg _) hγn_nn)) (by norm_num))
      have h1 := (norm_toEuclideanLin_le (R_hat⁻¹ * D) (R_hat.toEuclideanLin δx_hat)).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      have hA_nn : 0 ≤ ‖A‖ := norm_nonneg A
      have hκ_nn : 0 ≤ rectCondNumber A := (rectCondNumber_nonneg A)
      exact (h1.trans (mul_le_mul (mul_le_mul hinv_le hD_step (norm_nonneg _) (by positivity))
        hRδh_norm (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have hC_nn : 0 ≤ 120 * (Real.sqrt n * γn) :=
      mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hγn_nn)
    have hlinf : ‖WithLp.ofLp (δx_tilde - δx_hat)‖ ≤ ‖δx_tilde - δx_hat‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ PiLp.norm_apply_le _ i
    refine ⟨hdiff_bound, fun hx hur_le hrec ↦ ?_, fun hur_pos hx hrec_ur ↦ ?_⟩
    · have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
      have hrel : ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * (Real.sqrt n * γn) * u :=
        ((div_le_div_of_nonneg_right hdiff_bound hx_pos.le).trans_eq (by ring)).trans
          (rel_bound_of_semiNormalRecognitionCond hAne hx hu hur hur_le hC_nn hrec)
      exact ⟨div_le_div_of_nonneg_right hlinf hx_pos.le, hrel, fun hγ1 ↦
        hrel.trans (mul_le_mul_of_nonneg_right (by nlinarith) hu.le)⟩
    · have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
      have hur_bound : u_r * rectCondNumber A ^ 2 *
          (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left (semiNormalRecognitionCond_iff.mp hrec_ur).le hur
        rw [mul_inv_cancel₀ hur_pos.ne'] at h1; linarith
      have hrel_ur : ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤ 120 * (Real.sqrt n * γn) := by
        have hstep1 : ‖δx_tilde - δx_hat‖ / ‖trueSol A b‖ ≤
            (120 * (Real.sqrt n * γn)) *
              (u_r * rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))) := by
          refine (div_le_div_of_nonneg_right hdiff_bound hx_pos.le).trans_eq ?_
          rw [mul_div_assoc, div_div]; ring
        exact hstep1.trans ((mul_le_mul_of_nonneg_left hur_bound hC_nn).trans_eq (mul_one _))
      refine ⟨div_le_div_of_nonneg_right hlinf hx_pos.le, hrel_ur, fun hnu ↦ hrel_ur.trans ?_⟩
      have hγ_le := FloatingPoint.triGammaConst_le_two_mul hu.le hnu
      calc 120 * (Real.sqrt n * γn)
          ≤ 120 * (Real.sqrt n * (2 * (n : ℝ) * u)) := by gcongr
        _ = 240 * Real.sqrt n * (n : ℝ) * u := by ring

/-- **Separation between semi-normal and least-squares recognition (`Fin 3 × Fin 2`)**: on the
Golub–Wilkinson obstruction family $A = \mathrm{diag}(\sigma, 1)$ padded with a zero row and
$b = A (1, 0)^T + (0, 0, \sigma \rho)^T$, $\kappa_2(A) = \sigma$ and
$\|r^*\|_2 / (\|A\|_2 \|x^*\|_2) = \rho$. Whenever $\rho > 1/\sigma^2$,
`GolubWilkinsonCond A b` fails, whereas `SemiNormalRecognitionCond A b u` still holds whenever
$\sigma^2 \rho < u^{-1}$. -/
theorem semiNormalRecognition_beats_golubWilkinson_fin_three_two {σ ρ u : ℝ}
    (hσ : 1 < σ) (hρ : 0 < ρ) :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
    let b : EuclideanSpace ℝ (Fin 3) :=
      A.toEuclideanLin (WithLp.toLp 2 ![1, 0]) + WithLp.toLp 2 ![0, 0, σ * ρ]
    Function.Injective A.mulVec ∧ rectCondNumber A = σ ∧ trueSol A b ≠ 0 ∧
      ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖) = ρ ∧
      (1 / σ ^ 2 < ρ → ¬ GolubWilkinsonCond A b) ∧
      (0 < u → σ ^ 2 * ρ < u⁻¹ → SemiNormalRecognitionCond A b u) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, σ * ρ]
  set b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin x₀ + r
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hσρ_pos : 0 < σ * ρ := mul_pos hσ_pos hρ
  obtain ⟨hinjA, hnormA, hcondA, hATr, hnorm_r, -, -, -⟩ :=
    Matrix.wedin_leastSquares_cond_sq_sharp_fin_three_two hσ hσρ_pos (ε := 1 / (2 * σ))
      (by positivity) (by have : σ ≠ 0 := hσ_pos.ne'; field_simp; norm_num)
  have hx_sol : trueSol A b = x₀ := by
    rw [trueSol_add, trueSol_toEuclideanLin_of_injective hinjA,
      (trueSol_eq_zero_iff_transpose_mulVec_eq_zero A r).mpr hATr, add_zero]
  have hnorm_x₀ : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x₀]
  have hx_ne : trueSol A b ≠ 0 := fun h ↦ by rw [hx_sol] at h; norm_num [h] at hnorm_x₀
  have hr_eq : trueResidual A b = r := by rw [trueResidual_def, hx_sol]; dsimp [b]; abel
  have hratio : ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖) = ρ := by
    rw [hr_eq, hnorm_r, hnormA, hx_sol, hnorm_x₀, mul_one, mul_div_cancel_left₀ _ hσ_pos.ne']
  refine ⟨hinjA, hcondA, hx_ne, hratio, fun hgt ↦ ?_, fun _ hlt ↦ ?_⟩
  · rw [golubWilkinsonCond_iff, hcondA, hratio]
    have h1 : 1 < σ ^ 2 * ρ := by rwa [div_lt_iff₀' (sq_pos_of_pos hσ_pos)] at hgt
    linarith
  · rwa [semiNormalRecognitionCond_iff, hcondA, hratio]

end SolutionRecognition

/-! ### 4. Forward error analysis (Section 3.3, Theorem 3.1) -/

section ForwardErrorTheorem

/-- Exact one-step error recurrence for the perturbed semi-normal equations iteration:
$x^* - \widehat{x}_{i+1} = M (x^* - \widehat{x}_i) - (\widehat{R}^T \widehat{R})^{-1}
(A^T f + k) - e$. -/
theorem semiNormalPerturbedStep_sub_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R_hat : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin m)) (k e : EuclideanSpace ℝ (Fin n)) :
    trueSol A b - semiNormalPerturbedStep A R_hat b x_i f k e =
      (Matrix.semiNormalIterMatrix A R_hat).toEuclideanLin (trueSol A b - x_i) -
        (R_hatᵀ * R_hat)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin f + k) - e := by
  have hATr : Aᵀ.toEuclideanLin (lsSystemResidual A b x_i) =
      (Aᵀ * A).toEuclideanLin (trueSol A b - x_i) := by
    rw [lsSystemResidual_eq_trueResidual_add, map_add, transpose_toEuclideanLin_trueResidual,
      zero_add, ← toEuclideanLin_mul_apply]
  rw [semiNormalPerturbedStep, semiNormalPerturbedCorrection, semiNormalPerturbedResidual,
    map_add (Matrix.toEuclideanLin Aᵀ), hATr, add_assoc, map_add,
    Matrix.semiNormalIterMatrix_def]
  apply WithLp.ofLp_injective 2
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

/-- Spectral-norm bound on the semi-normal iteration matrix $M$:
$\|M\|_2 \le 18 \sqrt{n} \tilde{\gamma}_{mn} \kappa_2(A)^2 \le 36 c m n^2 u \kappa_2(A)^2$. -/
theorem hhqr_semiNormalIterMatrix_opNorm_le {m n : ℕ}
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {c u : ℝ} (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1) :
    let γ := FloatingPoint.gammaTilde c (m * n) u
    ‖Matrix.semiNormalIterMatrix A R_hat‖ ≤ 18 * Real.sqrt n * γ * rectCondNumber A ^ 2 ∧
      (c * ((m * n : ℕ) : ℝ) * u ≤ 1 / 2 →
        ‖Matrix.semiNormalIterMatrix A R_hat‖ ≤ 36 * c * (m : ℝ) * (n : ℝ) ^ 2 * u *
          rectCondNumber A ^ 2) := by
  have hγ := FloatingPoint.gammaTilde_nonneg hc hu hlt
  have hraw := Matrix.l2_opNorm_semiNormalIterMatrix_le_of_quad_lt_one hQ hR hA hQ_tilde hAE hγ hE
    (by simpa only [Fintype.card_fin] using hquad)
  simp only [Fintype.card_fin] at hraw
  set α := Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ) (rectCondNumber_nonneg A)
  have hα_lt : α < 1 / 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
  have hcoef : (2 + α * (1 + 2 * α)) * (1 + α) * (1 + 2 * α) ^ 2 ≤ 18 := by
    have h12 : (2 + α * (1 + 2 * α)) * (1 + α) ≤ 9 / 2 := by nlinarith
    have h3 : (1 + 2 * α) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (1 + 2 * α)]
  have h1 : ‖Matrix.semiNormalIterMatrix A R_hat‖ ≤
      18 * Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A ^ 2 :=
    (hraw.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u *
        rectCondNumber A ^ 2)).trans_eq (by ring))
  refine ⟨h1, fun hle ↦ h1.trans ?_⟩
  have hprod : 18 * Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u ≤
      36 * c * (m : ℝ) * (n : ℝ) ^ 2 * u :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_nat_le n) (by norm_num))
      (FloatingPoint.gammaTilde_le_two_mul hc hu hle) hγ (by positivity)).trans_eq
      (by push_cast; ring)
  exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)

/-- Algebraic decomposition of the triangular-solve error $k_2 = k - k_1$:
$\widehat{R}^{-T} k_2 = -(\Delta R_2 \widehat{R}^{-1} + \widehat{R}^{-T}\Delta R_1^T +
\widehat{R}^{-T}\Delta R_1^T \Delta R_2 \widehat{R}^{-1})(\widehat{R}\delta \widehat{x}_i)$. -/
theorem semiNormal_triangular_backward_error_eq {n : ℕ}
    {R_hat ΔR₁ ΔR₂ : Matrix (Fin n) (Fin n) ℝ} (hR_hat : IsUnit R_hat)
    (rhs δx_hat k₁ k₂ : EuclideanSpace ℝ (Fin n))
    (hexact : (R_hatᵀ * R_hat).toEuclideanLin δx_hat = rhs + (k₁ + k₂))
    (hpert : ((R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin δx_hat = rhs + k₁) :
    k₂ = - (R_hatᵀ * ΔR₂ + ΔR₁ᵀ * R_hat + ΔR₁ᵀ * ΔR₂).toEuclideanLin δx_hat ∧
      (R_hat⁻¹)ᵀ.toEuclideanLin k₂ =
        - (ΔR₂ * R_hat⁻¹ + (R_hat⁻¹)ᵀ * ΔR₁ᵀ +
            (R_hat⁻¹)ᵀ * ΔR₁ᵀ * ΔR₂ * R_hat⁻¹).toEuclideanLin (R_hat.toEuclideanLin δx_hat) := by
  have hdet : IsUnit R_hat.det := (Matrix.isUnit_iff_isUnit_det R_hat).mp hR_hat
  have hdetT : IsUnit R_hatᵀ.det := by rwa [Matrix.det_transpose]
  have hsub_mat : R_hatᵀ * R_hat - (R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂) =
      - (R_hatᵀ * ΔR₂ + ΔR₁ᵀ * R_hat + ΔR₁ᵀ * ΔR₂) := by
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  have hk₂ : k₂ = - (R_hatᵀ * ΔR₂ + ΔR₁ᵀ * R_hat + ΔR₁ᵀ * ΔR₂).toEuclideanLin δx_hat := by
    have hdiff : (R_hatᵀ * R_hat - (R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin δx_hat = k₂ := by
      rw [map_sub, LinearMap.sub_apply, hexact, hpert]; abel
    rw [← hdiff, hsub_mat, map_neg, LinearMap.neg_apply]
  refine ⟨hk₂, ?_⟩
  rw [hk₂, map_neg, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]; congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc (R_hatᵀ)⁻¹ R_hatᵀ ΔR₂,
    Matrix.nonsing_inv_mul R_hatᵀ hdetT, Matrix.one_mul,
    Matrix.nonsing_inv_mul R_hat hdet, Matrix.mul_one]

/-- Concrete floating-point forward and backward triangular substitution backward-error bridge. -/
theorem exists_backwardError_semiNormal_triangular_solves {n : ℕ}
    {R_hat : Matrix (Fin n) (Fin n) ℝ} (hR_hat : R_hat.IsUpperTriangular)
    (hdiag : ∀ i, R_hat i i ≠ 0) (rhs : EuclideanSpace ℝ (Fin n))
    (δ₁ η₁ δ₂ η₂ : Fin n → Fin n → ℝ) (ζ₁ ζ₂ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hlt : (n : ℝ) * u < 1) (hδ₁ : ∀ i j, |δ₁ i j| ≤ u) (hη₁ : ∀ i j, |η₁ i j| ≤ u)
    (hζ₁ : ∀ i, |ζ₁ i| ≤ u) (hδ₂ : ∀ i j, |δ₂ i j| ≤ u) (hη₂ : ∀ i j, |η₂ i j| ≤ u)
    (hζ₂ : ∀ i, |ζ₂ i| ≤ u) :
    let y : Fin n → ℝ := FloatingPoint.flForwardSub R_hatᵀ rhs.ofLp δ₁ η₁ ζ₁
    let δx_hat : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (FloatingPoint.flBackSub R_hat y δ₂ η₂ ζ₂)
    ∃ ΔR₁ ΔR₂ : Matrix (Fin n) (Fin n) ℝ,
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (ΔR₁ i j) ^ 2) ≤
        FloatingPoint.triGammaConst n u * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (R_hat i j) ^ 2) ∧
      Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (ΔR₂ i j) ^ 2) ≤
        FloatingPoint.triGammaConst n u * Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (R_hat i j) ^ 2) ∧
      ‖ΔR₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖ ∧
      ‖ΔR₂‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖ ∧
      ((R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin δx_hat = rhs := by
  intro y δx_hat
  obtain ⟨ΔL, -, -, hsol₁, hfrob₁, hop₁⟩ :=
    FloatingPoint.exists_backwardError_flForwardSub_transpose hR_hat hdiag rhs.ofLp
      δ₁ η₁ ζ₁ hu hlt hδ₁ hη₁ hζ₁
  obtain ⟨ΔU, -, -, hsol₂, hfrob₂, hop₂⟩ :=
    FloatingPoint.exists_backwardError_flBackSub hR_hat hdiag y δ₂ η₂ ζ₂ hu hlt hδ₂ hη₂ hζ₂
  refine ⟨ΔLᵀ, ΔU, ?_, hfrob₂, ?_, hop₂, ?_⟩
  · have hsum : (∑ i : Fin n, ∑ j : Fin n, (ΔLᵀ i j) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (ΔL i j) ^ 2 := by rw [Finset.sum_comm]; rfl
    rwa [hsum]
  · rwa [l2_opNorm_transpose_eq]
  · apply WithLp.ofLp_injective 2; rw [Matrix.transpose_transpose]
    change ((R_hatᵀ + ΔL) * (R_hat + ΔU)) *ᵥ FloatingPoint.flBackSub R_hat y δ₂ η₂ ζ₂ = rhs.ofLp
    rw [← Matrix.mulVec_mulVec, hsol₂, hsol₁]

/-- Norm bounds on $\widehat{R}^{-T} k_2$ using the orthogonality relation $A^T r^* = 0$. -/
theorem semiNormal_triangular_backward_error_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {R_hat ΔR₁ ΔR₂ : Matrix (Fin n) (Fin n) ℝ} (hR_hat : IsUnit R_hat)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin m)) (δx_hat k₁ k₂ : EuclideanSpace ℝ (Fin n))
    {u : ℝ} (hu : 0 ≤ u) (hltn : (n : ℝ) * u < 1)
    (hΔR₁ : ‖ΔR₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hΔR₂ : ‖ΔR₂‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2)
    (hexact : (R_hatᵀ * R_hat).toEuclideanLin δx_hat =
      Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + (k₁ + k₂))
    (hpert : ((R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin δx_hat =
      Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k₁) :
    let β := Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber
    ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ ≤ (2 * β + β ^ 2) * ‖R_hat.toEuclideanLin δx_hat‖ ∧
      ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ ≤ ((2 * β + β ^ 2) / (1 - β) ^ 2) *
        (‖A * R_hat⁻¹‖ * (‖A‖ * ‖trueSol A b - x_i‖ + ‖f‖) + ‖R_hat⁻¹‖ * ‖k₁‖) := by
  have hRinvT_norm : ‖(R_hat⁻¹)ᵀ‖ = ‖R_hat⁻¹‖ := l2_opNorm_transpose_eq R_hat⁻¹
  have hΔR₁T_norm : ‖ΔR₁ᵀ‖ = ‖ΔR₁‖ := l2_opNorm_transpose_eq ΔR₁
  set β := Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber
  have hγn_nn : 0 ≤ FloatingPoint.triGammaConst n u := FloatingPoint.triGammaConst_nonneg hu hltn
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγn_nn)
    R_hat.l2CondNumber_nonneg
  have hM₁ : ‖(R_hat⁻¹)ᵀ * ΔR₁ᵀ‖ ≤ β :=
    ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hΔR₁T_norm ▸ hΔR₁) (norm_nonneg _))).trans_eq
      (by rw [hRinvT_norm]; simp only [β, Matrix.l2CondNumber_def]; ring)
  have hM₂ : ‖ΔR₂ * R_hat⁻¹‖ ≤ β :=
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hΔR₂ (norm_nonneg _))).trans_eq
      (by simp only [β, Matrix.l2CondNumber_def]; ring)
  obtain ⟨-, hinv_eq⟩ := semiNormal_triangular_backward_error_eq hR_hat _ δx_hat k₁ k₂ hexact hpert
  let D : Matrix (Fin n) (Fin n) ℝ :=
    ΔR₂ * R_hat⁻¹ + (R_hat⁻¹)ᵀ * ΔR₁ᵀ + (R_hat⁻¹)ᵀ * ΔR₁ᵀ * ΔR₂ * R_hat⁻¹
  have hD_norm : ‖D‖ ≤ 2 * β + β ^ 2 := by
    have hterm3 : ‖(R_hat⁻¹)ᵀ * ΔR₁ᵀ * ΔR₂ * R_hat⁻¹‖ ≤ β ^ 2 := by
      rw [show (R_hat⁻¹)ᵀ * ΔR₁ᵀ * ΔR₂ * R_hat⁻¹ = ((R_hat⁻¹)ᵀ * ΔR₁ᵀ) * (ΔR₂ * R_hat⁻¹) by
        simp only [Matrix.mul_assoc]]
      exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hM₁ hM₂ (norm_nonneg _) hβ_nn)).trans_eq
        (sq β).symm
    dsimp only [D]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hterm3)).trans
      (by linarith [hM₂, hM₁])
  have hbound1 :
      ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ ≤ (2 * β + β ^ 2) * ‖R_hat.toEuclideanLin δx_hat‖ := by
    rw [hinv_eq, norm_neg]
    exact (norm_toEuclideanLin_le D _).trans (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _))
  have hquad_nn : 0 ≤ 2 * β + β ^ 2 := add_nonneg (mul_nonneg zero_le_two hβ_nn) (sq_nonneg β)
  have hRδh := norm_rhat_mul_of_perturbed_triangular hR_hat hβ hM₁ hM₂ δx_hat
    (Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k₁) hpert
  have hrhs_eq : (R_hat⁻¹)ᵀ.toEuclideanLin
      (Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k₁) =
      (A * R_hat⁻¹)ᵀ.toEuclideanLin (A.toEuclideanLin (trueSol A b - x_i) + f) +
        (R_hat⁻¹)ᵀ.toEuclideanLin k₁ := by
    rw [map_add, semiNormalPerturbedResidual, lsSystemResidual_eq_trueResidual_add, add_assoc,
      map_add (Matrix.toEuclideanLin Aᵀ), transpose_toEuclideanLin_trueResidual, zero_add,
      ← toEuclideanLin_mul_apply, ← Matrix.transpose_mul]
  have hp1 : ‖(A * R_hat⁻¹)ᵀ.toEuclideanLin (A.toEuclideanLin (trueSol A b - x_i) + f)‖ ≤
      ‖A * R_hat⁻¹‖ * (‖A‖ * ‖trueSol A b - x_i‖ + ‖f‖) :=
    ((norm_toEuclideanLin_le (A * R_hat⁻¹)ᵀ _).trans_eq (by rw [l2_opNorm_transpose_eq])).trans
      (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (norm_toEuclideanLin_le A _) le_rfl)) (norm_nonneg _))
  have hRδh_bound : ‖R_hat.toEuclideanLin δx_hat‖ ≤ (1 / (1 - β) ^ 2) *
      (‖A * R_hat⁻¹‖ * (‖A‖ * ‖trueSol A b - x_i‖ + ‖f‖) + ‖R_hat⁻¹‖ * ‖k₁‖) := by
    refine hRδh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hrhs_eq]; exact (norm_add_le _ _).trans
      (add_le_add hp1 ((norm_toEuclideanLin_le (R_hat⁻¹)ᵀ k₁).trans_eq (by rw [hRinvT_norm])))
  exact ⟨hbound1,
    hbound1.trans ((mul_le_mul_of_nonneg_left hRδh_bound hquad_nn).trans_eq (by ring))⟩

/-- Explicit positive polynomial constant $c_1(m, n)$ in the semi-normal relative forward
error bound. -/
@[expose] def semiNormalForwardErrorC1 (c : ℝ) (m n : ℕ) : ℝ :=
  (36 * c * (m : ℝ) + 240) * ((n : ℝ) ^ 2 + 1)

theorem semiNormal_forward_error_c1_pos {c : ℝ} (hc : 0 ≤ c) (m n : ℕ) :
    0 < semiNormalForwardErrorC1 c m n := by unfold semiNormalForwardErrorC1; positivity

/-- Explicit positive polynomial constant $c_2(n)$ in the semi-normal relative forward
error bound (Theorem 3.1). -/
@[expose] def semiNormalForwardErrorC2 (c_r : ℝ) (n : ℕ) : ℝ :=
  (48 * c_r + 96) * ((n : ℝ) ^ 2 + 1)

theorem semiNormal_forward_error_c2_pos {c_r : ℝ} (hcr : 0 ≤ c_r) (n : ℕ) :
    0 < semiNormalForwardErrorC2 c_r n := by unfold semiNormalForwardErrorC2; positivity

private lemma quad_div_sq_le_ten_mul {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) :
    (2 * β + β ^ 2) / (1 - β) ^ 2 ≤ 10 * β := by
  have hden_ge : (1 : ℝ) / 4 ≤ (1 - β) ^ 2 := by nlinarith
  have hnum_le : 2 * β + β ^ 2 ≤ (5 / 2) * β := by nlinarith
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Generalized one-step relative forward error bound for two-precision semi-normal iterative
refinement (parameterized by inner-product length `m_k1`, update constant `c_e`, and `C₂`). -/
theorem semiNormal_forward_error_general {m n m_k1 : ℕ}
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat ΔR₁ ΔR₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0)
    (x_i : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin m))
    (k₁ k₂ e : EuclideanSpace ℝ (Fin n)) {c c_r c_e u u_r C₂ : ℝ}
    (hc : 0 ≤ c) (hcr : 0 ≤ c_r) (hu : 0 ≤ u) (hur : 0 ≤ u_r)
    (hmn_u : c * ((m * n : ℕ) : ℝ) * u ≤ 1 / 2) (hnu : (n : ℝ) * u ≤ 1 / 2)
    (hmk_ur : (m_k1 : ℝ) * u_r ≤ 1 / 2) (hcn_ur : c_r * (n : ℝ) * u_r ≤ 1 / 2)
    (hn2_ur : 2 * c_r * (n : ℝ) ^ 2 * u_r ≤ 1)
    (hC₂ : 48 * c_r * (n : ℝ) ^ 2 + 96 * (m_k1 : ℝ) * (n : ℝ) ≤ C₂)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hΔR₁ : ‖ΔR₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hΔR₂ : ‖ΔR₂‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2)
    (hpert_tri : ((R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin
      (semiNormalPerturbedCorrection A R_hat b x_i f (k₁ + k₂)) =
      Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k₁)
    (hf : ‖f‖ ≤ Real.sqrt n * FloatingPoint.gammaTilde c_r n u_r * (‖A‖ * ‖x_i‖ + ‖b‖))
    (hk₁ : ‖k₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst m_k1 u_r *
      ‖A‖ * ‖semiNormalPerturbedResidual A b x_i f‖)
    (he : ‖e‖ ≤ c_e * u * ‖semiNormalPerturbedStep A R_hat b x_i f (k₁ + k₂) e‖) :
    let x_next := semiNormalPerturbedStep A R_hat b x_i f (k₁ + k₂) e
    ‖trueSol A b - x_next‖ / ‖trueSol A b‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
        (‖trueSol A b - x_i‖ / ‖trueSol A b‖) +
      c_e * u * (‖x_next‖ / ‖trueSol A b‖) +
      C₂ * u_r * rectCondNumber A ^ 2 *
        ((‖A‖ * ‖x_i‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖)) := by
  intro x_next
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  suffices hunnorm : ‖trueSol A b - x_next‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 * ‖trueSol A b - x_i‖ +
      c_e * u * ‖x_next‖ +
      C₂ * u_r * rectCondNumber A ^ 2 * ((‖A‖ * ‖x_i‖ + ‖b‖) / ‖A‖) from
    (div_le_div_of_nonneg_right hunnorm hx_pos.le).trans_eq
      (by rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, div_div])
  have hA_ne : ‖A‖ ≠ 0 := (norm_pos_iff.mpr hAne).ne'
  have hκ_ge : 1 ≤ rectCondNumber A := Matrix.one_le_rectCondNumber_of_ne_zero hAne
  have hκ_le_sq : rectCondNumber A ≤ rectCondNumber A ^ 2 := by nlinarith
  have hlt_mn : c * ((m * n : ℕ) : ℝ) * u < 1 := by linarith
  have hlt_n : (n : ℝ) * u < 1 := by linarith
  obtain ⟨hunit, hinv_le, hκ_le, hQbar_le⟩ :=
    hhqr_rhat_summary hQ hR hA hQ_tilde hAE hAne hc hu hlt_mn hE hquad
  have hM_bound := (hhqr_semiNormalIterMatrix_opNorm_le hQ hR hA hQ_tilde hAE hc hu hlt_mn hE
    hquad).2 hmn_u
  set S : ℝ := ‖A‖ * ‖x_i‖ + ‖b‖
  have hS_nn : 0 ≤ S := by positivity
  have hf_le : ‖f‖ ≤ 2 * c_r * (n : ℝ) ^ 2 * u_r * S :=
    (hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul (sqrt_nat_le n)
      (FloatingPoint.gammaTilde_le_two_mul hcr hur hcn_ur)
      (FloatingPoint.gammaTilde_nonneg hcr hur (by linarith)) (Nat.cast_nonneg n)) hS_nn)).trans_eq
      (by ring)
  have hrhat_le : ‖semiNormalPerturbedResidual A b x_i f‖ ≤ 2 * S := by
    rw [semiNormalPerturbedResidual, lsSystemResidual_def]
    have h1 := ((norm_add_le _ f).trans (add_le_add (norm_sub_le b _) le_rfl)).trans
      (add_le_add (add_le_add le_rfl (norm_toEuclideanLin_le A x_i)) le_rfl)
    have hf_le_S : ‖f‖ ≤ S :=
      hf_le.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn2_ur hS_nn)
    dsimp only [S] at hf_le_S ⊢; linarith
  have hk₁_le : ‖k₁‖ ≤ 4 * (m_k1 : ℝ) * (n : ℝ) * u_r * ‖A‖ * S := by
    have hprod1 : Real.sqrt n * FloatingPoint.triGammaConst m_k1 u_r ≤
        2 * (m_k1 : ℝ) * (n : ℝ) * u_r :=
      (mul_le_mul (sqrt_nat_le n) (FloatingPoint.triGammaConst_le_two_mul hur hmk_ur)
        (FloatingPoint.triGammaConst_nonneg hur (by linarith)) (Nat.cast_nonneg n)).trans_eq
        (by ring)
    exact (hk₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right hprod1 (norm_nonneg A)) hrhat_le
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  obtain ⟨-, hk₂_raw⟩ := semiNormal_triangular_backward_error_le A hunit b x_i f
    (semiNormalPerturbedCorrection A R_hat b x_i f (k₁ + k₂)) k₁ k₂ hu hlt_n hΔR₁ hΔR₂ hβ
    (transpose_mul_self_toEuclideanLin_semiNormalPerturbedCorrection A hunit b x_i f (k₁ + k₂))
    hpert_tri
  set β := Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber
  have hγn_nn : 0 ≤ FloatingPoint.triGammaConst n u := FloatingPoint.triGammaConst_nonneg hu hlt_n
  have hβ_nn : 0 ≤ β := mul_nonneg (by positivity) R_hat.l2CondNumber_nonneg
  have hβ_le_poly : β ≤ 6 * (n : ℝ) ^ 2 * u * rectCondNumber A :=
    (mul_le_mul (mul_le_mul (sqrt_nat_le n) (FloatingPoint.triGammaConst_le_two_mul hu hnu) hγn_nn
      (Nat.cast_nonneg n)) hκ_le R_hat.l2CondNumber_nonneg (by positivity)).trans_eq (by ring)
  have hk₂_bound : ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ ≤
      (10 * β) * (2 * (‖A‖ * ‖trueSol A b - x_i‖ + ‖f‖) + ‖R_hat⁻¹‖ * ‖k₁‖) :=
    hk₂_raw.trans (mul_le_mul (quad_div_sq_le_ten_mul hβ_nn hβ)
      (add_le_add (mul_le_mul_of_nonneg_right hQbar_le (by positivity)) le_rfl)
      (by positivity) (by positivity))
  have hRinv_k₁ : ‖R_hat⁻¹‖ ^ 2 * ‖k₁‖ ≤
      16 * (m_k1 : ℝ) * (n : ℝ) * u_r * rectCondNumber A ^ 2 * (S / ‖A‖) :=
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv_le 2) hk₁_le (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp; ring)
  have hRinv_f_step : ‖R_hat⁻¹‖ * ‖A * R_hat⁻¹‖ * ‖f‖ ≤
      8 * c_r * (n : ℝ) ^ 2 * u_r * rectCondNumber A * (S / ‖A‖) :=
    (mul_le_mul (mul_le_mul hinv_le hQbar_le (norm_nonneg _) (by positivity)) hf_le
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hRinv_f : ‖R_hat⁻¹‖ * ‖A * R_hat⁻¹‖ * ‖f‖ ≤
      8 * c_r * (n : ℝ) ^ 2 * u_r * rectCondNumber A ^ 2 * (S / ‖A‖) :=
    hRinv_f_step.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hκ_le_sq (by positivity)) (by positivity))
  have hk₂_exp : ‖R_hat⁻¹‖ * ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ ≤
      240 * (n : ℝ) ^ 2 * u * rectCondNumber A ^ 2 * ‖trueSol A b - x_i‖ +
      (40 * c_r * (n : ℝ) ^ 2 + 80 * (m_k1 : ℝ) * (n : ℝ)) *
        u_r * rectCondNumber A ^ 2 * (S / ‖A‖) := by
    have h10β_le_5 : 10 * β ≤ 5 := by linarith
    have ha : ‖R_hat⁻¹‖ * (10 * β) * 2 * ‖A‖ ≤ 240 * (n : ℝ) ^ 2 * u * rectCondNumber A ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hinv_le (mul_le_mul_of_nonneg_left hβ_le_poly (by norm_num))
          (by positivity) (by positivity)) (by norm_num)) (norm_nonneg _)).trans_eq
        (by field_simp; ring)
    have hb_step : (‖R_hat⁻¹‖ * 5 * 2) * ‖f‖ ≤
        40 * c_r * (n : ℝ) ^ 2 * u_r * rectCondNumber A * (S / ‖A‖) :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le
        (by norm_num)) (by norm_num)) hf_le (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp; ring)
    have hb : (‖R_hat⁻¹‖ * 5 * 2) * ‖f‖ ≤
        40 * c_r * (n : ℝ) ^ 2 * u_r * rectCondNumber A ^ 2 * (S / ‖A‖) :=
      hb_step.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hκ_le_sq (by positivity)) (by positivity))
    have hc_term : 5 * (‖R_hat⁻¹‖ ^ 2 * ‖k₁‖) ≤
        80 * (m_k1 : ℝ) * (n : ℝ) * u_r * rectCondNumber A ^ 2 * (S / ‖A‖) :=
      (mul_le_mul_of_nonneg_left hRinv_k₁ (by norm_num)).trans_eq (by ring)
    have hf_t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h10β_le_5 (norm_nonneg R_hat⁻¹)) (zero_le_two : (0 : ℝ) ≤ 2))
      (norm_nonneg f)
    have hk_t := mul_le_mul_of_nonneg_right h10β_le_5 (by positivity : 0 ≤ ‖R_hat⁻¹‖ ^ 2 * ‖k₁‖)
    have h1_raw : ‖R_hat⁻¹‖ * ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ ≤
        (‖R_hat⁻¹‖ * (10 * β) * 2 * ‖A‖) * ‖trueSol A b - x_i‖ +
        ‖R_hat⁻¹‖ * (10 * β) * 2 * ‖f‖ + 10 * β * (‖R_hat⁻¹‖ ^ 2 * ‖k₁‖) :=
      (mul_le_mul_of_nonneg_left hk₂_bound (norm_nonneg R_hat⁻¹)).trans_eq (by ring)
    have h1 : ‖R_hat⁻¹‖ * ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ ≤
        240 * (n : ℝ) ^ 2 * u * rectCondNumber A ^ 2 * ‖trueSol A b - x_i‖ +
        ‖R_hat⁻¹‖ * 5 * 2 * ‖f‖ + 5 * (‖R_hat⁻¹‖ ^ 2 * ‖k₁‖) :=
      h1_raw.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hf_t)
        hk_t)
    linarith [h1, hb, hc_term]
  have hinv_split : (R_hatᵀ * R_hat)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin f + (k₁ + k₂)) =
      (R_hat⁻¹ * (A * R_hat⁻¹)ᵀ).toEuclideanLin f + (R_hat⁻¹ * (R_hat⁻¹)ᵀ).toEuclideanLin k₁ +
      R_hat⁻¹.toEuclideanLin ((R_hat⁻¹)ᵀ.toEuclideanLin k₂) := by
    rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, map_add, map_add,
      ← toEuclideanLin_mul_apply, Matrix.transpose_mul, ← Matrix.mul_assoc R_hat⁻¹,
      toEuclideanLin_mul_apply R_hat⁻¹ (R_hat⁻¹)ᵀ k₂, add_assoc]
  have htot : ‖trueSol A b - x_next‖ ≤
      ‖Matrix.semiNormalIterMatrix A R_hat‖ * ‖trueSol A b - x_i‖ +
      ‖R_hat⁻¹‖ * ‖A * R_hat⁻¹‖ * ‖f‖ + ‖R_hat⁻¹‖ ^ 2 * ‖k₁‖ +
      ‖R_hat⁻¹‖ * ‖(R_hat⁻¹)ᵀ.toEuclideanLin k₂‖ + ‖e‖ := by
    dsimp only [x_next]; rw [semiNormalPerturbedStep_sub_eq, hinv_split]
    have hp2 := (norm_toEuclideanLin_le (R_hat⁻¹ * (A * R_hat⁻¹)ᵀ) f).trans
      (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans_eq
        (by rw [l2_opNorm_transpose_eq])) (norm_nonneg f))
    have hp3 : ‖(R_hat⁻¹ * (R_hat⁻¹)ᵀ).toEuclideanLin k₁‖ ≤ ‖R_hat⁻¹‖ ^ 2 * ‖k₁‖ :=
      (norm_toEuclideanLin_le (R_hat⁻¹ * (R_hat⁻¹)ᵀ) k₁).trans
        (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans_eq
          (by rw [l2_opNorm_transpose_eq]; ring)) (norm_nonneg k₁))
    refine (norm_sub_le _ e).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
    linarith [norm_toEuclideanLin_le (Matrix.semiNormalIterMatrix A R_hat) (trueSol A b - x_i),
      norm_add_le ((R_hat⁻¹ * (A * R_hat⁻¹)ᵀ).toEuclideanLin f +
        (R_hat⁻¹ * (R_hat⁻¹)ᵀ).toEuclideanLin k₁)
        (R_hat⁻¹.toEuclideanLin ((R_hat⁻¹)ᵀ.toEuclideanLin k₂)),
      norm_add_le ((R_hat⁻¹ * (A * R_hat⁻¹)ᵀ).toEuclideanLin f)
        ((R_hat⁻¹ * (R_hat⁻¹)ᵀ).toEuclideanLin k₁),
      hp2, hp3, norm_toEuclideanLin_le R_hat⁻¹ ((R_hat⁻¹)ᵀ.toEuclideanLin k₂)]
  have hsum_c1 : (36 * c * (m : ℝ) + 240) * (n : ℝ) ^ 2 ≤ semiNormalForwardErrorC1 c m n := by
    unfold semiNormalForwardErrorC1
    exact mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 1) (by positivity)
  have hc1_step : ‖Matrix.semiNormalIterMatrix A R_hat‖ * ‖trueSol A b - x_i‖ +
      240 * (n : ℝ) ^ 2 * u * rectCondNumber A ^ 2 * ‖trueSol A b - x_i‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 * ‖trueSol A b - x_i‖ :=
    ((add_le_add (mul_le_mul_of_nonneg_right hM_bound (norm_nonneg _)) le_rfl).trans_eq
      (by ring)).trans ((mul_le_mul_of_nonneg_right hsum_c1
        (by positivity : 0 ≤ u * rectCondNumber A ^ 2 * ‖trueSol A b - x_i‖)).trans_eq (by ring))
  have hc2_step : 8 * c_r * (n : ℝ) ^ 2 * u_r * rectCondNumber A ^ 2 * (S / ‖A‖) +
      16 * (m_k1 : ℝ) * (n : ℝ) * u_r * rectCondNumber A ^ 2 * (S / ‖A‖) +
      (40 * c_r * (n : ℝ) ^ 2 + 80 * (m_k1 : ℝ) * (n : ℝ)) *
        u_r * rectCondNumber A ^ 2 * (S / ‖A‖) ≤ C₂ * u_r * rectCondNumber A ^ 2 * (S / ‖A‖) :=
    ((mul_le_mul_of_nonneg_right hC₂
      (by positivity : 0 ≤ u_r * rectCondNumber A ^ 2 * (S / ‖A‖))).trans_eq' (by ring)).trans_eq
      (by ring)
  linarith [htot, add_le_add (add_le_add (add_le_add (add_le_add
    (le_rfl : ‖Matrix.semiNormalIterMatrix A R_hat‖ * ‖trueSol A b - x_i‖ ≤ _)
    hRinv_f) hRinv_k₁) hk₂_exp) he, hc1_step, hc2_step]

/-- **One-step relative forward error bound for two-precision semi-normal iterative refinement**
(Theorem 3.1):
$$\frac{\|x^* - \widehat{x}_{i+1}\|_2}{\|x^*\|_2} \le
c_1(m, n) u \kappa_2(A)^2 \frac{\|x^* - \widehat{x}_i\|_2}{\|x^*\|_2} +
u \frac{\|\widehat{x}_{i+1}\|_2}{\|x^*\|_2} +
c_2(n) u_r \kappa_2(A)^2 \frac{\|A\|_2 \|\widehat{x}_i\|_2 + \|b\|_2}{\|A\|_2 \|x^*\|_2}.$$ -/
theorem semiNormal_forward_error_bound {m n : ℕ}
    {A E Q Q_tilde : Matrix (Fin m) (Fin n) ℝ} {R R_hat ΔR₁ ΔR₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0)
    (x_i : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin m))
    (k₁ k₂ e : EuclideanSpace ℝ (Fin n)) {c c_r u u_r : ℝ}
    (hc : 0 ≤ c) (hcr : 0 ≤ c_r) (hu : 0 ≤ u) (hur : 0 ≤ u_r)
    (hmn_u : c * ((m * n : ℕ) : ℝ) * u ≤ 1 / 2)
    (hnu : (n : ℝ) * u ≤ 1 / 2) (hnu_r : (n : ℝ) * u_r ≤ 1 / 2)
    (hcn_ur : c_r * (n : ℝ) * u_r ≤ 1 / 2) (hn2_ur : 2 * c_r * (n : ℝ) ^ 2 * u_r ≤ 1)
    (hE : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u * Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) +
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A) ^ 2 < 1)
    (hΔR₁ : ‖ΔR₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hΔR₂ : ‖ΔR₂‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R_hat‖)
    (hβ : Real.sqrt n * FloatingPoint.triGammaConst n u * R_hat.l2CondNumber ≤ 1 / 2)
    (hpert_tri : ((R_hatᵀ + ΔR₁ᵀ) * (R_hat + ΔR₂)).toEuclideanLin
      (semiNormalPerturbedCorrection A R_hat b x_i f (k₁ + k₂)) =
      Aᵀ.toEuclideanLin (semiNormalPerturbedResidual A b x_i f) + k₁)
    (hf : ‖f‖ ≤ Real.sqrt n * FloatingPoint.gammaTilde c_r n u_r * (‖A‖ * ‖x_i‖ + ‖b‖))
    (hk₁ : ‖k₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u_r *
      ‖A‖ * ‖semiNormalPerturbedResidual A b x_i f‖)
    (he : ‖e‖ ≤ u * ‖semiNormalPerturbedStep A R_hat b x_i f (k₁ + k₂) e‖) :
    let x_next := semiNormalPerturbedStep A R_hat b x_i f (k₁ + k₂) e
    ‖trueSol A b - x_next‖ / ‖trueSol A b‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
        (‖trueSol A b - x_i‖ / ‖trueSol A b‖) +
      u * (‖x_next‖ / ‖trueSol A b‖) +
      semiNormalForwardErrorC2 c_r n * u_r * rectCondNumber A ^ 2 *
        ((‖A‖ * ‖x_i‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖)) := by
  have hC₂ : 48 * c_r * (n : ℝ) ^ 2 + 96 * (n : ℝ) * (n : ℝ) ≤
      semiNormalForwardErrorC2 c_r n := by
    unfold semiNormalForwardErrorC2; nlinarith [sq_nonneg (n : ℝ)]
  simpa only [one_mul] using semiNormal_forward_error_general (c_e := 1) hQ hR hA hQ_tilde hAE hx
    x_i f k₁ k₂ e hc hcr hu hur hmn_u hnu hnu_r hcn_ur hn2_ur hC₂ hE hquad hΔR₁ hΔR₂ hβ
    hpert_tri hf hk₁ (by simpa only [one_mul] using he)

end ForwardErrorTheorem

/-! ### 5. Multi-step convergence (Observation 3.2) and CSNE comparison (Section 3.3.1) -/

section MultiStepAndCSNE

private lemma norm_div_le_one_add_sub_div {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖y‖ / ‖x‖ ≤ 1 + ‖x - y‖ / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
  rw [div_le_iff₀ hx_pos, add_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']; exact h1

private lemma norm_b_div_opNorm_mul_trueSol_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hx : trueSol A b ≠ 0) :
    ‖b‖ / (‖A‖ * ‖trueSol A b‖) ≤ 1 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖) := by
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  have hb_le := norm_le_opNorm_mul_trueSol_add_trueResidual A b
  rw [div_le_iff₀ (mul_pos hA_pos hx_pos), add_mul, one_mul,
    div_mul_cancel₀ _ (mul_ne_zero hA_pos.ne' hx_pos.ne')]; linarith

private lemma le_two_mul_of_le_add_mul {e A u : ℝ} (he : 0 ≤ e) (hu : u ≤ 1 / 2)
    (h : e ≤ A + u * e) : e ≤ 2 * A := by nlinarith

/-- Unrolled geometric contraction bound: if $e_{k+1} \le q e_k + \eta$ for all $k < i$ with
$0 \le q < 1$ and $0 \le \eta$, then $e_i \le q^i e_0 + \eta / (1 - q)$. -/
theorem semiNormal_multistep_geometric_bound {e : ℕ → ℝ} {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hη : 0 ≤ η) (hstep : ∀ k, e (k + 1) ≤ q * e k + η) (i : ℕ) :
    e i ≤ q ^ i * e 0 + η / (1 - q) := by
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hne : 1 - q ≠ 0 := hden_pos.ne'
  have h1 : ∀ k : ℕ, e k ≤ q ^ k * e 0 + η * ((1 - q ^ k) / (1 - q)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      refine (hstep k).trans ((add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl).trans_eq ?_)
      rw [pow_succ']; field_simp; ring
  have hq_pow_nn : 0 ≤ q ^ i := pow_nonneg hq0 i
  exact (h1 i).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_self 1 hq_pow_nn : 1 - q ^ i ≤ 1) hden_pos.le)
    hη).trans_eq (by ring)))

/-- **Limiting accuracy of two-precision semi-normal iterative refinement**:
unrolling $i$ iterations using $\|b\|_2 \le \|r^*\|_2 + \|A\|_2 \|x^*\|_2$ yields the
multi-step relative forward error bound and limiting accuracy
$u + c_2(m, n) u_r \kappa_2(A)^2 \left(2 + \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2}\right)$,
which achieves $\mathcal{O}(u)$ under `SemiNormalLimitCond`. -/
theorem semiNormal_multistep_forward_error_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) {c c_r u u_r : ℝ}
    (hc : 0 ≤ c) (hcr : 0 ≤ c_r) (hu : 0 ≤ u) (hur : 0 ≤ u_r)
    (hstep : ∀ k : ℕ,
      ‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖ ≤
        semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
          (‖trueSol A b - x k‖ / ‖trueSol A b‖) +
        u * (‖x (k + 1)‖ / ‖trueSol A b‖) +
        semiNormalForwardErrorC2 c_r n * u_r * rectCondNumber A ^ 2 *
          ((‖A‖ * ‖x k‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖)))
    (hconv : u + semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 +
      semiNormalForwardErrorC2 c_r n * u_r * rectCondNumber A ^ 2 < 1) :
    let q := semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2
    let p := semiNormalForwardErrorC2 c_r n * u_r * rectCondNumber A ^ 2
    let q_eff := (q + p) / (1 - u)
    let floor_num := u + p * (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))
    0 ≤ q_eff ∧ q_eff < 1 ∧
      (∀ i : ℕ, ‖trueSol A b - x i‖ / ‖trueSol A b‖ ≤
        q_eff ^ i * (‖trueSol A b - x 0‖ / ‖trueSol A b‖) +
          floor_num / (1 - u - q - p)) ∧
      (u_r * rectCondNumber A ^ 2 * (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u →
        floor_num ≤ (1 + semiNormalForwardErrorC2 c_r n) * u) ∧
      (0 < u → u_r = u ^ 2 →
        rectCondNumber A ^ 2 * (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u⁻¹ →
        floor_num ≤ (1 + semiNormalForwardErrorC2 c_r n) * u) := by
  intro q p q_eff floor_num
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hA_ne : ‖A‖ ≠ 0 := (norm_pos_iff.mpr hAne).ne'
  have hx_ne : ‖trueSol A b‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  have hq_nn : 0 ≤ q :=
    mul_nonneg (mul_nonneg (semiNormal_forward_error_c1_pos hc m n).le hu) (sq_nonneg _)
  have hp_nn : 0 ≤ p :=
    mul_nonneg (mul_nonneg (semiNormal_forward_error_c2_pos hcr n).le hur) (sq_nonneg _)
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (by linarith)
  have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
  have hqeff_nn : 0 ≤ q_eff := div_nonneg (add_nonneg hq_nn hp_nn) h1u_pos.le
  have hqeff_lt1 : q_eff < 1 := by rw [div_lt_one h1u_pos]; linarith
  have hfloor_nn : 0 ≤ floor_num := by dsimp only [floor_num]; positivity
  have hrec_step : ∀ k : ℕ, ‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖ ≤
      q_eff * (‖trueSol A b - x k‖ / ‖trueSol A b‖) + floor_num / (1 - u) := by
    intro k
    have hsplit : (‖A‖ * ‖x k‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖) =
        ‖x k‖ / ‖trueSol A b‖ + ‖b‖ / (‖A‖ * ‖trueSol A b‖) := by field_simp
    have hb_div := norm_b_div_opNorm_mul_trueSol_le A b hx
    have hb_ratio : (‖A‖ * ‖x k‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖) ≤
        ‖trueSol A b - x k‖ / ‖trueSol A b‖ + (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) := by
      linarith [norm_div_le_one_add_sub_div (y := x k) hx]
    have hk_raw := (hstep k).trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (norm_div_le_one_add_sub_div (y := x (k + 1)) hx) hu))
      (mul_le_mul_of_nonneg_left hb_ratio hp_nn))
    refine le_of_mul_le_mul_right ?_ h1u_pos
    have hmul : (q_eff * (‖trueSol A b - x k‖ / ‖trueSol A b‖) + floor_num / (1 - u)) * (1 - u) =
        (q + p) * (‖trueSol A b - x k‖ / ‖trueSol A b‖) + floor_num := by
      dsimp only [q_eff]; field_simp
    rw [hmul]; dsimp only [floor_num]
    have hsub_u : (‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖) * (1 - u) =
        ‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖ -
          u * (‖trueSol A b - x (k + 1)‖ / ‖trueSol A b‖) := by ring
    rw [hsub_u]; linarith
  have hfloor_of_ur : u_r * rectCondNumber A ^ 2 *
      (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < u →
      floor_num ≤ (1 + semiNormalForwardErrorC2 c_r n) * u := by
    intro hcond_ur; dsimp only [floor_num, p]
    have h1 := mul_le_mul_of_nonneg_left hcond_ur.le (semiNormal_forward_error_c2_pos hcr n).le
    linarith [show semiNormalForwardErrorC2 c_r n * u_r * rectCondNumber A ^ 2 *
      (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) = semiNormalForwardErrorC2 c_r n *
        (u_r * rectCondNumber A ^ 2 * (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))) by ring]
  refine ⟨hqeff_nn, hqeff_lt1, fun i ↦ ?_, hfloor_of_ur, fun hu_pos hur_sq hcond_u2 ↦ ?_⟩
  · have hgeo := semiNormal_multistep_geometric_bound
      (e := fun k ↦ ‖trueSol A b - x k‖ / ‖trueSol A b‖) hqeff_nn hqeff_lt1
      (div_nonneg hfloor_nn h1u_pos.le) hrec_step i
    have hden_eq : (1 - u) * (1 - q_eff) = 1 - u - q - p := by dsimp only [q_eff]; field_simp; ring
    rwa [div_div, hden_eq] at hgeo
  · refine hfloor_of_ur ?_
    calc u_r * rectCondNumber A ^ 2 * (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))
        = u * (rectCondNumber A ^ 2 *
            (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))) * u := by rw [hur_sq]; ring
      _ < u * u⁻¹ * u := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcond_u2 hu_pos) hu_pos
      _ = u := by rw [mul_inv_cancel₀ hu_pos.ne', one_mul]

/-- **Corrected semi-normal equations (CSNE) one-step forward error bound**:
from $\|x^* - x_0\|_2 \le c_0 u \kappa_2(A)(\|x^*\|_2 + \|b\|_2 / \|A\|_2)$, one refinement
step satisfies the cubic-$\kappa_2(A)$ bound. -/
theorem csne_one_step_forward_error_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {c c_r c₀ u u_r : ℝ}
    (hc : 0 ≤ c) (hcr : 0 ≤ c_r) (hc₀ : 0 ≤ c₀) (hu : 0 ≤ u) (hur : 0 ≤ u_r)
    (hx₀ : ‖trueSol A b - x₀‖ ≤ c₀ * u * rectCondNumber A * (‖trueSol A b‖ + ‖b‖ / ‖A‖))
    (hstep : ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
        (‖trueSol A b - x₀‖ / ‖trueSol A b‖) +
      u * (‖x₁‖ / ‖trueSol A b‖) +
      semiNormalForwardErrorC2 c_r n * u_r * rectCondNumber A ^ 2 *
        ((‖A‖ * ‖x₀‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖))) :
    let ρ_r := ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)
    ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      (semiNormalForwardErrorC1 c m n * c₀) * u ^ 2 * rectCondNumber A ^ 3 * (2 + ρ_r) +
      u * (‖x₁‖ / ‖trueSol A b‖) +
      semiNormalForwardErrorC2 c_r n * u_r * rectCondNumber A ^ 2 *
        ((1 + c₀ * u * rectCondNumber A) * (2 + ρ_r)) := by
  intro ρ_r
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hA_ne : ‖A‖ ≠ 0 := (norm_pos_iff.mpr hAne).ne'
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  have hx_ne : ‖trueSol A b‖ ≠ 0 := hx_pos.ne'
  have hb_div : ‖b‖ / (‖A‖ * ‖trueSol A b‖) ≤ 1 + ρ_r :=
    norm_b_div_opNorm_mul_trueSol_le A b hx
  have h1b : (‖trueSol A b‖ + ‖b‖ / ‖A‖) / ‖trueSol A b‖ ≤ 2 + ρ_r := by
    rw [add_div, div_self hx_ne, div_div]; linarith
  have hx₀_rel : ‖trueSol A b - x₀‖ / ‖trueSol A b‖ ≤ c₀ * u * rectCondNumber A * (2 + ρ_r) :=
    ((div_le_div_of_nonneg_right hx₀ hx_pos.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left h1b (mul_nonneg (mul_nonneg hc₀ hu) (rectCondNumber_nonneg A)))
  have hterm1 : semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
      (‖trueSol A b - x₀‖ / ‖trueSol A b‖) ≤
      (semiNormalForwardErrorC1 c m n * c₀) * u ^ 2 * rectCondNumber A ^ 3 * (2 + ρ_r) :=
    (mul_le_mul_of_nonneg_left hx₀_rel
      (mul_nonneg (mul_nonneg (semiNormal_forward_error_c1_pos hc m n).le hu)
        (sq_nonneg _))).trans_eq (by ring)
  have hterm3_ratio : (‖A‖ * ‖x₀‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖) ≤
      (1 + c₀ * u * rectCondNumber A) * (2 + ρ_r) := by
    have hx₀_div : ‖x₀‖ / ‖trueSol A b‖ ≤ 1 + c₀ * u * rectCondNumber A * (2 + ρ_r) :=
      (norm_div_le_one_add_sub_div (y := x₀) hx).trans (add_le_add le_rfl hx₀_rel)
    have hsplit : (‖A‖ * ‖x₀‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖) =
        ‖x₀‖ / ‖trueSol A b‖ + ‖b‖ / (‖A‖ * ‖trueSol A b‖) := by field_simp
    have hρ_nn : 0 ≤ ρ_r := div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hx_pos.le)
    nlinarith
  have hterm3 := mul_le_mul_of_nonneg_left hterm3_ratio
    (mul_nonneg (mul_nonneg (semiNormal_forward_error_c2_pos hcr n).le hur)
      (sq_nonneg (rectCondNumber A)))
  exact hstep.trans (add_le_add (add_le_add hterm1 le_rfl) hterm3)

/-- **CSNE working-precision condition**:
when $u_r = u^2$ and $u \kappa_2(A)^3 \left(2 + \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2}\right) < 1$
($u \le 1/2$), one CSNE step achieves $\mathcal{O}(u)$ relative forward error. -/
theorem csne_working_precision_of_cond {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {c c_r c₀ u : ℝ}
    (hc : 0 ≤ c) (hcr : 0 ≤ c_r) (hc₀ : 0 ≤ c₀) (hu : 0 ≤ u) (hu_half : u ≤ 1 / 2)
    (hx₀ : ‖trueSol A b - x₀‖ ≤ c₀ * u * rectCondNumber A * (‖trueSol A b‖ + ‖b‖ / ‖A‖))
    (hstep : ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
        (‖trueSol A b - x₀‖ / ‖trueSol A b‖) +
      u * (‖x₁‖ / ‖trueSol A b‖) +
      semiNormalForwardErrorC2 c_r n * u ^ 2 * rectCondNumber A ^ 2 *
        ((‖A‖ * ‖x₀‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖)))
    (hcsne : u * rectCondNumber A ^ 3 *
      (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < 1) :
    ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      2 * (1 + semiNormalForwardErrorC1 c m n * c₀ +
        semiNormalForwardErrorC2 c_r n * (1 + c₀)) * u := by
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  have hκ_ge : 1 ≤ rectCondNumber A := Matrix.one_le_rectCondNumber_of_ne_zero hAne
  set ρ_r := ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)
  have hρ_nn : 0 ≤ ρ_r := div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hx_pos.le)
  have hκ_le_sq : rectCondNumber A ≤ rectCondNumber A ^ 2 := by nlinarith
  have hκ2_le_κ3 : rectCondNumber A ^ 2 ≤ rectCondNumber A ^ 3 := by nlinarith
  have hc1_nn := (semiNormal_forward_error_c1_pos hc m n).le
  have hc2_nn := (semiNormal_forward_error_c2_pos hcr n).le
  have hcsne_le : u * rectCondNumber A ^ 3 * (2 + ρ_r) ≤ 1 := hcsne.le
  have h1 : (semiNormalForwardErrorC1 c m n * c₀) * u ^ 2 * rectCondNumber A ^ 3 * (2 + ρ_r) ≤
      (semiNormalForwardErrorC1 c m n * c₀) * u :=
    ((mul_le_mul_of_nonneg_left hcsne_le (mul_nonneg (mul_nonneg hc1_nn hc₀) hu)).trans_eq
      (mul_one _)).trans_eq' (by ring)
  have hcuκ : u * rectCondNumber A ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hκ_le_sq.trans hκ2_le_κ3) hu).trans
      ((le_mul_of_one_le_right (mul_nonneg hu (pow_nonneg (rectCondNumber_nonneg A) 3))
        (by linarith)).trans hcsne_le)
  have hκ2_term : u * rectCondNumber A ^ 2 * (2 + ρ_r) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ2_le_κ3 hu) (by linarith)).trans
      hcsne_le
  have hfactor : (1 + c₀ * u * rectCondNumber A) * (2 + ρ_r) ≤ (1 + c₀) * (2 + ρ_r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h2a : semiNormalForwardErrorC2 c_r n * u ^ 2 * rectCondNumber A ^ 2 *
      ((1 + c₀ * u * rectCondNumber A) * (2 + ρ_r)) ≤
      (semiNormalForwardErrorC2 c_r n * (1 + c₀) * u) *
        (u * rectCondNumber A ^ 2 * (2 + ρ_r)) :=
    (mul_le_mul_of_nonneg_left hfactor
      (mul_nonneg (mul_nonneg hc2_nn (sq_nonneg u)) (sq_nonneg (rectCondNumber A)))).trans_eq
        (by ring)
  have h2 : semiNormalForwardErrorC2 c_r n * u ^ 2 * rectCondNumber A ^ 2 *
      ((1 + c₀ * u * rectCondNumber A) * (2 + ρ_r)) ≤
      semiNormalForwardErrorC2 c_r n * (1 + c₀) * u :=
    h2a.trans ((mul_le_mul_of_nonneg_left hκ2_term
      (mul_nonneg (mul_nonneg hc2_nn (by linarith)) hu)).trans_eq (mul_one _))
  have hbase := csne_one_step_forward_error_bound hx x₀ x₁ hc hcr hc₀ hu (sq_nonneg u) hx₀ hstep
  dsimp only at hbase
  have hmul_u := mul_le_mul_of_nonneg_left (norm_div_le_one_add_sub_div (y := x₁) hx) hu
  have hsum := hbase.trans (add_le_add (add_le_add h1 hmul_u) h2)
  have hraw : ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      2 * ((1 + semiNormalForwardErrorC1 c m n * c₀ +
        semiNormalForwardErrorC2 c_r n * (1 + c₀)) * u) :=
    le_two_mul_of_le_add_mul (div_nonneg (norm_nonneg (trueSol A b - x₁)) hx_pos.le) hu_half
      (by linarith)
  exact hraw.trans_eq (by ring)

/-- **Uniform-precision ($u_r = u$) CSNE precision floor**:
when $u_r = u$ and $c_0 u \kappa_2(A) \le 1$, the single-step CSNE relative forward error is
governed by $u \kappa_2(A)^2 \left(2 + \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2}\right)$. -/
theorem csne_uniform_precision_floor {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) {c c_r c₀ u : ℝ}
    (hc : 0 ≤ c) (hcr : 0 ≤ c_r) (hc₀ : 0 ≤ c₀) (hu : 0 ≤ u) (hu_half : u ≤ 1 / 2)
    (hc₀_uκ : c₀ * u * rectCondNumber A ≤ 1)
    (hx₀ : ‖trueSol A b - x₀‖ ≤ c₀ * u * rectCondNumber A * (‖trueSol A b‖ + ‖b‖ / ‖A‖))
    (hstep : ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      semiNormalForwardErrorC1 c m n * u * rectCondNumber A ^ 2 *
        (‖trueSol A b - x₀‖ / ‖trueSol A b‖) +
      u * (‖x₁‖ / ‖trueSol A b‖) +
      semiNormalForwardErrorC2 c_r n * u * rectCondNumber A ^ 2 *
        ((‖A‖ * ‖x₀‖ + ‖b‖) / (‖A‖ * ‖trueSol A b‖))) :
    let floor_term := u * rectCondNumber A ^ 2 *
      (2 + ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖))
    ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      2 * (semiNormalForwardErrorC1 c m n * c₀ * u * rectCondNumber A +
        2 * semiNormalForwardErrorC2 c_r n) * floor_term + 2 * u := by
  intro floor_term
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  set ρ_r := ‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)
  have hρ_nn : 0 ≤ ρ_r := div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hx_pos.le)
  have hc2_nn := (semiNormal_forward_error_c2_pos hcr n).le
  have hbase := csne_one_step_forward_error_bound hx x₀ x₁ hc hcr hc₀ hu hu hx₀ hstep
  dsimp only at hbase
  have h1 : (semiNormalForwardErrorC1 c m n * c₀) * u ^ 2 * rectCondNumber A ^ 3 * (2 + ρ_r) =
      (semiNormalForwardErrorC1 c m n * c₀ * u * rectCondNumber A) * floor_term := by
    dsimp only [floor_term, ρ_r]; ring
  have hfactor : (1 + c₀ * u * rectCondNumber A) * (2 + ρ_r) ≤ 2 * (2 + ρ_r) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2a : semiNormalForwardErrorC2 c_r n * u * rectCondNumber A ^ 2 *
      ((1 + c₀ * u * rectCondNumber A) * (2 + ρ_r)) ≤
      semiNormalForwardErrorC2 c_r n * u * rectCondNumber A ^ 2 * (2 * (2 + ρ_r)) :=
    mul_le_mul_of_nonneg_left hfactor
      (mul_nonneg (mul_nonneg hc2_nn hu) (sq_nonneg (rectCondNumber A)))
  have h2 : semiNormalForwardErrorC2 c_r n * u * rectCondNumber A ^ 2 *
      ((1 + c₀ * u * rectCondNumber A) * (2 + ρ_r)) ≤
      (2 * semiNormalForwardErrorC2 c_r n) * floor_term :=
    h2a.trans_eq (by dsimp only [floor_term, ρ_r]; ring)
  have hmul_u := mul_le_mul_of_nonneg_left (norm_div_le_one_add_sub_div (y := x₁) hx) hu
  dsimp only [ρ_r] at h1
  have hsum := hbase.trans (add_le_add (add_le_add h1.le hmul_u) h2)
  dsimp only [floor_term] at h1 h2 hsum
  have hraw : ‖trueSol A b - x₁‖ / ‖trueSol A b‖ ≤
      2 * ((semiNormalForwardErrorC1 c m n * c₀ * u * rectCondNumber A +
        2 * semiNormalForwardErrorC2 c_r n) * floor_term + u) :=
    le_two_mul_of_le_add_mul (div_nonneg (norm_nonneg (trueSol A b - x₁)) hx_pos.le) hu_half
      (by linarith)
  exact hraw.trans_eq (by ring)

end MultiStepAndCSNE

end Papers.arxiv_2405_18363
