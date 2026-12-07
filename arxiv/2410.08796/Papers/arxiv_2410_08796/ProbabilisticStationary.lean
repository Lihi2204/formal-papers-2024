module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Mohamed Adil, Jon Cockayne,
   "Calibrated Computation-Aware Gaussian Processes", arXiv:2410.08796 (v2),
   https://arxiv.org/abs/2410.08796v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2410_08796.GpModel

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Probabilistic Stationary Iterative Methods, Inverse-Prior Downdates, and Gauss–Seidel

This module formalizes probabilistic stationary iterative methods (PSIMs), the inverse-prior
precision downdate recurrence for completely consistent linear stationary iterations, end-to-end
strong calibration of computation-aware Gaussian processes driven by completely consistent PSIMs,
and the forward Gauss–Seidel splitting, downdate simplification, and global convergence on
symmetric positive-definite Gramians from `arXiv:2410.08796v2`, verified under standard Lean
axioms.

In particular, `isStronglyCalibrated_psim` establishes strong calibration of completely consistent
PSIMs unconditionally for every square matrix `M = 1 - Mtilde * G`, strengthening the complex
diagonalizability condition cited in `main.tex:283`.

## Main declarations

* `Papers.arxiv_2410_08796.psimStep`, `psimMean`, `psimCov`: affine stationary iteration step,
  mean iterate from zero, and pushforward covariance `(M ^ m) * Sigma0 * (M ^ m)ᵀ`.
* `Papers.arxiv_2410_08796.psimStep_iterate_eq`, `psimMean_eq_sum`,
  `map_psimStep_iterate_multivariateGaussian`: closed-form iterate expansion and multivariate
  Gaussian pushforward law.
* `Papers.arxiv_2410_08796.psimStep_fixed_iff`, `psimMean_sub_inv`,
  `isStronglyCalibrated_psim`: fixed-point consistency, exact error `-((1 - Mtilde * G) ^ m) v`,
  and unconditional strong calibration under the inverse prior `N(0, G⁻¹)`.
* `Papers.arxiv_2410_08796.psimDowndate`, `prop_pim_itergp`, `isStronglyCalibrated_cagp_psim`:
  inverse-prior precision downdate recurrence `G⁻¹ - psimDowndate G Mtilde m`, closed-form finite
  sum, and end-to-end strong calibration of CAGP with any completely consistent PSIM.
* `Papers.arxiv_2410_08796.gsLower`, `gsStrictUpper`, `gsMean`, `gsDowndate`,
  `gs_base_downdate_eq`, `gsDowndate_succ`, `gsDowndate_eq_sum`: forward Gauss–Seidel triangular
  decomposition `G = L + U` and simplified precision downdate recurrence and sum.
* `Papers.arxiv_2410_08796.tendsto_gaussSeidelMatrix_pow`, `tendsto_gsStep_iterate`,
  `tendsto_gsMean`, `tendsto_gsDowndate`: spectral-radius contraction and global convergence of
  forward Gauss–Seidel iterates, posterior covariances, and precision downdates for SPD `G`.

## Source correspondence

* `main.tex` and `supplement.tex` (`arXiv:2410.08796v2`):
  * `\label{sec:PIMs}`, `\label{eq:psim_cov}` (`main.tex:266-289`): `psimStep`, `psimMean`,
    `psimCov`, `psimMean_eq_sum`, `psimStep_iterate_eq`,
    `map_psimStep_iterate_multivariateGaussian`, `isStronglyCalibrated_psim`.
  * `\label{sec:inverse_pims}`, `\label{prop:pim_itergp}`
    (`main.tex:338-359`, `supplement.tex:344-365`): `psimStep_fixed_iff`, `psimMean_sub_inv`,
    `psimDowndate`, `psimCov_eq_inv_sub_psimDowndate`, `prop_pim_itergp`,
    `isStronglyCalibrated_cagp_psim`.
  * `\label{sec:GaussSeidal}` (`main.tex:367-390`): `gsLower`, `gsStrictUpper`, `gsMean`,
    `gsDowndate`, `gs_base_downdate_eq`, `gsDowndate_succ`, `gsDowndate_eq_sum`,
    `tendsto_gaussSeidelMatrix_pow`, `tendsto_gsStep_iterate`, `tendsto_gsMean`,
    `tendsto_gsDowndate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace MatrixOrder NNReal Topology ComplexOrder

namespace Papers.arxiv_2410_08796

/-! ### 1. Affine Stationary Iterations and Probabilistic Pushforward -/

section PsimGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  DFunLike.congr_fun (Matrix.toLpLin_mul 2 2 2 A B) x

private lemma toEuclideanLin_sub_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_neg_apply (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (-A).toEuclideanLin x = -A.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_zero_apply (x : EuclideanSpace ℝ ι) :
    (0 : Matrix ι ι ℝ).toEuclideanLin x = 0 := by ext i; simp

/-- One step `v ↦ M v + g` of an affine stationary linear iterative method. -/
@[expose] def psimStep (M : Matrix ι ι ℝ) (g v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  M.toEuclideanLin v + g

/-- Unapplied unfolding equation for `psimStep`. -/
theorem psimStep_def (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    psimStep M g = fun v ↦ M.toEuclideanLin v + g := rfl

/-- Evaluation of `psimStep`. -/
@[simp] theorem psimStep_apply (M : Matrix ι ι ℝ) (g v : EuclideanSpace ℝ ι) :
    psimStep M g v = M.toEuclideanLin v + g := rfl

/-- Mean iterate `v_m = (psimStep M g)^[m] 0` started at the origin. -/
@[expose] def psimMean (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (m : ℕ) :
    EuclideanSpace ℝ ι := (psimStep M g)^[m] 0

/-- Unfolding equation for `psimMean`. -/
theorem psimMean_def (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (m : ℕ) :
    psimMean M g m = (psimStep M g)^[m] 0 := rfl

/-- Initial value `psimMean M g 0 = 0`. -/
@[simp] theorem psimMean_zero (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    psimMean M g 0 = 0 := rfl

/-- One-step recurrence `v_{m+1} = M v_m + g` for `psimMean`. -/
theorem psimMean_succ (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (m : ℕ) :
    psimMean M g (m + 1) = psimStep M g (psimMean M g m) :=
  Function.iterate_succ_apply' (psimStep M g) m 0

/-- First iterate `psimMean M g 1 = g`. -/
@[simp] theorem psimMean_one (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    psimMean M g 1 = g := by simp [psimMean_def]

/-- Decomposition `(psimStep M g)^[m] v = (M ^ m) v + psimMean M g m` for arbitrary `v`. -/
theorem psimStep_iterate_eq (M : Matrix ι ι ℝ) (g v : EuclideanSpace ℝ ι) (m : ℕ) :
    (psimStep M g)^[m] v = (M ^ m).toEuclideanLin v + psimMean M g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, psimMean_succ, psimStep_apply, psimStep_apply,
      LinearMap.map_add, pow_succ', toEuclideanLin_mul_apply]; abel

/-- Explicit finite sum `psimMean M g m = ∑ i ∈ Finset.range m, (M ^ i) g`. -/
theorem psimMean_eq_sum (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (m : ℕ) :
    psimMean M g m = ∑ i ∈ Finset.range m, (M ^ i).toEuclideanLin g := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [psimMean_succ, psimStep_apply, ih, map_sum, Finset.sum_range_succ']
    simp only [pow_succ', toEuclideanLin_mul_apply, pow_zero, Matrix.toLpLin_one,
      LinearMap.id_apply]

/-- Pushforward covariance matrix `C_m = (M ^ m) * Sigma0 * (M ^ m)ᵀ` after `m` steps. -/
@[expose] def psimCov (M Sigma0 : Matrix ι ι ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  (M ^ m) * Sigma0 * ((M ^ m)ᵀ)

/-- Unfolding equation for `psimCov`. -/
theorem psimCov_def (M Sigma0 : Matrix ι ι ℝ) (m : ℕ) :
    psimCov M Sigma0 m = (M ^ m) * Sigma0 * ((M ^ m)ᵀ) := rfl

/-- Initial covariance `psimCov M Sigma0 0 = Sigma0`. -/
@[simp] theorem psimCov_zero (M Sigma0 : Matrix ι ι ℝ) :
    psimCov M Sigma0 0 = Sigma0 := by simp [psimCov_def]

/-- Equivalent form `(M ^ m) * Sigma0 * ((Mᵀ) ^ m)` with power outside the transpose. -/
theorem psimCov_eq_mul_transpose_pow (M Sigma0 : Matrix ι ι ℝ) (m : ℕ) :
    psimCov M Sigma0 m = (M ^ m) * Sigma0 * ((Mᵀ) ^ m) := by
  rw [psimCov_def, Matrix.transpose_pow]

/-- One-step covariance congruence recurrence `C_{m+1} = M * C_m * Mᵀ`. -/
theorem psimCov_succ (M Sigma0 : Matrix ι ι ℝ) (m : ℕ) :
    psimCov M Sigma0 (m + 1) = M * psimCov M Sigma0 m * Mᵀ := by
  rw [psimCov_def, psimCov_def, pow_succ' M m, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of `psimCov M Sigma0 m` whenever `Sigma0.PosSemidef`. -/
theorem posSemidef_psimCov (M : Matrix ι ι ℝ) {Sigma0 : Matrix ι ι ℝ}
    (hSigma0 : Sigma0.PosSemidef) (m : ℕ) : (psimCov M Sigma0 m).PosSemidef := by
  simpa only [psimCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSigma0.mul_mul_conjTranspose_same (M ^ m)

/-- Pushing forward `N(v0, Sigma0)` through `(psimStep M g)^[m]` yields
`N((M ^ m) v0 + psimMean M g m, psimCov M Sigma0 m)`. -/
theorem map_psimStep_iterate_multivariateGaussian (M : Matrix ι ι ℝ)
    (g v0 : EuclideanSpace ℝ ι) {Sigma0 : Matrix ι ι ℝ} (hSigma0 : Sigma0.PosSemidef) (m : ℕ) :
    (multivariateGaussian v0 Sigma0).map (psimStep M g)^[m] =
      multivariateGaussian ((M ^ m).toEuclideanLin v0 + psimMean M g m) (psimCov M Sigma0 m) := by
  rw [show (psimStep M g)^[m] = fun v ↦ (M ^ m).toEuclideanLin v + psimMean M g m from
      funext fun v ↦ psimStep_iterate_eq M g v m,
    TauCeti.Probability.map_affine_multivariateGaussian v0 hSigma0 (M ^ m) (psimMean M g m),
    psimCov_def]

/-- Centered Gaussian pushforward `(multivariateGaussian 0 Sigma0).map (psimStep M g)^[m] =
multivariateGaussian (psimMean M g m) (psimCov M Sigma0 m)`. -/
theorem map_psimStep_iterate_multivariateGaussian_zero (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) {Sigma0 : Matrix ι ι ℝ} (hSigma0 : Sigma0.PosSemidef) (m : ℕ) :
    (multivariateGaussian 0 Sigma0).map (psimStep M g)^[m] =
      multivariateGaussian (psimMean M g m) (psimCov M Sigma0 m) := by
  simpa only [LinearMap.map_zero, zero_add] using
    map_psimStep_iterate_multivariateGaussian M g 0 hSigma0 m

/-- Complete consistency of `M = 1 - Mtilde * G` and `g = Mtilde b`: when `IsUnit Mtilde`, fixed
points of `psimStep (1 - Mtilde * G) (Mtilde b)` coincide with solutions of `G x = b`. -/
theorem psimStep_fixed_iff {G Mtilde : Matrix ι ι ℝ} (hMtilde : IsUnit Mtilde)
    (b x : EuclideanSpace ℝ ι) :
    psimStep (1 - Mtilde * G) (Mtilde.toEuclideanLin b) x = x ↔ G.toEuclideanLin x = b := by
  have hdet : IsUnit Mtilde.det := (Matrix.isUnit_iff_isUnit_det Mtilde).mp hMtilde
  have hstep : psimStep (1 - Mtilde * G) (Mtilde.toEuclideanLin b) x =
      x + Mtilde.toEuclideanLin (b - G.toEuclideanLin x) := by
    rw [psimStep_apply, toEuclideanLin_sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      toEuclideanLin_mul_apply, LinearMap.map_sub]; abel
  rw [hstep, add_eq_left]
  refine ⟨fun h0 ↦ ?_, fun hGx ↦ by rw [hGx, sub_self, LinearMap.map_zero]⟩
  have hinv := congrArg Mtilde⁻¹.toEuclideanLin h0
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul Mtilde hdet, Matrix.toLpLin_one,
    LinearMap.id_apply, LinearMap.map_zero] at hinv
  exact (sub_eq_zero.mp hinv).symm

/-- Fixed-point characterization against `G⁻¹ b` when both `G` and `Mtilde` are nonsingular. -/
theorem psimStep_fixed_iff_eq_inv {G Mtilde : Matrix ι ι ℝ} (hG : IsUnit G)
    (hMtilde : IsUnit Mtilde) (b x : EuclideanSpace ℝ ι) :
    psimStep (1 - Mtilde * G) (Mtilde.toEuclideanLin b) x = x ↔ x = G⁻¹.toEuclideanLin b := by
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [psimStep_fixed_iff hMtilde]; refine ⟨fun hGx ↦ ?_, fun hx ↦ ?_⟩
  · simpa only [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul G hdetG, Matrix.toLpLin_one,
      LinearMap.id_apply] using congrArg G⁻¹.toEuclideanLin hGx
  · rw [hx, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv G hdetG, Matrix.toLpLin_one,
      LinearMap.id_apply]

/-- Exact error formula `psimMean (1 - Mtilde * G) (Mtilde b) m - G⁻¹ b =
-((1 - Mtilde * G) ^ m) (G⁻¹ b)` on nonsingular `G`. -/
theorem psimMean_sub_inv {G : Matrix ι ι ℝ} (hG : IsUnit G) (Mtilde : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (m : ℕ) :
    psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin b) m - G⁻¹.toEuclideanLin b =
      -((1 - Mtilde * G) ^ m).toEuclideanLin (G⁻¹.toEuclideanLin b) := by
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  set xStar : EuclideanSpace ℝ ι := G⁻¹.toEuclideanLin b
  have hGx : G.toEuclideanLin xStar = b := by
    dsimp only [xStar]; rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv G hdetG,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hfix : psimStep (1 - Mtilde * G) (Mtilde.toEuclideanLin b) xStar = xStar := by
    rw [psimStep_apply, toEuclideanLin_sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      toEuclideanLin_mul_apply, hGx]; abel
  have hexp := (Function.iterate_fixed hfix m).symm.trans
    (psimStep_iterate_eq (1 - Mtilde * G) (Mtilde.toEuclideanLin b) xStar m)
  calc psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin b) m - xStar
      = psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin b) m -
          (((1 - Mtilde * G) ^ m).toEuclideanLin xStar +
            psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin b) m) := congrArg _ hexp
    _ = -((1 - Mtilde * G) ^ m).toEuclideanLin xStar := by abel

/-- **Unconditional strong calibration of PSIMs under the inverse prior**: if `G` is positive
definite and `v ~ N(0, G⁻¹)`, then `(psimMean (1 - Mtilde * G) (Mtilde (G v)) m,
psimCov (1 - Mtilde * G) G⁻¹ m)` is strongly calibrated for `v` for all `Mtilde` and `m : ℕ`. -/
theorem isStronglyCalibrated_psim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → EuclideanSpace ℝ ι} {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (Mtilde : Matrix ι ι ℝ) (m : ℕ) (hv : HasLaw v (multivariateGaussian 0 G⁻¹) P) :
    IsStronglyCalibrated P v
      (fun ω ↦ psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin (G.toEuclideanLin (v ω))) m)
      (psimCov (1 - Mtilde * G) G⁻¹ m) := by
  set M : Matrix ι ι ℝ := 1 - Mtilde * G
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hpsd : (psimCov M G⁻¹ m).PosSemidef := posSemidef_psimCov M hG.inv.posSemidef m
  rw [isStronglyCalibrated_iff_sub_hasLaw hpsd]
  have haff :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ (-(M ^ m)).toEuclideanLin x + 0)
        (multivariateGaussian ((-(M ^ m)).toEuclideanLin 0 + 0)
          ((-(M ^ m)) * G⁻¹ * (-(M ^ m))ᵀ)) (multivariateGaussian 0 G⁻¹) :=
    ⟨by fun_prop,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hG.inv.posSemidef (-(M ^ m)) 0⟩
  have hcov : (-(M ^ m)) * G⁻¹ * (-(M ^ m))ᵀ = psimCov M G⁻¹ m := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, psimCov_def]
  rw [hcov, add_zero, LinearMap.map_zero] at haff
  refine (haff.fun_comp hv).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hv_eq : G⁻¹.toEuclideanLin (G.toEuclideanLin (v ω)) = v ω := by
    rw [← toEuclideanLin_mul_apply G⁻¹ G, Matrix.nonsing_inv_mul G hdetG, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have herr := psimMean_sub_inv hG.isUnit Mtilde (G.toEuclideanLin (v ω)) m
  rw [hv_eq] at herr; dsimp only [Function.comp_apply]
  rw [add_zero, herr, toEuclideanLin_neg_apply]

/-- Right-hand-side formulation of `isStronglyCalibrated_psim` when `G⁻¹ b ~ N(0, G⁻¹)`. -/
theorem isStronglyCalibrated_psim_of_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → EuclideanSpace ℝ ι} {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (Mtilde : Matrix ι ι ℝ) (m : ℕ)
    (hv : HasLaw (fun ω ↦ G⁻¹.toEuclideanLin (b ω)) (multivariateGaussian 0 G⁻¹) P) :
    IsStronglyCalibrated P (fun ω ↦ G⁻¹.toEuclideanLin (b ω))
      (fun ω ↦ psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin (b ω)) m)
      (psimCov (1 - Mtilde * G) G⁻¹ m) := by
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hcal := isStronglyCalibrated_psim hG Mtilde m hv
  have hfun : (fun ω ↦ psimMean (1 - Mtilde * G)
      (Mtilde.toEuclideanLin (G.toEuclideanLin (G⁻¹.toEuclideanLin (b ω)))) m) =
      fun ω ↦ psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin (b ω)) m := by
    funext ω
    rw [← toEuclideanLin_mul_apply G G⁻¹ (b ω), Matrix.mul_nonsing_inv G hdetG,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rwa [hfun] at hcal

end PsimGeneral

/-! ### 2. Inverse-Prior Downdate Recurrence and End-to-End CAGP-PSIM Calibration -/

section InversePriorDowndate

variable {𝒟 ι κ Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Precision downdate `D_m` for a PSIM with `M = 1 - Mtilde * G`, defined by `D_0 = 0` and
`D_{m+1} = Mtilde + Mtildeᵀ - Mtilde G Mtildeᵀ + (1 - Mtilde G) D_m (1 - Mtilde G)ᵀ`. -/
@[expose] def psimDowndate (G Mtilde : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | m + 1 =>
    Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ +
      (1 - Mtilde * G) * psimDowndate G Mtilde m * (1 - Mtilde * G)ᵀ

/-- Initial precision downdate `psimDowndate G Mtilde 0 = 0`. -/
@[simp] theorem psimDowndate_zero (G Mtilde : Matrix ι ι ℝ) : psimDowndate G Mtilde 0 = 0 := rfl

/-- One-step recurrence equation for `psimDowndate`. -/
theorem psimDowndate_succ (G Mtilde : Matrix ι ι ℝ) (m : ℕ) :
    psimDowndate G Mtilde (m + 1) = Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ +
      (1 - Mtilde * G) * psimDowndate G Mtilde m * (1 - Mtilde * G)ᵀ := rfl

/-- First-step precision downdate `Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ`. -/
@[simp] theorem psimDowndate_one (G Mtilde : Matrix ι ι ℝ) :
    psimDowndate G Mtilde 1 = Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ := by
  simp [psimDowndate_succ]

/-- Symmetry of `psimDowndate G Mtilde m` whenever `G` is symmetric. -/
theorem psimDowndate_isSymm {G : Matrix ι ι ℝ} (hG : G.IsSymm) (Mtilde : Matrix ι ι ℝ) (m : ℕ) :
    (psimDowndate G Mtilde m).IsSymm := by
  induction m with
  | zero => exact Matrix.isSymm_zero
  | succ m ih =>
    rw [psimDowndate_succ, Matrix.IsSymm]
    have hbase : (Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ)ᵀ =
        Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hG.eq,
        Matrix.mul_assoc, add_comm Mtildeᵀ Mtilde]
    have hstep : ((1 - Mtilde * G) * psimDowndate G Mtilde m * (1 - Mtilde * G)ᵀ)ᵀ =
        (1 - Mtilde * G) * psimDowndate G Mtilde m * (1 - Mtilde * G)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ih.eq,
        Matrix.mul_assoc]
    rw [Matrix.transpose_add, hbase, hstep]

/-- Inductive identity `psimCov (1 - Mtilde * G) G⁻¹ m = G⁻¹ - psimDowndate G Mtilde m` for any
symmetric nonsingular matrix `G`. -/
theorem psimCov_eq_inv_sub_psimDowndate {G : Matrix ι ι ℝ} (hG_unit : IsUnit G)
    (hG_symm : G.IsSymm) (Mtilde : Matrix ι ι ℝ) (m : ℕ) :
    psimCov (1 - Mtilde * G) G⁻¹ m = G⁻¹ - psimDowndate G Mtilde m := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_unit
  set M : Matrix ι ι ℝ := 1 - Mtilde * G
  have hC1 : M * G⁻¹ * Mᵀ = G⁻¹ - (Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ) := by
    have hleft : M * G⁻¹ = G⁻¹ - Mtilde := by
      dsimp only [M]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv G hdet, Matrix.mul_one]
    have hright : Mᵀ = 1 - G * Mtildeᵀ := by
      dsimp only [M]; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        hG_symm.eq]
    rw [hleft, hright, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      ← Matrix.mul_assoc G⁻¹ G Mtildeᵀ, Matrix.nonsing_inv_mul G hdet]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; abel
  induction m with
  | zero => simp
  | succ m ih =>
    rw [psimCov_succ, ih, Matrix.mul_sub, Matrix.sub_mul, hC1, psimDowndate_succ]
    dsimp only [M]; abel

/-- Non-recursive finite-sum expansion of `psimDowndate G Mtilde m`. -/
theorem psimDowndate_eq_sum (G Mtilde : Matrix ι ι ℝ) (m : ℕ) :
    psimDowndate G Mtilde m = ∑ i ∈ Finset.range m,
      ((1 - Mtilde * G) ^ i) * (Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ) *
        (((1 - Mtilde * G)ᵀ) ^ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [psimDowndate_succ, ih, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
    rw [add_comm (Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ)]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ' (1 - Mtilde * G) i, pow_succ ((1 - Mtilde * G)ᵀ) i]
    simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of `G⁻¹ - psimDowndate G Mtilde m` when `G.PosDef`. -/
theorem posSemidef_inv_sub_psimDowndate {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (Mtilde : Matrix ι ι ℝ) (m : ℕ) : (G⁻¹ - psimDowndate G Mtilde m).PosSemidef := by
  rw [← psimCov_eq_inv_sub_psimDowndate hG.isUnit hG.isHermitian.isSymm Mtilde m]
  exact posSemidef_psimCov (1 - Mtilde * G) hG.inv.posSemidef m

/-- **Inverse-prior PSIM representation**: for positive-definite `G`, `psimDowndate G Mtilde m` is
symmetric, satisfies `psimCov (1 - Mtilde * G) G⁻¹ m = G⁻¹ - psimDowndate G Mtilde m` and the
finite-sum expansion, makes `G⁻¹ - psimDowndate G Mtilde m` positive semidefinite, and pushes
`N(0, G⁻¹)` to `N(psimMean (1 - Mtilde * G) (Mtilde b) m, G⁻¹ - psimDowndate G Mtilde m)`. -/
theorem prop_pim_itergp {G : Matrix ι ι ℝ} (hG : G.PosDef) (Mtilde : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (m : ℕ) :
    (psimDowndate G Mtilde m).IsSymm ∧
      psimCov (1 - Mtilde * G) G⁻¹ m = G⁻¹ - psimDowndate G Mtilde m ∧
      psimDowndate G Mtilde m = (∑ i ∈ Finset.range m,
        ((1 - Mtilde * G) ^ i) * (Mtilde + Mtildeᵀ - Mtilde * G * Mtildeᵀ) *
          (((1 - Mtilde * G)ᵀ) ^ i)) ∧
      (G⁻¹ - psimDowndate G Mtilde m).PosSemidef ∧
      (multivariateGaussian 0 G⁻¹).map
          (psimStep (1 - Mtilde * G) (Mtilde.toEuclideanLin b))^[m] =
        multivariateGaussian (psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin b) m)
          (G⁻¹ - psimDowndate G Mtilde m) := by
  have hcov := psimCov_eq_inv_sub_psimDowndate hG.isUnit hG.isHermitian.isSymm Mtilde m
  refine ⟨psimDowndate_isSymm hG.isHermitian.isSymm Mtilde m, hcov,
    psimDowndate_eq_sum G Mtilde m, posSemidef_inv_sub_psimDowndate hG Mtilde m, ?_⟩
  rw [map_psimStep_iterate_multivariateGaussian_zero _ _ hG.inv.posSemidef m, hcov]

/-- **End-to-end strong calibration of CAGP with PSIMs**: under `f ~ GP(m₀, k)` and independent
observation noise `ζ ~ N(0, σ² I)` (`σ ≠ 0`), marginalizing the GP posterior with `m` steps of
`M = 1 - Mtilde * G`, `g = Mtilde (y - m₀(X))` yields a positive-semidefinite CAGP posterior that
is strongly calibrated for `f(X')`. -/
theorem isStronglyCalibrated_cagp_psim [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) (Mtilde : Matrix ι ι ℝ) (m : ℕ) :
    let y : Ω → EuclideanSpace ℝ ι := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
    let fX' : Ω → EuclideanSpace ℝ κ := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    let G : Matrix ι ι ℝ := gramian k X σ
    let vBar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun yVal ↦
      psimMean (1 - Mtilde * G) (Mtilde.toEuclideanLin (yVal - vecOn m₀ X)) m
    let D : Matrix ι ι ℝ := psimDowndate G Mtilde m
    (cagpCov k X' X D).PosSemidef ∧
      IsStronglyCalibrated P fX' (fun ω ↦ cagpMean k m₀ X' X (vBar (y ω)))
        (cagpCov k X' X D) := by
  intro y fX' G vBar D
  have hk : IsCovarianceKernel k := hGP.isCovarianceKernel
  have hG : G.PosDef := posDef_gramian hk X hσ
  have hCm : (G⁻¹ - D).PosSemidef := posSemidef_inv_sub_psimDowndate hG Mtilde m
  have hind_fX : IndepFun (fun ω ↦ WithLp.toLp 2 fun i ↦ f (X i) ω) ζ P :=
    hindep.comp
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (κ ⊕ ι) ↦ WithLp.toLp 2 fun i ↦ z (.inr i))
      measurable_id
  have hv : HasLaw (fun ω ↦ G⁻¹.toEuclideanLin (y ω - vecOn m₀ X))
      (multivariateGaussian 0 G⁻¹) P := by
    simpa only [vStar_def] using corr_cagp_req_prior hGP hζ hind_fX hσ
  have hcal_v : IsStronglyCalibrated P
      (fun ω ↦ G⁻¹.toEuclideanLin (y ω - vecOn m₀ X)) (fun ω ↦ vBar (y ω)) (G⁻¹ - D) := by
    rw [← psimCov_eq_inv_sub_psimDowndate hG.isUnit hG.isHermitian.isSymm Mtilde m]
    exact isStronglyCalibrated_psim_of_rhs hG Mtilde m hv
  have hvBar_meas : Measurable vBar := by
    rw [show vBar = fun yVal ↦ ∑ i ∈ Finset.range m,
        ((1 - Mtilde * G) ^ i).toEuclideanLin (Mtilde.toEuclideanLin (yVal - vecOn m₀ X)) from
      funext fun yVal ↦ psimMean_eq_sum _ _ m]; fun_prop
  obtain ⟨hKCm, hcal_m⟩ := hcal_v.toEuclideanLin_comp hCm (gramMatrix k X' X) (vecOn m₀ X')
  obtain ⟨hr, hind_y, -, -⟩ := gpResidual_hasLaw_and_indep hGP hζ hindep hσ
  have hind_err : IndepFun
      (fun ω ↦ (vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin (vBar (y ω))) -
        (vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin (G⁻¹.toEuclideanLin (y ω - vecOn m₀ X))))
      (fun ω ↦ fX' ω - gpPostMean k m₀ X X' σ (y ω)) P := by
    have hmeas_diff : Measurable (fun yVal : EuclideanSpace ℝ ι ↦
        (vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin (vBar yVal)) -
          (vecOn m₀ X' +
            (gramMatrix k X' X).toEuclideanLin (G⁻¹.toEuclideanLin (yVal - vecOn m₀ X)))) := by
      fun_prop
    exact hind_y.symm.comp hmeas_diff measurable_id
  have hcal_tot :=
    (hcal_m.add_indep_gaussian hKCm (posSemidef_gpPostCov hk X X' hσ) hr hind_err).2
  have htarget : (fun ω ↦ (vecOn m₀ X' +
      (gramMatrix k X' X).toEuclideanLin (G⁻¹.toEuclideanLin (y ω - vecOn m₀ X))) +
      (fX' ω - gpPostMean k m₀ X X' σ (y ω))) = fX' :=
    funext fun ω ↦ add_sub_cancel _ _
  have hcov_tot :
      gramMatrix k X' X * (G⁻¹ - D) * (gramMatrix k X' X)ᵀ + gpPostCov k X X' σ =
        cagpCov k X' X D := by
    rw [add_comm, ← cagpCov_eq_gpPostCov_add]
  rw [htarget, hcov_tot] at hcal_tot
  exact ⟨posSemidef_cagpCov hk X X' hσ hCm, hcal_tot⟩

end InversePriorDowndate

/-! ### 3. Forward Gauss–Seidel Splitting, Downdate Formula, and Global Convergence -/

section GaussSeidel

section TriangularParts

variable {ι : Type*} [LinearOrder ι]

/-- Lower-triangular part `L = D_G - strictLowerNegPart G` of `G` (including the diagonal). -/
@[expose] def gsLower (G : Matrix ι ι ℝ) : Matrix ι ι ℝ := G.diagPart - G.strictLowerNegPart

/-- Unfolding equation for `gsLower`. -/
theorem gsLower_def (G : Matrix ι ι ℝ) : gsLower G = G.diagPart - G.strictLowerNegPart := rfl

/-- Entrywise evaluation of `gsLower G`. -/
@[simp] theorem gsLower_apply (G : Matrix ι ι ℝ) (i j : ι) :
    gsLower G i j = if j ≤ i then G i j else 0 := by
  rw [gsLower_def, Matrix.sub_apply, Matrix.strictLowerNegPart_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji, hji.le, hji.ne']
  · simp
  · simp [not_le_of_gt hij, not_lt_of_gt hij, hij.ne]

/-- Lower triangularity of `gsLower G`. -/
theorem isLowerTriangular_gsLower (G : Matrix ι ι ℝ) : (gsLower G).IsLowerTriangular :=
  fun i j hij ↦ by change i < j at hij; simp [not_le_of_gt hij]

/-- Strict upper-triangular part `U = -strictUpperNegPart G` of `G`. -/
@[expose] def gsStrictUpper (G : Matrix ι ι ℝ) : Matrix ι ι ℝ := -G.strictUpperNegPart

/-- Unfolding equation for `gsStrictUpper`. -/
theorem gsStrictUpper_def (G : Matrix ι ι ℝ) : gsStrictUpper G = -G.strictUpperNegPart := rfl

/-- Entrywise evaluation of `gsStrictUpper G`. -/
@[simp] theorem gsStrictUpper_apply (G : Matrix ι ι ℝ) (i j : ι) :
    gsStrictUpper G i j = if i < j then G i j else 0 := by
  rw [gsStrictUpper_def, Matrix.neg_apply, Matrix.strictUpperNegPart_apply]; split_ifs <;> simp

/-- Upper triangularity of `gsStrictUpper G`. -/
theorem isUpperTriangular_gsStrictUpper (G : Matrix ι ι ℝ) :
    (gsStrictUpper G).IsUpperTriangular :=
  fun i j hji ↦ by change j < i at hji; simp [not_lt_of_gt hji]

/-- Partition identity `L + U = G`. -/
theorem gsLower_add_gsStrictUpper (G : Matrix ι ι ℝ) : gsLower G + gsStrictUpper G = G := by
  rw [gsLower_def, gsStrictUpper_def, ← sub_eq_add_neg,
    ← Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart G]

/-- Strict upper-triangular part written as `U = G - L`. -/
theorem gsStrictUpper_eq_sub (G : Matrix ι ι ℝ) : gsStrictUpper G = G - gsLower G :=
  eq_sub_of_add_eq' (gsLower_add_gsStrictUpper G)

/-- For symmetric `G`, `(gsStrictUpper G)ᵀ = gsLower G - G.diagPart`. -/
theorem transpose_gsStrictUpper_of_isSymm {G : Matrix ι ι ℝ} (hG : G.IsSymm) :
    (gsStrictUpper G)ᵀ = gsLower G - G.diagPart := by
  ext i j; rw [Matrix.transpose_apply, gsStrictUpper_apply, Matrix.sub_apply, gsLower_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji, hji.le, hji.ne', hG.apply i j]
  · simp
  · simp [not_lt_of_gt hij, not_le_of_gt hij, hij.ne]

/-- For symmetric `G`, `gsLower G = G.diagPart + (gsStrictUpper G)ᵀ`. -/
theorem gsLower_eq_diagPart_add_transpose_of_isSymm {G : Matrix ι ι ℝ} (hG : G.IsSymm) :
    gsLower G = G.diagPart + (gsStrictUpper G)ᵀ := by
  rw [transpose_gsStrictUpper_of_isSymm hG, add_sub_cancel]

/-- Symmetric decomposition `L + Lᵀ - D_G = G` for symmetric `G`. -/
theorem gsLower_add_transpose_sub_diagPart_of_isSymm {G : Matrix ι ι ℝ} (hG : G.IsSymm) :
    gsLower G + (gsLower G)ᵀ - G.diagPart = G := by
  have hLt : (gsLower G)ᵀ = G.diagPart + gsStrictUpper G := by
    conv_lhs => rw [gsLower_eq_diagPart_add_transpose_of_isSymm hG]
    rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.diagPart_def,
      Matrix.diagonal_transpose]
  rw [hLt, add_sub_assoc, add_sub_cancel_left, gsLower_add_gsStrictUpper]

end TriangularParts

section DowndateAndConvergence

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Forward Gauss–Seidel mean iterate `v_m = psimMean G.gaussSeidelMatrix (L⁻¹ b) m`. -/
@[expose] def gsMean (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (m : ℕ) : EuclideanSpace ℝ ι :=
  psimMean G.gaussSeidelMatrix ((gsLower G)⁻¹.toEuclideanLin b) m

/-- Unfolding equation for `gsMean`. -/
theorem gsMean_def (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (m : ℕ) :
    gsMean G b m = psimMean G.gaussSeidelMatrix ((gsLower G)⁻¹.toEuclideanLin b) m := rfl

/-- Initial value `gsMean G b 0 = 0`. -/
@[simp] theorem gsMean_zero (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) : gsMean G b 0 = 0 := rfl

/-- One-step recurrence for `gsMean`. -/
theorem gsMean_succ (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (m : ℕ) :
    gsMean G b (m + 1) =
      psimStep G.gaussSeidelMatrix ((gsLower G)⁻¹.toEuclideanLin b) (gsMean G b m) :=
  psimMean_succ _ _ m

/-- First Gauss–Seidel iterate `gsMean G b 1 = L⁻¹ b`. -/
@[simp] theorem gsMean_one (G : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    gsMean G b 1 = (gsLower G)⁻¹.toEuclideanLin b := psimMean_one _ _

/-- Forward Gauss–Seidel precision downdate `D_m = psimDowndate G (gsLower G)⁻¹ m`. -/
@[expose] def gsDowndate (G : Matrix ι ι ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  psimDowndate G (gsLower G)⁻¹ m

/-- Unfolding equation for `gsDowndate`. -/
theorem gsDowndate_def (G : Matrix ι ι ℝ) (m : ℕ) :
    gsDowndate G m = psimDowndate G (gsLower G)⁻¹ m := rfl

/-- Initial Gauss–Seidel precision downdate `gsDowndate G 0 = 0`. -/
@[simp] theorem gsDowndate_zero (G : Matrix ι ι ℝ) : gsDowndate G 0 = 0 := rfl

/-- Bridge `G.gaussSeidelMatrix = -(gsLower G)⁻¹ * gsStrictUpper G`. -/
theorem gaussSeidelMatrix_eq_neg_inv_mul (G : Matrix ι ι ℝ) :
    G.gaussSeidelMatrix = -(gsLower G)⁻¹ * gsStrictUpper G := by
  rw [Matrix.gaussSeidelMatrix_def, ← gsLower_def, gsStrictUpper_def, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]

/-- For SPD `G`, `(gsLower G, -gsStrictUpper G)` is a nonsingular splitting of `G`. -/
theorem isMatrixSplitting_gs_of_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    G.IsMatrixSplitting (gsLower G) (-gsStrictUpper G) := by
  rw [gsLower_def, gsStrictUpper_def, neg_neg]
  exact Matrix.isMatrixSplitting_gaussSeidel fun i ↦ (hG.diag_pos (i := i)).ne'

/-- Nonsingularity of `gsLower G` when `G` is positive definite. -/
theorem isUnit_gsLower_of_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef) : IsUnit (gsLower G) :=
  (isMatrixSplitting_gs_of_posDef hG).isUnit

/-- Completely consistent representation `G.gaussSeidelMatrix = 1 - (gsLower G)⁻¹ * G` for
positive-definite `G`. -/
theorem gaussSeidelMatrix_eq_one_sub {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    G.gaussSeidelMatrix = 1 - (gsLower G)⁻¹ * G := by
  have h1 := Matrix.one_sub_splittingIterMatrix
    (Matrix.isMatrixSplitting_gaussSeidel (A := G) fun i ↦ (hG.diag_pos (i := i)).ne')
  rw [← Matrix.gaussSeidelMatrix_eq_splittingIterMatrix, ← gsLower_def] at h1
  exact eq_sub_of_add_eq (by rw [← h1]; abel)

/-- Base Gauss–Seidel downdate simplification
`L⁻¹ + L⁻¹ᵀ - L⁻¹ * G * L⁻¹ᵀ = L⁻¹ * D_G * L⁻¹ᵀ` for positive-definite `G`. -/
theorem gs_base_downdate_eq {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    (gsLower G)⁻¹ + (gsLower G)⁻¹ᵀ - (gsLower G)⁻¹ * G * (gsLower G)⁻¹ᵀ =
      (gsLower G)⁻¹ * G.diagPart * (gsLower G)⁻¹ᵀ := by
  set L : Matrix ι ι ℝ := gsLower G
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp (isUnit_gsLower_of_posDef hG)
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hdetL
  have hLtLinvt : Lᵀ * L⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hLinvL, Matrix.transpose_one]
  have hLG : L⁻¹ * G * L⁻¹ᵀ = L⁻¹ᵀ + L⁻¹ - L⁻¹ * G.diagPart * L⁻¹ᵀ := by
    conv_lhs => rw [← gsLower_add_transpose_sub_diagPart_of_isSymm hG.isHermitian.isSymm]
    change L⁻¹ * (L + Lᵀ - G.diagPart) * L⁻¹ᵀ = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hLinvL, Matrix.one_mul,
      Matrix.mul_assoc L⁻¹ Lᵀ L⁻¹ᵀ, hLtLinvt, Matrix.mul_one]
  rw [hLG]; abel

/-- First Gauss–Seidel precision downdate `gsDowndate G 1 = L⁻¹ * D_G * L⁻¹ᵀ` for SPD `G`. -/
theorem gsDowndate_one {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    gsDowndate G 1 = (gsLower G)⁻¹ * G.diagPart * (gsLower G)⁻¹ᵀ := by
  rw [gsDowndate_def, psimDowndate_one, gs_base_downdate_eq hG]

/-- Simplified Gauss–Seidel downdate recurrence
`D_{m+1} = L⁻¹ D_G L⁻¹ᵀ + L⁻¹ U D_m Uᵀ L⁻¹ᵀ` for positive-definite `G`. -/
theorem gsDowndate_succ {G : Matrix ι ι ℝ} (hG : G.PosDef) (m : ℕ) :
    gsDowndate G (m + 1) = (gsLower G)⁻¹ * G.diagPart * (gsLower G)⁻¹ᵀ +
      (gsLower G)⁻¹ * gsStrictUpper G * gsDowndate G m * (gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ := by
  rw [gsDowndate_def, psimDowndate_succ, ← gsDowndate_def, gs_base_downdate_eq hG,
    ← gaussSeidelMatrix_eq_one_sub hG, gaussSeidelMatrix_eq_neg_inv_mul G]
  congr 1
  simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc]

/-- Non-recursive Gauss–Seidel precision downdate sum
`D_m = ∑ i ∈ Finset.range m, (L⁻¹ U) ^ i * (L⁻¹ D_G L⁻¹ᵀ) * (Uᵀ L⁻¹ᵀ) ^ i` for SPD `G`. -/
theorem gsDowndate_eq_sum {G : Matrix ι ι ℝ} (hG : G.PosDef) (m : ℕ) :
    gsDowndate G m = ∑ i ∈ Finset.range m,
      ((gsLower G)⁻¹ * gsStrictUpper G) ^ i * ((gsLower G)⁻¹ * G.diagPart * (gsLower G)⁻¹ᵀ) *
        ((gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ) ^ i := by
  set B₀ : Matrix ι ι ℝ := (gsLower G)⁻¹ * G.diagPart * (gsLower G)⁻¹ᵀ
  set A : Matrix ι ι ℝ := (gsLower G)⁻¹ * gsStrictUpper G
  set C : Matrix ι ι ℝ := (gsStrictUpper G)ᵀ * (gsLower G)⁻¹ᵀ
  induction m with
  | zero => simp
  | succ m ih =>
    have hsucc : gsDowndate G (m + 1) = B₀ + A * gsDowndate G m * C := by
      rw [gsDowndate_succ hG m]; simp only [B₀, A, C, Matrix.mul_assoc]
    rw [hsucc, ih, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
    rw [add_comm B₀]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ' A i, pow_succ C i]; simp only [Matrix.mul_assoc]

/-- Covariance identity `psimCov G.gaussSeidelMatrix G⁻¹ m = G⁻¹ - gsDowndate G m` for SPD `G`. -/
theorem psimCov_gaussSeidel_eq {G : Matrix ι ι ℝ} (hG : G.PosDef) (m : ℕ) :
    psimCov G.gaussSeidelMatrix G⁻¹ m = G⁻¹ - gsDowndate G m := by
  rw [gaussSeidelMatrix_eq_one_sub hG, gsDowndate_def,
    psimCov_eq_inv_sub_psimDowndate hG.isUnit hG.isHermitian.isSymm (gsLower G)⁻¹ m]

/-- Positive semidefiniteness of `G⁻¹ - gsDowndate G m` for positive-definite `G`. -/
theorem posSemidef_inv_sub_gsDowndate {G : Matrix ι ι ℝ} (hG : G.PosDef) (m : ℕ) :
    (G⁻¹ - gsDowndate G m).PosSemidef := by
  rw [← psimCov_gaussSeidel_eq hG m]
  exact posSemidef_psimCov G.gaussSeidelMatrix hG.inv.posSemidef m

private lemma isHermitian_map_ofRealHom {G : Matrix ι ι ℝ} (hG : G.IsSymm) :
    ((RingHom.mapMatrix Complex.ofRealHom) G).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, hG.apply i j]

private lemma posDef_map_ofRealHom {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    ((RingHom.mapMatrix Complex.ofRealHom) G).PosDef := by
  set G_C : Matrix ι ι ℂ := (RingHom.mapMatrix Complex.ofRealHom) G
  have hGC_herm : G_C.IsHermitian := isHermitian_map_ofRealHom hG.isHermitian.isSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hGC_herm fun v hv ↦ ?_
  let a : ι → ℝ := fun i ↦ (v i).re
  let b : ι → ℝ := fun i ↦ (v i).im
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hnot; push Not at hnot; apply hv; ext i
    exact Complex.ext (congrFun hnot.1 i) (congrFun hnot.2 i)
  have hre : (star v ⬝ᵥ (G_C *ᵥ v)).re = a ⬝ᵥ (G *ᵥ a) + b ⬝ᵥ (G *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [G_C, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, a, b]
    ring
  have ha_nn : 0 ≤ a ⬝ᵥ (G *ᵥ a) := by
    simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg a
  have hb_nn : 0 ≤ b ⬝ᵥ (G *ᵥ b) := by
    simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg b
  have hre_pos : 0 < (star v ⬝ᵥ (G_C *ᵥ v)).re := by
    rw [hre]; rcases hab with ha | hb
    · have ha_pos : 0 < a ⬝ᵥ (G *ᵥ a) := by
        simpa only [star_trivial] using hG.dotProduct_mulVec_pos ha
      linarith
    · have hb_pos : 0 < b ⬝ᵥ (G *ᵥ b) := by
        simpa only [star_trivial] using hG.dotProduct_mulVec_pos hb
      linarith
  exact RCLike.pos_iff.mpr ⟨hre_pos,
    RCLike.conj_eq_iff_im.mp (hGC_herm.star_dotProduct_mulVec_comm v v)⟩

private lemma gaussSeidelMatrix_map_ofRealHom {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    ((RingHom.mapMatrix Complex.ofRealHom) G).gaussSeidelMatrix =
      (RingHom.mapMatrix Complex.ofRealHom) G.gaussSeidelMatrix := by
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hdiag : (φ G).diagPart = φ G.diagPart := by
    ext i j; by_cases hij : i = j <;> simp [φ, RingHom.mapMatrix_apply, hij]
  have hlow : (φ G).strictLowerNegPart = φ G.strictLowerNegPart := by
    ext i j; by_cases hji : j < i <;> simp [φ, RingHom.mapMatrix_apply, hji]
  have hupp : (φ G).strictUpperNegPart = φ G.strictUpperNegPart := by
    ext i j; by_cases hij : i < j <;> simp [φ, RingHom.mapMatrix_apply, hij]
  have hdetL : IsUnit (G.diagPart - G.strictLowerNegPart).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gsLower_of_posDef hG)
  have hinv : (φ (G.diagPart - G.strictLowerNegPart))⁻¹ =
      φ (G.diagPart - G.strictLowerNegPart)⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [← map_mul, Matrix.mul_nonsing_inv _ hdetL, map_one])
  rw [Matrix.gaussSeidelMatrix_def, Matrix.gaussSeidelMatrix_def, hdiag, hlow, hupp, ← map_sub,
    hinv, ← map_mul]

/-- Spectral radius strictly below `1` for the complexified Gauss–Seidel iteration matrix of any
real positive-definite matrix `G`. -/
theorem spectralRadius_gaussSeidelMatrix_lt_one {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    spectralRadius ℂ ((RingHom.mapMatrix Complex.ofRealHom) G.gaussSeidelMatrix) < 1 := by
  have hGC := posDef_map_ofRealHom hG
  rw [← gaussSeidelMatrix_map_ofRealHom hG]
  exact (hGC.isHermitian.spectralRadius_gaussSeidelMatrix_lt_one_iff_posDef
    fun i ↦ hGC.diag_pos).mpr hGC

/-- **Ostrowski–Reich power convergence for real SPD Gauss–Seidel**: if `G : Matrix ι ι ℝ` is
positive definite, then `G.gaussSeidelMatrix ^ m → 0` as `m → ∞`. -/
theorem tendsto_gaussSeidelMatrix_pow {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    Tendsto (fun m : ℕ ↦ G.gaussSeidelMatrix ^ m) atTop (nhds 0) := by
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := RingHom.mapMatrix Complex.ofRealHom
  have hC : Tendsto (fun m : ℕ ↦ φ (G.gaussSeidelMatrix ^ m)) atTop (nhds 0) := by
    simpa only [map_pow] using (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one
      (φ G.gaussSeidelMatrix)).mpr (spectralRadius_gaussSeidelMatrix_lt_one hG)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcont : Continuous (fun M : Matrix ι ι ℂ ↦ (M i j).re) :=
    Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))
  simpa [Function.comp_def, φ, RingHom.mapMatrix_apply] using (hcont.tendsto 0).comp hC

/-- **Global iterate convergence of forward Gauss–Seidel**: for positive-definite `G`, every
right-hand side `b`, and every initial guess `v₀`, the iterates of
`psimStep G.gaussSeidelMatrix (L⁻¹ b)` converge to `G⁻¹ b`. -/
theorem tendsto_gsStep_iterate {G : Matrix ι ι ℝ} (hG : G.PosDef) (b v₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun m : ℕ ↦
      (psimStep G.gaussSeidelMatrix ((gsLower G)⁻¹.toEuclideanLin b))^[m] v₀)
      atTop (nhds (G⁻¹.toEuclideanLin b)) := by
  set xStar : EuclideanSpace ℝ ι := G⁻¹.toEuclideanLin b
  have hrew : (fun m : ℕ ↦
      (psimStep G.gaussSeidelMatrix ((gsLower G)⁻¹.toEuclideanLin b))^[m] v₀) =
      fun m : ℕ ↦ (G.gaussSeidelMatrix ^ m).toEuclideanLin (v₀ - xStar) + xStar := by
    funext m; rw [psimStep_iterate_eq, gaussSeidelMatrix_eq_one_sub hG]
    have herr : psimMean (1 - (gsLower G)⁻¹ * G) ((gsLower G)⁻¹.toEuclideanLin b) m - xStar =
        -((1 - (gsLower G)⁻¹ * G) ^ m).toEuclideanLin xStar :=
      psimMean_sub_inv hG.isUnit (gsLower G)⁻¹ b m
    have hmean : psimMean (1 - (gsLower G)⁻¹ * G) ((gsLower G)⁻¹.toEuclideanLin b) m =
        xStar - ((1 - (gsLower G)⁻¹ * G) ^ m).toEuclideanLin xStar := by
      calc psimMean (1 - (gsLower G)⁻¹ * G) ((gsLower G)⁻¹.toEuclideanLin b) m
          = (psimMean (1 - (gsLower G)⁻¹ * G) ((gsLower G)⁻¹.toEuclideanLin b) m - xStar) +
              xStar := by abel
        _ = xStar - ((1 - (gsLower G)⁻¹ * G) ^ m).toEuclideanLin xStar := by rw [herr]; abel
    rw [hmean, LinearMap.map_sub]; abel
  rw [hrew]
  have hcont : Continuous (fun A : Matrix ι ι ℝ ↦ A.toEuclideanLin (v₀ - xStar) + xStar) := by
    change Continuous (fun A : Matrix ι ι ℝ ↦
      (EuclideanSpace.equiv ι ℝ).symm (A *ᵥ (v₀ - xStar).ofLp) + xStar)
    refine ((EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)).add
      continuous_const
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  simpa only [Function.comp_def, toEuclideanLin_zero_apply, zero_add] using
    (hcont.tendsto 0).comp (tendsto_gaussSeidelMatrix_pow hG)

/-- **Probabilistic Gauss–Seidel mean convergence**: for positive-definite `G` and any `b`,
`gsMean G b m → G⁻¹ b` as `m → ∞`. -/
theorem tendsto_gsMean {G : Matrix ι ι ℝ} (hG : G.PosDef) (b : EuclideanSpace ℝ ι) :
    Tendsto (fun m : ℕ ↦ gsMean G b m) atTop (nhds (G⁻¹.toEuclideanLin b)) :=
  tendsto_gsStep_iterate hG b 0

/-- **Probabilistic Gauss–Seidel covariance contraction**: for positive-definite `G`,
`psimCov G.gaussSeidelMatrix G⁻¹ m → 0` as `m → ∞`. -/
theorem tendsto_psimCov_gaussSeidel {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    Tendsto (fun m : ℕ ↦ psimCov G.gaussSeidelMatrix G⁻¹ m) atTop (nhds 0) := by
  have hcont : Continuous (fun A : Matrix ι ι ℝ ↦ A * G⁻¹ * Aᵀ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  simpa only [Function.comp_def, psimCov_def, Matrix.zero_mul, Matrix.transpose_zero,
    Matrix.mul_zero] using (hcont.tendsto 0).comp (tendsto_gaussSeidelMatrix_pow hG)

/-- **Probabilistic Gauss–Seidel precision downdate convergence**: for positive-definite `G`,
`gsDowndate G m → G⁻¹` as `m → ∞`. -/
theorem tendsto_gsDowndate {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    Tendsto (fun m : ℕ ↦ gsDowndate G m) atTop (nhds G⁻¹) := by
  rw [show (fun m : ℕ ↦ gsDowndate G m) = fun m ↦ G⁻¹ - psimCov G.gaussSeidelMatrix G⁻¹ m from
    funext fun m ↦ by rw [psimCov_gaussSeidel_eq hG m, sub_sub_cancel]]
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_psimCov_gaussSeidel hG)

end DowndateAndConvergence
end GaussSeidel
end Papers.arxiv_2410_08796
