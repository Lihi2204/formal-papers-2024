module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Convergence of the Deterministic Update Gibbs Sampler for Gaussian Targets

Matrix-splitting analysis, Gaussian full conditionals, autoregressive DUGS recurrence and Markov
kernel dynamics, and expected $\chi^2$-divergence convergence rate for the Deterministic Update
Gibbs Sampler (DUGS) targeting $\mathcal{N}(\mu, H^{-1})$ on $\mathbb{R}^d$, stated directly on
canonical `PaperLib` carriers (`Matrix.diagPart`, `Matrix.strictLowerNegPart`,
`Matrix.strictUpperNegPart`, `Matrix.gaussSeidelMatrix`, `Matrix.realSpectralRadius`) and
`TauCeti.Probability.multivariateGaussian`.

## Main declarations

* `ostrowskiReich_matrix_identity`, `ostrowskiReich_quadForm`, `ostrowskiReich_sub_posDef`,
  `gaussSeidel_cov_identity`, `gaussSeidel_cov_posDef`, `realSpectralRadius_gaussSeidel_lt_one`.
* `gaussianFullCondMean`, `multivariateGaussian_fullConditional_density`,
  `multivariateGaussian_fullConditional_eq_gaussianPDFReal`.
* `dugsStep`, `dugsStep_eq_recurrence`, `dugsMean`, `dugsCov`, `dugsGaussianKernel`,
  `dugsGaussianKernel_apply_eq_map_dugsStep`, `dugsGaussianKernel_nStep_law`,
  `dugsGaussianKernel_invariant`.
* `gaussianChiSqDiv`, `gaussianChiSqDiv_eq`, `expected_dugs_gaussianChiSqDiv_eq`,
  `dugs_gaussian_chiSq_isLittleO`.

## Source correspondence

Chapter 5, Section 5.3.2 (`booksamp.tex`, `arXiv:2405.16359v1`): `\label{ex:fullcondGau}`,
`\label{gibbs_ar}`, `\label{eq:chisqdivergenceGaussians}`, and `\label{thm:gibbs_cvg_rate}`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal
open scoped RealInnerProductSpace Topology
open Asymptotics Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2405_16359

/-! ### Matrix Splitting, Gauss–Seidel Companion Matrix, and Ostrowski–Reich Theorem -/

section MatrixSplitting

variable {d : ℕ}

/-- Every diagonal entry of a symmetric positive definite matrix is strictly positive. -/
theorem posDef_diag_pos {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (i : Fin d) :
    0 < H i i := by
  have h := hH.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) fun h0 ↦ by
    simpa using congrFun h0 i
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- The diagonal part $H_D$ of a symmetric positive definite matrix is positive definite. -/
theorem diagPart_posDef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    H.diagPart.PosDef := by
  rw [Matrix.diagPart_def]
  exact Matrix.posDef_diagonal_iff.mpr fun i ↦ posDef_diag_pos hH i

/-- The determinant of $H_D - L = H_D + H_L$ equals the product of the diagonal entries of $H$. -/
theorem det_diagPart_sub_strictLowerNegPart (H : Matrix (Fin d) (Fin d) ℝ) :
    (H.diagPart - H.strictLowerNegPart).det = ∏ i : Fin d, H i i := by
  have hbt : (H.diagPart - H.strictLowerNegPart).BlockTriangular OrderDual.toDual :=
    fun i j hij ↦ by
      have hlt : i < j := hij
      simp [Matrix.sub_apply, Matrix.diagPart_apply_ne H hlt.ne, not_lt_of_gt hlt]
  rw [hbt.det_eq_prod_diag OrderDual.toDual.injective]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.sub_apply]

/-- For positive definite $H$, $\det(H_D - L)$ is a unit (in particular, strictly positive). -/
theorem isUnit_det_diagPart_sub_strictLowerNegPart {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    IsUnit (H.diagPart - H.strictLowerNegPart).det := by
  rw [det_diagPart_sub_strictLowerNegPart]
  exact (Finset.prod_pos fun i _ ↦ posDef_diag_pos hH i).ne'.isUnit

private lemma strictLowerNegPart_transpose_of_isHermitian {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : H.strictLowerNegPartᵀ = H.strictUpperNegPart := by
  have h := Matrix.strictUpperNegPart_conjTranspose H
  rw [hH.eq] at h
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.symm

private lemma strictUpperNegPart_transpose_of_isHermitian {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : H.strictUpperNegPartᵀ = H.strictLowerNegPart := by
  rw [← strictLowerNegPart_transpose_of_isHermitian hH, Matrix.transpose_transpose]

/-- Fundamental splitting identity: $(H_D - L)(I - B) = H$. -/
theorem diagPart_sub_strictLowerNegPart_mul_one_sub_gaussSeidel {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    (H.diagPart - H.strictLowerNegPart) * (1 - H.gaussSeidelMatrix) = H := by
  rw [Matrix.gaussSeidelMatrix_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_diagPart_sub_strictLowerNegPart hH), Matrix.one_mul]
  exact (Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart H).symm

/-- The matrix $I - B$ is invertible for symmetric positive definite $H$. -/
theorem isUnit_one_sub_gaussSeidel {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    IsUnit (1 - H.gaussSeidelMatrix) := by
  have hdet : (H.diagPart - H.strictLowerNegPart).det * (1 - H.gaussSeidelMatrix).det = H.det := by
    rw [← Matrix.det_mul, diagPart_sub_strictLowerNegPart_mul_one_sub_gaussSeidel hH]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
  rw [h0, mul_zero] at hdet; exact hH.det_pos.ne' hdet.symm

/-- **Ostrowski–Reich matrix Lyapunov identity**: $H - B^{\top} H B = (I - B)^{\top} H_D (I - B)$
for symmetric positive definite $H$ and Gauss–Seidel matrix $B = (H_D - L)^{-1} U$. -/
theorem ostrowskiReich_matrix_identity {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    H - H.gaussSeidelMatrixᵀ * H * H.gaussSeidelMatrix =
      (1 - H.gaussSeidelMatrix)ᵀ * H.diagPart * (1 - H.gaussSeidelMatrix) := by
  set D := H.diagPart; set L := H.strictLowerNegPart; set U := H.strictUpperNegPart
  set M := D - L; set B := H.gaussSeidelMatrix
  have hMH : M * (1 - B) = H := diagPart_sub_strictLowerNegPart_mul_one_sub_gaussSeidel hH
  have hHM : (1 - B)ᵀ * Mᵀ = H := by
    rw [← Matrix.transpose_mul, hMH]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have hD_tr : Dᵀ = D := by
    dsimp only [D]; rw [Matrix.diagPart_def]; exact Matrix.diagonal_transpose H.diag
  have hL_tr : Lᵀ = U := strictLowerNegPart_transpose_of_isHermitian hH.1
  have hHD : D = M + Mᵀ - H := by
    have hsplit : H = D - L - U :=
      Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart H
    simp only [M, Matrix.transpose_sub, hD_tr, hL_tr]
    rw [hsplit]; abel
  rw [hHD, Matrix.mul_sub (1 - B)ᵀ, Matrix.mul_add (1 - B)ᵀ, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_assoc _ M, hMH, hHM]
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]; abel

/-- **Ostrowski–Reich quadratic-form identity**: $x^{\top} H x - (B x)^{\top} H (B x) =
(x - B x)^{\top} H_D (x - B x)$ for every $x \in \mathbb{R}^d$. -/
theorem ostrowskiReich_quadForm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (x : Fin d → ℝ) :
    x ⬝ᵥ (H *ᵥ x) - (H.gaussSeidelMatrix *ᵥ x) ⬝ᵥ (H *ᵥ (H.gaussSeidelMatrix *ᵥ x)) =
      (x - H.gaussSeidelMatrix *ᵥ x) ⬝ᵥ (H.diagPart *ᵥ (x - H.gaussSeidelMatrix *ᵥ x)) := by
  have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ ↦ x ⬝ᵥ (A *ᵥ x))
    (ostrowskiReich_matrix_identity hH)
  simpa only [Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.one_mulVec] using h

/-- For symmetric positive definite $H$, $H - B^{\top} H B$ is symmetric positive definite. -/
theorem ostrowskiReich_sub_posDef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (H - H.gaussSeidelMatrixᵀ * H * H.gaussSeidelMatrix).PosDef := by
  rw [ostrowskiReich_matrix_identity hH]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (diagPart_posDef hH).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (isUnit_one_sub_gaussSeidel hH))

/-- Exact noise-covariance identity for the Gauss–Seidel DUGS step:
$(H_D - L)^{-1} H_D (H_D - L)^{-\top} = H^{-1} - B H^{-1} B^{\top}$. -/
theorem gaussSeidel_cov_identity {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (H.diagPart - H.strictLowerNegPart)⁻¹ * H.diagPart *
        ((H.diagPart - H.strictLowerNegPart)⁻¹)ᵀ =
      H⁻¹ - H.gaussSeidelMatrix * H⁻¹ * H.gaussSeidelMatrixᵀ := by
  set D := H.diagPart; set L := H.strictLowerNegPart; set U := H.strictUpperNegPart
  set M := D - L; set B := H.gaussSeidelMatrix
  have hu := isUnit_det_diagPart_sub_strictLowerNegPart hH
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hMt_inv : Mᵀ * (M⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hMinv, Matrix.transpose_one]
  have hMB : M * B = U := by
    dsimp only [B, M, D, L, U]; rw [Matrix.gaussSeidelMatrix_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hBtMt : Bᵀ * Mᵀ = L := by
    rw [← Matrix.transpose_mul, hMB, strictUpperNegPart_transpose_of_isHermitian hH.1]
  have hD_tr : Dᵀ = D := by
    dsimp only [D]; rw [Matrix.diagPart_def]; exact Matrix.diagonal_transpose H.diag
  have hL_tr : Lᵀ = U := strictLowerNegPart_transpose_of_isHermitian hH.1
  have hsplit : H = D - L - U :=
    Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart H
  have hM_eq : M = H + U := by dsimp only [M]; rw [hsplit]; abel
  have hMt_eq : Mᵀ = H + L := by
    simp only [M, Matrix.transpose_sub, hD_tr, hL_tr]; rw [hsplit]; abel
  have hmiddle : M * (H⁻¹ - B * H⁻¹ * Bᵀ) * Mᵀ = D := by
    have h1 : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH.det_pos.ne'.isUnit
    have h2 : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH.det_pos.ne'.isUnit
    calc M * (H⁻¹ - B * H⁻¹ * Bᵀ) * Mᵀ
        = M * H⁻¹ * Mᵀ - (M * B) * H⁻¹ * (Bᵀ * Mᵀ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (H + U) * H⁻¹ * (H + L) - U * H⁻¹ * L := by rw [hMB, hBtMt, hMt_eq, hM_eq]
      _ = H + L + U := by
          simp only [Matrix.add_mul, Matrix.mul_add, h1, Matrix.one_mul, Matrix.mul_assoc, h2,
            Matrix.mul_one]; abel
      _ = D := by rw [hsplit]; abel
  calc M⁻¹ * D * (M⁻¹)ᵀ
      = (M⁻¹ * M) * (H⁻¹ - B * H⁻¹ * Bᵀ) * (Mᵀ * (M⁻¹)ᵀ) := by
        rw [← hmiddle]; simp only [Matrix.mul_assoc]
    _ = H⁻¹ - B * H⁻¹ * Bᵀ := by rw [hMinv, hMt_inv, Matrix.one_mul, Matrix.mul_one]

/-- The one-step DUGS innovation covariance $H^{-1} - B H^{-1} B^{\top}$ is positive definite. -/
theorem gaussSeidel_cov_posDef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    (H⁻¹ - H.gaussSeidelMatrix * H⁻¹ * H.gaussSeidelMatrixᵀ).PosDef := by
  rw [← gaussSeidel_cov_identity hH]
  have hu : IsUnit (H.diagPart - H.strictLowerNegPart)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_diagPart_sub_strictLowerNegPart hH))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (diagPart_posDef hH).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)

private lemma posDef_sqrt_props {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * CFC.sqrt S = S ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S ∧ IsUnit (CFC.sqrt S) ∧
      (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 ∧ CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 ∧
      (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ ∧ ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  have hunit : IsUnit (CFC.sqrt S) := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact ⟨hsq, hsymm, hunit, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet,
    by rw [← Matrix.mul_inv_rev, hsq], by rw [Matrix.transpose_nonsing_inv, hsymm]⟩

private lemma posDef_symm_conj_iff {R A : Matrix (Fin d) (Fin d) ℝ}
    (hR : Rᵀ = R) (hu : IsUnit R) : (R * A * R).PosDef ↔ A.PosDef := by
  have hstar : star R = R := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hR]
  nth_rewrite 1 [← hstar]; exact Matrix.IsUnit.posDef_star_left_conjugate_iff hu

private lemma matrix_map_ofReal_conjTranspose (A : Matrix (Fin d) (Fin d) ℝ) :
    (A.map (algebraMap ℝ ℂ))ᴴ = Aᵀ.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma posDef_map_ofReal {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (A.map (algebraMap ℝ ℂ)).PosDef := by
  obtain ⟨hsq, hsymm, hu, _, _, _, _⟩ := posDef_sqrt_props hA
  set R := CFC.sqrt A; set Rc : Matrix (Fin d) (Fin d) ℂ := R.map (algebraMap ℝ ℂ)
  have hmap : A.map (algebraMap ℝ ℂ) = Rcᴴ * Rc := by
    rw [← hsq]; nth_rw 1 [← hsymm]
    change RingHom.mapMatrix (algebraMap ℝ ℂ) (Rᵀ * R) = Rcᴴ * Rc
    rw [map_mul]; exact congrArg (· * Rc) (matrix_map_ofReal_conjTranspose R).symm
  have hRc_u : IsUnit Rc := by
    rw [Matrix.isUnit_iff_isUnit_det,
      show Rc.det = algebraMap ℝ ℂ R.det from (RingHom.map_det (algebraMap ℝ ℂ) R).symm]
    exact isUnit_iff_ne_zero.mpr (by simpa using ((Matrix.isUnit_iff_isUnit_det R).mp hu).ne_zero)
  rw [hmap]; exact Matrix.PosDef.conjTranspose_mul_self Rc (Matrix.mulVec_injective_of_isUnit hRc_u)

/-- **Ostrowski–Reich Theorem**: if $H$ is symmetric positive definite, then the Gauss–Seidel
companion matrix $B = (H_D - L)^{-1} U$ has spectral radius strictly less than $1$. -/
theorem realSpectralRadius_gaussSeidel_lt_one {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    H.gaussSeidelMatrix.realSpectralRadius < 1 := by
  open scoped Matrix.Norms.L2Operator in
  set B := H.gaussSeidelMatrix; set Bc : Matrix (Fin d) (Fin d) ℂ := B.map (algebraMap ℝ ℂ)
  rw [Matrix.realSpectralRadius_def]
  rcases eq_or_ne d 0 with rfl | hd
  · have hBc : Bc = 0 := by ext i; exact i.elim0
    change (spectralRadius ℂ Bc).toReal < 1; rw [hBc, spectrum.spectralRadius_zero]; simp
  · have : NeZero d := ⟨hd⟩
    have hlt : spectralRadius ℂ Bc < (1 : ℝ≥0) := by
      refine spectrum.spectralRadius_lt_of_forall_lt Bc fun z hz ↦ ?_
      have hnu : ¬ IsUnit (z • (1 : Matrix (Fin d) (Fin d) ℂ) - Bc) := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
      have hdet0 : (z • (1 : Matrix (Fin d) (Fin d) ℂ) - Bc).det = 0 := by
        by_contra hne
        exact hnu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hBv : Bc *ᵥ v = z • v := (sub_eq_zero.mp <| by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv_eq).symm
      set Hc : Matrix (Fin d) (Fin d) ℂ := H.map (algebraMap ℝ ℂ)
      have hDiff : (Hc - Bcᴴ * Hc * Bc).PosDef := by
        have hmap : (H - Bᵀ * H * B).map (algebraMap ℝ ℂ) = Hc - Bcᴴ * Hc * Bc := by
          change RingHom.mapMatrix (algebraMap ℝ ℂ) (H - Bᵀ * H * B) = _
          simp only [map_sub, map_mul]
          change Hc - Bᵀ.map (algebraMap ℝ ℂ) * Hc * Bc = _
          rw [matrix_map_ofReal_conjTranspose]
        rw [← hmap]; exact posDef_map_ofReal (ostrowskiReich_sub_posDef hH)
      have hpos_diff := hDiff.re_dotProduct_pos hv_ne
      have hpos_H := (posDef_map_ofReal hH).re_dotProduct_pos hv_ne
      have hval : star v ⬝ᵥ ((Hc - Bcᴴ * Hc * Bc) *ᵥ v) =
          ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Hc *ᵥ v)) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc Bcᴴ, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star v) Bcᴴ,
          Matrix.vecMul_conjTranspose, star_star, hBv, Matrix.mulVec_smul, star_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          Complex.star_def, Complex.mul_conj']; push_cast; ring
      rw [RCLike.re_eq_complex_re, hval, Complex.re_ofReal_mul] at hpos_diff
      rw [RCLike.re_eq_complex_re] at hpos_H
      have h1sub : 0 < 1 - ‖z‖ ^ 2 := pos_of_mul_pos_left hpos_diff hpos_H.le
      exact_mod_cast (by nlinarith [norm_nonneg z] : ‖z‖ < 1)
    change (spectralRadius ℂ Bc).toReal < 1
    simpa only [ENNReal.coe_toReal, NNReal.coe_one] using
      ENNReal.toReal_strict_mono ENNReal.coe_ne_top hlt

end MatrixSplitting

/-! ### Full Conditionals of Multivariate Gaussians -/

section FullConditionals

variable {d : ℕ}

/-- Replace coordinate $j$ of a vector $x \in \mathbb{R}^d$ by $t \in \mathbb{R}$. -/
def updateCoord (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp j t)

/-- Coordinate evaluation of `updateCoord`. -/
@[simp] theorem updateCoord_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) (i : Fin d) :
    updateCoord x j t i = Function.update x.ofLp j t i := rfl

/-- Full conditional mean $\nu_j = \mu_j - H_{jj}^{-1} \sum_{k \neq j} H_{jk}(x_k - \mu_k)$ for
coordinate $j$ of $\mathcal{N}(\mu, H^{-1})$ given the remaining coordinates of $x$. -/
def gaussianFullCondMean (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  μ j - (H j j)⁻¹ * ∑ k ∈ Finset.univ.erase j, H j k * (x k - μ k)

private lemma quadForm_updateCoord_eq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (μ x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    let s := ∑ k ∈ Finset.univ.erase j, H j k * (x k - μ k)
    let rem := ∑ a ∈ Finset.univ.erase j, ∑ b ∈ Finset.univ.erase j,
      (x a - μ a) * (H a b * (x b - μ b))
    ⟪updateCoord x j t - μ, H.toEuclideanLin (updateCoord x j t - μ)⟫ =
      H j j * (t - gaussianFullCondMean μ H x j) ^ 2 + (rem - (H j j)⁻¹ * s ^ 2) := by
  intro s rem
  have hHjj : H j j ≠ 0 := (posDef_diag_pos hH j).ne'
  have hsymm : ∀ a b, H a b = H b a := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.isHermitian.eq b) a
  let y : Fin d → ℝ := fun a ↦ updateCoord x j t a - μ a
  have hyk : ∀ k ∈ Finset.univ.erase j, y k = x k - μ k := fun k hk ↦ by
    simp [y, (Finset.mem_erase.mp hk).1]
  have hinner : ⟪updateCoord x j t - μ, H.toEuclideanLin (updateCoord x j t - μ)⟫ =
      ∑ a : Fin d, ∑ b : Fin d, y a * (H a b * y b) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
      Matrix.inner_toEuclideanCLM]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, y]; rfl
  rw [hinner, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrowj : ∑ b : Fin d, y j * (H j b * y b) = H j j * (y j) ^ 2 + y j * s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl fun k hk ↦ by
      rw [hyk k hk], ← Finset.mul_sum]; ring
  have hrest : ∑ a ∈ Finset.univ.erase j, ∑ b : Fin d, y a * (H a b * y b) = y j * s + rem := by
    have hterm : ∀ a ∈ Finset.univ.erase j, ∑ b : Fin d, y a * (H a b * y b) =
        y j * (H j a * (x a - μ a)) +
          ∑ b ∈ Finset.univ.erase j, (x a - μ a) * (H a b * (x b - μ b)) := fun a ha ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      exact congrArg₂ (· + ·) (by rw [hyk a ha, hsymm a j]; ring)
        (Finset.sum_congr rfl fun b hb ↦ by rw [hyk a ha, hyk b hb])
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrowj, hrest, show y j = t - μ j by simp [y], gaussianFullCondMean]; field_simp [hHjj]; ring

/-- **Full conditional proportionality for multivariate Gaussians**: the coordinate-$j$ slice of
the density of $\mathcal{N}(\mu, H^{-1})$ is a positive constant multiple (independent of $t$) of
the univariate Gaussian density $\mathcal{N}(\nu_j, H_{jj}^{-1})$. -/
theorem multivariateGaussian_fullConditional_density {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (μ x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∃ C > 0, ∀ t : ℝ,
      multivariateGaussianPDFReal μ H⁻¹ (updateCoord x j t) =
        C * gaussianPDFReal (gaussianFullCondMean μ H x j) (Real.toNNReal (H j j)⁻¹) t := by
  have hHjj_pos := posDef_diag_pos hH j; have hinv_pos := inv_pos.mpr hHjj_pos
  have hdet_pos := hH.inv.det_pos
  set s := ∑ k ∈ Finset.univ.erase j, H j k * (x k - μ k)
  set rem := ∑ a ∈ Finset.univ.erase j, ∑ b ∈ Finset.univ.erase j,
    (x a - μ a) * (H a b * (x b - μ b))
  set C := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * H⁻¹.det ^ (-(1 : ℝ) / 2) *
    Real.sqrt (2 * Real.pi * (H j j)⁻¹) * Real.exp (-(rem - (H j j)⁻¹ * s ^ 2) / 2)
  refine ⟨C, by positivity, fun t ↦ ?_⟩
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [Matrix.nonsing_inv_nonsing_inv H hH.det_pos.ne'.isUnit, quadForm_updateCoord_eq hH μ x j t,
    gaussianPDFReal_def, Real.coe_toNNReal _ hinv_pos.le,
    show -(H j j * (t - gaussianFullCondMean μ H x j) ^ 2 + (rem - (H j j)⁻¹ * s ^ 2)) / 2 =
      -(rem - (H j j)⁻¹ * s ^ 2) / 2 +
        -(t - gaussianFullCondMean μ H x j) ^ 2 / (2 * (H j j)⁻¹) by
      field_simp [hHjj_pos.ne']; ring,
    Real.exp_add]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (H j j)⁻¹) ≠ 0 := by positivity
  dsimp only [C]; field_simp [hsqrt_ne]

/-- **Normalized full conditional density for multivariate Gaussians**: dividing the coordinate-$j$
slice of $\mathcal{N}(\mu, H^{-1})$ by its marginal integral yields $\mathcal{N}(\nu_j,
H_{jj}^{-1})$. -/
theorem multivariateGaussian_fullConditional_eq_gaussianPDFReal {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (μ x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    multivariateGaussianPDFReal μ H⁻¹ (updateCoord x j t) /
        (∫ r : ℝ, multivariateGaussianPDFReal μ H⁻¹ (updateCoord x j r)) =
      gaussianPDFReal (gaussianFullCondMean μ H x j) (Real.toNNReal (H j j)⁻¹) t := by
  obtain ⟨C, hC_pos, hC⟩ := multivariateGaussian_fullConditional_density hH μ x j
  have hv_ne : Real.toNNReal (H j j)⁻¹ ≠ 0 := fun h0 ↦
    not_lt_of_ge (Real.toNNReal_eq_zero.mp h0) (inv_pos.mpr (posDef_diag_pos hH j))
  simp_rw [hC, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv_ne, mul_one]
  exact mul_div_cancel_left₀ _ hC_pos.ne'

end FullConditionals

/-! ### DUGS Recurrence and Gaussian Markov Kernel -/

section DUGSRecurrence

variable {d : ℕ}

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; simp [map_mul]

/-- Sequential coordinate update for one full Deterministic Update Gibbs Sampler (DUGS) sweep. -/
def dugsStepCoord (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ
  | j =>
    μ j - (H j j)⁻¹ *
      (∑ i : Fin d, if _ : i < j then H j i * (dugsStepCoord μ H x u i - μ i) else 0) -
    (H j j)⁻¹ * (∑ i : Fin d, if j < i then H j i * (x i - μ i) else 0) +
    (H j j)⁻¹ * u j
termination_by j => j.val

/-- Vectorized one-step Deterministic Update Gibbs Sampler (DUGS) sweep map on $\mathbb{R}^d$. -/
def dugsStep (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (dugsStepCoord μ H x u)

/-- **Vectorized DUGS recurrence**: for symmetric positive definite $H = H_D - L - U$, one
sequential Gibbs sweep satisfies
$x' - \mu = B (x - \mu) + (H_D - L)^{-1} u$, where $B = (H_D - L)^{-1} U$ is the Gauss–Seidel
iteration matrix. -/
theorem dugsStep_eq_recurrence {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (μ x u : EuclideanSpace ℝ (Fin d)) :
    dugsStep μ H x u - μ =
      H.gaussSeidelMatrix.toEuclideanLin (x - μ) +
        (H.diagPart - H.strictLowerNegPart)⁻¹.toEuclideanLin u := by
  set M := H.diagPart - H.strictLowerNegPart; set x' := dugsStep μ H x u
  have hlin : M.toEuclideanLin (x' - μ) - H.strictUpperNegPart.toEuclideanLin (x - μ) = u := by
    ext j
    have hHjj : H j j ≠ 0 := (posDef_diag_pos hH j).ne'
    have hdef : x' j =
        μ j - (H j j)⁻¹ * (∑ i : Fin d, if i < j then H j i * (x' i - μ i) else 0) -
        (H j j)⁻¹ * (∑ i : Fin d, if j < i then H j i * (x i - μ i) else 0) +
        (H j j)⁻¹ * u j := by
      change dugsStepCoord μ H x u j = _; rw [dugsStepCoord]; simp [x', dugsStep]
    have hL : (H.strictLowerNegPart.toEuclideanLin (x' - μ)) j =
        -(∑ i : Fin d, if i < j then H j i * (x' i - μ i) else 0) := by
      change (H.strictLowerNegPart *ᵥ (x' - μ).ofLp) j = _
      rw [← Finset.sum_neg_distrib]
      simp only [Matrix.mulVec, dotProduct, Matrix.strictLowerNegPart_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hD : (H.diagPart.toEuclideanLin (x' - μ)) j = H j j * (x' j - μ j) := by
      change (H.diagPart *ᵥ (x' - μ).ofLp) j = _
      rw [Matrix.diagPart_def, Matrix.mulVec_diagonal]; rfl
    have hU : (H.strictUpperNegPart.toEuclideanLin (x - μ)) j =
        -(∑ i : Fin d, if j < i then H j i * (x i - μ i) else 0) := by
      change (H.strictUpperNegPart *ᵥ (x - μ).ofLp) j = _
      rw [← Finset.sum_neg_distrib]
      simp only [Matrix.mulVec, dotProduct, Matrix.strictUpperNegPart_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    change (M.toEuclideanLin (x' - μ)) j - (H.strictUpperNegPart.toEuclideanLin (x - μ)) j = u j
    have hMsub : (M.toEuclideanLin (x' - μ)) j =
        (H.diagPart.toEuclideanLin (x' - μ)) j -
          (H.strictLowerNegPart.toEuclideanLin (x' - μ)) j := by
      change ((H.diagPart - H.strictLowerNegPart) *ᵥ (x' - μ).ofLp) j =
        (H.diagPart *ᵥ (x' - μ).ofLp) j - (H.strictLowerNegPart *ᵥ (x' - μ).ofLp) j
      rw [Matrix.sub_mulVec]; rfl
    rw [hMsub, hL, hD, hU, hdef]
    field_simp [hHjj]; ring
  have happly := congrArg M⁻¹.toEuclideanLin hlin
  rw [map_sub, ← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul M (isUnit_det_diagPart_sub_strictLowerNegPart hH),
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (x' - μ) = x' - μ by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; simp,
    ← toEuclideanLin_mul_apply, ← Matrix.gaussSeidelMatrix_def] at happly
  exact eq_add_of_sub_eq' happly

/-- Conditional mean $\mu_n(x_0) = \mu + B^n (x_0 - \mu)$ of the $n$-step DUGS chain. -/
def dugsMean (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  μ + (H.gaussSeidelMatrix ^ n).toEuclideanLin (x₀ - μ)

/-- Conditional covariance $\Sigma_n = H^{-1} - B^n H^{-1} (B^{\top})^n$ of $n$-step DUGS. -/
def dugsCov (H : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  H⁻¹ - H.gaussSeidelMatrix ^ n * H⁻¹ * H.gaussSeidelMatrixᵀ ^ n

/-- At step $0$, the DUGS conditional mean is the initial state $x_0$. -/
@[simp] theorem dugsMean_zero (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : dugsMean μ H 0 x₀ = x₀ := by simp [dugsMean]

/-- At step $0$, the DUGS conditional covariance is $0$. -/
@[simp] theorem dugsCov_zero (H : Matrix (Fin d) (Fin d) ℝ) : dugsCov H 0 = 0 := by simp [dugsCov]

/-- One-step covariance recursion: $\Sigma_{n+1} = \Sigma_1 + B \Sigma_n B^{\top}$. -/
theorem dugsCov_succ (H : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    dugsCov H (n + 1) =
      dugsCov H 1 + H.gaussSeidelMatrix * dugsCov H n * H.gaussSeidelMatrixᵀ := by
  set B := H.gaussSeidelMatrix
  simp only [dugsCov, pow_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B (B ^ n), ← pow_succ', ← pow_succ Bᵀ n]; abel

/-- For positive definite $H$, `dugsCov H n` is positive semidefinite for all $n \ge 0$. -/
theorem dugsCov_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (n : ℕ) :
    (dugsCov H n).PosSemidef := by
  induction n with
  | zero => rw [dugsCov_zero]; exact Matrix.PosSemidef.zero
  | succ n ih =>
    have h1 : (dugsCov H 1).PosSemidef := by
      simpa [dugsCov] using (gaussSeidel_cov_posDef hH).posSemidef
    rw [dugsCov_succ]; refine h1.add ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ih.mul_mul_conjTranspose_same H.gaussSeidelMatrix

/-- For positive definite $H$, `dugsCov H n` is strictly positive definite for every $n \ge 1$. -/
theorem dugsCov_posDef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {n : ℕ} (hn : n ≠ 0) :
    (dugsCov H n).PosDef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : (dugsCov H 1).PosDef := by simpa [dugsCov] using gaussSeidel_cov_posDef hH
  rw [dugsCov_succ]; refine h1.add_posSemidef ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (dugsCov_posSemidef hH k).mul_mul_conjTranspose_same H.gaussSeidelMatrix

/-- One-step Markov transition kernel of DUGS targeting $\mathcal{N}(\mu, H^{-1})$. -/
def dugsGaussianKernel (μ : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun x ↦ multivariateGaussian (dugsMean μ H 1 x) (dugsCov H 1),
    measurable_multivariateGaussian.comp
      ((measurable_const.add
        ((H.gaussSeidelMatrix ^ 1).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
          (measurable_id.sub measurable_const))).prodMk measurable_const)⟩

/-- `dugsGaussianKernel` is a Markov kernel. -/
instance instIsMarkovKernelDugsGaussianKernel (μ : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) : IsMarkovKernel (dugsGaussianKernel μ H) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian (dugsMean μ H 1 x) (dugsCov H 1)))⟩

/-- Direct evaluation of `dugsGaussianKernel`. -/
@[simp] theorem dugsGaussianKernel_apply (μ : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dugsGaussianKernel μ H x = multivariateGaussian (dugsMean μ H 1 x) (dugsCov H 1) := rfl

/-- Pushforward characterization: one DUGS step from $x$ with independent noise
$U \sim \mathcal{N}(0, H_D)$ has law `dugsGaussianKernel μ H x`. -/
theorem dugsGaussianKernel_apply_eq_map_dugsStep {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    dugsGaussianKernel μ H x = (multivariateGaussian 0 H.diagPart).map (dugsStep μ H x) := by
  have hfun : dugsStep μ H x =
      fun u ↦ (H.diagPart - H.strictLowerNegPart)⁻¹.toEuclideanLin u + dugsMean μ H 1 x := funext
    fun u ↦ by
      have heq : dugsStep μ H x u = μ + (H.gaussSeidelMatrix.toEuclideanLin (x - μ) +
          (H.diagPart - H.strictLowerNegPart)⁻¹.toEuclideanLin u) :=
        eq_add_of_sub_eq'
          (by simpa [sub_eq_add_neg, add_comm] using dugsStep_eq_recurrence hH μ x u)
      rw [heq, dugsMean, pow_one]; abel
  rw [hfun, map_affine_multivariateGaussian 0 (diagPart_posDef hH).posSemidef, map_zero, zero_add,
    gaussSeidel_cov_identity hH, dugsGaussianKernel_apply, dugsCov, pow_one, pow_one]

private lemma bind_multivariateGaussian_affine {m c : EuclideanSpace ℝ (Fin d)}
    {S Q : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hQ : Q.PosSemidef)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian m S).bind
        (fun y ↦ multivariateGaussian (c + A.toEuclideanLin y) Q) =
      multivariateGaussian (c + A.toEuclideanLin m) (Q + A * S * Aᵀ) := by
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun y ↦ multivariateGaussian (c + A.toEuclideanLin y) Q,
      measurable_multivariateGaussian.comp ((measurable_const.add
        A.toEuclideanLin.continuous_of_finiteDimensional.measurable).prodMk measurable_const)⟩
  have : IsMarkovKernel κ := ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian (c + A.toEuclideanLin y) Q))⟩
  have hcov : (Q + A * S * Aᵀ).PosSemidef := hQ.add <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  change κ ∘ₘ multivariateGaussian m S = _
  apply Measure.ext_of_charFun; funext t
  rw [charFun_apply, charFun_multivariateGaussian hcov]
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪z, t⟫ : ℂ) * Complex.I)) (κ ∘ₘ multivariateGaussian m S) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun z ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  change ∫ z, Complex.exp ((⟪z, t⟫ : ℂ) * Complex.I) ∂((multivariateGaussian m S).bind κ) = _
  rw [Measure.integral_bind κ.aemeasurable hint]
  have hadj : ∀ v, ⟪Aᵀ.toEuclideanLin t, v⟫ = ⟪t, A.toEuclideanLin v⟫ := fun v ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  simp_rw [show ∀ y, ∫ z, Complex.exp ((⟪z, t⟫ : ℂ) * Complex.I) ∂κ y =
      Complex.exp ((⟪t, c⟫ : ℂ) * Complex.I - ((t.ofLp ⬝ᵥ Q *ᵥ t.ofLp : ℝ) : ℂ) / 2) *
        Complex.exp ((⟪y, Aᵀ.toEuclideanLin t⟫ : ℂ) * Complex.I) from fun y ↦ by
      change charFun (multivariateGaussian (c + A.toEuclideanLin y) Q) t = _
      rw [charFun_multivariateGaussian hQ, ← Complex.exp_add]; congr 1
      rw [inner_add_right, ← hadj y, real_inner_comm y, Complex.ofReal_add]; ring,
    integral_const_mul]
  rw [show ∫ y, Complex.exp ((⟪y, Aᵀ.toEuclideanLin t⟫ : ℂ) * Complex.I)
      ∂multivariateGaussian m S = charFun (multivariateGaussian m S) (Aᵀ.toEuclideanLin t) from
      (charFun_apply _).symm, charFun_multivariateGaussian hS, ← Complex.exp_add]
  congr 1
  have hquad : (Aᵀ.toEuclideanLin t).ofLp ⬝ᵥ S *ᵥ (Aᵀ.toEuclideanLin t).ofLp =
      t.ofLp ⬝ᵥ (A * S * Aᵀ) *ᵥ t.ofLp := by
    rw [show (Aᵀ.toEuclideanLin t).ofLp = Aᵀ *ᵥ t.ofLp by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Aᵀ t]
    nth_rw 1 [Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hadj m, hquad, inner_add_right, Matrix.add_mulVec, dotProduct_add,
    Complex.ofReal_add, Complex.ofReal_add]; ring

private lemma dugsGaussianKernel_eq_affine (μ : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) :
    (dugsGaussianKernel μ H : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) =
      fun y ↦ multivariateGaussian
        ((μ - H.gaussSeidelMatrix.toEuclideanLin μ) + H.gaussSeidelMatrix.toEuclideanLin y)
        (dugsCov H 1) := by
  funext y; rw [dugsGaussianKernel_apply, dugsMean, pow_one, map_sub]; congr 1; abel

/-- **Exact $n$-step Gaussian transition law of DUGS**: $(P_{\mathrm{DUGS}}^n)(x_0, \cdot) =
\mathcal{N}(\mu + B^n(x_0 - \mu), H^{-1} - B^n H^{-1} (B^{\top})^n)$. -/
theorem dugsGaussianKernel_nStep_law {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (μ x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ((dugsGaussianKernel μ H) ^ n) x₀ = multivariateGaussian (dugsMean μ H n x₀) (dugsCov H n) := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, dugsMean_zero, dugsCov_zero,
      multivariateGaussian_zero_right]
  | succ n ih =>
    rw [pow_succ']
    change ((dugsGaussianKernel μ H) ∘ₖ ((dugsGaussianKernel μ H) ^ n)) x₀ = _
    rw [Kernel.comp_apply, ih, dugsGaussianKernel_eq_affine,
      bind_multivariateGaussian_affine (dugsCov_posSemidef hH n)
        (by simpa [dugsCov] using (gaussSeidel_cov_posDef hH).posSemidef)]
    exact congrArg₂ multivariateGaussian
      (by simp only [dugsMean, map_add, ← toEuclideanLin_mul_apply, ← pow_succ']; abel)
      (dugsCov_succ H n).symm

/-- **Invariance of the Gaussian target**: $\mathcal{N}(\mu, H^{-1})$ is invariant under the
DUGS Markov kernel. -/
theorem dugsGaussianKernel_invariant {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) :
    (dugsGaussianKernel μ H).Invariant (multivariateGaussian μ H⁻¹) := by
  rw [Kernel.Invariant, dugsGaussianKernel_eq_affine,
    bind_multivariateGaussian_affine hH.inv.posSemidef
      (by simpa [dugsCov] using (gaussSeidel_cov_posDef hH).posSemidef)]
  exact congrArg₂ multivariateGaussian (by abel) (by simp [dugsCov])

end DUGSRecurrence

/-! ### Gaussian $\chi^2$-Divergence and Convergence Rate -/

section ConvergenceRate

variable {d : ℕ}

/-- $\chi^2$-divergence between multivariate Gaussian densities
$\mathcal{N}(\mu_1, S_1)$ and $\mathcal{N}(\mu_2, S_2)$. -/
def gaussianChiSqDiv (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ x, (multivariateGaussianPDFReal μ₁ S₁ x / multivariateGaussianPDFReal μ₂ S₂ x - 1) ^ 2 *
    multivariateGaussianPDFReal μ₂ S₂ x

private lemma lintegral_multivariateGaussianPDFReal {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal m S x) = 1 := by
  have h := congrArg (· Set.univ) (multivariateGaussian_eq_withDensity hS m)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    multivariateGaussianPDF_def] at h; exact h.symm

private lemma integral_multivariateGaussianPDFReal {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ (Fin d)) : ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))
    (measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable,
    lintegral_multivariateGaussianPDFReal hS m]; simp

private lemma integrable_multivariateGaussianPDFReal {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ (Fin d)) : Integrable (multivariateGaussianPDFReal m S) :=
  ⟨(measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S)),
      lintegral_multivariateGaussianPDFReal hS m]; exact ENNReal.one_lt_top⟩

private lemma posDef_smul_one_sub_transpose_mul_of_mul_transpose {c : ℝ} (hc : 0 < c)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - X * Xᵀ).PosDef) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ) - Xᵀ * X).PosDef := by
  have hH : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - Xᵀ * X).IsHermitian :=
    Matrix.IsHermitian.sub
      (by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm])
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self X)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  have hnorm_v : 0 < v ⬝ᵥ v := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hv
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  by_cases hXv : X *ᵥ v = 0
  · rw [hXv, dotProduct_zero, sub_zero]; exact mul_pos hc hnorm_v
  · set w := X *ᵥ v
    have hnorm_w : 0 < w ⬝ᵥ w := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hXv
    have hXtw : w ⬝ᵥ ((X * Xᵀ) *ᵥ w) = (Xᵀ *ᵥ w) ⬝ᵥ (Xᵀ *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hlt_w : (Xᵀ *ᵥ w) ⬝ᵥ (Xᵀ *ᵥ w) < c * (w ⬝ᵥ w) := by
      have hpos := hX.dotProduct_mulVec_pos hXv
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hXtw] at hpos; linarith
    have hcs : (w ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * ((Xᵀ *ᵥ w) ⬝ᵥ (Xᵀ *ᵥ w)) := by
      have hw : w ⬝ᵥ w = v ⬝ᵥ (Xᵀ *ᵥ w) := by
        simp only [w]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      simpa [star_trivial, hw, sq] using Matrix.PosDef.one.star_dotProduct_mulVec_mul_le v (Xᵀ *ᵥ w)
    have : (w ⬝ᵥ w) ^ 2 < (v ⬝ᵥ v) * (c * (w ⬝ᵥ w)) :=
      lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left hlt_w hnorm_v)
    nlinarith

private lemma posDef_two_inv_sub_inv {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (h2 : ((2 : ℝ) • S₂ - S₁).PosDef) :
    ((2 : ℝ) • S₁⁻¹ - S₂⁻¹).PosDef := by
  set R₁ := CFC.sqrt S₁; set R₂ := CFC.sqrt S₂
  obtain ⟨hR₁_sq, hR₁_symm, hR₁_u, hR₁_im, hR₁_mi, hR₁_isq, hR₁_isymm⟩ := posDef_sqrt_props hS₁
  obtain ⟨hR₂_sq, _, hR₂_u, hR₂_im, hR₂_mi, hR₂_isq, hR₂_isymm⟩ := posDef_sqrt_props hS₂
  set X := R₂⁻¹ * R₁
  have hXt : Xᵀ = R₁ * R₂⁻¹ := by rw [Matrix.transpose_mul, hR₁_symm, hR₂_isymm]
  have hXXt_pos : ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - X * Xᵀ).PosDef := by
    rw [show (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - X * Xᵀ =
        R₂⁻¹ * ((2 : ℝ) • S₂ - S₁) * R₂⁻¹ by
      rw [hXt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hR₂_sq,
        ← Matrix.mul_assoc R₂⁻¹ R₂ R₂, hR₂_im, Matrix.one_mul, hR₂_mi]
      simp only [X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc R₁ R₁, hR₁_sq]]
    exact (posDef_symm_conj_iff hR₂_isymm (Matrix.isUnit_nonsing_inv_iff.mpr hR₂_u)).mpr h2
  rw [show (2 : ℝ) • S₁⁻¹ - S₂⁻¹ =
      R₁⁻¹ * ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - Xᵀ * X) * R₁⁻¹ by
    rw [hXt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hR₁_isq]
    congr 1
    calc S₂⁻¹ = (R₁⁻¹ * R₁) * (R₂⁻¹ * R₂⁻¹) * (R₁ * R₁⁻¹) := by rw [hR₁_im, hR₁_mi, hR₂_isq]; simp
      _ = R₁⁻¹ * (R₁ * R₂⁻¹ * (R₂⁻¹ * R₁)) * R₁⁻¹ := by simp only [Matrix.mul_assoc]]
  exact (posDef_symm_conj_iff hR₁_isymm (Matrix.isUnit_nonsing_inv_iff.mpr hR₁_u)).mpr
    (posDef_smul_one_sub_transpose_mul_of_mul_transpose (by positivity) hXXt_pos)

/-- **Closed-form $\chi^2$-divergence between multivariate Gaussians**: for symmetric positive
definite $S_1$, $S_2$, and $2 S_2 - S_1$,
$d_{\chi^2}(\mathcal{N}(\mu_1, S_1) \| \mathcal{N}(\mu_2, S_2)) =
\frac{|S_2|}{\sqrt{|S_1|\,|2 S_2 - S_1|}}
\exp\langle \mu_1 - \mu_2, (2 S_2 - S_1)^{-1}(\mu_1 - \mu_2)\rangle - 1$. -/
theorem gaussianChiSqDiv_eq {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (h2 : ((2 : ℝ) • S₂ - S₁).PosDef)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    gaussianChiSqDiv μ₁ μ₂ S₁ S₂ =
      S₂.det / Real.sqrt (S₁.det * ((2 : ℝ) • S₂ - S₁).det) *
        Real.exp ⟪μ₁ - μ₂, ((2 : ℝ) • S₂ - S₁)⁻¹.toEuclideanLin (μ₁ - μ₂)⟫ - 1 := by
  set P := (2 : ℝ) • S₁⁻¹ - S₂⁻¹
  have hP : P.PosDef := posDef_two_inv_sub_inv hS₁ hS₂ h2; have hPinv : P⁻¹.PosDef := hP.inv
  have hS₁_det := hS₁.det_pos; have hS₂_det := hS₂.det_pos
  have h2_det := h2.det_pos; have hP_det := hP.det_pos
  have hS₁_mul := Matrix.mul_nonsing_inv S₁ hS₁_det.ne'.isUnit
  have hS₂_mul := Matrix.mul_nonsing_inv S₂ hS₂_det.ne'.isUnit
  have hP_mul := Matrix.mul_nonsing_inv P hP_det.ne'.isUnit
  have hfactor : S₂ * P * S₁ = (2 : ℝ) • S₂ - S₁ := by
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul S₁ hS₁_det.ne'.isUnit, hS₂_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hinv_factor : ((2 : ℝ) • S₂ - S₁)⁻¹ = S₁⁻¹ * P⁻¹ * S₂⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hfactor]
    calc S₂ * P * S₁ * (S₁⁻¹ * P⁻¹ * S₂⁻¹)
        = S₂ * P * (S₁ * S₁⁻¹) * P⁻¹ * S₂⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S₂ * (P * P⁻¹) * S₂⁻¹ := by rw [hS₁_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP_mul, Matrix.mul_one, hS₂_mul]
  set u := μ₁ - μ₂; set v := ((2 : ℝ) • (P⁻¹ * S₁⁻¹)).toEuclideanLin u; set m := μ₂ + v
  set C := S₂.det / Real.sqrt (S₁.det * ((2 : ℝ) • S₂ - S₁).det) *
    Real.exp ⟪u, ((2 : ℝ) • S₂ - S₁)⁻¹.toEuclideanLin u⟫
  have hdet_pref : (S₁.det ^ (-(1 : ℝ) / 2)) ^ 2 / S₂.det ^ (-(1 : ℝ) / 2) =
      S₂.det / Real.sqrt (S₁.det * ((2 : ℝ) • S₂ - S₁).det) * P⁻¹.det ^ (-(1 : ℝ) / 2) := by
    have hPinv_det : P⁻¹.det = S₂.det * S₁.det / ((2 : ℝ) • S₂ - S₁).det := by
      have hdet := congrArg Matrix.det hfactor
      rw [Matrix.det_mul, Matrix.det_mul] at hdet
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        show P.det = ((2 : ℝ) • S₂ - S₁).det / (S₂.det * S₁.det) by
          field_simp [hS₁_det.ne', hS₂_det.ne']; linarith, inv_div]
    have hr : ∀ {a : ℝ}, 0 < a → a ^ (-(1 : ℝ) / 2) = (Real.sqrt a)⁻¹ := fun {a} ha ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]; congr 1; ring
    rw [hr hS₁_det, hr hS₂_det, hr hPinv.det_pos, hPinv_det, Real.sqrt_div (by positivity),
      Real.sqrt_mul hS₂_det.le, Real.sqrt_mul hS₁_det.le, inv_div, inv_pow, Real.sq_sqrt hS₁_det.le]
    have hs1 : Real.sqrt S₁.det ≠ 0 := by positivity
    have hs2 : Real.sqrt S₂.det ≠ 0 := by positivity
    have hs21 : Real.sqrt ((2 : ℝ) • S₂ - S₁).det ≠ 0 := by positivity
    field_simp [hs1, hs2, hs21, hS₁_det.ne']
    rw [Real.sq_sqrt hS₁_det.le, Real.sq_sqrt hS₂_det.le]; ring
  have hq : ∀ {A : Matrix (Fin d) (Fin d) ℝ}, A.IsHermitian →
      ∀ a b, ⟪a - b, A.toEuclideanLin (a - b)⟫ =
        ⟪a, A.toEuclideanLin a⟫ - 2 * ⟪a, A.toEuclideanLin b⟫ + ⟪b, A.toEuclideanLin b⟫ :=
    fun {A} hA a b ↦ by
      have hs : ⟪b, A.toEuclideanLin a⟫ = ⟪a, A.toEuclideanLin b⟫ := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hA.eq, real_inner_comm]
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs]; ring
  have hPv : P.toEuclideanLin v = ((2 : ℝ) • S₁⁻¹).toEuclideanLin u := by
    simp only [v, ← toEuclideanLin_mul_apply, Matrix.mul_smul, ← Matrix.mul_assoc, hP_mul,
      Matrix.one_mul]
  have hu_eq : ⟪v, P.toEuclideanLin v⟫ - 2 * ⟪u, S₁⁻¹.toEuclideanLin u⟫ =
      2 * ⟪u, ((2 : ℝ) • S₂ - S₁)⁻¹.toEuclideanLin u⟫ := by
    have hvq : ⟪v, P.toEuclideanLin v⟫ = 4 * ⟪u, (S₁⁻¹ * P⁻¹ * S₁⁻¹).toEuclideanLin u⟫ := by
      have h2v : ⟪(P⁻¹ * S₁⁻¹).toEuclideanLin u, S₁⁻¹.toEuclideanLin u⟫ =
          ⟪u, (S₁⁻¹ * P⁻¹ * S₁⁻¹).toEuclideanLin u⟫ := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← toEuclideanLin_mul_apply, Matrix.conjTranspose_mul, hS₁.inv.isHermitian.eq,
          hPinv.isHermitian.eq, Matrix.mul_assoc]
      rw [hPv]; simp only [v, map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h2v]; ring
    have hcomb : (4 : ℝ) • (S₁⁻¹ * P⁻¹ * S₁⁻¹) - (2 : ℝ) • S₁⁻¹ =
        (2 : ℝ) • ((2 : ℝ) • S₂ - S₁)⁻¹ := by
      rw [hinv_factor]
      calc (4 : ℝ) • (S₁⁻¹ * P⁻¹ * S₁⁻¹) - (2 : ℝ) • S₁⁻¹
          = (2 : ℝ) • (S₁⁻¹ * P⁻¹ * ((2 : ℝ) • S₁⁻¹)) - (2 : ℝ) • (S₁⁻¹ * P⁻¹ * P) := by
            rw [Matrix.mul_assoc S₁⁻¹ P⁻¹ P, Matrix.nonsing_inv_mul P hP_det.ne'.isUnit,
              Matrix.mul_one, Matrix.mul_smul, smul_smul]; norm_num
        _ = (2 : ℝ) • (S₁⁻¹ * P⁻¹ * ((2 : ℝ) • S₁⁻¹ - P)) := by rw [← smul_sub, ← Matrix.mul_sub]
        _ = (2 : ℝ) • (S₁⁻¹ * P⁻¹ * S₂⁻¹) := by simp [P]
    have happ := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ⟪u, M.toEuclideanLin u⟫) hcomb
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right] at happ
    rw [hvq]; linarith
  have hratio : ∀ x : EuclideanSpace ℝ (Fin d),
      (multivariateGaussianPDFReal μ₁ S₁ x) ^ 2 / multivariateGaussianPDFReal μ₂ S₂ x =
        C * multivariateGaussianPDFReal m P⁻¹ x := fun x ↦ by
    have hquad_id : 2 * (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫ / 2) -
          (-⟪x - μ₂, S₂⁻¹.toEuclideanLin (x - μ₂)⟫ / 2) =
        ⟪u, ((2 : ℝ) • S₂ - S₁)⁻¹.toEuclideanLin u⟫ +
          (-⟪x - m, (P⁻¹)⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
      set y := x - μ₂
      rw [Matrix.nonsing_inv_nonsing_inv P hP_det.ne'.isUnit,
        show x - μ₁ = y - u by simp only [y, u]; abel,
        show x - m = y - v by simp only [y, m]; abel,
        hq hS₁.inv.isHermitian y u, hq hP.isHermitian y v]
      nth_rw 1 [hPv]
      have hPy : ⟪y, P.toEuclideanLin y⟫ =
          2 * ⟪y, S₁⁻¹.toEuclideanLin y⟫ - ⟪y, S₂⁻¹.toEuclideanLin y⟫ := by
        simp [P, map_sub, map_smul, inner_sub_right, inner_smul_right]
      simp only [map_smul, LinearMap.smul_apply, inner_smul_right]; linarith
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def]; dsimp only [C]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_mul_comm, ← Real.exp_sub,
      hquad_id, Real.exp_add, mul_div_mul_comm, sq, mul_div_cancel_right₀ _ (by positivity),
      hdet_pref]; ring
  rw [gaussianChiSqDiv]
  simp_rw [show ∀ x, (multivariateGaussianPDFReal μ₁ S₁ x / multivariateGaussianPDFReal μ₂ S₂ x - 1)
      ^ 2 * multivariateGaussianPDFReal μ₂ S₂ x =
      (C * multivariateGaussianPDFReal m P⁻¹ x - 2 * multivariateGaussianPDFReal μ₁ S₁ x) +
        multivariateGaussianPDFReal μ₂ S₂ x from fun x ↦ by
    rw [← hratio x]; field_simp [(multivariateGaussianPDFReal_pos hS₂_det μ₂ x).ne']; ring]
  have hi1 := (integrable_multivariateGaussianPDFReal hPinv m).const_mul C
  have hi2 := (integrable_multivariateGaussianPDFReal hS₁ μ₁).const_mul 2
  have hi12 : Integrable (fun x ↦ C * multivariateGaussianPDFReal m P⁻¹ x -
      2 * multivariateGaussianPDFReal μ₁ S₁ x) := hi1.sub hi2
  rw [integral_add hi12 (integrable_multivariateGaussianPDFReal hS₂ μ₂),
    integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_multivariateGaussianPDFReal hPinv m, integral_multivariateGaussianPDFReal hS₁ μ₁,
    integral_multivariateGaussianPDFReal hS₂ μ₂]; ring

private lemma posDef_one_sub_two_quad {M : Matrix (Fin d) (Fin d) ℝ}
    (hMMt : (1 - M * Mᵀ).PosDef) :
    (1 - (2 : ℝ) • (Mᵀ * (1 + M * Mᵀ)⁻¹ * M)).PosDef ∧
      (1 - (2 : ℝ) • (Mᵀ * (1 + M * Mᵀ)⁻¹ * M)).det =
        (1 - M * Mᵀ).det / (1 + M * Mᵀ).det := by
  have hMtM : (1 - Mᵀ * M).PosDef := by
    simpa using posDef_smul_one_sub_transpose_mul_of_mul_transpose zero_lt_one (by simpa using hMMt)
  have hadd1 : (1 + M * Mᵀ).PosDef := Matrix.PosDef.one.add_posSemidef <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M
  have hadd2 : (1 + Mᵀ * M).PosDef := Matrix.PosDef.one.add_posSemidef <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hadd2_im := Matrix.nonsing_inv_mul _ hadd2.det_pos.ne'.isUnit
  have hpush : Mᵀ * (1 + M * Mᵀ)⁻¹ = (1 + Mᵀ * M)⁻¹ * Mᵀ := by
    calc Mᵀ * (1 + M * Mᵀ)⁻¹
        = ((1 + Mᵀ * M)⁻¹ * (1 + Mᵀ * M)) * Mᵀ * (1 + M * Mᵀ)⁻¹ := by rw [hadd2_im, Matrix.one_mul]
      _ = (1 + Mᵀ * M)⁻¹ * (Mᵀ * (1 + M * Mᵀ)) * (1 + M * Mᵀ)⁻¹ := by
          rw [Matrix.mul_assoc (1 + Mᵀ * M)⁻¹, show (1 + Mᵀ * M) * Mᵀ = Mᵀ * (1 + M * Mᵀ) by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]]
      _ = (1 + Mᵀ * M)⁻¹ * Mᵀ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadd1.det_pos.ne'.isUnit,
            Matrix.mul_one]
  have hform : 1 - (2 : ℝ) • (Mᵀ * (1 + M * Mᵀ)⁻¹ * M) = (1 + Mᵀ * M)⁻¹ * (1 - Mᵀ * M) := by
    have hMtM_eq : (1 + Mᵀ * M)⁻¹ * (Mᵀ * M) = 1 - (1 + Mᵀ * M)⁻¹ := by
      calc (1 + Mᵀ * M)⁻¹ * (Mᵀ * M) = (1 + Mᵀ * M)⁻¹ * ((1 + Mᵀ * M) - 1) := by abel_nf
        _ = 1 - (1 + Mᵀ * M)⁻¹ := by rw [Matrix.mul_sub, hadd2_im, Matrix.mul_one]
    rw [hpush, Matrix.mul_assoc, hMtM_eq, Matrix.mul_sub, Matrix.mul_one, hMtM_eq, two_smul]; abel
  refine ⟨?_, ?_⟩
  · have hprod_pos : ((1 - Mᵀ * M) * (1 + Mᵀ * M)).PosDef := by
      rw [show (1 - Mᵀ * M) * (1 + Mᵀ * M) = (1 - Mᵀ * M) + Mᵀ * (1 - M * Mᵀ) * M by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]]
      exact hMtM.add_posSemidef <| by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hMMt.posSemidef.conjTranspose_mul_mul_same M
    rw [hform, show (1 + Mᵀ * M)⁻¹ * (1 - Mᵀ * M) =
        (1 + Mᵀ * M)⁻¹ * ((1 - Mᵀ * M) * (1 + Mᵀ * M)) * (1 + Mᵀ * M)⁻¹ by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (1 - Mᵀ * M),
        Matrix.mul_nonsing_inv _ hadd2.det_pos.ne'.isUnit, Matrix.mul_one]]
    exact (posDef_symm_conj_iff
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hadd2.inv.isHermitian.eq)
      hadd2.inv.isUnit).mpr hprod_pos
  · rw [hform, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Matrix.det_one_sub_mul_comm Mᵀ M,
      show (1 + Mᵀ * M).det = (1 + M * Mᵀ).det by
        simpa [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add] using
          Matrix.det_one_sub_mul_comm (-Mᵀ) M, inv_mul_eq_div]

/-- **Exact expected $\chi^2$-divergence of the $n$-step DUGS chain**: for every $n \ge 1$,
$\mathbb{E}_{X_0 \sim \mathcal{N}(\mu, H^{-1})}
\bigl[d_{\chi^2}(P_{\mathrm{DUGS}}^n(X_0, \cdot) \| \mathcal{N}(\mu, H^{-1}))\bigr]
= \det\bigl(I - H B^n H^{-1} (B^{\top})^n\bigr)^{-1} - 1$. -/
theorem expected_dugs_gaussianChiSqDiv_eq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : n ≠ 0) :
    ∫ x₀, gaussianChiSqDiv (dugsMean μ H n x₀) μ (dugsCov H n) H⁻¹
        ∂(multivariateGaussian μ H⁻¹) =
      (1 - H * H.gaussSeidelMatrix ^ n * H⁻¹ * H.gaussSeidelMatrixᵀ ^ n).det⁻¹ - 1 := by
  set B := H.gaussSeidelMatrix; set S := H⁻¹; set Sn := dugsCov H n
  have hS : S.PosDef := hH.inv; have hSn : Sn.PosDef := dugsCov_posDef hH hn
  have h2_eq : (2 : ℝ) • S - Sn = S + B ^ n * S * Bᵀ ^ n := by
    simp only [Sn, dugsCov, two_smul]; abel
  have h2 : ((2 : ℝ) • S - Sn).PosDef := by
    rw [h2_eq]; refine hS.add_posSemidef ?_
    rw [← show (B ^ n)ᴴ = Bᵀ ^ n by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow]]
    exact hS.posSemidef.mul_mul_conjTranspose_same (B ^ n)
  set R := CFC.sqrt S
  obtain ⟨hR_sq, hR_symm, hR_u, hR_im, hR_mi, hR_isq, hR_isymm⟩ := posDef_sqrt_props hS
  set M := R⁻¹ * B ^ n * R
  have hMt : Mᵀ = R * Bᵀ ^ n * R⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hR_symm, hR_isymm, Matrix.transpose_pow,
      Matrix.mul_assoc]
  have hMMt_conj : B ^ n * S * Bᵀ ^ n = R * (M * Mᵀ) * R := by
    rw [hMt]
    calc B ^ n * S * Bᵀ ^ n
        = (R * R⁻¹ * B ^ n) * (R * R) * (Bᵀ ^ n * (R⁻¹ * R)) := by rw [hR_sq, hR_mi, hR_im]; simp
      _ = R * (R⁻¹ * B ^ n * R * (R * Bᵀ ^ n * R⁻¹)) * R := by simp only [Matrix.mul_assoc]
  have hSn_eq : Sn = R * (1 - M * Mᵀ) * R := by
    rw [show Sn = S - B ^ n * S * Bᵀ ^ n from rfl, hMMt_conj, ← hR_sq, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one]
  have h2_conj : (2 : ℝ) • S - Sn = R * (1 + M * Mᵀ) * R := by
    rw [h2_eq, hMMt_conj, ← hR_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hMMt_pos : (1 - M * Mᵀ).PosDef := (posDef_symm_conj_iff hR_symm hR_u).mp (hSn_eq ▸ hSn)
  have h1pMMt_pos : (1 + M * Mᵀ).PosDef := (posDef_symm_conj_iff hR_symm hR_u).mp (h2_conj ▸ h2)
  set Θ := Bᵀ ^ n * ((2 : ℝ) • S - Sn)⁻¹ * B ^ n
  have hΘ_herm : Θ.IsHermitian := by
    rw [show Θ = (B ^ n)ᴴ * ((2 : ℝ) • S - Sn)⁻¹ * B ^ n by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow]]
    exact Matrix.isHermitian_conjTranspose_mul_mul (B ^ n) h2.inv.isHermitian
  have hsand : R * Θ * R = Mᵀ * (1 + M * Mᵀ)⁻¹ * M := by
    have h2_inv : ((2 : ℝ) • S - Sn)⁻¹ = R⁻¹ * (1 + M * Mᵀ)⁻¹ * R⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [h2_conj]
      calc R * (1 + M * Mᵀ) * R * (R⁻¹ * (1 + M * Mᵀ)⁻¹ * R⁻¹)
          = R * ((1 + M * Mᵀ) * (R * R⁻¹) * (1 + M * Mᵀ)⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hR_mi, Matrix.mul_one, Matrix.mul_nonsing_inv _ h1pMMt_pos.det_pos.ne'.isUnit,
              Matrix.mul_one, hR_mi]
    nth_rw 1 [hMt]; simp only [Θ, h2_inv, M, Matrix.mul_assoc]
  obtain ⟨hmgf_pos, hmgf_det⟩ := posDef_one_sub_two_quad hMMt_pos
  have hmgf_pos' : (1 - (2 * 1 : ℝ) • (CFC.sqrt S * Θ * CFC.sqrt S)).PosDef := by
    simpa [R, hsand] using hmgf_pos
  have hint_exp : Integrable (fun z ↦ Real.exp ⟪z, Θ.toEuclideanLin z⟫)
      (multivariateGaussian 0 S) := by
    simpa [integrableExpSet, one_mul] using
      (mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff S hΘ_herm 1).mpr hmgf_pos'
  have hmgf_val : ∫ z, Real.exp ⟪z, Θ.toEuclideanLin z⟫ ∂(multivariateGaussian 0 S) =
      ((1 - M * Mᵀ).det / (1 + M * Mᵀ).det) ^ (-1 / 2 : ℝ) := by
    have h := mgf_inner_toEuclideanLin_multivariateGaussian_sqrt S hΘ_herm hmgf_pos'
    rw [show CFC.sqrt S * Θ * CFC.sqrt S = Mᵀ * (1 + M * Mᵀ)⁻¹ * M from hsand,
      mul_one, hmgf_det] at h; simpa [mgf, one_mul] using h
  set C := S.det / Real.sqrt (Sn.det * ((2 : ℝ) • S - Sn).det)
  simp_rw [show ∀ x₀, gaussianChiSqDiv (dugsMean μ H n x₀) μ Sn S =
      C * Real.exp ⟪x₀ - μ, Θ.toEuclideanLin (x₀ - μ)⟫ - 1 from fun x₀ ↦ by
    rw [gaussianChiSqDiv_eq hSn hS h2,
      show dugsMean μ H n x₀ - μ = (B ^ n).toEuclideanLin (x₀ - μ) by simp [dugsMean, B],
      Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_pow]]
  have hshift : (multivariateGaussian μ S).map (fun x₀ ↦ x₀ - μ) = multivariateGaussian 0 S := by
    rw [show (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ x₀ - μ) =
      fun x₀ ↦ (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x₀ + (-μ) from
      funext fun x₀ ↦ by simp [sub_eq_add_neg], map_affine_multivariateGaussian μ hS.posSemidef]
    simp
  have hint_full : Integrable (fun x₀ ↦ C * Real.exp ⟪x₀ - μ, Θ.toEuclideanLin (x₀ - μ)⟫)
      (multivariateGaussian μ S) := by
    rw [← hshift] at hint_exp
    exact ((integrable_map_measure hint_exp.aestronglyMeasurable
      (by fun_prop)).mp hint_exp).const_mul C
  rw [integral_sub hint_full (integrable_const 1), integral_const_mul, integral_const,
    probReal_univ, one_smul,
    show ∫ x₀, Real.exp ⟪x₀ - μ, Θ.toEuclideanLin (x₀ - μ)⟫ ∂multivariateGaussian μ S =
        ∫ z, Real.exp ⟪z, Θ.toEuclideanLin z⟫ ∂multivariateGaussian 0 S by
      rw [← hshift, integral_map (by fun_prop) (hshift ▸ hint_exp.aestronglyMeasurable)], hmgf_val]
  congr 1
  have hdet_Rsq : R.det * R.det = S.det := by rw [← Matrix.det_mul, hR_sq]
  have hdet_final : (1 - M * Mᵀ).det = (1 - H * B ^ n * S * Bᵀ ^ n).det := by
    have hR_isqH : R⁻¹ * R⁻¹ = H := by
      rw [hR_isq, Matrix.nonsing_inv_nonsing_inv H hH.det_pos.ne'.isUnit]
    rw [show M * Mᵀ = R⁻¹ * (B ^ n * S * Bᵀ ^ n) * R⁻¹ by
        rw [hMMt_conj]
        calc M * Mᵀ = (R⁻¹ * R) * (M * Mᵀ) * (R * R⁻¹) := by rw [hR_im, hR_mi]; simp
          _ = R⁻¹ * (R * (M * Mᵀ) * R) * R⁻¹ := by simp only [Matrix.mul_assoc],
      Matrix.det_one_sub_mul_comm]; simp only [← Matrix.mul_assoc, hR_isqH]
  have hpos1 := hMMt_pos.det_pos; have hpos2 := h1pMMt_pos.det_pos
  rw [← hdet_final, show (-1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_div hpos1.le, inv_div]
  dsimp only [C]
  rw [show Sn.det = S.det * (1 - M * Mᵀ).det by
      rw [hSn_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_Rsq],
    show ((2 : ℝ) • S - Sn).det = S.det * (1 + M * Mᵀ).det by
      rw [h2_conj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_Rsq],
    show S.det * (1 - M * Mᵀ).det * (S.det * (1 + M * Mᵀ).det) =
      (S.det * S.det) * ((1 - M * Mᵀ).det * (1 + M * Mᵀ).det) by ring,
    Real.sqrt_mul (mul_self_nonneg S.det), Real.sqrt_mul_self hS.det_pos.le,
    Real.sqrt_mul hpos1.le]
  have hs1 : Real.sqrt (1 - M * Mᵀ).det ≠ 0 := by positivity
  have hs2 : Real.sqrt (1 + M * Mᵀ).det ≠ 0 := by positivity
  field_simp [hS.det_pos.ne', hs1, hs2]; rw [Real.sq_sqrt hpos1.le]

private lemma pow_dim_eq_zero_of_realSpectralRadius_eq_zero {B : Matrix (Fin d) (Fin d) ℝ}
    (hρ : B.realSpectralRadius = 0) : B ^ d = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.realSpectralRadius_def] at hρ
  rcases eq_or_ne d 0 with rfl | hd
  · ext i; exact i.elim0
  · set Bc : Matrix (Fin d) (Fin d) ℂ := B.map (algebraMap ℝ ℂ)
    have hsr0 : spectralRadius ℂ Bc = 0 := ((ENNReal.toReal_eq_zero_iff _).mp hρ).resolve_right
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm Bc))
    have hroots : ∀ z ∈ Bc.charpoly.roots, z = 0 := fun z hz ↦ by
      have hdet : (z • (1 : Matrix (Fin d) (Fin d) ℂ) - Bc).det = 0 := by
        rw [show z • (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.scalar (Fin d) z by
            ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply],
          ← Matrix.eval_charpoly Bc z]
        exact (Polynomial.mem_roots Bc.charpoly_monic.ne_zero).mp hz
      have hmem : z ∈ spectrum ℂ Bc := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, hdet]
        exact not_isUnit_zero
      have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Bc := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ Bc) ↦ (‖k‖₊ : ℝ≥0∞)) z hmem
      rw [hsr0, nonpos_iff_eq_zero] at hle
      exact norm_eq_zero.mp (congrArg NNReal.toReal (ENNReal.coe_eq_zero.mp hle))
    have hsplits : Bc.charpoly.Splits := IsAlgClosed.splits Bc.charpoly
    have hcp : Bc.charpoly = Polynomial.X ^ d := by
      have hall : Bc.charpoly.roots = Multiset.replicate d (0 : ℂ) := Multiset.eq_replicate.mpr
        ⟨by rw [hsplits.natDegree_eq_card_roots.symm, Matrix.charpoly_natDegree_eq_dim,
          Fintype.card_fin], hroots⟩
      rw [hsplits.eq_prod_roots_of_monic Bc.charpoly_monic, hall, Multiset.map_replicate,
        Multiset.prod_replicate, map_zero, sub_zero]
    have hBc_pow : Bc ^ d = 0 := by
      have hch := Matrix.aeval_self_charpoly Bc; rwa [hcp, map_pow, Polynomial.aeval_X] at hch
    ext i j
    simpa [Matrix.map_apply] using congrFun (congrFun
      ((map_pow (RingHom.mapMatrix (algebraMap ℝ ℂ)) B d).trans hBc_pow) i) j

private lemma isBigO_det_inv_sub_one :
    open scoped Matrix.Norms.L2Operator in
    (fun X : Matrix (Fin d) (Fin d) ℂ ↦ (1 - X).det⁻¹ - 1) =O[𝓝 (0 : Matrix (Fin d) (Fin d) ℂ)]
      (fun X ↦ X) := by
  open scoped Matrix.Norms.L2Operator in
  have hdiff_entry : ∀ i j : Fin d,
      Differentiable ℂ (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X i j) := fun i j ↦
    ({ toFun := fun X : Matrix (Fin d) (Fin d) ℂ ↦ X i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl :
         Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ }.toContinuousLinearMap).differentiable
  have hdiff_det : Differentiable ℂ (Matrix.det : Matrix (Fin d) (Fin d) ℂ → ℂ) := by
    rw [show (Matrix.det : Matrix (Fin d) (Fin d) ℂ → ℂ) = fun X ↦
        ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin d, X (σ i) i from
      funext fun X ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
    exact Differentiable.fun_sum fun σ _ ↦ (differentiable_const _).mul fun X ↦
      (HasFDerivAt.finsetProd fun i _ ↦ (hdiff_entry (σ i) i X).hasFDerivAt).differentiableAt
  have hdiff_at : DifferentiableAt ℂ (fun X : Matrix (Fin d) (Fin d) ℂ ↦ (1 - X).det⁻¹) 0 :=
    ((hdiff_det.comp ((differentiable_const 1).sub differentiable_id)).differentiableAt).inv
      (by simp)
  simpa using hdiff_at.isBigO_sub

/-- **Convergence rate of DUGS for Gaussian targets**: for symmetric positive definite $H$ and
mean $\mu$, the expected $\chi^2$-divergence of the $n$-step DUGS law from
$\mathcal{N}(\mu, H^{-1})$ satisfies
$\mathbb{E}_{X_0 \sim \mathcal{N}(\mu, H^{-1})}\bigl[d_{\chi^2}(P_{\mathrm{DUGS}}^n(X_0, \cdot)
\| \mathcal{N}(\mu, H^{-1}))\bigr] = o(\rho(B)^n)$ as $n \to \infty$. -/
theorem dugs_gaussian_chiSq_isLittleO {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) :
    (fun n : ℕ ↦
      ∫ x₀, gaussianChiSqDiv (dugsMean μ H n x₀) μ (dugsCov H n) H⁻¹
        ∂(multivariateGaussian μ H⁻¹)) =o[atTop]
      (fun n : ℕ ↦ H.gaussSeidelMatrix.realSpectralRadius ^ n) := by
  open scoped Matrix.Norms.L2Operator in
  set B := H.gaussSeidelMatrix; set ρ := B.realSpectralRadius
  have hρ_nonneg : 0 ≤ ρ := Matrix.realSpectralRadius_nonneg B
  have hρ_lt_one : ρ < 1 := realSpectralRadius_gaussSeidel_lt_one hH
  have hev_eq :
      (fun n : ℕ ↦ ∫ x₀, gaussianChiSqDiv (dugsMean μ H n x₀) μ (dugsCov H n) H⁻¹
        ∂(multivariateGaussian μ H⁻¹)) =ᶠ[atTop]
      (fun n : ℕ ↦ (1 - H * B ^ n * H⁻¹ * Bᵀ ^ n).det⁻¹ - 1) :=
    (eventually_ge_atTop 1).mono fun n hn ↦
      expected_dugs_gaussianChiSqDiv_eq hH μ (Nat.one_le_iff_ne_zero.mp hn)
  refine IsLittleO.congr' ?_ hev_eq.symm EventuallyEq.rfl
  rcases eq_or_lt_of_le hρ_nonneg with hρ0 | hρ_pos
  · have hBd := pow_dim_eq_zero_of_realSpectralRadius_eq_zero hρ0.symm
    rw [isLittleO_iff]; intro c _
    filter_upwards [eventually_ge_atTop d] with n hn
    have hBn : B ^ n = 0 := by rw [← Nat.add_sub_of_le hn, pow_add, hBd, Matrix.zero_mul]
    simp only [hBn, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.det_one, inv_one, sub_self,
      norm_zero]; positivity
  · set Bc : Matrix (Fin d) (Fin d) ℂ := B.map (algebraMap ℝ ℂ)
    set Hc : Matrix (Fin d) (Fin d) ℂ := H.map (algebraMap ℝ ℂ)
    set Hcinv : Matrix (Fin d) (Fin d) ℂ := H⁻¹.map (algebraMap ℝ ℂ)
    set r : ℝ := ρ ^ (3 / 4 : ℝ)
    have hρ_lt_r : ρ < r := by
      simpa [r] using Real.rpow_lt_rpow_of_exponent_gt hρ_pos hρ_lt_one
        (by norm_num : (3 / 4 : ℝ) < 1)
    have hr_sq_lt_ρ : r ^ 2 < ρ := by
      rw [show r ^ 2 = ρ ^ (3 / 2 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; norm_num]
      simpa using Real.rpow_lt_rpow_of_exponent_gt hρ_pos hρ_lt_one (by norm_num : (1 : ℝ) < 3 / 2)
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Bc (by
      rwa [show gelfandRadius Bc = ρ by
        rw [show ρ = (spectralRadius ℂ Bc).toReal from Matrix.realSpectralRadius_def B,
          spectrum.spectralRadius_eq_gelfandRadius,
          ENNReal.toReal_ofReal (gelfandRadius_nonneg Bc)]])
    set A : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦ Hc * Bc ^ n * Hcinv * (Bc ^ n)ᴴ
    have hA_map : ∀ n, (H * B ^ n * H⁻¹ * Bᵀ ^ n).map (algebraMap ℝ ℂ) = A n := fun n ↦ by
      change RingHom.mapMatrix (algebraMap ℝ ℂ) (H * B ^ n * H⁻¹ * Bᵀ ^ n) = A n
      simp only [map_mul, map_pow]
      change Hc * Bc ^ n * Hcinv * (Bᵀ.map (algebraMap ℝ ℂ)) ^ n = A n
      rw [← matrix_map_ofReal_conjTranspose, ← Matrix.conjTranspose_pow]
    have hA_norm : ∀ n, ‖A n‖ ≤ (‖Hc‖ * ‖Hcinv‖ * C ^ 2) * (r ^ 2) ^ n := fun n ↦ by
      calc ‖A n‖ ≤ ‖Hc‖ * ‖Bc ^ n‖ * ‖Hcinv‖ * ‖(Bc ^ n)ᴴ‖ := by
            refine (Matrix.l2_opNorm_mul _ _).trans ?_; gcongr
            refine (Matrix.l2_opNorm_mul _ _).trans ?_; gcongr; exact Matrix.l2_opNorm_mul _ _
        _ = ‖Hc‖ * ‖Hcinv‖ * ‖Bc ^ n‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose]; ring
        _ ≤ ‖Hc‖ * ‖Hcinv‖ * (C * r ^ n) ^ 2 := by gcongr; exact hC n
        _ = (‖Hc‖ * ‖Hcinv‖ * C ^ 2) * (r ^ 2) ^ n := by
            rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; ring
    have hA_tendsto : Tendsto A atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hA_norm ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (hr_sq_lt_ρ.trans hρ_lt_one)).const_mul (‖Hc‖ * ‖Hcinv‖ * C ^ 2)
    have hpow_littleO : (fun n : ℕ ↦ (r ^ 2) ^ n) =o[atTop] (fun n : ℕ ↦ ρ ^ n) := by
      refine isLittleO_iff_tendsto' (Eventually.of_forall fun n h ↦
        absurd h (pow_ne_zero n hρ_pos.ne')) |>.mpr ?_
      simp_rw [← div_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hρ_pos).mpr hr_sq_lt_ρ)
    have hcomplex := ((isBigO_det_inv_sub_one.comp_tendsto hA_tendsto).trans
      (IsBigO.of_bound (‖Hc‖ * ‖Hcinv‖ * C ^ 2) (Eventually.of_forall fun n ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hA_norm n))).trans_isLittleO hpow_littleO
    rw [isLittleO_iff] at hcomplex ⊢; intro c hc
    filter_upwards [hcomplex hc] with n hn
    have hcoe : (((1 - H * B ^ n * H⁻¹ * Bᵀ ^ n).det⁻¹ - 1 : ℝ) : ℂ) = (1 - A n).det⁻¹ - 1 := by
      rw [← hA_map n]
      have hdet_map : (1 - (H * B ^ n * H⁻¹ * Bᵀ ^ n).map (algebraMap ℝ ℂ)).det =
          ((1 - H * B ^ n * H⁻¹ * Bᵀ ^ n).det : ℂ) := by
        rw [← show RingHom.mapMatrix (algebraMap ℝ ℂ) (1 - H * B ^ n * H⁻¹ * Bᵀ ^ n) =
            1 - (H * B ^ n * H⁻¹ * Bᵀ ^ n).map (algebraMap ℝ ℂ) by rw [map_sub, map_one]; rfl,
          ← RingHom.map_det]; rfl
      rw [hdet_map]; push_cast; rfl
    rwa [← Complex.norm_real, hcoe]

end ConvergenceRate

end Papers.arxiv_2405_16359
