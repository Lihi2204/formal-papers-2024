module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.EncodingScheme
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# JADCE-MP-SBL Message-Passing Sparse Bayesian Learning Algorithm

Formalization of Section 3.2 (`JADCE-MP-SBL Algorithm`, `main.tex`, ll. 194–298:
`\label{equ-10}`–`\label{equ-29}`) of
Tianya Li et al., "Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword
Collisions" (`arXiv:2405.11883v1`), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence (`main.tex`, ll. 194–298)

* `\label{equ-10}`, `\label{pic-2}`: `cnPdf`, `cnPdf_eq_exp`, `cnPdf_pos`,
  `cnPdf_comm`, `factorLambda`, `factorGamma`, `factorX`, `factorY`, `factorDelta`,
  `jointPosteriorUnnorm`, `factorGraphProduct`, `factorGraphProduct_eq_jointPosteriorUnnorm`,
  `factorGraphProduct_eq_zero_of_ne`.
* `\label{equ-12}`, `\label{equ-13}`: `mpForwardMean`, `mpForwardVar`, `mpForwardVar_pos`,
  `hasLaw_mpForward_residual`.
* `\label{equ-15}`, `\label{equ-16}`: `mpVnBeliefVar`, `mpVnBeliefMean`, `mpVnBeliefVar_pos`,
  `mpVnBeliefVar_lt_fwd`, `cnPdf_mul_prod_eq_vnBelief`.
* `\label{equ-17}`, `\label{equ-20}`:
  `integral_norm_sq_properComplexGaussianMeasure`, `mpGammaBelief`, `mpUpdateGamma`,
  `mpUpdateGamma_pos`, `gammaPDFReal_mul_prod_eq_mpGammaBelief`,
  `integral_id_gammaMeasure_mpGammaBelief`, `mpUpdateEpsilon`, `mpUpdateEpsilon_nonneg`,
  `mpUpdateEpsilon_sq_eq`, `mpUpdateEpsilon_pos_of_ne`.
* `\label{equ-21}`–`\label{equ-24}`: `mpCavityVar`, `mpCavityMean`, `mpCavityVar_pos`,
  `inv_mpCavityVar_mpVnBeliefVar`, `mpCavityVar_mpVnBeliefVar_pos`,
  `cnPdf_div_cnPdf_eq_cavity`, `mpDeltaToWMean`, `mpDeltaToWVar`, `mpDeltaToWVar_pos`,
  `hasLaw_mpDeltaToW_sum`.
* `\label{equ-26}`–`\label{equ-29}`: `mpWBeliefVar`, `mpWBeliefMean`, `mpWBeliefVar_pos`,
  `cnPdf_mul_cnPdf_eq_wBelief`, `integral_norm_sq_sub_properComplexGaussianMeasure`,
  `mpLambdaBelief`, `mpUpdateLambda`, `mpUpdateLambda_pos`,
  `factorLambda_mul_prod_eq_mpLambdaBelief`, `integral_id_gammaMeasure_mpLambdaBelief`.
* `\label{alg-1}`, `l. 271`: `SblBeliefs`, `mpSblInitEta`, `mpSblInit`,
  `mpSblInit_pos`, `mpSblStep`, `mpSblStep_pos`, `mpSblNmseStop`, `mpSblRun`, `mpSblRun_zero`,
  `mpSblRun_pos`, `mpSblActiveRows`, `card_mpSblActiveRows_le_dd_sparse`,
  `mpSbl_joint_nonvacuity`.

## Source notes

* `main.tex:240` prints `|\mu_{n,m}^2|^x` in place of `|\mu_{n,m}^x|^2`
  (compare `\label{equ-17}` at `main.tex:235`, which gives `|\mu_{n,m}^x|^2 + \nu_{n,m}^x`).
* `main.tex:201` writes both `\omega_{s,m}` and `w_{s,m}` for the auxiliary linear-constraint
  variables appearing in `\label{equ-11}` and `\label{pic-2}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_11883

/-! ### Section 1: 1D Complex Gaussian Density and Factorized Posterior (`equ-10`, `equ-11`) -/

/-- Scalar 1D proper complex Gaussian PDF `CN(x; μ, ν)` via `properComplexGaussianPDFReal` on
`Fin 1`. -/
def cnPdf (μ : ℂ) (ν : ℝ) (x : ℂ) : ℝ :=
  properComplexGaussianPDFReal (fun _ : Fin 1 ↦ μ) ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (fun _ : Fin 1 ↦ x)

theorem cnPdf_def : cnPdf = fun (μ : ℂ) (ν : ℝ) (x : ℂ) ↦
    properComplexGaussianPDFReal (fun _ : Fin 1 ↦ μ) ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ : Fin 1 ↦ x) := by rfl

theorem cnPdf_apply (μ : ℂ) (ν : ℝ) (x : ℂ) : cnPdf μ ν x =
    properComplexGaussianPDFReal (fun _ : Fin 1 ↦ μ) ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ : Fin 1 ↦ x) := by rfl

private lemma scalarMat1_eq_diagonal (c : ℂ) :
    c • (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma scalarMat1_posDef {ν : ℝ} (hν : 0 < ν) :
    ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := by
  rw [scalarMat1_eq_diagonal, Matrix.posDef_diagonal_iff]
  exact fun _ ↦ Complex.zero_lt_real.mpr hν

private lemma scalarMat1_posSemidef {ν : ℝ} (hν : 0 ≤ ν) :
    ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
  rw [scalarMat1_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  exact fun _ ↦ Complex.zero_le_real.mpr hν

/-- Closed-form exponential formula `exp (-‖x - μ‖^2 / ν) / (π * ν)` for `cnPdf` when `ν > 0`. -/
theorem cnPdf_eq_exp (μ : ℂ) {ν : ℝ} (x : ℂ) (hν : 0 < ν) :
    cnPdf μ ν x = Real.exp (-(‖x - μ‖ ^ 2 / ν)) / (Real.pi * ν) := by
  rw [cnPdf_apply, properComplexGaussianPDFReal_of_posDef _ _ (scalarMat1_posDef hν)]
  have hdet : (((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det).re = ν := by
    rw [scalarMat1_eq_diagonal, Matrix.det_diagonal]; simp
  have hinv : ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = (ν : ℂ)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hν.ne'), one_smul]
  have hq : (star ((fun _ : Fin 1 ↦ x) - (fun _ : Fin 1 ↦ μ)) ⬝ᵥ
      ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
      ((fun _ : Fin 1 ↦ x) - (fun _ : Fin 1 ↦ μ))).re = ‖x - μ‖ ^ 2 / ν := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Pi.sub_apply, Pi.star_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    have hmul : (ν : ℂ)⁻¹ * (star (x - μ) * (x - μ)) = ((‖x - μ‖ ^ 2 / ν : ℝ) : ℂ) := by
      rw [mul_comm (star (x - μ)) (x - μ), Complex.star_def, Complex.mul_conj']
      push_cast; ring
    rw [hmul, Complex.ofReal_re]
  rw [hdet, hq, Fintype.card_fin, pow_one]

/-- Positivity of `cnPdf` when the variance parameter is strictly positive. -/
theorem cnPdf_pos (μ : ℂ) {ν : ℝ} (x : ℂ) (hν : 0 < ν) : 0 < cnPdf μ ν x :=
  properComplexGaussianPDFReal_pos _ _ (scalarMat1_posDef hν)

/-- Symmetry of `cnPdf` in mean and evaluation point. -/
theorem cnPdf_comm (μ : ℂ) (ν : ℝ) (x : ℂ) : cnPdf μ ν x = cnPdf x ν μ := by
  by_cases hν : 0 < ν
  · rw [cnPdf_eq_exp μ x hν, cnPdf_eq_exp x μ hν, norm_sub_rev]
  · have hnot : ¬ ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef := by
      rw [scalarMat1_eq_diagonal, Matrix.posDef_diagonal_iff]
      intro h; exact hν (Complex.zero_lt_real.mp (h 0))
    simp only [cnPdf_apply, properComplexGaussianPDFReal_of_not_posDef _ _ hnot]

/-- Prior factor node `f_λ(λ) = λ⁻¹` (`equ-10`, `equ-11`). -/
def factorLambda (lam : ℝ) : ℝ := lam⁻¹
theorem factorLambda_def : factorLambda = fun lam ↦ lam⁻¹ := by rfl
@[simp, grind =] theorem factorLambda_apply (lam : ℝ) : factorLambda lam = lam⁻¹ := by rfl

/-- Hyper-prior factor node `f_{γ_n}(γ_n, ε) = Ga(γ_n; ε, η)` (`equ-10`, `equ-11`). -/
def factorGamma (ε η γ : ℝ) : ℝ := gammaPDFReal ε η γ
theorem factorGamma_def : factorGamma = gammaPDFReal := by rfl
@[simp, grind =] theorem factorGamma_apply (ε η γ : ℝ) :
    factorGamma ε η γ = gammaPDFReal ε η γ := by rfl

/-- Channel prior factor node `f_{x_{n,m}}(x_{n,m}, γ_n) = CN(x_{n,m}; 0, γ_n⁻¹)` (`equ-10`). -/
def factorX (γ : ℝ) (x : ℂ) : ℝ := cnPdf 0 γ⁻¹ x
theorem factorX_def : factorX = fun γ x ↦ cnPdf 0 γ⁻¹ x := by rfl
@[simp, grind =] theorem factorX_apply (γ : ℝ) (x : ℂ) : factorX γ x = cnPdf 0 γ⁻¹ x := by rfl

/-- Observation likelihood factor node `f_{y_{s,m}}(w_{s,m}, λ) = CN(y_{s,m}; w_{s,m}, λ⁻¹)`. -/
def factorY (y w : ℂ) (lam : ℝ) : ℝ := cnPdf w lam⁻¹ y
theorem factorY_def : factorY = fun y w lam ↦ cnPdf w lam⁻¹ y := by rfl
@[simp, grind =] theorem factorY_apply (y w : ℂ) (lam : ℝ) :
    factorY y w lam = cnPdf w lam⁻¹ y := by rfl

/-- Deterministic linear constraint indicator `f_{δ_{s,m}}(w_{s,m}, x_m)` (`equ-11`, `pic-2`). -/
def factorDelta {NL : ℕ} (gRow : Fin NL → ℂ) (w : ℂ) (xCol : Fin NL → ℂ) : ℝ :=
  if w = ∑ n : Fin NL, gRow n * xCol n then 1 else 0

theorem factorDelta_def {NL : ℕ} : factorDelta (NL := NL) = fun gRow w xCol ↦
    if w = ∑ n : Fin NL, gRow n * xCol n then 1 else 0 := by rfl

/-- When `w = ∑ n, gRow n * xCol n`, `factorDelta` evaluates to `1`. -/
theorem factorDelta_eq_one {NL : ℕ} (gRow : Fin NL → ℂ) {w : ℂ} (xCol : Fin NL → ℂ)
    (hw : w = ∑ n : Fin NL, gRow n * xCol n) : factorDelta gRow w xCol = 1 := by
  rw [factorDelta, ite_eq_left_iff.mpr fun h ↦ (h hw).elim]

/-- When `w ≠ ∑ n, gRow n * xCol n`, `factorDelta` evaluates to `0`. -/
theorem factorDelta_eq_zero {NL : ℕ} (gRow : Fin NL → ℂ) {w : ℂ} (xCol : Fin NL → ℂ)
    (hw : w ≠ ∑ n : Fin NL, gRow n * xCol n) : factorDelta gRow w xCol = 0 := by
  rw [factorDelta, ite_eq_right_iff.mpr fun h ↦ (hw h).elim]

/-- Unnormalized joint posterior density `equ-10`. -/
def jointPosteriorUnnorm {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (X : Matrix (Fin NL) (Fin M) ℂ)
    (γ : Fin NL → ℝ) (lam ε η : ℝ) : ℝ :=
  factorLambda lam *
    (∏ s : Fin S, ∏ m : Fin M, cnPdf (∑ n : Fin NL, G s n * X n m) lam⁻¹ (Y s m)) *
    (∏ n : Fin NL, factorGamma ε η (γ n) * ∏ m : Fin M, factorX (γ n) (X n m))

theorem jointPosteriorUnnorm_def {S NL M : ℕ} :
    jointPosteriorUnnorm (S := S) (NL := NL) (M := M) = fun G Y X γ lam ε η ↦
      factorLambda lam *
        (∏ s : Fin S, ∏ m : Fin M, cnPdf (∑ n : Fin NL, G s n * X n m) lam⁻¹ (Y s m)) *
        (∏ n : Fin NL, factorGamma ε η (γ n) * ∏ m : Fin M, factorX (γ n) (X n m)) := by rfl

/-- Factor-graph factorization `equ-11` over auxiliary variables `w_{s,m}`. -/
def factorGraphProduct {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (W : Matrix (Fin S) (Fin M) ℂ)
    (X : Matrix (Fin NL) (Fin M) ℂ) (γ : Fin NL → ℝ) (lam ε η : ℝ) : ℝ :=
  factorLambda lam *
    (∏ s : Fin S, ∏ m : Fin M,
      factorY (Y s m) (W s m) lam * factorDelta (fun n ↦ G s n) (W s m) (fun n ↦ X n m)) *
    (∏ n : Fin NL, factorGamma ε η (γ n) * ∏ m : Fin M, factorX (γ n) (X n m))

theorem factorGraphProduct_def {S NL M : ℕ} :
    factorGraphProduct (S := S) (NL := NL) (M := M) = fun G Y W X γ lam ε η ↦
      factorLambda lam *
        (∏ s : Fin S, ∏ m : Fin M,
          factorY (Y s m) (W s m) lam * factorDelta (fun n ↦ G s n) (W s m) (fun n ↦ X n m)) *
        (∏ n : Fin NL, factorGamma ε η (γ n) * ∏ m : Fin M, factorX (γ n) (X n m)) := by rfl

/-- Exact factorization identity (`equ-11` = `equ-10`) under `W s m = ∑ n, G s n * X n m`. -/
theorem factorGraphProduct_eq_jointPosteriorUnnorm {S NL M : ℕ}
    (G : Matrix (Fin S) (Fin NL) ℂ) (Y : Matrix (Fin S) (Fin M) ℂ)
    (W : Matrix (Fin S) (Fin M) ℂ) (X : Matrix (Fin NL) (Fin M) ℂ)
    (γ : Fin NL → ℝ) (lam ε η : ℝ)
    (hw : ∀ s m, W s m = ∑ n : Fin NL, G s n * X n m) :
    factorGraphProduct G Y W X γ lam ε η = jointPosteriorUnnorm G Y X γ lam ε η := by
  rw [factorGraphProduct_def, jointPosteriorUnnorm_def]; dsimp only
  have hprod : (∏ s : Fin S, ∏ m : Fin M,
        factorY (Y s m) (W s m) lam * factorDelta (fun n ↦ G s n) (W s m) (fun n ↦ X n m)) =
      ∏ s : Fin S, ∏ m : Fin M, cnPdf (∑ n : Fin NL, G s n * X n m) lam⁻¹ (Y s m) :=
    Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun m _ ↦ by
      rw [factorY_apply, factorDelta_eq_one _ _ (hw s m), mul_one, hw s m]
  rw [hprod]

/-- Outside the linear constraint manifold `W s m = ∑ n, G s n * X n m`, `equ-11` vanishes. -/
theorem factorGraphProduct_eq_zero_of_ne {S NL M : ℕ}
    (G : Matrix (Fin S) (Fin NL) ℂ) (Y : Matrix (Fin S) (Fin M) ℂ)
    (W : Matrix (Fin S) (Fin M) ℂ) (X : Matrix (Fin NL) (Fin M) ℂ)
    (γ : Fin NL → ℝ) (lam ε η : ℝ)
    (hne : ∃ s m, W s m ≠ ∑ n : Fin NL, G s n * X n m) :
    factorGraphProduct G Y W X γ lam ε η = 0 := by
  obtain ⟨s₀, m₀, hs⟩ := hne
  rw [factorGraphProduct_def]; dsimp only
  have hm : (∏ m : Fin M, factorY (Y s₀ m) (W s₀ m) lam *
      factorDelta (fun n ↦ G s₀ n) (W s₀ m) (fun n ↦ X n m)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ m₀) (by rw [factorDelta_eq_zero _ _ hs, mul_zero])
  have hsprod : (∏ s : Fin S, ∏ m : Fin M, factorY (Y s m) (W s m) lam *
      factorDelta (fun n ↦ G s n) (W s m) (fun n ↦ X n m)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s₀) hm
  rw [hsprod, mul_zero, zero_mul]

/-! ### Section 2: Forward Message Passing (`equ-12`–`equ-20`) -/

/-- Forward BP mean `μ_{s → n}^m` from factor node `f_{δ_{s,m}}` to `x_{n,m}` (`equ-12`). -/
def mpForwardMean {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (μBwd : Fin NL → Fin S → Fin M → ℂ)
    (s : Fin S) (n : Fin NL) (m : Fin M) : ℂ :=
  (Y s m - ∑ k ∈ Finset.univ.erase n, G s k * μBwd k s m) / G s n

theorem mpForwardMean_def {S NL M : ℕ} : mpForwardMean (S := S) (NL := NL) (M := M) =
    fun G Y μBwd s n m ↦
      (Y s m - ∑ k ∈ Finset.univ.erase n, G s k * μBwd k s m) / G s n := by rfl

@[simp, grind =] theorem mpForwardMean_apply {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (μBwd : Fin NL → Fin S → Fin M → ℂ)
    (s : Fin S) (n : Fin NL) (m : Fin M) : mpForwardMean G Y μBwd s n m =
      (Y s m - ∑ k ∈ Finset.univ.erase n, G s k * μBwd k s m) / G s n := by rfl

/-- Forward BP variance `ν_{s → n}^m` from factor node `f_{δ_{s,m}}` to `x_{n,m}` (`equ-13`). -/
def mpForwardVar {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (lamHat : ℝ) (νBwd : Fin NL → Fin S → Fin M → ℝ)
    (s : Fin S) (n : Fin NL) (m : Fin M) : ℝ :=
  ((∑ k ∈ Finset.univ.erase n, ‖G s k‖ ^ 2 * νBwd k s m) + lamHat⁻¹) / ‖G s n‖ ^ 2

theorem mpForwardVar_def {S NL M : ℕ} : mpForwardVar (S := S) (NL := NL) (M := M) =
    fun G lamHat νBwd s n m ↦
      ((∑ k ∈ Finset.univ.erase n, ‖G s k‖ ^ 2 * νBwd k s m) + lamHat⁻¹) / ‖G s n‖ ^ 2 := by rfl

@[simp, grind =] theorem mpForwardVar_apply {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (lamHat : ℝ) (νBwd : Fin NL → Fin S → Fin M → ℝ)
    (s : Fin S) (n : Fin NL) (m : Fin M) : mpForwardVar G lamHat νBwd s n m =
      ((∑ k ∈ Finset.univ.erase n, ‖G s k‖ ^ 2 * νBwd k s m) + lamHat⁻¹) / ‖G s n‖ ^ 2 := by rfl

/-- Strict positivity of the forward BP variance `ν_{s → n}^m`. -/
theorem mpForwardVar_pos {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    {lamHat : ℝ} {νBwd : Fin NL → Fin S → Fin M → ℝ} {s : Fin S} {n : Fin NL} {m : Fin M}
    (hG : G s n ≠ 0) (hlam : 0 < lamHat) (hν : ∀ k, k ≠ n → 0 ≤ νBwd k s m) :
    0 < mpForwardVar G lamHat νBwd s n m := by
  rw [mpForwardVar_apply]
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase n, ‖G s k‖ ^ 2 * νBwd k s m :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (sq_nonneg _) (hν k (Finset.ne_of_mem_erase hk))
  exact div_pos (add_pos_of_nonneg_of_pos hsum (inv_pos.mpr hlam))
    (sq_pos_of_pos (norm_pos_iff.mpr hG))

private lemma sum_ite_eq_zero_eq_erase {NL : ℕ} {α : Type*} [AddCommMonoid α]
    (n : Fin NL) (f : Fin NL → α) :
    (∑ k : Fin NL, if k = n then 0 else f k) = ∑ k ∈ Finset.univ.erase n, f k := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  congr 1; ext k; simp [and_comm]

/-- BP Gaussian marginalization (`equ-12`, `equ-13`): for independent incoming proper complex
Gaussians `X_k ~ CN(μ_{k → s}^m, ν_{k → s}^m)` (`k ≠ n`) and noise `Z ~ CN(0, λ̂⁻¹)` represented
by a diagonal joint proper complex Gaussian vector `XZ`, the isolated residual has law
`CN(mpForwardMean, mpForwardVar)`. -/
theorem hasLaw_mpForward_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ) (Y : Matrix (Fin S) (Fin M) ℂ)
    (lamHat : ℝ) (μBwd : Fin NL → Fin S → Fin M → ℂ) (νBwd : Fin NL → Fin S → Fin M → ℝ)
    (s : Fin S) (n : Fin NL) (m : Fin M)
    (hlam : 0 < lamHat) (hν : ∀ k, k ≠ n → 0 ≤ νBwd k s m)
    {XZ : Ω → Option (Fin NL) → ℂ}
    (hXZ : HasLaw XZ (properComplexGaussianMeasure (fun opt ↦ opt.elim 0 fun k ↦ μBwd k s m)
      (Matrix.diagonal (fun opt ↦ opt.elim (lamHat⁻¹ : ℂ)
        fun k ↦ if k = n then 0 else (νBwd k s m : ℂ)))) P) :
    HasLaw (fun ω (_ : Fin 1) ↦
      (Y s m - ∑ k ∈ Finset.univ.erase n, G s k * XZ ω (some k) - XZ ω none) / G s n)
      (properComplexGaussianMeasure (fun _ : Fin 1 ↦ mpForwardMean G Y μBwd s n m)
        ((mpForwardVar G lamHat νBwd s n m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := by
  let d : Option (Fin NL) → ℂ := fun opt ↦
    opt.elim (lamHat⁻¹ : ℂ) fun k ↦ if k = n then 0 else (νBwd k s m : ℂ)
  have hC : (Matrix.diagonal d).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    rintro (_ | k)
    · simp only [d, Option.elim_none, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr hlam.le)
    · by_cases hk : k = n
      · simp [d, hk]
      · simp only [d, Option.elim_some, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        exact Complex.zero_le_real.mpr (hν k hk)
  let L : Matrix (Fin 1) (Option (Fin NL)) ℂ := Matrix.of fun _ opt ↦ match opt with
    | none => -(G s n)⁻¹
    | some k => if k = n then 0 else -(G s k / G s n)
  let c : Fin 1 → ℂ := fun _ ↦ Y s m / G s n
  have haff := hXZ.affine_properComplexGaussianMeasure hC L c
  have hmean : L *ᵥ (fun opt ↦ opt.elim 0 fun k ↦ μBwd k s m) + c =
      fun _ : Fin 1 ↦ mpForwardMean G Y μBwd s n m := by
    ext _; simp only [L, c, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_option, Option.elim_none, mul_zero, Option.elim_some, mpForwardMean_apply]
    have hite : ∀ k : Fin NL, (if k = n then 0 else -(G s k / G s n)) * μBwd k s m =
        if k = n then 0 else (-(G s k * μBwd k s m)) / G s n := fun k ↦ by
      by_cases hk : k = n <;> simp [hk]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hite k, sum_ite_eq_zero_eq_erase, ← Finset.sum_div,
      Finset.sum_neg_distrib]
    ring
  have hcov : L * Matrix.diagonal d * Lᴴ =
      (mpForwardVar G lamHat νBwd s n m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [scalarMat1_eq_diagonal]; ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fintype.sum_option, L, d, Option.elim_none, Option.elim_some, mpForwardVar_apply]
    have hnoise : -(G s n)⁻¹ * ((lamHat : ℂ)⁻¹) * star (-(G s n)⁻¹) =
        ((lamHat⁻¹ / ‖G s n‖ ^ 2 : ℝ) : ℂ) := by
      have hstar : (G s n)⁻¹ * star (G s n)⁻¹ = (((‖G s n‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.mul_conj']; push_cast; rfl
      calc -(G s n)⁻¹ * ((lamHat : ℂ)⁻¹) * star (-(G s n)⁻¹)
          = ((G s n)⁻¹ * star (G s n)⁻¹) * ((lamHat : ℂ)⁻¹) := by rw [star_neg]; ring
        _ = (((‖G s n‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((lamHat : ℂ)⁻¹) := by rw [hstar]
        _ = ((lamHat⁻¹ / ‖G s n‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1; ring
    have hsum : (∑ k : Fin NL,
        (if k = n then (0 : ℂ) else
          (if k = n then (0 : ℂ) else -(G s k / G s n)) * (νBwd k s m : ℂ)) *
          star (if k = n then (0 : ℂ) else -(G s k / G s n))) =
        ∑ k : Fin NL, if k = n then 0 else
          ((‖G s k‖ ^ 2 * νBwd k s m / ‖G s n‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = n
      · simp [hk]
      · simp only [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, star_neg]
        have hgs : (G s k / G s n) * star (G s k / G s n) =
            ((‖G s k‖ ^ 2 / ‖G s n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', norm_div]; push_cast; ring
        calc -(G s k / G s n) * (νBwd k s m : ℂ) * -(star (G s k / G s n))
            = ((G s k / G s n) * star (G s k / G s n)) * (νBwd k s m : ℂ) := by ring
          _ = ((‖G s k‖ ^ 2 / ‖G s n‖ ^ 2 : ℝ) : ℂ) * (νBwd k s m : ℂ) := by rw [hgs]
          _ = ((‖G s k‖ ^ 2 * νBwd k s m / ‖G s n‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsum, sum_ite_eq_zero_eq_erase, hnoise, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    congr 1; rw [← Finset.sum_div]; ring
  rw [hmean, hcov] at haff
  refine haff.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ext _; simp only [L, c, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_option]
  have hite : ∀ k : Fin NL, (if k = n then 0 else -(G s k / G s n)) * XZ ω (some k) =
      if k = n then 0 else (-(G s k * XZ ω (some k))) / G s n := fun k ↦ by
    by_cases hk : k = n <;> simp [hk]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hite k, sum_ite_eq_zero_eq_erase, ← Finset.sum_div,
    Finset.sum_neg_distrib]
  ring

/-- Quadratic-exponential completion-of-the-square helper for Gaussian PDF products/quotients. -/
private lemma exists_pos_mul_cnPdf_of_quadratic (τ c A : ℝ) (hτ : 0 < τ) (hA : 0 < A)
    (b : ℂ) {f : ℂ → ℝ}
    (hf : ∀ x : ℂ, f x = A * Real.exp (-(τ * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, f x = C * cnPdf (τ⁻¹ • b) τ⁻¹ x := by
  refine ⟨A * (Real.pi * τ⁻¹) * Real.exp (τ * ‖τ⁻¹ • b‖ ^ 2 - c), by positivity, fun x ↦ ?_⟩
  rw [hf x, cnPdf_eq_exp _ x (inv_pos.mpr hτ)]
  have hpi : Real.pi * τ⁻¹ ≠ 0 := by positivity
  have hexp : -(τ * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c) =
      (τ * ‖τ⁻¹ • b‖ ^ 2 - c) + -(‖x - τ⁻¹ • b‖ ^ 2 / τ⁻¹) := by
    rw [norm_sub_sq_real, div_inv_eq_mul, mul_comm _ τ, mul_add, mul_sub, inner_smul_right]
    have hmul : τ * (2 * (τ⁻¹ * ⟪x, b⟫)) = 2 * ⟪x, b⟫ := by
      calc τ * (2 * (τ⁻¹ * ⟪x, b⟫))
          = 2 * ((τ * τ⁻¹) * ⟪x, b⟫) := by ring
        _ = 2 * ⟪x, b⟫ := by rw [mul_inv_cancel₀ hτ.ne', one_mul]
    linarith
  rw [hexp, Real.exp_add]; field_simp

/-- Posterior variance `ν_{n,m}^x = (γ̂_n + ∑_s (ν_{s → n}^m)⁻¹)⁻¹` (`equ-15`). -/
def mpVnBeliefVar {S : ℕ} (γHat : ℝ) (νFwd : Fin S → ℝ) : ℝ :=
  (γHat + ∑ s : Fin S, (νFwd s)⁻¹)⁻¹

theorem mpVnBeliefVar_def {S : ℕ} : mpVnBeliefVar (S := S) =
    fun γHat νFwd ↦ (γHat + ∑ s : Fin S, (νFwd s)⁻¹)⁻¹ := by rfl

@[simp, grind =] theorem mpVnBeliefVar_apply {S : ℕ} (γHat : ℝ) (νFwd : Fin S → ℝ) :
    mpVnBeliefVar γHat νFwd = (γHat + ∑ s : Fin S, (νFwd s)⁻¹)⁻¹ := by rfl

/-- Posterior mean `μ_{n,m}^x = ν_{n,m}^x ∑_s μ_{s → n}^m / ν_{s → n}^m` (`equ-16`). -/
def mpVnBeliefMean {S : ℕ} (γHat : ℝ) (μFwd : Fin S → ℂ) (νFwd : Fin S → ℝ) : ℂ :=
  (mpVnBeliefVar γHat νFwd : ℂ) * ∑ s : Fin S, μFwd s / (νFwd s : ℂ)

theorem mpVnBeliefMean_def {S : ℕ} : mpVnBeliefMean (S := S) =
    fun γHat μFwd νFwd ↦
      (mpVnBeliefVar γHat νFwd : ℂ) * ∑ s : Fin S, μFwd s / (νFwd s : ℂ) := by rfl

@[simp, grind =] theorem mpVnBeliefMean_apply {S : ℕ} (γHat : ℝ) (μFwd : Fin S → ℂ)
    (νFwd : Fin S → ℝ) : mpVnBeliefMean γHat μFwd νFwd =
      (mpVnBeliefVar γHat νFwd : ℂ) * ∑ s : Fin S, μFwd s / (νFwd s : ℂ) := by rfl

/-- Positivity of the variable-node posterior variance `ν_{n,m}^x`. -/
theorem mpVnBeliefVar_pos {S : ℕ} {γHat : ℝ} {νFwd : Fin S → ℝ}
    (hγ : 0 < γHat) (hν : ∀ s, 0 < νFwd s) : 0 < mpVnBeliefVar γHat νFwd := by
  rw [mpVnBeliefVar_apply]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg hγ
    (Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hν s).le))

/-- The posterior variance `ν_{n,m}^x` is strictly smaller than every incoming `ν_{s → n}^m`. -/
theorem mpVnBeliefVar_lt_fwd {S : ℕ} {γHat : ℝ} {νFwd : Fin S → ℝ}
    (hγ : 0 < γHat) (hν : ∀ s, 0 < νFwd s) (s : Fin S) :
    mpVnBeliefVar γHat νFwd < νFwd s := by
  rw [mpVnBeliefVar_apply, inv_lt_iff_one_lt_mul₀ (add_pos_of_pos_of_nonneg hγ
    (Finset.sum_nonneg fun s' _ ↦ inv_nonneg.mpr (hν s').le))]
  have hle : (νFwd s)⁻¹ ≤ ∑ s' : Fin S, (νFwd s')⁻¹ :=
    Finset.single_le_sum (fun s' _ ↦ inv_nonneg.mpr (hν s').le) (Finset.mem_univ s)
  have hlt : (νFwd s)⁻¹ < γHat + ∑ s' : Fin S, (νFwd s')⁻¹ := lt_of_le_of_lt hle (by linarith)
  have hmul := mul_lt_mul_of_pos_left hlt (hν s)
  rwa [mul_inv_cancel₀ (hν s).ne'] at hmul

/-- Gaussian precision-pooling identity for `b(x_{n,m})` (`equ-15`, `equ-16`): the product of
prior `CN(0, γ̂_n⁻¹)` and incoming forward messages `∏_s CN(μ_{s → n}^m, ν_{s → n}^m)` equals a
positive constant multiple of `CN(μ_{n,m}^x, ν_{n,m}^x)`. -/
theorem cnPdf_mul_prod_eq_vnBelief {S : ℕ} {γHat : ℝ} (μFwd : Fin S → ℂ) {νFwd : Fin S → ℝ}
    (hγ : 0 < γHat) (hν : ∀ s, 0 < νFwd s) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ,
      cnPdf 0 γHat⁻¹ x * ∏ s : Fin S, cnPdf (μFwd s) (νFwd s) x =
        C * cnPdf (mpVnBeliefMean γHat μFwd νFwd) (mpVnBeliefVar γHat νFwd) x := by
  let τ : ℝ := γHat + ∑ s : Fin S, (νFwd s)⁻¹
  let b : ℂ := ∑ s : Fin S, (νFwd s)⁻¹ • μFwd s
  let c : ℝ := ∑ s : Fin S, (νFwd s)⁻¹ * ‖μFwd s‖ ^ 2
  let A : ℝ := (Real.pi * γHat⁻¹)⁻¹ * ∏ s : Fin S, (Real.pi * νFwd s)⁻¹
  have hτ : 0 < τ := add_pos_of_pos_of_nonneg hγ
    (Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hν s).le)
  have hA : 0 < A := mul_pos (inv_pos.mpr (mul_pos Real.pi_pos (inv_pos.mpr hγ)))
    (Finset.prod_pos fun s _ ↦ inv_pos.mpr (mul_pos Real.pi_pos (hν s)))
  have hmean : τ⁻¹ • b = mpVnBeliefMean γHat μFwd νFwd := by
    rw [mpVnBeliefMean_apply, mpVnBeliefVar_apply, Complex.real_smul]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.real_smul, div_eq_inv_mul]; push_cast; rfl
  rw [← hmean]; change ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, _ = C * cnPdf (τ⁻¹ • b) τ⁻¹ x
  refine exists_pos_mul_cnPdf_of_quadratic τ c A hτ hA b fun x ↦ ?_
  rw [cnPdf_eq_exp 0 x (inv_pos.mpr hγ), sub_zero, div_inv_eq_mul, mul_comm _ γHat]
  have hprod : (∏ s : Fin S, cnPdf (μFwd s) (νFwd s) x) =
      (∏ s : Fin S, (Real.pi * νFwd s)⁻¹) *
        Real.exp (-((∑ s : Fin S, (νFwd s)⁻¹) * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c)) := by
    have hterm : ∀ s : Fin S, cnPdf (μFwd s) (νFwd s) x =
        (Real.pi * νFwd s)⁻¹ * Real.exp (-(‖x - μFwd s‖ ^ 2 / νFwd s)) := fun s ↦ by
      rw [cnPdf_eq_exp (μFwd s) x (hν s), div_eq_inv_mul, mul_comm]
    simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2; rw [Finset.sum_neg_distrib]; simp_rw [norm_sub_sq_real, div_eq_inv_mul]
    congr 1
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      b, c, inner_sum, Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [inner_smul_right]; ring
  rw [hprod, div_eq_inv_mul]
  calc (Real.pi * γHat⁻¹)⁻¹ * Real.exp (-(γHat * ‖x‖ ^ 2)) *
        ((∏ s : Fin S, (Real.pi * νFwd s)⁻¹) *
          Real.exp (-((∑ s : Fin S, (νFwd s)⁻¹) * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c)))
      = A * (Real.exp (-(γHat * ‖x‖ ^ 2)) *
          Real.exp (-((∑ s : Fin S, (νFwd s)⁻¹) * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c))) := by ring
    _ = A * Real.exp (-(τ * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c)) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integral_sub_eval_pcgm (μ : ℂ) (ν : ℝ) :
    ∫ z : Fin 1 → ℂ, (z 0 - μ) ∂(properComplexGaussianMeasure (fun _ : Fin 1 ↦ μ)
      ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = 0 := by
  let Pμ := properComplexGaussianMeasure (fun _ : Fin 1 ↦ μ)
    ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  change ∫ z : Fin 1 → ℂ, (z 0 - μ) ∂Pμ = 0
  have hint : Integrable (fun z : Fin 1 → ℂ ↦ z 0) Pμ :=
    (memLp_apply_properComplexGaussianMeasure _ _ 0 1 (by simp)).integrable le_rfl
  have hid : ∫ z : Fin 1 → ℂ, z 0 ∂Pμ = μ := by
    have hproj : ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℝ] ℂ)
        (∫ z, z ∂Pμ)) = ∫ z, z 0 ∂Pμ :=
      (ContinuousLinearMap.integral_comp_comm _
        ((IsGaussian.memLp_id Pμ 1 (by simp)).integrable le_rfl)).symm
    rw [← hproj, integral_id_properComplexGaussianMeasure]; rfl
  rw [integral_sub hint (integrable_const μ), integral_const, hid]
  simp [Pμ]

private lemma integral_norm_sq_sub_const_pcgm (c μ : ℂ) {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ z : Fin 1 → ℂ, ‖z 0 - c‖ ^ 2 ∂(properComplexGaussianMeasure (fun _ : Fin 1 ↦ μ)
      ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = ‖μ - c‖ ^ 2 + ν := by
  let Pμ := properComplexGaussianMeasure (fun _ : Fin 1 ↦ μ)
    ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  change ∫ z : Fin 1 → ℂ, ‖z 0 - c‖ ^ 2 ∂Pμ = ‖μ - c‖ ^ 2 + ν
  have hsub : ∫ z : Fin 1 → ℂ, ‖z 0 - μ‖ ^ 2 ∂Pμ = ν := by
    simpa [Pμ] using integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (fun _ : Fin 1 ↦ μ) (scalarMat1_posSemidef hν) (0 : Fin 1)
  have h1 : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0 - μ‖ ^ 2) Pμ :=
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure _ _ 0
  have hint0 : Integrable (fun z : Fin 1 → ℂ ↦ z 0 - μ) Pμ :=
    ((memLp_apply_properComplexGaussianMeasure _ _ 0 1 (by simp)).sub
      (memLp_const μ)).integrable le_rfl
  have hcross_int : Integrable (fun z : Fin 1 → ℂ ↦ 2 * ⟪z 0 - μ, μ - c⟫) Pμ := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      ((innerSL ℝ (μ - c)).integrable_comp hint0).const_mul 2
  have hcross_zero : ∫ z : Fin 1 → ℂ, 2 * ⟪z 0 - μ, μ - c⟫ ∂Pμ = 0 := by
    rw [integral_const_mul]
    have hcomp : (∫ z : Fin 1 → ℂ, ⟪z 0 - μ, μ - c⟫ ∂Pμ) =
        ⟪∫ z : Fin 1 → ℂ, (z 0 - μ) ∂Pμ, μ - c⟫ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (μ - c)).integral_comp_comm hint0
    rw [hcomp, integral_sub_eval_pcgm, inner_zero_left, mul_zero]
  have hexpand : ∀ z : Fin 1 → ℂ, ‖z 0 - c‖ ^ 2 =
      ‖z 0 - μ‖ ^ 2 + 2 * ⟪z 0 - μ, μ - c⟫ + ‖μ - c‖ ^ 2 := fun z ↦ by
    have hz : z 0 - c = (z 0 - μ) + (μ - c) := by ring
    conv_lhs => rw [hz, norm_add_sq_real]
  have h12 : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0 - μ‖ ^ 2 + 2 * ⟪z 0 - μ, μ - c⟫) Pμ :=
    h1.add hcross_int
  simp_rw [hexpand]
  rw [integral_add h12 (integrable_const _), integral_add h1 hcross_int,
    hsub, hcross_zero, integral_const]
  simp [Pμ, add_comm]

/-- Second moment of a 1D proper complex Gaussian `CN(μ, ν)`: `E[‖X‖^2] = ‖μ‖^2 + ν`. -/
theorem integral_norm_sq_properComplexGaussianMeasure (μ : ℂ) {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂(properComplexGaussianMeasure (fun _ : Fin 1 ↦ μ)
      ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = ‖μ‖ ^ 2 + ν := by
  simpa using integral_norm_sq_sub_const_pcgm 0 μ hν

/-- Mean-field posterior Gamma belief `b(γ_n)` (`equ-17`). -/
def mpGammaBelief {M : ℕ} (εHat η : ℝ) (μX : Fin M → ℂ) (νX : Fin M → ℝ) (γ : ℝ) : ℝ :=
  gammaPDFReal (εHat + M) (η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)) γ

theorem mpGammaBelief_def {M : ℕ} : mpGammaBelief (M := M) = fun εHat η μX νX γ ↦
    gammaPDFReal (εHat + M) (η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)) γ := by rfl

@[simp, grind =] theorem mpGammaBelief_apply {M : ℕ} (εHat η : ℝ) (μX : Fin M → ℂ)
    (νX : Fin M → ℝ) (γ : ℝ) : mpGammaBelief εHat η μX νX γ =
      gammaPDFReal (εHat + M) (η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)) γ := by rfl

/-- Updated channel precision `γ̂_n = (ε̂ + M) / (η + ∑_m (‖μ_{n,m}^x‖^2 + ν_{n,m}^x))`
(`equ-18`). -/
def mpUpdateGamma {M : ℕ} (εHat η : ℝ) (μX : Fin M → ℂ) (νX : Fin M → ℝ) : ℝ :=
  (εHat + M) / (η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m))

theorem mpUpdateGamma_def {M : ℕ} : mpUpdateGamma (M := M) = fun (εHat η : ℝ) μX νX ↦
    (εHat + M) / (η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)) := by rfl

@[simp, grind =] theorem mpUpdateGamma_apply {M : ℕ} (εHat η : ℝ) (μX : Fin M → ℂ)
    (νX : Fin M → ℝ) :
    mpUpdateGamma εHat η μX νX = (εHat + M) / (η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)) := by rfl

/-- Positivity of the updated channel precision `γ̂_n`. -/
theorem mpUpdateGamma_pos {M : ℕ} {εHat η : ℝ} (μX : Fin M → ℂ) {νX : Fin M → ℝ}
    (hεM : 0 < εHat + M) (hη : 0 < η) (hν : ∀ m, 0 ≤ νX m) :
    0 < mpUpdateGamma εHat η μX νX := by
  rw [mpUpdateGamma_apply]
  exact div_pos hεM (add_pos_of_pos_of_nonneg hη
    (Finset.sum_nonneg fun m _ ↦ add_nonneg (sq_nonneg _) (hν m)))

/-- Mean-field product for `b(γ_n)` (`equ-17`): the Gamma prior times the exponentiated
mean-field messages is a positive constant multiple of `mpGammaBelief`. -/
theorem gammaPDFReal_mul_prod_eq_mpGammaBelief {M : ℕ} {εHat η : ℝ}
    (μX : Fin M → ℂ) {νX : Fin M → ℝ}
    (hε : 0 < εHat) (hη : 0 < η) (hν : ∀ m, 0 ≤ νX m) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ →
      gammaPDFReal εHat η γ *
        ∏ m : Fin M, γ * Real.exp (-(γ * (‖μX m‖ ^ 2 + νX m))) =
        C * mpGammaBelief εHat η μX νX γ := by
  let r : ℝ := η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)
  have hr : 0 < r := add_pos_of_pos_of_nonneg hη
    (Finset.sum_nonneg fun m _ ↦ add_nonneg (sq_nonneg _) (hν m))
  have hεM : 0 < εHat + M := add_pos_of_pos_of_nonneg hε (Nat.cast_nonneg M)
  let C : ℝ := (η ^ εHat / Real.Gamma εHat) * Real.Gamma (εHat + M) / r ^ (εHat + M)
  have hC : 0 < C := by
    have := Real.rpow_pos_of_pos hη εHat
    have := Real.Gamma_pos_of_pos hε
    have := Real.Gamma_pos_of_pos hεM
    have := Real.rpow_pos_of_pos hr (εHat + M)
    positivity
  refine ⟨C, hC, fun γ hγ ↦ ?_⟩
  rw [mpGammaBelief_apply, gammaPDFReal_of_nonneg hγ.le, gammaPDFReal_of_nonneg hγ.le]
  have hprod : (∏ m : Fin M, γ * Real.exp (-(γ * (‖μX m‖ ^ 2 + νX m)))) =
      γ ^ (M : ℝ) * Real.exp (-(γ * ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Real.rpow_natCast,
      ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hpow : γ ^ (εHat - 1) * γ ^ (M : ℝ) = γ ^ (εHat + M - 1) := by
    rw [← Real.rpow_add hγ]; congr 1; ring
  have hexp : Real.exp (-(η * γ)) * Real.exp (-(γ * ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m))) =
      Real.exp (-(r * γ)) := by
    rw [← Real.exp_add]; congr 1; dsimp [r]; ring
  rw [hprod]
  have hGr := (Real.Gamma_pos_of_pos hεM).ne'
  have hrp := (Real.rpow_pos_of_pos hr (εHat + M)).ne'
  calc η ^ εHat / Real.Gamma εHat * γ ^ (εHat - 1) * Real.exp (-(η * γ)) *
        (γ ^ (M : ℝ) * Real.exp (-(γ * ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m))))
      = (η ^ εHat / Real.Gamma εHat) * (γ ^ (εHat - 1) * γ ^ (M : ℝ)) *
          (Real.exp (-(η * γ)) * Real.exp (-(γ * ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)))) := by ring
    _ = (η ^ εHat / Real.Gamma εHat) * γ ^ (εHat + M - 1) * Real.exp (-(r * γ)) := by
          rw [hpow, hexp]
    _ = C * (r ^ (εHat + M) / Real.Gamma (εHat + M) * γ ^ (εHat + M - 1) *
          Real.exp (-(r * γ))) := by dsimp [C]; field_simp

/-- Posterior expectation of `mpGammaBelief` gives `mpUpdateGamma` (`equ-18`). -/
theorem integral_id_gammaMeasure_mpGammaBelief {M : ℕ} {εHat η : ℝ}
    (μX : Fin M → ℂ) {νX : Fin M → ℝ}
    (hεM : 0 < εHat + M) (hη : 0 < η) (hν : ∀ m, 0 ≤ νX m) :
    ∫ γ, γ ∂gammaMeasure (εHat + M) (η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m)) =
      mpUpdateGamma εHat η μX νX := by
  have hr : 0 < η + ∑ m : Fin M, (‖μX m‖ ^ 2 + νX m) :=
    add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg fun m _ ↦ add_nonneg (sq_nonneg _) (hν m))
  rw [integral_id_gammaMeasure hεM hr, mpUpdateGamma_apply]

/-- Empirical update for shape hyperparameter `ε̂` (`equ-20`). -/
def mpUpdateEpsilon {NL : ℕ} (γHat : Fin NL → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt (Real.log ((∑ n : Fin NL, γHat n) / NL) -
    (∑ n : Fin NL, Real.log (γHat n)) / NL)

theorem mpUpdateEpsilon_def {NL : ℕ} : mpUpdateEpsilon (NL := NL) = fun γHat ↦
    (1 / 2 : ℝ) * Real.sqrt (Real.log ((∑ n : Fin NL, γHat n) / NL) -
      (∑ n : Fin NL, Real.log (γHat n)) / NL) := by rfl

@[simp, grind =] theorem mpUpdateEpsilon_apply {NL : ℕ} (γHat : Fin NL → ℝ) :
    mpUpdateEpsilon γHat = (1 / 2 : ℝ) * Real.sqrt (Real.log ((∑ n : Fin NL, γHat n) / NL) -
      (∑ n : Fin NL, Real.log (γHat n)) / NL) := by rfl

/-- Nonnegativity of `mpUpdateEpsilon`. -/
theorem mpUpdateEpsilon_nonneg {NL : ℕ} (γHat : Fin NL → ℝ) : 0 ≤ mpUpdateEpsilon γHat := by
  rw [mpUpdateEpsilon_apply]; positivity

private lemma log_avg_ge_avg_log {NL : ℕ} (hNL : 0 < NL) {γHat : Fin NL → ℝ}
    (hγ : ∀ n, 0 < γHat n) :
    (∑ n : Fin NL, Real.log (γHat n)) / NL ≤ Real.log ((∑ n : Fin NL, γHat n) / NL) := by
  have hNLR : (0 : ℝ) < NL := Nat.cast_pos.mpr hNL
  have hw0 : ∀ n ∈ (Finset.univ : Finset (Fin NL)), 0 ≤ (NL : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hNLR.le
  have hw1 : ∑ _n : Fin NL, (NL : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNLR.ne']
  have hmem : ∀ n ∈ (Finset.univ : Finset (Fin NL)), γHat n ∈ Set.Ioi (0 : ℝ) :=
    fun n _ ↦ hγ n
  have hjen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw0 hw1 hmem
  simp only [smul_eq_mul] at hjen
  rwa [← Finset.mul_sum, ← Finset.mul_sum, mul_comm (NL : ℝ)⁻¹, mul_comm (NL : ℝ)⁻¹,
    ← div_eq_mul_inv, ← div_eq_mul_inv] at hjen

/-- Exact square of `mpUpdateEpsilon` via concavity of `Real.log` (`equ-20`). -/
theorem mpUpdateEpsilon_sq_eq {NL : ℕ} (hNL : 0 < NL) {γHat : Fin NL → ℝ}
    (hγ : ∀ n, 0 < γHat n) :
    (mpUpdateEpsilon γHat) ^ 2 = (1 / 4 : ℝ) *
      (Real.log ((∑ n : Fin NL, γHat n) / NL) - (∑ n : Fin NL, Real.log (γHat n)) / NL) := by
  have hrad : 0 ≤ Real.log ((∑ n : Fin NL, γHat n) / NL) -
      (∑ n : Fin NL, Real.log (γHat n)) / NL := sub_nonneg.mpr (log_avg_ge_avg_log hNL hγ)
  rw [mpUpdateEpsilon_apply, mul_pow, Real.sq_sqrt hrad]; norm_num

/-- Strict positivity of `mpUpdateEpsilon` whenever the precision vector is non-constant. -/
theorem mpUpdateEpsilon_pos_of_ne {NL : ℕ} (hNL : 0 < NL) {γHat : Fin NL → ℝ}
    (hγ : ∀ n, 0 < γHat n) (hne : ∃ n₁ n₂ : Fin NL, γHat n₁ ≠ γHat n₂) :
    0 < mpUpdateEpsilon γHat := by
  have hNLR : (0 : ℝ) < NL := Nat.cast_pos.mpr hNL
  have hw0 : ∀ n ∈ (Finset.univ : Finset (Fin NL)), 0 < (NL : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hNLR
  have hw1 : ∑ _n : Fin NL, (NL : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNLR.ne']
  have hmem : ∀ n ∈ (Finset.univ : Finset (Fin NL)), γHat n ∈ Set.Ioi (0 : ℝ) :=
    fun n _ ↦ hγ n
  obtain ⟨n₁, n₂, hn⟩ := hne
  have hjen := strictConcaveOn_log_Ioi.lt_map_sum hw0 hw1 hmem
    ⟨n₁, Finset.mem_univ n₁, n₂, Finset.mem_univ n₂, hn⟩
  simp only [smul_eq_mul] at hjen
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_comm (NL : ℝ)⁻¹, mul_comm (NL : ℝ)⁻¹,
    ← div_eq_mul_inv, ← div_eq_mul_inv] at hjen
  rw [mpUpdateEpsilon_apply]
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hjen))

/-! ### Section 3: Backward Message Passing (`equ-21`–`equ-29`) -/

/-- Backward cavity variance `ν_{n → s}^m = ((ν_{n,m}^x)⁻¹ - (ν_{s → n}^m)⁻¹)⁻¹` (`equ-22`). -/
def mpCavityVar (νX νFwd : ℝ) : ℝ := (νX⁻¹ - νFwd⁻¹)⁻¹
theorem mpCavityVar_def : mpCavityVar = fun νX νFwd ↦ (νX⁻¹ - νFwd⁻¹)⁻¹ := by rfl
@[simp, grind =] theorem mpCavityVar_apply (νX νFwd : ℝ) :
    mpCavityVar νX νFwd = (νX⁻¹ - νFwd⁻¹)⁻¹ := by rfl

/-- Backward cavity mean `μ_{n → s}^m = ν_{n → s}^m (μ_{n,m}^x / ν_{n,m}^x - μ_{s → n}^m /
ν_{s → n}^m)` (`equ-21`). -/
def mpCavityMean (μX : ℂ) (νX : ℝ) (μFwd : ℂ) (νFwd : ℝ) : ℂ :=
  (mpCavityVar νX νFwd : ℂ) * (μX / (νX : ℂ) - μFwd / (νFwd : ℂ))

theorem mpCavityMean_def : mpCavityMean = fun μX νX μFwd νFwd ↦
    (mpCavityVar νX νFwd : ℂ) * (μX / (νX : ℂ) - μFwd / (νFwd : ℂ)) := by rfl

@[simp, grind =] theorem mpCavityMean_apply (μX : ℂ) (νX : ℝ) (μFwd : ℂ) (νFwd : ℝ) :
    mpCavityMean μX νX μFwd νFwd =
      (mpCavityVar νX νFwd : ℂ) * (μX / (νX : ℂ) - μFwd / (νFwd : ℂ)) := by rfl

/-- Positivity of `mpCavityVar` whenever `0 < νX < νFwd`. -/
theorem mpCavityVar_pos {νX νFwd : ℝ} (hνX : 0 < νX) (hlt : νX < νFwd) :
    0 < mpCavityVar νX νFwd := by
  rw [mpCavityVar_apply, inv_pos, sub_pos]; exact inv_strictAnti₀ hνX hlt

/-- Exact precision subtraction identity (`equ-15`, `equ-22`): removing incoming message `s`
from the variable-node precision leaves `γ̂_n + ∑_{s' ≠ s} (ν_{s' → n}^m)⁻¹`. -/
theorem inv_mpCavityVar_mpVnBeliefVar {S : ℕ} {γHat : ℝ} {νFwd : Fin S → ℝ} (s : Fin S) :
    (mpCavityVar (mpVnBeliefVar γHat νFwd) (νFwd s))⁻¹ =
      γHat + ∑ s' ∈ Finset.univ.erase s, (νFwd s')⁻¹ := by
  rw [mpCavityVar_apply, inv_inv, mpVnBeliefVar_apply, inv_inv,
    ← Finset.add_sum_erase Finset.univ (fun s' ↦ (νFwd s')⁻¹) (Finset.mem_univ s)]
  ring

/-- Positivity of `mpCavityVar` when instantiated with `mpVnBeliefVar`. -/
theorem mpCavityVar_mpVnBeliefVar_pos {S : ℕ} {γHat : ℝ} {νFwd : Fin S → ℝ}
    (hγ : 0 < γHat) (hν : ∀ s', 0 < νFwd s') (s : Fin S) :
    0 < mpCavityVar (mpVnBeliefVar γHat νFwd) (νFwd s) :=
  mpCavityVar_pos (mpVnBeliefVar_pos hγ hν) (mpVnBeliefVar_lt_fwd hγ hν s)

/-- Gaussian cavity quotient identity (`equ-21`, `equ-22`): dividing `CN(μ^x, ν^x)` by
`CN(μ_{s → n}, ν_{s → n})` yields a positive constant multiple of `CN(μ_{n → s}, ν_{n → s})`. -/
theorem cnPdf_div_cnPdf_eq_cavity (μX : ℂ) {νX : ℝ} (μFwd : ℂ) {νFwd : ℝ}
    (hνX : 0 < νX) (hlt : νX < νFwd) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ,
      cnPdf μX νX x / cnPdf μFwd νFwd x =
        C * cnPdf (mpCavityMean μX νX μFwd νFwd) (mpCavityVar νX νFwd) x := by
  have hνF : 0 < νFwd := lt_trans hνX hlt
  let τ : ℝ := νX⁻¹ - νFwd⁻¹
  let b : ℂ := νX⁻¹ • μX - νFwd⁻¹ • μFwd
  let c : ℝ := νX⁻¹ * ‖μX‖ ^ 2 - νFwd⁻¹ * ‖μFwd‖ ^ 2
  let A : ℝ := (Real.pi * νFwd) / (Real.pi * νX)
  have hτ : 0 < τ := sub_pos.mpr (inv_strictAnti₀ hνX hlt)
  have hA : 0 < A := div_pos (mul_pos Real.pi_pos hνF) (mul_pos Real.pi_pos hνX)
  have hmean : τ⁻¹ • b = mpCavityMean μX νX μFwd νFwd := by
    rw [mpCavityMean_apply, mpCavityVar_apply]
    simp only [τ, b, Complex.real_smul, div_eq_inv_mul]; push_cast; rfl
  rw [← hmean]; change ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, _ = C * cnPdf (τ⁻¹ • b) τ⁻¹ x
  refine exists_pos_mul_cnPdf_of_quadratic τ c A hτ hA b fun x ↦ ?_
  rw [cnPdf_eq_exp μX x hνX, cnPdf_eq_exp μFwd x hνF]
  have hexp : Real.exp (-(‖x - μX‖ ^ 2 / νX)) / Real.exp (-(‖x - μFwd‖ ^ 2 / νFwd)) =
      Real.exp (-(τ * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c)) := by
    rw [← Real.exp_sub]; congr 1
    simp only [div_eq_inv_mul, norm_sub_sq_real, b, c, τ, inner_sub_right, inner_smul_right]
    ring
  calc (Real.exp (-(‖x - μX‖ ^ 2 / νX)) / (Real.pi * νX)) /
        (Real.exp (-(‖x - μFwd‖ ^ 2 / νFwd)) / (Real.pi * νFwd))
      = ((Real.pi * νFwd) / (Real.pi * νX)) *
          (Real.exp (-(‖x - μX‖ ^ 2 / νX)) / Real.exp (-(‖x - μFwd‖ ^ 2 / νFwd))) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
    _ = A * Real.exp (-(τ * ‖x‖ ^ 2 - 2 * ⟪x, b⟫ + c)) := by rw [hexp]

/-- Mean `μ_{δ → w}^{s,m} = ∑_n g_{s,n} μ_{n → s}^m` passed from `f_{δ_{s,m}}` to `w_{s,m}`
(`equ-23`). -/
def mpDeltaToWMean {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (μBwd : Fin NL → Fin S → Fin M → ℂ) (s : Fin S) (m : Fin M) : ℂ :=
  ∑ n : Fin NL, G s n * μBwd n s m

theorem mpDeltaToWMean_def {S NL M : ℕ} : mpDeltaToWMean (S := S) (NL := NL) (M := M) =
    fun G μBwd s m ↦ ∑ n : Fin NL, G s n * μBwd n s m := by rfl

@[simp, grind =] theorem mpDeltaToWMean_apply {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (μBwd : Fin NL → Fin S → Fin M → ℂ) (s : Fin S) (m : Fin M) :
    mpDeltaToWMean G μBwd s m = ∑ n : Fin NL, G s n * μBwd n s m := by rfl

/-- Variance `ν_{δ → w}^{s,m} = ∑_n |g_{s,n}|^2 ν_{n → s}^m` passed from `f_{δ_{s,m}}` to
`w_{s,m}` (`equ-24`). -/
def mpDeltaToWVar {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (νBwd : Fin NL → Fin S → Fin M → ℝ) (s : Fin S) (m : Fin M) : ℝ :=
  ∑ n : Fin NL, ‖G s n‖ ^ 2 * νBwd n s m

theorem mpDeltaToWVar_def {S NL M : ℕ} : mpDeltaToWVar (S := S) (NL := NL) (M := M) =
    fun G νBwd s m ↦ ∑ n : Fin NL, ‖G s n‖ ^ 2 * νBwd n s m := by rfl

@[simp, grind =] theorem mpDeltaToWVar_apply {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (νBwd : Fin NL → Fin S → Fin M → ℝ) (s : Fin S) (m : Fin M) :
    mpDeltaToWVar G νBwd s m = ∑ n : Fin NL, ‖G s n‖ ^ 2 * νBwd n s m := by rfl

/-- Positivity of `ν_{δ → w}^{s,m}` when variances are nonnegative and one term is positive. -/
theorem mpDeltaToWVar_pos {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    {νBwd : Fin NL → Fin S → Fin M → ℝ} {s : Fin S} {m : Fin M}
    (hν : ∀ n, 0 ≤ νBwd n s m) (hne : ∃ n : Fin NL, G s n ≠ 0 ∧ 0 < νBwd n s m) :
    0 < mpDeltaToWVar G νBwd s m := by
  obtain ⟨n₀, hG0, hν0⟩ := hne
  rw [mpDeltaToWVar_apply]
  exact Finset.sum_pos' (fun n _ ↦ mul_nonneg (sq_nonneg _) (hν n))
    ⟨n₀, Finset.mem_univ n₀, mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hG0)) hν0⟩

/-- Linear-combination law for `f_{δ_{s,m}} → w_{s,m}` (`equ-23`, `equ-24`) via
`HasLaw.affine_properComplexGaussianMeasure`. -/
theorem hasLaw_mpDeltaToW_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (μBwd : Fin NL → Fin S → Fin M → ℂ) (νBwd : Fin NL → Fin S → Fin M → ℝ)
    (s : Fin S) (m : Fin M) (hν : ∀ n, 0 ≤ νBwd n s m)
    {X : Ω → Fin NL → ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure (fun n ↦ μBwd n s m)
      (Matrix.diagonal (fun n ↦ (νBwd n s m : ℂ)))) P) :
    HasLaw (fun ω (_ : Fin 1) ↦ ∑ n : Fin NL, G s n * X ω n)
      (properComplexGaussianMeasure (fun _ : Fin 1 ↦ mpDeltaToWMean G μBwd s m)
        ((mpDeltaToWVar G νBwd s m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := by
  have hC : (Matrix.diagonal (fun n : Fin NL ↦ (νBwd n s m : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; exact fun n ↦ Complex.zero_le_real.mpr (hν n)
  let L : Matrix (Fin 1) (Fin NL) ℂ := Matrix.of fun _ n ↦ G s n
  have haff := hX.affine_properComplexGaussianMeasure hC L 0
  have hmean : L *ᵥ (fun n ↦ μBwd n s m) + 0 = fun _ : Fin 1 ↦ mpDeltaToWMean G μBwd s m := by
    ext _; simp [L, Matrix.mulVec, dotProduct]
  have hcov : L * Matrix.diagonal (fun n : Fin NL ↦ (νBwd n s m : ℂ)) * Lᴴ =
      (mpDeltaToWVar G νBwd s m : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [scalarMat1_eq_diagonal]; ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      L, mpDeltaToWVar_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hgs : G s n * star (G s n) = ((‖G s n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    rw [Complex.ofReal_mul, ← hgs]; ring
  rw [hmean, hcov] at haff
  refine haff.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ext _; simp [L, Matrix.mulVec, dotProduct]

/-- Posterior variance `ν_{s,m}^w = (λ̂ + (ν_{δ → w}^{s,m})⁻¹)⁻¹` of `w_{s,m}` (`equ-26`). -/
def mpWBeliefVar (lamHat νDeltaW : ℝ) : ℝ := (lamHat + νDeltaW⁻¹)⁻¹
theorem mpWBeliefVar_def : mpWBeliefVar = fun lamHat νDeltaW ↦ (lamHat + νDeltaW⁻¹)⁻¹ := by rfl
@[simp, grind =] theorem mpWBeliefVar_apply (lamHat νDeltaW : ℝ) :
    mpWBeliefVar lamHat νDeltaW = (lamHat + νDeltaW⁻¹)⁻¹ := by rfl

/-- Posterior mean `μ_{s,m}^w = ν_{s,m}^w (y_{s,m} λ̂ + μ_{δ → w}^{s,m} / ν_{δ → w}^{s,m})`
(`equ-27`). -/
def mpWBeliefMean (y : ℂ) (lamHat : ℝ) (μDeltaW : ℂ) (νDeltaW : ℝ) : ℂ :=
  (mpWBeliefVar lamHat νDeltaW : ℂ) * (y * (lamHat : ℂ) + μDeltaW / (νDeltaW : ℂ))

theorem mpWBeliefMean_def : mpWBeliefMean = fun y lamHat μDeltaW νDeltaW ↦
    (mpWBeliefVar lamHat νDeltaW : ℂ) * (y * (lamHat : ℂ) + μDeltaW / (νDeltaW : ℂ)) := by rfl

@[simp, grind =] theorem mpWBeliefMean_apply (y : ℂ) (lamHat : ℝ) (μDeltaW : ℂ) (νDeltaW : ℝ) :
    mpWBeliefMean y lamHat μDeltaW νDeltaW =
      (mpWBeliefVar lamHat νDeltaW : ℂ) * (y * (lamHat : ℂ) + μDeltaW / (νDeltaW : ℂ)) := by rfl

/-- Positivity of `ν_{s,m}^w`. -/
theorem mpWBeliefVar_pos {lamHat νDeltaW : ℝ} (hlam : 0 < lamHat) (hν : 0 < νDeltaW) :
    0 < mpWBeliefVar lamHat νDeltaW := by
  rw [mpWBeliefVar_apply]; positivity

/-- Gaussian belief product identity for `b(w_{s,m})` (`equ-26`, `equ-27`). -/
theorem cnPdf_mul_cnPdf_eq_wBelief (y : ℂ) {lamHat : ℝ} (μDeltaW : ℂ) {νDeltaW : ℝ}
    (hlam : 0 < lamHat) (hν : 0 < νDeltaW) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ,
      cnPdf y lamHat⁻¹ w * cnPdf μDeltaW νDeltaW w =
        C * cnPdf (mpWBeliefMean y lamHat μDeltaW νDeltaW) (mpWBeliefVar lamHat νDeltaW) w := by
  let τ : ℝ := lamHat + νDeltaW⁻¹
  let b : ℂ := lamHat • y + νDeltaW⁻¹ • μDeltaW
  let c : ℝ := lamHat * ‖y‖ ^ 2 + νDeltaW⁻¹ * ‖μDeltaW‖ ^ 2
  let A : ℝ := (Real.pi * lamHat⁻¹)⁻¹ * (Real.pi * νDeltaW)⁻¹
  have hτ : 0 < τ := add_pos hlam (inv_pos.mpr hν)
  have hA : 0 < A := mul_pos (inv_pos.mpr (mul_pos Real.pi_pos (inv_pos.mpr hlam)))
    (inv_pos.mpr (mul_pos Real.pi_pos hν))
  have hmean : τ⁻¹ • b = mpWBeliefMean y lamHat μDeltaW νDeltaW := by
    rw [mpWBeliefMean_apply, mpWBeliefVar_apply]
    simp only [τ, b, Complex.real_smul, div_eq_inv_mul]; push_cast; ring
  rw [← hmean]; change ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, _ = C * cnPdf (τ⁻¹ • b) τ⁻¹ w
  refine exists_pos_mul_cnPdf_of_quadratic τ c A hτ hA b fun w ↦ ?_
  rw [cnPdf_eq_exp y w (inv_pos.mpr hlam), cnPdf_eq_exp μDeltaW w hν,
    div_eq_inv_mul (Real.exp _), div_eq_inv_mul (Real.exp _)]
  have hexp : Real.exp (-(‖w - y‖ ^ 2 / lamHat⁻¹)) * Real.exp (-(‖w - μDeltaW‖ ^ 2 / νDeltaW)) =
      Real.exp (-(τ * ‖w‖ ^ 2 - 2 * ⟪w, b⟫ + c)) := by
    rw [← Real.exp_add]; congr 1
    simp only [div_eq_inv_mul, inv_inv, norm_sub_sq_real, b, c, τ, inner_add_right,
      inner_smul_right]
    ring
  calc (Real.pi * lamHat⁻¹)⁻¹ * Real.exp (-(‖w - y‖ ^ 2 / lamHat⁻¹)) *
        ((Real.pi * νDeltaW)⁻¹ * Real.exp (-(‖w - μDeltaW‖ ^ 2 / νDeltaW)))
      = A * (Real.exp (-(‖w - y‖ ^ 2 / lamHat⁻¹)) *
          Real.exp (-(‖w - μDeltaW‖ ^ 2 / νDeltaW))) := by ring
    _ = A * Real.exp (-(τ * ‖w‖ ^ 2 - 2 * ⟪w, b⟫ + c)) := by rw [hexp]

/-- Expected residual energy under `b(w_{s,m}) ~ CN(μ, ν)`:
`E[‖y - w‖^2] = ‖y - μ‖^2 + ν`. -/
theorem integral_norm_sq_sub_properComplexGaussianMeasure (y μ : ℂ) {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ z : Fin 1 → ℂ, ‖y - z 0‖ ^ 2 ∂(properComplexGaussianMeasure (fun _ : Fin 1 ↦ μ)
      ((ν : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = ‖y - μ‖ ^ 2 + ν := by
  simpa only [norm_sub_rev] using integral_norm_sq_sub_const_pcgm y μ hν

/-- Mean-field posterior Gamma belief `b(λ)` (`equ-28`). -/
def mpLambdaBelief {S M : ℕ} (Y μW : Matrix (Fin S) (Fin M) ℂ)
    (νW : Matrix (Fin S) (Fin M) ℝ) (lam : ℝ) : ℝ :=
  gammaPDFReal ((S * M : ℕ) : ℝ)
    (∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m)) lam

theorem mpLambdaBelief_def {S M : ℕ} : mpLambdaBelief (S := S) (M := M) = fun Y μW νW lam ↦
    gammaPDFReal ((S * M : ℕ) : ℝ)
      (∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m)) lam := by rfl

@[simp, grind =] theorem mpLambdaBelief_apply {S M : ℕ} (Y μW : Matrix (Fin S) (Fin M) ℂ)
    (νW : Matrix (Fin S) (Fin M) ℝ) (lam : ℝ) : mpLambdaBelief Y μW νW lam =
      gammaPDFReal ((S * M : ℕ) : ℝ)
        (∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m)) lam := by rfl

/-- Updated noise precision `λ̂ = SM / ∑_{s,m} (‖y_{s,m} - μ_{s,m}^w‖^2 + ν_{s,m}^w)`
(`equ-29`). -/
def mpUpdateLambda {S M : ℕ} (Y μW : Matrix (Fin S) (Fin M) ℂ)
    (νW : Matrix (Fin S) (Fin M) ℝ) : ℝ :=
  ((S * M : ℕ) : ℝ) / ∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m)

theorem mpUpdateLambda_def {S M : ℕ} : mpUpdateLambda (S := S) (M := M) = fun Y μW νW ↦
    ((S * M : ℕ) : ℝ) / ∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m) := by rfl

@[simp, grind =] theorem mpUpdateLambda_apply {S M : ℕ} (Y μW : Matrix (Fin S) (Fin M) ℂ)
    (νW : Matrix (Fin S) (Fin M) ℝ) : mpUpdateLambda Y μW νW =
      ((S * M : ℕ) : ℝ) / ∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m) := by rfl

/-- Positivity of the updated noise precision `λ̂`. -/
theorem mpUpdateLambda_pos {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (Y μW : Matrix (Fin S) (Fin M) ℂ) {νW : Matrix (Fin S) (Fin M) ℝ}
    (hν : ∀ s m, 0 < νW s m) : 0 < mpUpdateLambda Y μW νW := by
  have hSM : (0 : ℝ) < ((S * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hS hM)
  have hr : 0 < ∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m) :=
    Finset.sum_pos (fun s _ ↦ Finset.sum_pos
      (fun m _ ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (hν s m)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩)
      ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  exact div_pos hSM hr

/-- Mean-field product for `b(λ)` (`equ-28`): `factorLambda lam` times the exponentiated MF
likelihood messages is a positive constant multiple of `mpLambdaBelief`. -/
theorem factorLambda_mul_prod_eq_mpLambdaBelief {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (Y μW : Matrix (Fin S) (Fin M) ℂ) {νW : Matrix (Fin S) (Fin M) ℝ}
    (hν : ∀ s m, 0 < νW s m) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam →
      factorLambda lam *
        (∏ s : Fin S, ∏ m : Fin M, lam * Real.exp (-(lam * (‖Y s m - μW s m‖ ^ 2 + νW s m)))) =
        C * mpLambdaBelief Y μW νW lam := by
  let a : ℝ := ((S * M : ℕ) : ℝ)
  let r : ℝ := ∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.mul_pos hS hM)
  have hr : 0 < r := Finset.sum_pos (fun s _ ↦ Finset.sum_pos
    (fun m _ ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (hν s m)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩)
    ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  let C : ℝ := Real.Gamma a / r ^ a
  have hC : 0 < C := div_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hr a)
  refine ⟨C, hC, fun lam hlam ↦ ?_⟩
  rw [mpLambdaBelief_apply, factorLambda_apply, gammaPDFReal_of_nonneg hlam.le]
  have hprod : (∏ s : Fin S, ∏ m : Fin M,
      lam * Real.exp (-(lam * (‖Y s m - μW s m‖ ^ 2 + νW s m)))) =
      lam ^ a * Real.exp (-(r * lam)) := by
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
    rw [← pow_mul, mul_comm M S, ← Real.rpow_natCast]
    congr 1
    simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    simp [r, mul_comm]
  have hpow : lam⁻¹ * lam ^ a = lam ^ (a - 1) := by
    rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam]; congr 1; ring
  rw [hprod, ← mul_assoc, hpow]
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hrp := (Real.rpow_pos_of_pos hr a).ne'
  change (lam ^ (a - 1) * Real.exp (-(r * lam))) =
    (Real.Gamma a / r ^ a) * (r ^ a / Real.Gamma a * lam ^ (a - 1) * Real.exp (-(r * lam)))
  field_simp

/-- Posterior expectation of `mpLambdaBelief` gives `mpUpdateLambda` (`equ-29`). -/
theorem integral_id_gammaMeasure_mpLambdaBelief {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (Y μW : Matrix (Fin S) (Fin M) ℂ) {νW : Matrix (Fin S) (Fin M) ℝ}
    (hν : ∀ s m, 0 < νW s m) :
    ∫ lam, lam ∂gammaMeasure ((S * M : ℕ) : ℝ)
      (∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m)) =
      mpUpdateLambda Y μW νW := by
  have ha : (0 : ℝ) < ((S * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hS hM)
  have hr : 0 < ∑ s : Fin S, ∑ m : Fin M, (‖Y s m - μW s m‖ ^ 2 + νW s m) :=
    Finset.sum_pos (fun s _ ↦ Finset.sum_pos
      (fun m _ ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (hν s m)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩)
      ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  rw [integral_id_gammaMeasure ha hr, mpUpdateLambda_apply]

/-! ### Section 4: Algorithm 1 (`alg-1`, `line-14`, `l. 271`) and Non-Vacuity -/

/-- Iterative beliefs and hyperparameters maintained by JADCE-MP-SBL (`alg-1`). -/
@[ext]
structure SblBeliefs (NL S M : ℕ) where
  /-- Current channel estimate `X̂` (`μ_{n,m}^x`, `alg-1` line 13). -/
  xHat : Matrix (Fin NL) (Fin M) ℂ
  /-- Current channel precision vector `γ̂` (`alg-1` lines 2, 12). -/
  gammaHat : Fin NL → ℝ
  /-- Current Gamma shape parameter `ε̂` (`alg-1` lines 2, 12). -/
  epsHat : ℝ
  /-- Current noise precision `λ̂` (`alg-1` lines 2, 12). -/
  lambdaHat : ℝ
  /-- Backward message variances `ν_{n → s}^m` (`alg-1` lines 2, 8). -/
  nuBwd : Fin NL → Fin S → Fin M → ℝ
  /-- Backward message means `μ_{n → s}^m` (`alg-1` lines 2, 8). -/
  muBwd : Fin NL → Fin S → Fin M → ℂ

/-- Default Gamma rate hyperparameter `η = 10⁻⁴` from `alg-1` line 2. -/
def mpSblInitEta : ℝ := 1 / 10000
theorem mpSblInitEta_def : mpSblInitEta = 1 / 10000 := by rfl
theorem mpSblInitEta_pos : 0 < mpSblInitEta := by rw [mpSblInitEta_def]; norm_num

/-- Initialization of JADCE-MP-SBL (`alg-1` line 2): `γ̂_n = 1`, `ε̂ = 10⁻³`, `λ̂ = 1`,
`ν_{n → s}^m = 1`, `μ_{n → s}^m = 0`, `X̂ = 0`. -/
def mpSblInit (NL S M : ℕ) : SblBeliefs NL S M where
  xHat := 0; gammaHat := fun _ ↦ 1; epsHat := 1 / 1000; lambdaHat := 1
  nuBwd := fun _ _ _ ↦ 1; muBwd := fun _ _ _ ↦ 0

theorem mpSblInit_def (NL S M : ℕ) : mpSblInit NL S M =
    ⟨0, fun _ ↦ 1, 1 / 1000, 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 0⟩ := by rfl

/-- Positivity of all initial variances and hyperparameters in `mpSblInit`. -/
theorem mpSblInit_pos (NL S M : ℕ) :
    (∀ n, 0 < (mpSblInit NL S M).gammaHat n) ∧
      0 < (mpSblInit NL S M).epsHat ∧
      0 < (mpSblInit NL S M).lambdaHat ∧
      (∀ n s m, 0 < (mpSblInit NL S M).nuBwd n s m) :=
  ⟨fun _ ↦ by simp [mpSblInit], by norm_num [mpSblInit], by norm_num [mpSblInit],
    fun _ _ _ ↦ by simp [mpSblInit]⟩

/-- One full forward/backward/parameter-update iteration of `alg-1` lines 5–13. -/
def mpSblStep {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (η : ℝ) (b : SblBeliefs NL S M) : SblBeliefs NL S M :=
  let μFwd := fun s n m ↦ mpForwardMean G Y b.muBwd s n m
  let νFwd := fun s n m ↦ mpForwardVar G b.lambdaHat b.nuBwd s n m
  let νX := fun n m ↦ mpVnBeliefVar (b.gammaHat n) (fun s ↦ νFwd s n m)
  let μX := fun n m ↦ mpVnBeliefMean (b.gammaHat n) (fun s ↦ μFwd s n m) (fun s ↦ νFwd s n m)
  let νBwd' := fun n s m ↦ mpCavityVar (νX n m) (νFwd s n m)
  let μBwd' := fun n s m ↦ mpCavityMean (μX n m) (νX n m) (μFwd s n m) (νFwd s n m)
  let μDeltaW := Matrix.of fun s m ↦ mpDeltaToWMean G μBwd' s m
  let νDeltaW := Matrix.of fun s m ↦ mpDeltaToWVar G νBwd' s m
  let νW := Matrix.of fun s m ↦ mpWBeliefVar b.lambdaHat (νDeltaW s m)
  let μW := Matrix.of fun s m ↦ mpWBeliefMean (Y s m) b.lambdaHat (μDeltaW s m) (νDeltaW s m)
  let γHat' := fun n ↦ mpUpdateGamma b.epsHat η (μX n) (νX n)
  { xHat := Matrix.of μX
    gammaHat := γHat'
    epsHat := mpUpdateEpsilon γHat'
    lambdaHat := mpUpdateLambda Y μW νW
    nuBwd := νBwd'
    muBwd := μBwd' }

theorem mpSblStep_def {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (η : ℝ) (b : SblBeliefs NL S M) :
    mpSblStep G Y η b =
      let μFwd := fun s n m ↦ mpForwardMean G Y b.muBwd s n m
      let νFwd := fun s n m ↦ mpForwardVar G b.lambdaHat b.nuBwd s n m
      let νX := fun n m ↦ mpVnBeliefVar (b.gammaHat n) (fun s ↦ νFwd s n m)
      let μX := fun n m ↦ mpVnBeliefMean (b.gammaHat n) (fun s ↦ μFwd s n m) (fun s ↦ νFwd s n m)
      let νBwd' := fun n s m ↦ mpCavityVar (νX n m) (νFwd s n m)
      let μBwd' := fun n s m ↦ mpCavityMean (μX n m) (νX n m) (μFwd s n m) (νFwd s n m)
      let μDeltaW := Matrix.of fun s m ↦ mpDeltaToWMean G μBwd' s m
      let νDeltaW := Matrix.of fun s m ↦ mpDeltaToWVar G νBwd' s m
      let νW := Matrix.of fun s m ↦ mpWBeliefVar b.lambdaHat (νDeltaW s m)
      let μW := Matrix.of fun s m ↦ mpWBeliefMean (Y s m) b.lambdaHat (μDeltaW s m) (νDeltaW s m)
      let γHat' := fun n ↦ mpUpdateGamma b.epsHat η (μX n) (νX n)
      { xHat := Matrix.of μX, gammaHat := γHat', epsHat := mpUpdateEpsilon γHat',
        lambdaHat := mpUpdateLambda Y μW νW, nuBwd := νBwd', muBwd := μBwd' } := by rfl

/-- Positivity invariant of one `mpSblStep`: when `G` is entrywise nonzero and `S, NL, M > 0`,
all updated variances and precisions remain strictly positive and `0 ≤ epsHat`. -/
theorem mpSblStep_pos {S NL M : ℕ} (hS : 0 < S) (hNL : 0 < NL) (hM : 0 < M)
    (G : Matrix (Fin S) (Fin NL) ℂ) (Y : Matrix (Fin S) (Fin M) ℂ) {η : ℝ}
    (hG : ∀ s n, G s n ≠ 0) (hη : 0 < η) {b : SblBeliefs NL S M}
    (hγ : ∀ n, 0 < b.gammaHat n) (hε : 0 ≤ b.epsHat) (hlam : 0 < b.lambdaHat)
    (hν : ∀ n s m, 0 ≤ b.nuBwd n s m) :
    (∀ n, 0 < (mpSblStep G Y η b).gammaHat n) ∧
      0 ≤ (mpSblStep G Y η b).epsHat ∧
      0 < (mpSblStep G Y η b).lambdaHat ∧
      (∀ n s m, 0 < (mpSblStep G Y η b).nuBwd n s m) := by
  have hνFwd : ∀ s n m, 0 < mpForwardVar G b.lambdaHat b.nuBwd s n m :=
    fun s n m ↦ mpForwardVar_pos G (hG s n) hlam fun k _ ↦ hν k s m
  have hνX : ∀ n m, 0 < mpVnBeliefVar (b.gammaHat n)
      (fun s ↦ mpForwardVar G b.lambdaHat b.nuBwd s n m) :=
    fun n m ↦ mpVnBeliefVar_pos (hγ n) fun s ↦ hνFwd s n m
  have hνBwd' : ∀ n s m, 0 < (mpSblStep G Y η b).nuBwd n s m :=
    fun n s m ↦ mpCavityVar_mpVnBeliefVar_pos (hγ n) (fun s' ↦ hνFwd s' n m) s
  have hνDeltaW : ∀ s m, 0 < mpDeltaToWVar G (mpSblStep G Y η b).nuBwd s m := fun s m ↦
    mpDeltaToWVar_pos G (fun n ↦ (hνBwd' n s m).le) ⟨⟨0, hNL⟩, hG s ⟨0, hNL⟩, hνBwd' ⟨0, hNL⟩ s m⟩
  have hνW : ∀ s m,
      0 < mpWBeliefVar b.lambdaHat (mpDeltaToWVar G (mpSblStep G Y η b).nuBwd s m) :=
    fun s m ↦ mpWBeliefVar_pos hlam (hνDeltaW s m)
  have hεM : 0 < b.epsHat + M := add_pos_of_nonneg_of_pos hε (Nat.cast_pos.mpr hM)
  exact ⟨fun n ↦ mpUpdateGamma_pos _ hεM hη fun m ↦ (hνX n m).le,
    mpUpdateEpsilon_nonneg _, mpUpdateLambda_pos hS hM Y _ hνW, hνBwd'⟩

/-- NMSE stopping criterion (`alg-1`): `‖X_{i+1} - X_i‖_F^2 < τ ‖X_i‖_F^2`. -/
def mpSblNmseStop {NL M : ℕ} (xNext xPrev : Matrix (Fin NL) (Fin M) ℂ) (τ : ℝ) : Prop :=
  ‖xNext - xPrev‖ ^ 2 < τ * ‖xPrev‖ ^ 2

theorem mpSblNmseStop_def {NL M : ℕ} : mpSblNmseStop (NL := NL) (M := M) =
    fun xNext xPrev τ ↦ ‖xNext - xPrev‖ ^ 2 < τ * ‖xPrev‖ ^ 2 := by rfl

@[simp, grind =] theorem mpSblNmseStop_iff {NL M : ℕ}
    (xNext xPrev : Matrix (Fin NL) (Fin M) ℂ) (τ : ℝ) :
    mpSblNmseStop xNext xPrev τ ↔ ‖xNext - xPrev‖ ^ 2 < τ * ‖xPrev‖ ^ 2 := by exact Iff.rfl

private def mpSblIter {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (η τ : ℝ) (b : SblBeliefs NL S M) : ℕ → SblBeliefs NL S M
  | 0 => b
  | k + 1 => by
    classical
    let bNext := mpSblStep G Y η b
    exact if mpSblNmseStop bNext.xHat b.xHat τ then bNext else mpSblIter G Y η τ bNext k

/-- Bounded execution of JADCE-MP-SBL (`alg-1`) up to `nIter` iterations with early NMSE
stopping. -/
def mpSblRun {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (η τ : ℝ) (nIter : ℕ) : SblBeliefs NL S M :=
  mpSblIter G Y η τ (mpSblInit NL S M) nIter

theorem mpSblRun_zero {S NL M : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) (η τ : ℝ) :
    mpSblRun G Y η τ 0 = mpSblInit NL S M := by rfl

private lemma mpSblIter_pos {S NL M : ℕ} (hS : 0 < S) (hNL : 0 < NL) (hM : 0 < M)
    (G : Matrix (Fin S) (Fin NL) ℂ) (Y : Matrix (Fin S) (Fin M) ℂ) {η : ℝ} (τ : ℝ)
    (hG : ∀ s n, G s n ≠ 0) (hη : 0 < η) :
    ∀ (k : ℕ) {b : SblBeliefs NL S M},
      (∀ n, 0 < b.gammaHat n) → 0 ≤ b.epsHat → 0 < b.lambdaHat →
      (∀ n s m, 0 < b.nuBwd n s m) →
      (∀ n, 0 < (mpSblIter G Y η τ b k).gammaHat n) ∧
        0 ≤ (mpSblIter G Y η τ b k).epsHat ∧
        0 < (mpSblIter G Y η τ b k).lambdaHat ∧
        (∀ n s m, 0 < (mpSblIter G Y η τ b k).nuBwd n s m)
  | 0, _, hγ, hε, hlam, hν => ⟨hγ, hε, hlam, hν⟩
  | k + 1, b, hγ, hε, hlam, hν => by
    classical
    have hstep := mpSblStep_pos hS hNL hM G Y hG hη hγ hε hlam fun n s m ↦ (hν n s m).le
    dsimp only [mpSblIter]; split_ifs
    · exact hstep
    · exact mpSblIter_pos hS hNL hM G Y τ hG hη k hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2

/-- Positivity invariant across all `nIter` iterations of `mpSblRun`. -/
theorem mpSblRun_pos {S NL M : ℕ} (hS : 0 < S) (hNL : 0 < NL) (hM : 0 < M)
    (G : Matrix (Fin S) (Fin NL) ℂ) (Y : Matrix (Fin S) (Fin M) ℂ) {η : ℝ} (τ : ℝ)
    (hG : ∀ s n, G s n ≠ 0) (hη : 0 < η) (nIter : ℕ) :
    (∀ n, 0 < (mpSblRun G Y η τ nIter).gammaHat n) ∧
      0 ≤ (mpSblRun G Y η τ nIter).epsHat ∧
      0 < (mpSblRun G Y η τ nIter).lambdaHat ∧
      (∀ n s m, 0 < (mpSblRun G Y η τ nIter).nuBwd n s m) :=
  let hi := mpSblInit_pos NL S M
  mpSblIter_pos hS hNL hM G Y τ hG hη nIter hi.1 hi.2.1.le hi.2.2.1 hi.2.2.2

/-- Detected active-row set `I^t = {I | v < ∑_m ‖X̂(I, m)‖^2}` (`main.tex:271`). -/
def mpSblActiveRows {ι : Type*} [Fintype ι] {M : ℕ}
    (xHat : Matrix ι (Fin M) ℂ) (v : ℝ) : Finset ι :=
  Finset.univ.filter fun I ↦ v < ∑ m : Fin M, ‖xHat I m‖ ^ 2

theorem mpSblActiveRows_def {ι : Type*} [Fintype ι] {M : ℕ} :
    mpSblActiveRows (ι := ι) (M := M) = fun xHat v ↦
      Finset.univ.filter fun I ↦ v < ∑ m : Fin M, ‖xHat I m‖ ^ 2 := by
  rfl

@[simp, grind =] theorem mem_mpSblActiveRows {ι : Type*} [Fintype ι] {M : ℕ}
    (xHat : Matrix ι (Fin M) ℂ) (v : ℝ) (I : ι) :
    I ∈ mpSblActiveRows xHat v ↔ v < ∑ m : Fin M, ‖xHat I m‖ ^ 2 := by
  simp only [mpSblActiveRows_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Active-row cardinality bound (`main.tex:271`): when `X̂` equals `equivChannelMatrix` and
`0 ≤ v`, the number of detected active rows is at most `∑ k, (supp k).card`. -/
theorem card_mpSblActiveRows_le_dd_sparse {N Ka L M : ℕ}
    (d : Fin Ka → Fin N) (pVec : Fin Ka → ℂ) (hDd : Fin Ka → Fin L → Fin M → ℂ)
    (supp : Fin Ka → Finset (Fin L)) {v : ℝ} (hv : 0 ≤ v)
    (hSupp : ∀ k l m, hDd k l m ≠ 0 → l ∈ supp k) :
    (mpSblActiveRows (equivChannelMatrix d pVec hDd) v).card ≤ ∑ k : Fin Ka, (supp k).card := by
  classical
  have hsub : mpSblActiveRows (equivChannelMatrix d pVec hDd) v ⊆
      Finset.univ.filter fun ln : Fin L × Fin N ↦
        ∃ m : Fin M, equivChannelMatrix d pVec hDd ln m ≠ 0 := by
    intro ln hln; rw [mem_mpSblActiveRows] at hln; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ ln, ?_⟩
    by_contra hnone; push Not at hnone
    have hzero : ∑ m : Fin M, ‖equivChannelMatrix d pVec hDd ln m‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [hnone m, norm_zero, sq, mul_zero]
    linarith
  exact (Finset.card_le_card hsub).trans (equivChannelMatrix_dd_sparse d pVec hDd supp hSupp)

/-- Joint non-vacuity witness on `S = 2, N = 2, L = 1, M = 2` (`NL = 2`) with all entries
`G s n ≠ 0`, proving strict positivity of every variance and hyperparameter across `mpSblInit`
and one `mpSblStep` (including strict positivity of `ε̂`). -/
theorem mpSbl_joint_nonvacuity :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ),
      (∀ s n, G s n ≠ 0) ∧ 0 < η ∧
      let b0 := mpSblInit 2 2 2
      let b1 := mpSblStep G Y η b0
      ((∀ n, 0 < b0.gammaHat n) ∧ 0 < b0.epsHat ∧ 0 < b0.lambdaHat ∧
        (∀ n s m, 0 < b0.nuBwd n s m)) ∧
      (∀ s n m, 0 < mpForwardVar G b0.lambdaHat b0.nuBwd s n m) ∧
      (∀ n m, 0 < mpVnBeliefVar (b0.gammaHat n)
        (fun s ↦ mpForwardVar G b0.lambdaHat b0.nuBwd s n m)) ∧
      (∀ n s m, 0 < b1.nuBwd n s m) ∧
      (∀ s m, 0 < mpDeltaToWVar G b1.nuBwd s m) ∧
      (∀ s m, 0 < mpWBeliefVar b0.lambdaHat (mpDeltaToWVar G b1.nuBwd s m)) ∧
      (∀ n, 0 < b1.gammaHat n) ∧ 0 < b1.epsHat ∧ 0 < b1.lambdaHat := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, -1]]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1]]
  let η : ℝ := mpSblInitEta
  have hG : ∀ s n, G s n ≠ 0 := fun s n ↦ by fin_cases s <;> fin_cases n <;> simp [G]
  have hη : 0 < η := mpSblInitEta_pos
  have hi := mpSblInit_pos 2 2 2
  have hstep := mpSblStep_pos (by norm_num) (by norm_num) (by norm_num) G Y hG hη
    hi.1 hi.2.1.le hi.2.2.1 fun n s m ↦ (hi.2.2.2 n s m).le
  have hνFwd : ∀ s n m, 0 < mpForwardVar G (mpSblInit 2 2 2).lambdaHat
      (mpSblInit 2 2 2).nuBwd s n m :=
    fun s n m ↦ mpForwardVar_pos G (hG s n) hi.2.2.1 fun k _ ↦ (hi.2.2.2 k s m).le
  have hνX : ∀ n m, 0 < mpVnBeliefVar ((mpSblInit 2 2 2).gammaHat n)
      (fun s ↦ mpForwardVar G (mpSblInit 2 2 2).lambdaHat (mpSblInit 2 2 2).nuBwd s n m) :=
    fun n m ↦ mpVnBeliefVar_pos (hi.1 n) fun s ↦ hνFwd s n m
  have hνDeltaW : ∀ s m, 0 < mpDeltaToWVar G (mpSblStep G Y η (mpSblInit 2 2 2)).nuBwd s m :=
    fun s m ↦ mpDeltaToWVar_pos G (fun n ↦ (hstep.2.2.2 n s m).le) ⟨0, hG s 0, hstep.2.2.2 0 s m⟩
  have hνW : ∀ s m, 0 < mpWBeliefVar (mpSblInit 2 2 2).lambdaHat
      (mpDeltaToWVar G (mpSblStep G Y η (mpSblInit 2 2 2)).nuBwd s m) :=
    fun s m ↦ mpWBeliefVar_pos hi.2.2.1 (hνDeltaW s m)
  have hne : (mpSblStep G Y η (mpSblInit 2 2 2)).gammaHat 0 ≠
      (mpSblStep G Y η (mpSblInit 2 2 2)).gammaHat 1 := by
    have hγ0 : (mpSblStep G Y η (mpSblInit 2 2 2)).gammaHat 0 =
        (1 / 1000 + 2 : ℝ) / (1 / 10000 + 3 / 2) := by
      dsimp only [η]; simp [mpSblStep, mpSblInit, mpSblInitEta, G, Y, Fin.sum_univ_two]; norm_num
    have hγ1 : (mpSblStep G Y η (mpSblInit 2 2 2)).gammaHat 1 =
        (1 / 1000 + 2 : ℝ) / (1 / 10000 + 1) := by
      dsimp only [η]; simp [mpSblStep, mpSblInit, mpSblInitEta, G, Y, Fin.sum_univ_two]; norm_num
    rw [hγ0, hγ1]; norm_num
  have hεPos : 0 < (mpSblStep G Y η (mpSblInit 2 2 2)).epsHat :=
    mpUpdateEpsilon_pos_of_ne (by norm_num) hstep.1 ⟨0, 1, hne⟩
  exact ⟨G, Y, η, hG, hη, hi, hνFwd, hνX, hstep.2.2.2, hνDeltaW, hνW, hstep.1, hεPos,
    hstep.2.2.1⟩

end Papers.arxiv_2405_11883
