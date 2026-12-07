module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v2),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Oracle Bayesian Cramér–Rao Bound and O-MMSE Estimator

Formalization of Section 5.1 (`equ-50`–`equ-51`) and `equ-38` of Tianya Li et al., "Asynchronous
MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions" (`arXiv:2405.11883v2`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`)

* Sec. 5.1 (`ll. 468–478`, plus `\label{equ-38}` at `l. 365`):
  `oracleSensingMatrix`, `bayesianFim`, `bayesianFim_posDef`, `bayesianFim_isUnit`,
  `observedCov`, `observedCov_posDef`, `observedCov_isUnit`, `oracleMmseMatrix`,
  `oracleMmseEstimator`, `woodbury_oracleMmseMatrix_eq`, `oracleMmseEstimator_woodbury_eq`,
  `equ38_diagonal_bayesianFim_eq`, `equ38_diagonal_bayesianFim_posDef`, `equ38_trace_nonneg`,
  `equ38_trace_pos`, `indepFun_oracleError_obs`, `oracleMmse_mse_eq`, `oracleBcrb_pythagorean`,
  `oracleBcrb_le_mse`, `oracleBcrb_eq_iff`, and `oracleBcrb_nonvacuity`.
-/

public section

namespace Papers.arxiv_2405_11883

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius Topology InnerProductSpace

/-! ### Section 1: Oracle Sensing Matrix, Bayesian FIM, and Woodbury O-MMSE (Sec. 5.1) -/

section OracleMmseLinearAlgebra

/-- Oracle support sensing matrix `G_O = G(:, I)` extracting columns indexed by `supp`. -/
def oracleSensingMatrix {S NL : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (supp : Finset (Fin NL)) : Matrix (Fin S) supp ℂ :=
  Matrix.of fun s i ↦ G s i.1

theorem oracleSensingMatrix_def {S NL : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (supp : Finset (Fin NL)) :
    oracleSensingMatrix G supp = Matrix.of fun s i ↦ G s i.1 := by rfl

@[simp, grind =]
theorem oracleSensingMatrix_apply {S NL : ℕ} (G : Matrix (Fin S) (Fin NL) ℂ)
    (supp : Finset (Fin NL)) (s : Fin S) (i : supp) :
    oracleSensingMatrix G supp s i = G s i.1 := by rfl

/-- Bayesian Fisher information matrix `J = G_Oᴴ * Σ_n⁻¹ * G_O + Σ_x⁻¹` (`main.tex:470`). -/
def bayesianFim {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ) :
    Matrix κ κ ℂ :=
  Goᴴ * sigN⁻¹ * Go + sigX⁻¹

theorem bayesianFim_def {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ) :
    bayesianFim Go sigN sigX = Goᴴ * sigN⁻¹ * Go + sigX⁻¹ := by rfl

/-- Observed signal covariance `Σ_Y = G_O * Σ_x * G_Oᴴ + Σ_n`. -/
def observedCov {S : ℕ} {κ : Type*} [Fintype κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ) :
    Matrix (Fin S) (Fin S) ℂ :=
  Go * sigX * Goᴴ + sigN

theorem observedCov_def {S : ℕ} {κ : Type*} [Fintype κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ) :
    observedCov Go sigN sigX = Go * sigX * Goᴴ + sigN := by rfl

/-- Positive definiteness of the Bayesian FIM `J` when `Σ_n` and `Σ_x` are positive definite. -/
theorem bayesianFim_posDef {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Go : Matrix (Fin S) κ ℂ} {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) : (bayesianFim Go sigN sigX).PosDef := by
  rw [bayesianFim_def, add_comm]
  exact hsigX.inv.woodbury_posDef hsigN.inv Go

/-- Invertibility of the Bayesian FIM `J` when `Σ_n` and `Σ_x` are positive definite. -/
theorem bayesianFim_isUnit {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Go : Matrix (Fin S) κ ℂ} {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) : IsUnit (bayesianFim Go sigN sigX) :=
  (bayesianFim_posDef hsigN hsigX).isUnit

/-- Positive definiteness of the observed covariance `G_O * Σ_x * G_Oᴴ + Σ_n`. -/
theorem observedCov_posDef {S : ℕ} {κ : Type*} [Fintype κ]
    {Go : Matrix (Fin S) κ ℂ} {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) : (observedCov Go sigN sigX).PosDef := by
  rw [observedCov_def, add_comm]
  exact hsigN.add_mul_posSemidef_mul_conjTranspose hsigX.posSemidef Go

/-- Invertibility of the observed covariance `G_O * Σ_x * G_Oᴴ + Σ_n`. -/
theorem observedCov_isUnit {S : ℕ} {κ : Type*} [Fintype κ]
    {Go : Matrix (Fin S) κ ℂ} {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) : IsUnit (observedCov Go sigN sigX) :=
  (observedCov_posDef hsigN hsigX).isUnit

/-- Oracle-MMSE linear gain matrix `J⁻¹ * G_Oᴴ * Σ_n⁻¹` (`equ-50`). -/
def oracleMmseMatrix {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ) :
    Matrix κ (Fin S) ℂ :=
  (bayesianFim Go sigN sigX)⁻¹ * Goᴴ * sigN⁻¹

theorem oracleMmseMatrix_def {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ) :
    oracleMmseMatrix Go sigN sigX = (bayesianFim Go sigN sigX)⁻¹ * Goᴴ * sigN⁻¹ := by rfl

/-- Oracle-MMSE estimator `X̂^{O-MMSE} = J⁻¹ * G_Oᴴ * Σ_n⁻¹ * Y` (`equ-50`). -/
def oracleMmseEstimator {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) : Matrix κ (Fin M) ℂ :=
  oracleMmseMatrix Go sigN sigX * Y

theorem oracleMmseEstimator_def {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) (sigN : Matrix (Fin S) (Fin S) ℂ) (sigX : Matrix κ κ ℂ)
    (Y : Matrix (Fin S) (Fin M) ℂ) :
    oracleMmseEstimator Go sigN sigX Y =
      (bayesianFim Go sigN sigX)⁻¹ * Goᴴ * sigN⁻¹ * Y := by rfl

/-- **Woodbury O-MMSE equivalence**:
`J⁻¹ * G_Oᴴ * Σ_n⁻¹ = Σ_x * G_Oᴴ * (G_O * Σ_x * G_Oᴴ + Σ_n)⁻¹`. -/
theorem woodbury_oracleMmseMatrix_eq {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) :
    oracleMmseMatrix Go sigN sigX = sigX * Goᴴ * (Go * sigX * Goᴴ + sigN)⁻¹ := by
  have hC : IsUnit (sigX⁻¹ + Goᴴ * sigN⁻¹ * Go) := by
    rw [add_comm]
    exact bayesianFim_isUnit hsigN hsigX
  have hpush := Matrix.mul_woodbury_inv_eq hsigN.isUnit hsigX.isUnit hC
  have hmul := congrArg (sigX * ·) hpush
  have hxx : sigX * sigX⁻¹ = 1 :=
    Matrix.mul_nonsing_inv sigX ((Matrix.isUnit_iff_isUnit_det _).mp hsigX.isUnit)
  simp only [← Matrix.mul_assoc] at hmul
  rw [hxx, Matrix.one_mul, add_comm sigN _, add_comm sigX⁻¹ _] at hmul
  simpa only [oracleMmseMatrix_def, bayesianFim_def, Matrix.mul_assoc] using hmul.symm

/-- Woodbury equivalence for the Oracle-MMSE estimator applied to `Y`. -/
theorem oracleMmseEstimator_woodbury_eq {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) (Y : Matrix (Fin S) (Fin M) ℂ) :
    oracleMmseEstimator Go sigN sigX Y = sigX * Goᴴ * (Go * sigX * Goᴴ + sigN)⁻¹ * Y := by
  rw [oracleMmseEstimator, woodbury_oracleMmseMatrix_eq Go hsigN hsigX]

/-- Specialization of `bayesianFim` to `equ-38` (`Σ_n = λ̂⁻¹ I`, `Σ_x = diag(γ̂⁻¹)`). -/
theorem equ38_diagonal_bayesianFim_eq {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) {lambdaHat : ℝ} (hlam : 0 < lambdaHat) {gammaHat : κ → ℝ}
    (hgam : ∀ n, 0 < gammaHat n) :
    bayesianFim Go (((lambdaHat⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ))
        (Matrix.diagonal fun n ↦ ((gammaHat n)⁻¹ : ℂ)) =
      (lambdaHat : ℂ) • (Goᴴ * Go) + Matrix.diagonal fun n ↦ (gammaHat n : ℂ) := by
  have hsigN_inv : (((lambdaHat⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ))⁻¹ =
      (lambdaHat : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp [Matrix.one_apply]
    split_ifs with hij
    · norm_cast; simp [hlam.ne']
    · simp
  have hsigX_inv : (Matrix.diagonal fun n ↦ ((gammaHat n)⁻¹ : ℂ))⁻¹ =
      Matrix.diagonal fun n ↦ (gammaHat n : ℂ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_ne_zero.mpr (hgam i).ne']
    · simp [hij]
  rw [bayesianFim_def, hsigN_inv, hsigX_inv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Positive definiteness of `bayesianFim` in the `equ-38` diagonal model. -/
theorem equ38_diagonal_bayesianFim_posDef {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) {lambdaHat : ℝ} (hlam : 0 < lambdaHat) {gammaHat : κ → ℝ}
    (hgam : ∀ n, 0 < gammaHat n) :
    (bayesianFim Go (((lambdaHat⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ))
      (Matrix.diagonal fun n ↦ ((gammaHat n)⁻¹ : ℂ))).PosDef := by
  have hsigN : (((lambdaHat⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ)).PosDef := by
    have heq : (((lambdaHat⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ)) =
        lambdaHat⁻¹ • (1 : Matrix (Fin S) (Fin S) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]
    exact (Matrix.PosDef.one (n := Fin S) (R := ℂ)).smul (inv_pos.mpr hlam)
  have hsigX : (Matrix.diagonal fun n ↦ ((gammaHat n)⁻¹ : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun n ↦ by
      rw [RCLike.pos_iff]
      exact ⟨by simpa using inv_pos.mpr (hgam n), by simp⟩
  exact bayesianFim_posDef hsigN hsigX

/-- In the `equ-38` diagonal model, `Tr(J⁻¹)` has nonnegative real part. -/
theorem equ38_trace_nonneg {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) {lambdaHat : ℝ} (hlam : 0 < lambdaHat) {gammaHat : κ → ℝ}
    (hgam : ∀ n, 0 < gammaHat n) :
    0 ≤ ((bayesianFim Go (((lambdaHat⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ))
      (Matrix.diagonal fun n ↦ ((gammaHat n)⁻¹ : ℂ)))⁻¹).trace.re := by
  have hJinv := (equ38_diagonal_bayesianFim_posDef Go hlam hgam).inv
  simpa [Matrix.trace, Complex.re_sum] using
    Finset.sum_nonneg fun n _ ↦ (RCLike.pos_iff.mp (hJinv.diag_pos (i := n))).1.le

/-- In the `equ-38` diagonal model with nonempty support, `Tr(J⁻¹)` has positive real part. -/
theorem equ38_trace_pos {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (Go : Matrix (Fin S) κ ℂ) {lambdaHat : ℝ} (hlam : 0 < lambdaHat) {gammaHat : κ → ℝ}
    (hgam : ∀ n, 0 < gammaHat n) :
    0 < ((bayesianFim Go (((lambdaHat⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin S) (Fin S) ℂ))
      (Matrix.diagonal fun n ↦ ((gammaHat n)⁻¹ : ℂ)))⁻¹).trace.re := by
  have hJinv := (equ38_diagonal_bayesianFim_posDef Go hlam hgam).inv
  simpa [Matrix.trace, Complex.re_sum] using
    Finset.sum_pos (fun n _ ↦ (RCLike.pos_iff.mp (hJinv.diag_pos (i := n))).1) Finset.univ_nonempty

end OracleMmseLinearAlgebra

/-! ### Section 2: Proper Complex Gaussian Bridge and O-BCRB Theorem (`equ-51`) -/

section OracleBcrbProof

private lemma blockDiagonal_const_hermitian {α : Type*} (M : ℕ) {cov : Matrix α α ℂ}
    (hcov : cov.IsHermitian) :
    (Matrix.blockDiagonal (fun _ : Fin M ↦ cov)).IsHermitian := by
  ext ⟨i₁, m₁⟩ ⟨i₂, m₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply]
  split_ifs with h1 h2 h2
  · exact hcov.apply i₁ i₂
  · exact absurd h1 (Ne.symm h2)
  · exact absurd h2 (Ne.symm h1)
  · simp

private lemma blockDiagonal_const_quad {α : Type*} [Fintype α] (M : ℕ) (cov : Matrix α α ℂ)
    (v : α × Fin M → ℂ) :
    star v ⬝ᵥ (Matrix.blockDiagonal (fun _ : Fin M ↦ cov)) *ᵥ v =
      ∑ m : Fin M, star (fun i ↦ v (i, m)) ⬝ᵥ cov *ᵥ (fun i ↦ v (i, m)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (by simp)).trans ?_
  · simp [Ne.symm hm']
  · simp

private lemma posSemidef_blockDiagonal_const {α : Type*} [Finite α] (M : ℕ) {cov : Matrix α α ℂ}
    (hcov : cov.PosSemidef) :
    (Matrix.blockDiagonal (fun _ : Fin M ↦ cov)).PosSemidef := by
  let _ := Fintype.ofFinite α
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (blockDiagonal_const_hermitian M hcov.isHermitian) fun v ↦ ?_
  rw [blockDiagonal_const_quad]
  exact Finset.sum_nonneg fun m _ ↦ hcov.dotProduct_mulVec_nonneg (fun i ↦ v (i, m))

private lemma posDef_blockDiagonal_const {α : Type*} [Finite α] (M : ℕ) {cov : Matrix α α ℂ}
    (hcov : cov.PosDef) :
    (Matrix.blockDiagonal (fun _ : Fin M ↦ cov)).PosDef := by
  let _ := Fintype.ofFinite α
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (blockDiagonal_const_hermitian M hcov.isHermitian) fun v hv ↦ ?_
  rw [blockDiagonal_const_quad]
  have hv' : ∃ p, v p ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  rcases hv' with ⟨⟨i₀, m₀⟩, hne⟩
  refine Finset.sum_pos' (fun m _ ↦ hcov.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨m₀, Finset.mem_univ m₀, hcov.dotProduct_mulVec_pos fun h ↦ hne (congrFun h i₀)⟩

private lemma fromBlocks_diag_quad {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C₁ : Matrix ι₁ ι₁ ℂ) (C₂ : Matrix ι₂ ι₂ ℂ) (v : ι₁ ⊕ ι₂ → ℂ) :
    star v ⬝ᵥ (Matrix.fromBlocks C₁ 0 0 C₂) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ C₁ *ᵥ (v ∘ Sum.inl) +
      star (v ∘ Sum.inr) ⬝ᵥ C₂ *ᵥ (v ∘ Sum.inr) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

private lemma posSemidef_fromBlocks_diag {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {C₁ : Matrix ι₁ ι₁ ℂ} {C₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    (Matrix.fromBlocks C₁ 0 0 C₂).PosSemidef := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  have hH : (Matrix.fromBlocks C₁ 0 0 C₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hC₁.isHermitian.eq,
      hC₂.isHermitian.eq]
    simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  rw [fromBlocks_diag_quad]
  exact add_nonneg (hC₁.dotProduct_mulVec_nonneg _) (hC₂.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_diag {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {C₁ : Matrix ι₁ ι₁ ℂ} {C₂ : Matrix ι₂ ι₂ ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    (Matrix.fromBlocks C₁ 0 0 C₂).PosDef := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  have hH : (Matrix.fromBlocks C₁ 0 0 C₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hC₁.isHermitian.eq,
      hC₂.isHermitian.eq]
    simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  rw [fromBlocks_diag_quad]
  by_cases h1 : (v ∘ Sum.inl) = 0
  · have h2 : (v ∘ Sum.inr) ≠ 0 := fun h2 ↦
      hv (by ext (i | j) <;> [exact congrFun h1 i; exact congrFun h2 j])
    simpa [h1] using hC₂.dotProduct_mulVec_pos h2
  · by_cases h2 : (v ∘ Sum.inr) = 0
    · simpa [h2] using hC₁.dotProduct_mulVec_pos h1
    · exact add_pos (hC₁.dotProduct_mulVec_pos h1) (hC₂.dotProduct_mulVec_pos h2)

private lemma indepFun_comp_of_hasLaw {Ω Ω' β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : Ω → Ω'} (hf : HasLaw f ν P) {g₁ : Ω' → β} {g₂ : Ω' → γ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (h : IndepFun g₁ g₂ ν) :
    IndepFun (fun ω ↦ g₁ (f ω)) (fun ω ↦ g₂ (f ω)) P := by
  have hm₁ : AEMeasurable (fun ω ↦ g₁ (f ω)) P := hg₁.comp_aemeasurable hf.aemeasurable
  have hm₂ : AEMeasurable (fun ω ↦ g₂ (f ω)) P := hg₂.comp_aemeasurable hf.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hm₁ hm₂]
  have h1 : P.map (fun ω ↦ (g₁ (f ω), g₂ (f ω))) = ν.map (fun z ↦ (g₁ z, g₂ z)) := by
    change P.map ((fun z ↦ (g₁ z, g₂ z)) ∘ f) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (hg₁.prodMk hg₂).aemeasurable hf.aemeasurable,
      hf.map_eq]
  have h2 : P.map (fun ω ↦ g₁ (f ω)) = ν.map g₁ := by
    change P.map (g₁ ∘ f) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg₁.aemeasurable hf.aemeasurable, hf.map_eq]
  have h3 : P.map (fun ω ↦ g₂ (f ω)) = ν.map g₂ := by
    change P.map (g₂ ∘ f) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg₂.aemeasurable hf.aemeasurable, hf.map_eq]
  rw [h1, h2, h3]
  exact (indepFun_iff_map_prod_eq_prod_map_map hg₁.aemeasurable hg₂.aemeasurable).mp h

private lemma iIndepFun_comp_of_hasLaw {Ω Ω' ι : Type*} {β : ι → Type*}
    [Finite ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    {f : Ω → Ω'} (hf : HasLaw f ν P) {g : (i : ι) → Ω' → β i}
    (hg : ∀ i, Measurable (g i)) (h : iIndepFun g ν) :
    iIndepFun (fun i ω ↦ g i (f ω)) P := by
  let _ := Fintype.ofFinite ι
  have hm : ∀ i, AEMeasurable (fun ω ↦ g i (f ω)) P :=
    fun i ↦ (hg i).comp_aemeasurable hf.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hmap : P.map (fun ω i ↦ g i (f ω)) = ν.map (fun z i ↦ g i z) := by
    change P.map ((fun z i ↦ g i z) ∘ f) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_iff.mpr hg).aemeasurable
      hf.aemeasurable, hf.map_eq]
  have hpi : (fun i ↦ P.map (fun ω ↦ g i (f ω))) = fun i ↦ ν.map (g i) := by
    funext i
    change P.map (g i ∘ f) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (hg i).aemeasurable hf.aemeasurable, hf.map_eq]
  rw [hmap, hpi]
  exact (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hg i).aemeasurable).mp h

private lemma iIndepFun_cols_blockDiagonal {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) {cov : Matrix α α ℂ} (hcov : cov.PosSemidef) :
    iIndepFun (fun (m : Fin M) (z : α × Fin M → ℂ) (i : α) ↦ z (i, m))
      (properComplexGaussianMeasure 0 (Matrix.blockDiagonal fun _ : Fin M ↦ cov)) := by
  let C : Matrix (α × Fin M) (α × Fin M) ℂ := Matrix.blockDiagonal fun _ : Fin M ↦ cov
  let μ : Measure (α × Fin M → ℂ) := properComplexGaussianMeasure 0 C
  have hC : C.PosSemidef := posSemidef_blockDiagonal_const M hcov
  let toBlock : (α × Fin M → ℂ) →L[ℝ] (Fin M → α ⊕ α → ℝ) :=
    ContinuousLinearMap.pi fun m ↦ (complexToRealPi α).toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (i, m))
  have hG : HasGaussianLaw (fun z m k ↦ toBlock z m k) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun toBlock
  have hC_real : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).mpr hC
  let idx (m : Fin M) : α ⊕ α → (α × Fin M) ⊕ (α × Fin M) := Sum.map (·, m) (·, m)
  have hindReal : iIndepFun (fun m z ↦ toBlock z m) μ := by
    refine hG.iIndepFun_of_covariance_eval fun m₁ m₂ hm k₁ k₂ ↦ ?_
    have heval (m : Fin M) (k : α ⊕ α) :
        (fun z ↦ toBlock z m k) =
          (fun x : EuclideanSpace ℝ ((α × Fin M) ⊕ (α × Fin M)) ↦ x (idx m k)) ∘
            complexToRealEuclidean (α × Fin M) := by
      ext z; cases k <;> simp [toBlock, idx]
    rw [heval m₁ k₁, heval m₂ k₂, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      map_complexToRealEuclidean_properComplexGaussianMeasure,
      covariance_eval_multivariateGaussian hC_real]
    cases k₁ <;> cases k₂ <;> simp [idx, C, Matrix.blockDiagonal_apply, hm]
  have hindPi : iIndepFun (fun m z ↦ (complexToRealPi α).symm (toBlock z m)) μ :=
    hindReal.comp (fun _ ↦ (complexToRealPi α).symm) (fun _ ↦ by fun_prop)
  convert hindPi using 2
  ext z
  simp [toBlock]

private lemma hasLaw_matrix_of_iIndepFun_col {Ω α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {W : Ω → Matrix α (Fin M) ℂ} {cov : Matrix α α ℂ} (hcov : cov.PosSemidef)
    (hcol : ∀ m : Fin M, HasLaw (fun ω i ↦ W ω i m) (properComplexGaussianMeasure 0 cov) P)
    (hind : iIndepFun (fun (m : Fin M) ω i ↦ W ω i m) P) :
    HasLaw (fun ω (p : α × Fin M) ↦ W ω p.1 p.2)
      (properComplexGaussianMeasure 0 (Matrix.blockDiagonal fun _ : Fin M ↦ cov)) P := by
  let C : Matrix (α × Fin M) (α × Fin M) ℂ := Matrix.blockDiagonal fun _ : Fin M ↦ cov
  let μ : Measure (α × Fin M → ℂ) := properComplexGaussianMeasure 0 C
  have hC : C.PosSemidef := posSemidef_blockDiagonal_const M hcov
  have hP_pi := (hind.hasLaw_pi hcol).map_eq
  have hμ_col : ∀ m : Fin M, HasLaw (fun (z : α × Fin M → ℂ) i ↦ z (i, m))
      (properComplexGaussianMeasure 0 cov) μ := by
    intro m
    have hsub : C.submatrix (·, m) (·, m) = cov := by
      ext i j; simp [C, Matrix.blockDiagonal_apply]
    have hlaw := (HasLaw.id (μ := μ)).comp_properComplexGaussianMeasure hC (fun i ↦ (i, m))
    rw [show ((0 : α × Fin M → ℂ) ∘ fun i ↦ (i, m)) = 0 from rfl, hsub] at hlaw
    exact hlaw
  have hμ_pi := ((iIndepFun_cols_blockDiagonal M hcov).hasLaw_pi hμ_col).map_eq
  let e : (Fin M → α → ℂ) → (α × Fin M → ℂ) := fun f p ↦ f p.2 p.1
  have he_meas : Measurable e := by fun_prop
  have hmW : AEMeasurable (fun ω m i ↦ W ω i m) P := (hind.hasLaw_pi hcol).aemeasurable
  have hmZ : AEMeasurable (fun (z : α × Fin M → ℂ) (m : Fin M) (i : α) ↦ z (i, m)) μ :=
    ((iIndepFun_cols_blockDiagonal M hcov).hasLaw_pi hμ_col).aemeasurable
  refine ⟨by change AEMeasurable (e ∘ fun ω m i ↦ W ω i m) P; exact he_meas.comp_aemeasurable hmW,
    ?_⟩
  calc
    P.map (fun ω p ↦ W ω p.1 p.2) = (P.map (fun ω m i ↦ W ω i m)).map e := by
      rw [AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hmW]; rfl
    _ = (μ.map (fun (z : α × Fin M → ℂ) m i ↦ z (i, m))).map e := by rw [hP_pi, hμ_pi]
    _ = μ := by
      rw [AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable hmZ]; exact Measure.map_id

private lemma indepFun_blocks_properComplexGaussian {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {C₁ : Matrix ι₁ ι₁ ℂ} {C₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    IndepFun (fun (z : ι₁ ⊕ ι₂ → ℂ) ↦ z ∘ Sum.inl) (fun z ↦ z ∘ Sum.inr)
      (properComplexGaussianMeasure 0 (Matrix.fromBlocks C₁ 0 0 C₂)) := by
  let C := Matrix.fromBlocks C₁ 0 0 C₂
  let ν := properComplexGaussianMeasure (0 : ι₁ ⊕ ι₂ → ℂ) C
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag hC₁ hC₂
  let A : Matrix (ι₁ ⊕ ι₁) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ :=
    (1 : Matrix ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ).submatrix
      (Sum.map Sum.inl Sum.inl) id
  let B : Matrix (ι₂ ⊕ ι₂) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ :=
    (1 : Matrix ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ((ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂)) ℝ).submatrix
      (Sum.map Sum.inr Sum.inr) id
  have hcross : A * complexGaussianRealCovariance C * Bᵀ = 0 := by
    ext (i | i) (j | j) <;>
      simp [A, B, C, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hlaw : HasLaw (fun z : ι₁ ⊕ ι₂ → ℂ ↦ complexToRealEuclidean (ι₁ ⊕ ι₂) z)
      (multivariateGaussian 0 (complexGaussianRealCovariance C)) ν := by
    refine ⟨by fun_prop, ?_⟩
    simp [ν, map_complexToRealEuclidean_properComplexGaussianMeasure]
  have hind_real := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    ((posSemidef_complexGaussianRealCovariance_iff C).mpr hC) hlaw A B).mpr hcross
  have hA_eq : (complexToRealEuclidean ι₁).symm ∘
      (fun ω ↦ A.toEuclideanLin (complexToRealEuclidean (ι₁ ⊕ ι₂) ω)) = fun z ↦ z ∘ Sum.inl := by
    ext z i
    simp [A, Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_sum_type,
      complexToRealEuclidean_symm_apply]
  have hB_eq : (complexToRealEuclidean ι₂).symm ∘
      (fun ω ↦ B.toEuclideanLin (complexToRealEuclidean (ι₁ ⊕ ι₂) ω)) = fun z ↦ z ∘ Sum.inr := by
    ext z i
    simp [B, Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_sum_type,
      complexToRealEuclidean_symm_apply]
  have hcomp := hind_real.comp (by fun_prop : Measurable (complexToRealEuclidean ι₁).symm)
    (by fun_prop : Measurable (complexToRealEuclidean ι₂).symm)
  rwa [hA_eq, hB_eq] at hcomp

private lemma hasLaw_sumElim_of_indepFun {Ω ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ι₁ → ℂ} {V : Ω → ι₂ → ℂ} {C₁ : Matrix ι₁ ι₁ ℂ} {C₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (hU : HasLaw U (properComplexGaussianMeasure 0 C₁) P)
    (hV : HasLaw V (properComplexGaussianMeasure 0 C₂) P) (hUV : IndepFun U V P) :
    HasLaw (fun ω ↦ Sum.elim (U ω) (V ω))
      (properComplexGaussianMeasure 0 (Matrix.fromBlocks C₁ 0 0 C₂)) P := by
  let C := Matrix.fromBlocks C₁ 0 0 C₂
  let ν := properComplexGaussianMeasure (0 : ι₁ ⊕ ι₂ → ℂ) C
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag hC₁ hC₂
  have hν_inl : HasLaw (fun z : ι₁ ⊕ ι₂ → ℂ ↦ z ∘ Sum.inl)
      (properComplexGaussianMeasure 0 C₁) ν := by
    have hsub : C.submatrix Sum.inl Sum.inl = C₁ := by ext i j; simp [C]
    simpa [hsub] using (HasLaw.id (μ := ν)).comp_properComplexGaussianMeasure hC Sum.inl
  have hν_inr : HasLaw (fun z : ι₁ ⊕ ι₂ → ℂ ↦ z ∘ Sum.inr)
      (properComplexGaussianMeasure 0 C₂) ν := by
    have hsub : C.submatrix Sum.inr Sum.inr = C₂ := by ext i j; simp [C]
    simpa [hsub] using (HasLaw.id (μ := ν)).comp_properComplexGaussianMeasure hC Sum.inr
  have hP_prod := hUV.hasLaw_prod hU hV
  have hν_prod := (indepFun_blocks_properComplexGaussian hC₁ hC₂).hasLaw_prod hν_inl hν_inr
  let f : (ι₁ → ℂ) × (ι₂ → ℂ) → ι₁ ⊕ ι₂ → ℂ := fun p ↦ Sum.elim p.1 p.2
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hf_id : (f ∘ fun z : ι₁ ⊕ ι₂ → ℂ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) = id := by
    ext z (i | j) <;> rfl
  refine ⟨hf_meas.comp_aemeasurable hP_prod.aemeasurable, ?_⟩
  change P.map (f ∘ fun ω ↦ (U ω, V ω)) = ν
  rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hP_prod.aemeasurable,
    hP_prod.map_eq, ← hν_prod.map_eq,
    AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hν_prod.aemeasurable, hf_id,
    Measure.map_id]

private lemma blockDiagonal_const_mul {α β γ : Type*} [Fintype β] {M : ℕ}
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    Matrix.blockDiagonal (fun _ : Fin M ↦ A) * Matrix.blockDiagonal (fun _ : Fin M ↦ B) =
      Matrix.blockDiagonal (fun _ : Fin M ↦ A * B) :=
  (Matrix.blockDiagonal_mul _ _).symm

private lemma blockDiagonal_const_mulVec_mat {α β : Type*} [Fintype β] {M : ℕ}
    (A : Matrix α β ℂ) (B : Matrix β (Fin M) ℂ) :
    (Matrix.blockDiagonal (fun _ : Fin M ↦ A)) *ᵥ (fun p : β × Fin M ↦ B p.1 p.2) =
      fun p : α × Fin M ↦ (A * B) p.1 p.2 := by
  ext ⟨i, m⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_single m (fun m' _ hm' ↦ ?_) (by simp)).trans ?_
  · simp [Ne.symm hm']
  · simp [Matrix.mul_apply]

private lemma blockDiagonal_const_conjTranspose {α β : Type*} (M : ℕ) (A : Matrix α β ℂ) :
    (Matrix.blockDiagonal (fun _ : Fin M ↦ A))ᴴ = Matrix.blockDiagonal (fun _ : Fin M ↦ Aᴴ) := by
  ext ⟨j, m₁⟩ ⟨i, m₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 (Ne.symm h2)
  · exact absurd h2 (Ne.symm h1)
  · simp

private lemma blockDiagonal_const_add {α β : Type*} (M : ℕ) (A B : Matrix α β ℂ) :
    Matrix.blockDiagonal (fun _ : Fin M ↦ A) + Matrix.blockDiagonal (fun _ : Fin M ↦ B) =
      Matrix.blockDiagonal (fun _ : Fin M ↦ A + B) := by
  ext ⟨i, m₁⟩ ⟨j, m₂⟩
  simp only [Matrix.add_apply, Matrix.blockDiagonal_apply]
  split_ifs <;> simp

private lemma oracleMmse_cross_cov_eq_zero {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) :
    (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX * Goᴴ -
      oracleMmseMatrix Go sigN sigX * sigN = 0 := by
  have hSigY := observedCov_isUnit (Go := Go) hsigN hsigX
  rw [observedCov_def] at hSigY
  have hK := woodbury_oracleMmseMatrix_eq Go hsigN hsigX
  have hKSigY : oracleMmseMatrix Go sigN sigX * (Go * sigX * Goᴴ + sigN) = sigX * Goᴴ := by
    rw [hK, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSigY), Matrix.mul_one]
  calc
    (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX * Goᴴ -
        oracleMmseMatrix Go sigN sigX * sigN
        = sigX * Goᴴ - oracleMmseMatrix Go sigN sigX * (Go * sigX * Goᴴ + sigN) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
    _ = 0 := by rw [hKSigY, sub_self]

private lemma oracleMmse_error_cov_eq {S : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef) :
    (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX *
        (1 - oracleMmseMatrix Go sigN sigX * Go)ᴴ +
      oracleMmseMatrix Go sigN sigX * sigN * (oracleMmseMatrix Go sigN sigX)ᴴ =
      (bayesianFim Go sigN sigX)⁻¹ := by
  have hcross := oracleMmse_cross_cov_eq_zero Go hsigN hsigX
  have hsub :
      (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX *
          (1 - oracleMmseMatrix Go sigN sigX * Go)ᴴ +
        oracleMmseMatrix Go sigN sigX * sigN * (oracleMmseMatrix Go sigN sigX)ᴴ =
        sigX - oracleMmseMatrix Go sigN sigX * Go * sigX := by
    calc
      (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX *
            (1 - oracleMmseMatrix Go sigN sigX * Go)ᴴ +
          oracleMmseMatrix Go sigN sigX * sigN * (oracleMmseMatrix Go sigN sigX)ᴴ
          = (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX *
              (1 - Goᴴ * (oracleMmseMatrix Go sigN sigX)ᴴ) +
            oracleMmseMatrix Go sigN sigX * sigN * (oracleMmseMatrix Go sigN sigX)ᴴ := by
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
              Matrix.conjTranspose_mul]
      _ = (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX -
            ((1 - oracleMmseMatrix Go sigN sigX * Go) * sigX * Goᴴ -
              oracleMmseMatrix Go sigN sigX * sigN) * (oracleMmseMatrix Go sigN sigX)ᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
      _ = sigX - oracleMmseMatrix Go sigN sigX * Go * sigX := by
            rw [hcross, Matrix.zero_mul, sub_zero, Matrix.sub_mul, Matrix.one_mul,
              Matrix.mul_assoc]
  rw [hsub, woodbury_oracleMmseMatrix_eq Go hsigN hsigX]
  have hC : IsUnit (sigX⁻¹ + Goᴴ * sigN⁻¹ * Go) := by
    rw [add_comm]
    exact bayesianFim_isUnit hsigN hsigX
  have hcap := Matrix.woodbury_capacitance_inv_eq_sub_of_isUnit hsigN.isUnit hsigX.isUnit hC
  rw [add_comm sigN _, add_comm sigX⁻¹ _] at hcap
  simpa only [bayesianFim_def, Matrix.mul_assoc] using hcap.symm

private lemma oracleResidual_joint_hasLaw {Ω : Type*} {S M : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P) :
    HasLaw (fun ω ↦ Sum.elim
        (fun p : κ × Fin M ↦ (X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)) p.1 p.2)
        (fun p : Fin S × Fin M ↦ (Go * X ω + Z ω) p.1 p.2))
      (properComplexGaussianMeasure 0 (Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹) 0 0
        (Matrix.blockDiagonal fun _ : Fin M ↦ Go * sigX * Goᴴ + sigN))) P := by
  have hX_law := hasLaw_matrix_of_iIndepFun_col hsigX.posSemidef hX_col hX_ind
  have hZ_law := hasLaw_matrix_of_iIndepFun_col hsigN.posSemidef hZ_col hZ_ind
  have hXZ_flat : IndepFun (fun ω (p : κ × Fin M) ↦ X ω p.1 p.2)
      (fun ω (p : Fin S × Fin M) ↦ Z ω p.1 p.2) P :=
    hXZ.comp (by fun_prop : Measurable fun (A : Matrix κ (Fin M) ℂ) (p : κ × Fin M) ↦ A p.1 p.2)
      (by fun_prop : Measurable fun (A : Matrix (Fin S) (Fin M) ℂ) (p : Fin S × Fin M) ↦ A p.1 p.2)
  have hJoint := hasLaw_sumElim_of_indepFun
    (posSemidef_blockDiagonal_const M hsigX.posSemidef)
    (posSemidef_blockDiagonal_const M hsigN.posSemidef) hX_law hZ_law hXZ_flat
  have hC_psd := posSemidef_fromBlocks_diag
    (posSemidef_blockDiagonal_const M hsigX.posSemidef)
    (posSemidef_blockDiagonal_const M hsigN.posSemidef)
  let T := Matrix.fromBlocks
    (Matrix.blockDiagonal fun _ : Fin M ↦ (1 - oracleMmseMatrix Go sigN sigX * Go))
    (Matrix.blockDiagonal fun _ : Fin M ↦ (-oracleMmseMatrix Go sigN sigX))
    (Matrix.blockDiagonal fun _ : Fin M ↦ Go)
    (Matrix.blockDiagonal fun _ : Fin M ↦ (1 : Matrix (Fin S) (Fin S) ℂ))
  have hAff := hJoint.affine_properComplexGaussianMeasure hC_psd T 0
  have hTmulVec (ω : Ω) :
      T *ᵥ Sum.elim (fun p : κ × Fin M ↦ X ω p.1 p.2) (fun p : Fin S × Fin M ↦ Z ω p.1 p.2) + 0 =
        Sum.elim
          (fun p : κ × Fin M ↦
            (X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)) p.1 p.2)
          (fun p : Fin S × Fin M ↦ (Go * X ω + Z ω) p.1 p.2) := by
    rw [add_zero, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, blockDiagonal_const_mulVec_mat]
    congr 1
    · ext ⟨i, m⟩
      have hid : (1 - oracleMmseMatrix Go sigN sigX * Go) * X ω +
          (-oracleMmseMatrix Go sigN sigX) * Z ω =
          X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω) := by
        simp only [oracleMmseEstimator, Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul,
          Matrix.mul_add, Matrix.mul_assoc]
        abel
      simpa using congrFun (congrFun hid i) m
    · ext ⟨s, m⟩
      simp [Matrix.one_mul]
  have hTcov :
      T * Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Fin M ↦ sigX)) 0 0
          (Matrix.blockDiagonal (fun _ : Fin M ↦ sigN)) * Tᴴ =
        Matrix.fromBlocks
          (Matrix.blockDiagonal fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹) 0 0
          (Matrix.blockDiagonal fun _ : Fin M ↦ Go * sigX * Goᴴ + sigN) := by
    have hcross := oracleMmse_cross_cov_eq_zero Go hsigN hsigX
    have herr := oracleMmse_error_cov_eq Go hsigN hsigX
    have hcross_adj : Go * sigX * (1 - oracleMmseMatrix Go sigN sigX * Go)ᴴ -
        sigN * (oracleMmseMatrix Go sigN sigX)ᴴ = 0 := by
      have h0 := congrArg Matrix.conjTranspose hcross
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hsigX.isHermitian.eq,
        hsigN.isHermitian.eq, Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at h0
      exact h0
    simp only [T, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, add_zero, zero_add,
      blockDiagonal_const_conjTranspose,
      blockDiagonal_const_mul, blockDiagonal_const_add]
    congr 1
    · congr 1
      funext _
      simpa [Matrix.neg_mul, Matrix.conjTranspose_neg, Matrix.mul_neg] using herr
    · rw [show (1 - oracleMmseMatrix Go sigN sigX * Go) * sigX * Goᴴ +
          (-oracleMmseMatrix Go sigN sigX) * sigN * 1ᴴ = 0 by
        simpa [Matrix.neg_mul, Matrix.conjTranspose_one, Matrix.mul_one, ← sub_eq_add_neg] using
          hcross]
      ext ⟨i, m₁⟩ ⟨s, m₂⟩; simp [Matrix.blockDiagonal_apply]
    · rw [show Go * sigX * (1 - oracleMmseMatrix Go sigN sigX * Go)ᴴ +
          1 * sigN * (-oracleMmseMatrix Go sigN sigX)ᴴ = 0 by
        simpa [Matrix.one_mul, Matrix.conjTranspose_neg, Matrix.mul_neg, ← sub_eq_add_neg] using
          hcross_adj]
      ext ⟨s, m₁⟩ ⟨i, m₂⟩; simp [Matrix.blockDiagonal_apply]
    · simp [Matrix.conjTranspose_one]
  simpa only [hTmulVec, hTcov, Matrix.mulVec_zero, add_zero] using hAff

private lemma oracleError_hasLaw {Ω : Type*} {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P) :
    HasLaw (fun ω (p : κ × Fin M) ↦
        (X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)) p.1 p.2)
      (properComplexGaussianMeasure 0
        (Matrix.blockDiagonal fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹)) P := by
  have hJoint := oracleResidual_joint_hasLaw Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ
  have hC_psd := posSemidef_fromBlocks_diag
    (posSemidef_blockDiagonal_const M (bayesianFim_posDef (Go := Go) hsigN hsigX).inv.posSemidef)
    (posSemidef_blockDiagonal_const M (observedCov_posDef (Go := Go) hsigN hsigX).posSemidef)
  have hsub : (Matrix.fromBlocks
      (Matrix.blockDiagonal fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹) 0 0
      (Matrix.blockDiagonal fun _ : Fin M ↦ Go * sigX * Goᴴ + sigN)).submatrix
      Sum.inl Sum.inl =
      Matrix.blockDiagonal fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹ := by
    ext p q; simp
  simpa [hsub] using hJoint.comp_properComplexGaussianMeasure hC_psd Sum.inl

private lemma oracleMmseEstimator_memLp {Ω : Type*} {S M : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P) :
    MemLp (fun ω ↦ oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)) 2 P := by
  have hJoint := oracleResidual_joint_hasLaw Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ
  have hC_psd := posSemidef_fromBlocks_diag
    (posSemidef_blockDiagonal_const M (bayesianFim_posDef (Go := Go) hsigN hsigX).inv.posSemidef)
    (posSemidef_blockDiagonal_const M (observedCov_posDef (Go := Go) hsigN hsigX).posSemidef)
  have hsub : (Matrix.fromBlocks
      (Matrix.blockDiagonal fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹) 0 0
      (Matrix.blockDiagonal fun _ : Fin M ↦ Go * sigX * Goᴴ + sigN)).submatrix
      Sum.inr Sum.inr =
      Matrix.blockDiagonal fun _ : Fin M ↦ Go * sigX * Goᴴ + sigN := by
    ext p q; simp
  have hY_law : HasLaw (fun ω (p : Fin S × Fin M) ↦ (Go * X ω + Z ω) p.1 p.2)
      (properComplexGaussianMeasure 0
        (Matrix.blockDiagonal fun _ : Fin M ↦ Go * sigX * Goᴴ + sigN)) P := by
    simpa [hsub] using hJoint.comp_properComplexGaussianMeasure hC_psd Sum.inr
  let linK : (Fin S × Fin M → ℂ) →L[ℝ] Matrix κ (Fin M) ℂ :=
    { toFun := fun f ↦ oracleMmseEstimator Go sigN sigX (Matrix.of fun s m ↦ f (s, m))
      map_add' := fun f g ↦ by
        simp only [oracleMmseEstimator_def, Matrix.mul_assoc]
        have hof : Matrix.of (fun s m ↦ (f + g) (s, m)) =
            Matrix.of (fun s m ↦ f (s, m)) + Matrix.of (fun s m ↦ g (s, m)) := rfl
        rw [hof, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add]
      map_smul' := fun c f ↦ by
        simp only [oracleMmseEstimator_def, Matrix.mul_assoc, RingHom.id_apply]
        have hof : Matrix.of (fun s m ↦ (c • f) (s, m)) =
            c • Matrix.of (fun s m ↦ f (s, m)) := rfl
        rw [hof, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
      cont := continuous_matrix fun i m ↦ by
        simp only [oracleMmseEstimator_def, Matrix.mul_apply, Matrix.of_apply]; fun_prop }
  exact hY_law.hasGaussianLaw.memLp_two.continuousLinearMap_comp linK

/-- Independence of the Oracle-MMSE estimation error `X - X̂^{O-MMSE}` and the observation `Y` in
the proper complex Gaussian linear model `Y = G_O X + Z`. -/
theorem indepFun_oracleError_obs {Ω : Type*} {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P) :
    IndepFun (fun ω ↦ X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω))
      (fun ω ↦ Go * X ω + Z ω) P := by
  have hJoint := oracleResidual_joint_hasLaw Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ
  have hind_blocks := indepFun_blocks_properComplexGaussian
    (posSemidef_blockDiagonal_const M (bayesianFim_posDef (Go := Go) hsigN hsigX).inv.posSemidef)
    (posSemidef_blockDiagonal_const M (observedCov_posDef (Go := Go) hsigN hsigX).posSemidef)
  have hind_flat := indepFun_comp_of_hasLaw hJoint (by fun_prop) (by fun_prop) hind_blocks
  have hof₁ : Measurable (fun (f : κ × Fin M → ℂ) ↦ Matrix.of fun i m ↦ f (i, m)) := by fun_prop
  have hof₂ : Measurable (fun (f : Fin S × Fin M → ℂ) ↦ Matrix.of fun s m ↦ f (s, m)) := by
    fun_prop
  exact hind_flat.comp hof₁ hof₂

/-- Exact Bayesian MSE of the Oracle-MMSE estimator (`equ-51` equality):
`𝔼[‖X - X̂^{O-MMSE}(Y)‖_F^2] = M * Re(Tr(J⁻¹))`. -/
theorem oracleMmse_mse_eq {Ω : Type*} {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P) :
    ∫ ω, ‖X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)‖ ^ 2 ∂P =
      (M : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re := by
  let E := fun ω ↦ X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)
  let sigE := Matrix.blockDiagonal (fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹)
  have hsigE_psd := posSemidef_blockDiagonal_const M
    (bayesianFim_posDef (Go := Go) hsigN hsigX).inv.posSemidef
  have hE_law : HasLaw (fun ω p ↦ E ω p.1 p.2) (properComplexGaussianMeasure 0 sigE) P :=
    oracleError_hasLaw Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ
  have hint_entry (i : κ) (m : Fin M) : Integrable (fun ω ↦ ‖E ω i m‖ ^ 2) P := by
    have hi := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : κ × Fin M → ℂ) sigE
      (i, m)
    have hm : AEStronglyMeasurable
        (fun z : κ × Fin M → ℂ ↦ ‖z (i, m) - (0 : κ × Fin M → ℂ) (i, m)‖ ^ 2)
        (P.map fun ω p ↦ E ω p.1 p.2) :=
      (by fun_prop : Continuous fun z : κ × Fin M → ℂ ↦
        ‖z (i, m) - (0 : κ × Fin M → ℂ) (i, m)‖ ^ 2).aestronglyMeasurable
    rw [← hE_law.map_eq, integrable_map_measure hm hE_law.aemeasurable] at hi
    simpa [Function.comp_def] using hi
  have hval_entry (i : κ) (m : Fin M) :
      ∫ ω, ‖E ω i m‖ ^ 2 ∂P = ((bayesianFim Go sigN sigX)⁻¹ i i).re := by
    have hi := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : κ × Fin M → ℂ)
      hsigE_psd (i, m)
    have hm : AEStronglyMeasurable
        (fun z : κ × Fin M → ℂ ↦ ‖z (i, m) - (0 : κ × Fin M → ℂ) (i, m)‖ ^ 2)
        (P.map fun ω p ↦ E ω p.1 p.2) :=
      (by fun_prop : Continuous fun z : κ × Fin M → ℂ ↦
        ‖z (i, m) - (0 : κ × Fin M → ℂ) (i, m)‖ ^ 2).aestronglyMeasurable
    rw [← hE_law.map_eq, integral_map hE_law.aemeasurable hm] at hi
    simpa [sigE, Matrix.blockDiagonal_apply, Function.comp_def] using hi
  have hnorm (ω : Ω) : ‖E ω‖ ^ 2 = ∑ i : κ, ∑ m : Fin M, ‖E ω i m‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Complex.normSq_eq_norm_sq]
  calc
    ∫ ω, ‖E ω‖ ^ 2 ∂P = ∫ ω, ∑ i : κ, ∑ m : Fin M, ‖E ω i m‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all P hnorm)
    _ = ∑ i : κ, ∑ m : Fin M, ∫ ω, ‖E ω i m‖ ^ 2 ∂P := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦ hint_entry i m]
      refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun m _ ↦ hint_entry i m
    _ = ∑ i : κ, ∑ _m : Fin M, ((bayesianFim Go sigN sigX)⁻¹ i i).re := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ hval_entry i m
    _ = (M : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re := by
      simp [Matrix.trace, Complex.re_sum, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

/-- **Pythagorean bias–variance decomposition**: for any measurable `L²` estimator `X̂(Y)`,
`𝔼[‖X - X̂(Y)‖_F^2] = M * Re(Tr(J⁻¹)) + 𝔼[‖X̂^{O-MMSE}(Y) - X̂(Y)‖_F^2]`. -/
theorem oracleBcrb_pythagorean {Ω : Type*} {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P)
    {Xhat : Matrix (Fin S) (Fin M) ℂ → Matrix κ (Fin M) ℂ} (hXhat_meas : Measurable Xhat)
    (hXhat_L2 : MemLp (fun ω ↦ Xhat (Go * X ω + Z ω)) 2 P) :
    ∫ ω, ‖X ω - Xhat (Go * X ω + Z ω)‖ ^ 2 ∂P =
      (M : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re +
        ∫ ω, ‖oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω) -
          Xhat (Go * X ω + Z ω)‖ ^ 2 ∂P := by
  let Y := fun ω ↦ Go * X ω + Z ω
  let E := fun ω ↦ X ω - oracleMmseEstimator Go sigN sigX (Y ω)
  let D := fun ω ↦ oracleMmseEstimator Go sigN sigX (Y ω) - Xhat (Y ω)
  let sigE := Matrix.blockDiagonal (fun _ : Fin M ↦ (bayesianFim Go sigN sigX)⁻¹)
  have hE_law : HasLaw (fun ω p ↦ E ω p.1 p.2) (properComplexGaussianMeasure 0 sigE) P :=
    oracleError_hasLaw Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ
  have hE_memLp : MemLp E 2 P :=
    hE_law.hasGaussianLaw.memLp_two.continuousLinearMap_comp
      ({ toFun := fun f ↦ Matrix.of fun i m ↦ f (i, m)
         map_add' := fun _ _ ↦ by ext i m; rfl
         map_smul' := fun _ _ ↦ by ext i m; rfl
         cont := continuous_matrix fun i m ↦ continuous_apply (i, m) } :
        (κ × Fin M → ℂ) →L[ℝ] Matrix κ (Fin M) ℂ)
  have hD_memLp : MemLp D 2 P :=
    (oracleMmseEstimator_memLp Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ).sub hXhat_L2
  have hind_EY : IndepFun E Y P :=
    indepFun_oracleError_obs Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ
  have hE_mean (i : κ) (m : Fin M) : ∫ ω, E ω i m ∂P = 0 := by
    have hint_id := (IsGaussian.memLp_id
      (properComplexGaussianMeasure (0 : κ × Fin M → ℂ) sigE) 1 (by simp)).integrable le_rfl
    have hev := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (i, m) : (κ × Fin M → ℂ) →L[ℝ] ℂ) hint_id
    dsimp only [id] at hev
    rw [integral_id_properComplexGaussianMeasure] at hev
    have hcomp : ∫ ω, E ω i m ∂P =
        ∫ z : κ × Fin M → ℂ, z (i, m) ∂(P.map fun ω p ↦ E ω p.1 p.2) := by
      rw [integral_map hE_law.aemeasurable
        (Continuous.aestronglyMeasurable (continuous_apply (i, m)))]
    rw [hcomp, hE_law.map_eq]
    simpa using hev
  have hEntry_memLp (W : Ω → Matrix κ (Fin M) ℂ) (hW : MemLp W 2 P) (i : κ) (m : Fin M) :
      MemLp (fun ω ↦ W ω i m) 2 P :=
    hW.continuousLinearMap_comp
      ({ toFun := fun A : Matrix κ (Fin M) ℂ ↦ A i m
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl
         cont := (continuous_apply m).comp (continuous_apply i) } :
        Matrix κ (Fin M) ℂ →L[ℝ] ℂ)
  have hcross_term (i : κ) (m : Fin M) :
      Integrable (fun ω ↦ (E ω i m).re * (D ω i m).re + (E ω i m).im * (D ω i m).im) P ∧
      ∫ ω, ((E ω i m).re * (D ω i m).re + (E ω i m).im * (D ω i m).im) ∂P = 0 := by
    have hint_e : Integrable (fun ω ↦ E ω i m) P :=
      (hEntry_memLp E hE_memLp i m).integrable one_le_two
    have hEre_mean : ∫ ω, (E ω i m).re ∂P = 0 := by
      calc
        ∫ ω, (E ω i m).re ∂P = ∫ ω, Complex.reCLM (E ω i m) ∂P := rfl
        _ = Complex.reCLM (∫ ω, E ω i m ∂P) := Complex.reCLM.integral_comp_comm hint_e
        _ = 0 := by rw [hE_mean i m]; simp
    have hEim_mean : ∫ ω, (E ω i m).im ∂P = 0 := by
      calc
        ∫ ω, (E ω i m).im ∂P = ∫ ω, Complex.imCLM (E ω i m) ∂P := rfl
        _ = Complex.imCLM (∫ ω, E ω i m ∂P) := Complex.imCLM.integral_comp_comm hint_e
        _ = 0 := by rw [hE_mean i m]; simp
    have hEre_L2 : MemLp (fun ω ↦ (E ω i m).re) 2 P :=
      (hEntry_memLp E hE_memLp i m).continuousLinearMap_comp Complex.reCLM
    have hEim_L2 : MemLp (fun ω ↦ (E ω i m).im) 2 P :=
      (hEntry_memLp E hE_memLp i m).continuousLinearMap_comp Complex.imCLM
    have hDre_L2 : MemLp (fun ω ↦ (D ω i m).re) 2 P :=
      (hEntry_memLp D hD_memLp i m).continuousLinearMap_comp Complex.reCLM
    have hDim_L2 : MemLp (fun ω ↦ (D ω i m).im) 2 P :=
      (hEntry_memLp D hD_memLp i m).continuousLinearMap_comp Complex.imCLM
    have hAE : Measurable (fun A : Matrix κ (Fin M) ℂ ↦ A i m) :=
      (measurable_pi_apply m).comp (measurable_pi_apply i)
    have hDY_meas : Measurable (fun y : Matrix (Fin S) (Fin M) ℂ ↦
        oracleMmseEstimator Go sigN sigX y i m - Xhat y i m) := by
      have h1 : Measurable (fun y : Matrix (Fin S) (Fin M) ℂ ↦
          oracleMmseEstimator Go sigN sigX y i m) := by
        simp only [oracleMmseEstimator_def, Matrix.mul_apply]
        exact Finset.measurable_sum _ fun s _ ↦
          measurable_const.mul ((measurable_pi_apply m).comp (measurable_pi_apply s))
      exact h1.sub (hAE.comp hXhat_meas)
    have hIndRe : IndepFun (fun ω ↦ (E ω i m).re) (fun ω ↦ (D ω i m).re) P :=
      hind_EY.comp (Complex.continuous_re.measurable.comp hAE)
        (Complex.continuous_re.measurable.comp hDY_meas)
    have hIndIm : IndepFun (fun ω ↦ (E ω i m).im) (fun ω ↦ (D ω i m).im) P :=
      hind_EY.comp (Complex.continuous_im.measurable.comp hAE)
        (Complex.continuous_im.measurable.comp hDY_meas)
    have hIntRe : Integrable (fun ω ↦ (E ω i m).re * (D ω i m).re) P :=
      hEre_L2.integrable_mul hDre_L2
    have hIntIm : Integrable (fun ω ↦ (E ω i m).im * (D ω i m).im) P :=
      hEim_L2.integrable_mul hDim_L2
    refine ⟨hIntRe.add hIntIm, ?_⟩
    rw [integral_add hIntRe hIntIm,
      hIndRe.integral_fun_mul_eq_mul_integral hEre_L2.aestronglyMeasurable
        hDre_L2.aestronglyMeasurable,
      hIndIm.integral_fun_mul_eq_mul_integral hEim_L2.aestronglyMeasurable
        hDim_L2.aestronglyMeasurable,
      hEre_mean, hEim_mean, zero_mul, zero_mul, add_zero]
  have hpt (ω : Ω) :
      ‖X ω - Xhat (Y ω)‖ ^ 2 = (‖E ω‖ ^ 2 + ‖D ω‖ ^ 2) + 2 * ∑ i : κ, ∑ m : Fin M,
        ((E ω i m).re * (D ω i m).re + (E ω i m).im * (D ω i m).im) := by
    have hsplit : X ω - Xhat (Y ω) = E ω + D ω := by simp [E, D]
    rw [hsplit, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
    have hre : (⟪E ω, D ω⟫_ℂ).re = ∑ i : κ, ∑ m : Fin M,
        ((E ω i m).re * (D ω i m).re + (E ω i m).im * (D ω i m).im) := by
      rw [Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Complex.mul_re]
    rw [hre]; ring
  have hcross_int : Integrable (fun ω ↦ 2 * ∑ i : κ, ∑ m : Fin M,
      ((E ω i m).re * (D ω i m).re + (E ω i m).im * (D ω i m).im)) P :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun m _ ↦
      (hcross_term i m).1).const_mul 2
  have hcross_zero : ∫ ω, 2 * ∑ i : κ, ∑ m : Fin M,
      ((E ω i m).re * (D ω i m).re + (E ω i m).im * (D ω i m).im) ∂P = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun m _ ↦ (hcross_term i m).1]
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [integral_finsetSum _ fun m _ ↦ (hcross_term i m).1]
    exact Finset.sum_eq_zero fun m _ ↦ (hcross_term i m).2
  have hED_int : Integrable (fun ω ↦ ‖E ω‖ ^ 2 + ‖D ω‖ ^ 2) P :=
    (hE_memLp.integrable_norm_pow two_ne_zero).add (hD_memLp.integrable_norm_pow two_ne_zero)
  rw [integral_congr_ae (ae_of_all P hpt), integral_add hED_int hcross_int,
    integral_add (hE_memLp.integrable_norm_pow two_ne_zero)
      (hD_memLp.integrable_norm_pow two_ne_zero),
    hcross_zero, add_zero, oracleMmse_mse_eq Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ]

/-- **Oracle Bayesian Cramér–Rao bound (`equ-51`)**: for every measurable `L²` estimator `X̂(Y)`,
`M * Re(Tr(J⁻¹)) ≤ 𝔼[‖X - X̂(Y)‖_F^2]`. -/
theorem oracleBcrb_le_mse {Ω : Type*} {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P)
    {Xhat : Matrix (Fin S) (Fin M) ℂ → Matrix κ (Fin M) ℂ} (hXhat_meas : Measurable Xhat)
    (hXhat_L2 : MemLp (fun ω ↦ Xhat (Go * X ω + Z ω)) 2 P) :
    (M : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re ≤
      ∫ ω, ‖X ω - Xhat (Go * X ω + Z ω)‖ ^ 2 ∂P := by
  rw [oracleBcrb_pythagorean Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ hXhat_meas hXhat_L2]
  linarith [integral_nonneg (μ := P) fun ω ↦
    sq_nonneg ‖oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω) - Xhat (Go * X ω + Z ω)‖]

/-- **Almost-everywhere uniqueness of Oracle-MMSE**: a measurable `L²` estimator `X̂(Y)` achieves
the Oracle-BCRB `M * Re(Tr(J⁻¹))` iff `X̂(Y) = X̂^{O-MMSE}(Y)` almost surely. -/
theorem oracleBcrb_eq_iff {Ω : Type*} {S M : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Go : Matrix (Fin S) κ ℂ) {sigN : Matrix (Fin S) (Fin S) ℂ} {sigX : Matrix κ κ ℂ}
    (hsigN : sigN.PosDef) (hsigX : sigX.PosDef)
    {X : Ω → Matrix κ (Fin M) ℂ} {Z : Ω → Matrix (Fin S) (Fin M) ℂ}
    (hX_col : ∀ m : Fin M, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P)
    (hX_ind : iIndepFun (fun (m : Fin M) ω i ↦ X ω i m) P)
    (hZ_col : ∀ m : Fin M, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P)
    (hZ_ind : iIndepFun (fun (m : Fin M) ω s ↦ Z ω s m) P)
    (hXZ : IndepFun X Z P)
    {Xhat : Matrix (Fin S) (Fin M) ℂ → Matrix κ (Fin M) ℂ} (hXhat_meas : Measurable Xhat)
    (hXhat_L2 : MemLp (fun ω ↦ Xhat (Go * X ω + Z ω)) 2 P) :
    ∫ ω, ‖X ω - Xhat (Go * X ω + Z ω)‖ ^ 2 ∂P =
        (M : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re ↔
      (fun ω ↦ Xhat (Go * X ω + Z ω)) =ᵐ[P]
        (fun ω ↦ oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)) := by
  let D := fun ω ↦ oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω) - Xhat (Go * X ω + Z ω)
  have hD_memLp : MemLp D 2 P :=
    (oracleMmseEstimator_memLp Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ).sub hXhat_L2
  rw [oracleBcrb_pythagorean Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ hXhat_meas hXhat_L2,
    add_eq_left, integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun ω ↦ sq_nonneg ‖D ω‖)
      (hD_memLp.integrable_norm_pow two_ne_zero)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm
  · filter_upwards [h] with ω hω
    simp [D, hω]

end OracleBcrbProof

/-! ### Section 3: Non-Vacuity Witness -/

section Nonvacuity

/-- Non-vacuity witness for the Sec. 5.1 O-BCRB framework on `S = 2`, `K = 1`, `M = 2`. -/
theorem oracleBcrb_nonvacuity :
    ∃ (Go : Matrix (Fin 2) (Fin 1) ℂ) (sigN : Matrix (Fin 2) (Fin 2) ℂ)
      (sigX : Matrix (Fin 1) (Fin 1) ℂ),
      sigN.PosDef ∧ sigX.PosDef ∧ (bayesianFim Go sigN sigX).PosDef ∧
      IsUnit (bayesianFim Go sigN sigX) ∧
      oracleMmseMatrix Go sigN sigX = sigX * Goᴴ * (Go * sigX * Goᴴ + sigN)⁻¹ ∧
      (2 : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re = 2 / 3 ∧
      0 < (2 : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : Ω → Matrix (Fin 1) (Fin 2) ℂ) (Z : Ω → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ m : Fin 2, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P) ∧
        iIndepFun (fun (m : Fin 2) ω i ↦ X ω i m) P ∧
        (∀ m : Fin 2, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P) ∧
        iIndepFun (fun (m : Fin 2) ω s ↦ Z ω s m) P ∧
        IndepFun X Z P ∧
        ∫ ω, ‖X ω - oracleMmseEstimator Go sigN sigX (Go * X ω + Z ω)‖ ^ 2 ∂P = 2 / 3 := by
  let Go : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  let sigN : Matrix (Fin 2) (Fin 2) ℂ := 1
  let sigX : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hsigN : sigN.PosDef := Matrix.PosDef.one
  have hsigX : sigX.PosDef := Matrix.PosDef.one
  have hJ : bayesianFim Go sigN sigX = Matrix.of ![![(3 : ℂ)]] := by
    rw [bayesianFim_def]; ext i j; fin_cases i; fin_cases j
    simp [Go, sigN, sigX, Matrix.mul_apply]; norm_num
  have hJinv : (bayesianFim Go sigN sigX)⁻¹ = Matrix.of ![![(1 / 3 : ℂ)]] := by
    rw [hJ]; apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have htr : (2 : ℝ) * ((bayesianFim Go sigN sigX)⁻¹).trace.re = 2 / 3 := by
    rw [hJinv]; simp [Matrix.trace]; norm_num
  let μX := properComplexGaussianMeasure (0 : Fin 1 × Fin 2 → ℂ)
    (Matrix.blockDiagonal fun _ : Fin 2 ↦ sigX)
  let μZ := properComplexGaussianMeasure (0 : Fin 2 × Fin 2 → ℂ)
    (Matrix.blockDiagonal fun _ : Fin 2 ↦ sigN)
  let Ω := (Fin 1 × Fin 2 → ℂ) × (Fin 2 × Fin 2 → ℂ)
  let P : Measure Ω := μX.prod μZ
  let X : Ω → Matrix (Fin 1) (Fin 2) ℂ := fun ω ↦ Matrix.of fun i m ↦ ω.1 (i, m)
  let Z : Ω → Matrix (Fin 2) (Fin 2) ℂ := fun ω ↦ Matrix.of fun s m ↦ ω.2 (s, m)
  have hfst : HasLaw (Prod.fst : Ω → Fin 1 × Fin 2 → ℂ) μX P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hsnd : HasLaw (Prod.snd : Ω → Fin 2 × Fin 2 → ℂ) μZ P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hX_col : ∀ m : Fin 2, HasLaw (fun ω i ↦ X ω i m) (properComplexGaussianMeasure 0 sigX) P :=
    fun m ↦ by
      have hsub : (Matrix.blockDiagonal fun _ : Fin 2 ↦ sigX).submatrix (·, m) (·, m) = sigX := by
        ext i j; simp [Matrix.blockDiagonal_apply]
      have hlaw := ((HasLaw.id (μ := μX)).comp_properComplexGaussianMeasure
        (posSemidef_blockDiagonal_const 2 hsigX.posSemidef) (fun i ↦ (i, m))).comp hfst
      rw [show ((0 : Fin 1 × Fin 2 → ℂ) ∘ fun i ↦ (i, m)) = 0 from rfl, hsub] at hlaw
      exact hlaw
  have hZ_col : ∀ m : Fin 2, HasLaw (fun ω s ↦ Z ω s m) (properComplexGaussianMeasure 0 sigN) P :=
    fun m ↦ by
      have hsub : (Matrix.blockDiagonal fun _ : Fin 2 ↦ sigN).submatrix (·, m) (·, m) = sigN := by
        ext i j; simp [Matrix.blockDiagonal_apply]
      have hlaw := ((HasLaw.id (μ := μZ)).comp_properComplexGaussianMeasure
        (posSemidef_blockDiagonal_const 2 hsigN.posSemidef) (fun s ↦ (s, m))).comp hsnd
      rw [show ((0 : Fin 2 × Fin 2 → ℂ) ∘ fun s ↦ (s, m)) = 0 from rfl, hsub] at hlaw
      exact hlaw
  have hX_ind : iIndepFun (fun (m : Fin 2) ω i ↦ X ω i m) P :=
    iIndepFun_comp_of_hasLaw hfst (fun m ↦ by fun_prop)
      (iIndepFun_cols_blockDiagonal 2 hsigX.posSemidef)
  have hZ_ind : iIndepFun (fun (m : Fin 2) ω s ↦ Z ω s m) P :=
    iIndepFun_comp_of_hasLaw hsnd (fun m ↦ by fun_prop)
      (iIndepFun_cols_blockDiagonal 2 hsigN.posSemidef)
  have hXZ : IndepFun X Z P :=
    ((indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id).comp
      (by fun_prop : Measurable fun z : Fin 1 × Fin 2 → ℂ ↦ Matrix.of fun i m ↦ z (i, m))
      (by fun_prop : Measurable fun z : Fin 2 × Fin 2 → ℂ ↦ Matrix.of fun s m ↦ z (s, m))
  refine ⟨Go, sigN, sigX, hsigN, hsigX, bayesianFim_posDef hsigN hsigX,
    bayesianFim_isUnit hsigN hsigX, woodbury_oracleMmseMatrix_eq Go hsigN hsigX, htr,
    by linarith, Ω, inferInstance, P, inferInstance, X, Z, hX_col, hX_ind, hZ_col, hZ_ind, hXZ,
    ?_⟩
  rw [oracleMmse_mse_eq Go hsigN hsigX hX_col hX_ind hZ_col hZ_ind hXZ]
  simpa using htr

end Nonvacuity

end

end Papers.arxiv_2405_11883
