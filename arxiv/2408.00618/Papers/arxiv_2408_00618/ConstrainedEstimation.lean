module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Kowal, "Facilitating
   heterogeneous effect estimation via statistically efficient categorical modifiers",
   arXiv:2408.00618 (v1), https://arxiv.org/abs/2408.00618, DOI:
   https://doi.org/10.1080/01621459.2026.2635078. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.LinearModel.FrischWaughLovell
public import Mathlib.Data.Sigma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2408_00618.Identification
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Distributions.Gaussian.Affine
/-!
# QR Nullspace Reparametrization, Constrained OLS Inference, and Intercept Invariance
Section 2.2, Appendix A QR/FWL constrained estimation, and Theorem 1 of Daniel R. Kowal,
*Facilitating heterogeneous effect estimation via statistically efficient categorical modifiers*
(`arXiv:2408.00618v1`), formalized under standard Lean axioms.
## Main declarations
- `IsNullspaceBasis`, `IsQrConstraintDecomp`, `isQrConstraintDecomp_fin_two_witness`,
  `nullspaceBasisMatrix`, `IsConstrainedIdentifiable`, `constrainedOlsEstimate`,
  `constrainedOlsCovFactor`, `constrainedOlsSE`, `penalizedObjective`,
  `constrainedOlsEstimatorMatrix_mulVec_of_ker`,
  `hasLaw_constrainedOlsEstimate_multivariateGaussian`, `integral_constrainedOlsEstimate`,
  `cov_constrainedOlsEstimate`, `constrainedOlsEstimate_twoBlock_orthog_inl`,
  `constrainedOlsSE_twoBlock_orthog_inl_le`, `constrainedOlsEstimate_threeBlock_partialOrthog_inl`,
  `thm_intercept_variational`, `constrainedOlsSE_threeBlock_partialOrthog_inl_le`,
  `thm_intercept_constrainedOls`, `thm_intercept_nonvacuity_witness`,
  `thm_intercept_partialE_witness`.
## Source correspondence (`main.tex`, `arXiv:2408.00618v1`)
- `\label{sec-est}`, `\label{est-pen}`, `\label{pen-abc}`, `\label{sec-a-proofs}`,
  `\label{thm-resid}`, `\label{cond-a}`, `\label{cond-q-a}`, `\label{rv}`, `\label{thm-intercept}`.
## Formalization notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2408_00618
open ProbabilityTheory
open Real (sqrt_le_sqrt)
open scoped Matrix
open Matrix (fromCols fromBlocks fromRows mulVec_mulVec zero_mulVec one_mulVec mulVec_zero
  fromBlocks_mulVec fromBlocks_multiply fromBlocks_transpose fromCols_mul_fromRows
  transpose_fromCols fromRows_mul_fromCols fromCols_mulVec_sumElim nonsing_inv_mul
  mul_nonsing_inv transpose_mul transpose_one transpose_transpose transpose_nonsing_inv
  fromBlocks_toBlocks)
private lemma eq_of_mulVec_eq {m n : Type*} [Fintype n] {A B : Matrix m n ℝ} (h : ∀ v : n → ℝ, A *ᵥ
    v = B *ᵥ v) : A = B := by
  classical ext i j; simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i
private lemma sum_sq_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∑ i, u i ^ 2) = 0 ↔ u = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (u i)]; simp [funext_iff]
section NullspacePredicates
variable {M Θ Δ : Type*} [Fintype Θ] [Fintype Δ]
/-- Matrix `Q : Matrix Θ Δ ℝ` is an injective basis for the nullspace of `A : Matrix M Θ ℝ`. -/
def IsNullspaceBasis (A : Matrix M Θ ℝ) (Q : Matrix Θ Δ ℝ) : Prop := Function.Injective Q.mulVec ∧
    A * Q = 0 ∧ ∀ θ : Θ → ℝ, A *ᵥ θ = 0 ↔ ∃ θ_Q : Δ → ℝ, Q *ᵥ θ_Q = θ
lemma isNullspaceBasis_def (A : Matrix M Θ ℝ) (Q : Matrix Θ Δ ℝ) : IsNullspaceBasis A Q =
    (Function.Injective Q.mulVec ∧ A * Q = 0 ∧ ∀ θ, A *ᵥ θ = 0 ↔ ∃ θ_Q, Q *ᵥ θ_Q = θ) := rfl
@[simp, grind =] lemma isNullspaceBasis_iff (A : Matrix M Θ ℝ) (Q : Matrix Θ Δ ℝ) :
    IsNullspaceBasis A Q ↔ Function.Injective Q.mulVec ∧ A * Q = 0 ∧ ∀ θ, A *ᵥ θ = 0 ↔ ∃ θ_Q, Q *ᵥ
    θ_Q = θ := Iff.rfl
/-- Every reparametrized vector `Q *ᵥ θ_Q` satisfies `A *ᵥ (Q *ᵥ θ_Q) = 0`. -/
theorem IsNullspaceBasis.mulVec_mulVec_eq_zero {A : Matrix M Θ ℝ} {Q : Matrix Θ Δ ℝ}
    (hQ : IsNullspaceBasis A Q) (θ_Q : Δ → ℝ) : A *ᵥ (Q *ᵥ θ_Q) = 0 := by
  rw [mulVec_mulVec, hQ.2.1, zero_mulVec]
variable [DecidableEq Δ]
/-- Orthonormal nullspace basis predicate `IsNullspaceBasis A Q ∧ Qᵀ * Q = 1`. -/
def IsOrthonormalNullspaceBasis (A : Matrix M Θ ℝ) (Q : Matrix Θ Δ ℝ) : Prop := IsNullspaceBasis A
    Q ∧ Qᵀ * Q = 1
lemma isOrthonormalNullspaceBasis_def (A : Matrix M Θ ℝ) (Q : Matrix Θ Δ ℝ) :
    IsOrthonormalNullspaceBasis A Q = (IsNullspaceBasis A Q ∧ Qᵀ * Q = 1) := rfl
@[simp, grind =] lemma isOrthonormalNullspaceBasis_iff (A : Matrix M Θ ℝ) (Q : Matrix Θ Δ ℝ) :
    IsOrthonormalNullspaceBasis A Q ↔ IsNullspaceBasis A Q ∧ Qᵀ * Q = 1 := Iff.rfl
/-- Underlying `IsNullspaceBasis` extracted from `IsOrthonormalNullspaceBasis A Q`. -/
theorem IsOrthonormalNullspaceBasis.isNullspaceBasis {A : Matrix M Θ ℝ} {Q : Matrix Θ Δ ℝ} (hQ :
    IsOrthonormalNullspaceBasis A Q) : IsNullspaceBasis A Q := hQ.1
private lemma isOrthonormalNullspaceBasis_of_orthog {A : Matrix M Θ ℝ} {Q : Matrix Θ Δ ℝ} (hQTQ :
    Qᵀ * Q = 1) (hAQ : A * Q = 0) (hspan : ∀ θ : Θ → ℝ, A *ᵥ θ = 0 → ∃ u, Q *ᵥ u = θ) :
    IsOrthonormalNullspaceBasis A Q := by
  refine ⟨⟨fun u v huv ↦ ?_, hAQ, fun θ ↦ ⟨hspan θ, fun ⟨u, h⟩ ↦ ?_⟩⟩, hQTQ⟩
  · calc u = (Qᵀ * Q) *ᵥ u := by rw [hQTQ, one_mulVec]
      _ = v := by rw [← mulVec_mulVec, huv, mulVec_mulVec, hQTQ, one_mulVec]
  · rw [← h, mulVec_mulVec, hAQ, zero_mulVec]
variable [Fintype M] [DecidableEq M] [DecidableEq Θ]
/-- Partitioned QR decomposition `Aᵀ = [Q₁  Q_pi] * [R₁; 0]` with orthogonal `[Q₁  Q_pi]` and
upper-triangular invertible `R₁`. -/
def IsQrConstraintDecomp [LT M] (A : Matrix M Θ ℝ) (Q₁ : Matrix Θ M ℝ) (Q_pi : Matrix Θ Δ ℝ)
    (R₁ : Matrix M M ℝ) : Prop :=
  Matrix.transpose A = fromCols Q₁ Q_pi * fromRows R₁ 0 ∧
    (fromCols Q₁ Q_pi)ᵀ * fromCols Q₁ Q_pi = 1 ∧
    fromCols Q₁ Q_pi * (fromCols Q₁ Q_pi)ᵀ = 1 ∧
    (∀ i j : M, j < i → R₁ i j = 0) ∧
    IsUnit R₁.det
@[simp, grind =] lemma isQrConstraintDecomp_iff [LT M] (A : Matrix M Θ ℝ) (Q₁ : Matrix Θ M ℝ)
    (Q_pi : Matrix Θ Δ ℝ) (R₁ : Matrix M M ℝ) :
    IsQrConstraintDecomp A Q₁ Q_pi R₁ ↔
      Matrix.transpose A = fromCols Q₁ Q_pi * fromRows R₁ 0 ∧
      (fromCols Q₁ Q_pi)ᵀ * fromCols Q₁ Q_pi = 1 ∧
      fromCols Q₁ Q_pi * (fromCols Q₁ Q_pi)ᵀ = 1 ∧
      (∀ i j : M, j < i → R₁ i j = 0) ∧
      IsUnit R₁.det := Iff.rfl
/-- In any `IsQrConstraintDecomp A Q₁ Q_pi R₁`, `Q_pi` is an orthonormal nullspace basis of `A`. -/
theorem IsQrConstraintDecomp.isOrthonormalNullspaceBasis [LT M] {A : Matrix M Θ ℝ}
    {Q₁ : Matrix Θ M ℝ} {Q_pi : Matrix Θ Δ ℝ} {R₁ : Matrix M M ℝ}
    (hQR : IsQrConstraintDecomp A Q₁ Q_pi R₁) : IsOrthonormalNullspaceBasis A Q_pi := by
  rcases hQR with ⟨hAT, hQTQ, hQQT, _, hR₁⟩
  rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero] at hAT
  have hA : A = R₁ᵀ * Q₁ᵀ := by rw [← transpose_transpose A, hAT, transpose_mul]
  rw [transpose_fromCols, fromRows_mul_fromCols, ← Matrix.fromBlocks_one] at hQTQ
  have hQ₁_Qpi : Q₁ᵀ * Q_pi = 0 := by ext m d; simpa using congrArg (· (.inl m) (.inr d)) hQTQ
  have hQpi_Qpi : Q_piᵀ * Q_pi = 1 := by ext i j; simpa using congrArg (· (.inr i) (.inr j)) hQTQ
  refine isOrthonormalNullspaceBasis_of_orthog hQpi_Qpi (by rw [hA, Matrix.mul_assoc, hQ₁_Qpi,
    Matrix.mul_zero]) fun θ hθ ↦ ⟨Q_piᵀ *ᵥ θ, ?_⟩
  rw [transpose_fromCols, fromCols_mul_fromRows] at hQQT
  have hQ₁Tθ : Q₁ᵀ *ᵥ θ = 0 := by
    rw [hA, ← mulVec_mulVec] at hθ; have hinv := congrArg (R₁ᵀ)⁻¹.mulVec hθ
    rwa [mulVec_mulVec, nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), one_mulVec, mulVec_zero]
      at hinv
  calc Q_pi *ᵥ (Q_piᵀ *ᵥ θ) = (Q₁ * Q₁ᵀ + Q_pi * Q_piᵀ) *ᵥ θ := by
        rw [Matrix.add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hQ₁Tθ, mulVec_zero, zero_add]
    _ = θ := by rw [hQQT, one_mulVec]
end NullspacePredicates
/-- Non-vacuity witness for `IsQrConstraintDecomp` with `Fin 2 → Fin 3` constraints and
non-diagonal upper-triangular `R₁` (`R₁ 0 1 ≠ 0`). -/
theorem isQrConstraintDecomp_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (Q₁ : Matrix (Fin 3) (Fin 2) ℝ)
      (Q_pi : Matrix (Fin 3) (Fin 1) ℝ) (R₁ : Matrix (Fin 2) (Fin 2) ℝ),
      IsQrConstraintDecomp A Q₁ Q_pi R₁ ∧ R₁ 0 1 ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := ![![3, 4, 0], ![3, 4, 1]]
  let Q₁ : Matrix (Fin 3) (Fin 2) ℝ := ![![3 / 5, 0], ![4 / 5, 0], ![0, 1]]
  let Q_pi : Matrix (Fin 3) (Fin 1) ℝ := ![![-(4 / 5)], ![3 / 5], ![0]]
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![5, 5], ![0, 1]]
  refine ⟨A, Q₁, Q_pi, R₁, ⟨?_, ?_, ?_, ?_, ?_⟩, by norm_num [R₁]⟩
  · rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
    ext i j; rw [Matrix.transpose_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [A, Q₁, R₁]
  · ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Q₁, Q_pi, fromCols, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₁, Q_pi, Matrix.mul_apply, fromCols, Function.swap] <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [R₁]
  · rw [Matrix.det_fin_two]; norm_num [R₁]
private lemma isOrthonormalNullspaceBasis_of_kerBasis {M Θ Δ : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype Δ] [DecidableEq Δ] (A : Matrix M Θ ℝ) (b : OrthonormalBasis Δ ℝ (LinearMap.ker
    A.toEuclideanLin)) : IsOrthonormalNullspaceBasis A (Matrix.of fun j d ↦ (b d).1.ofLp j) := by
  set Q : Matrix Θ Δ ℝ := Matrix.of fun j d ↦ (b d).1.ofLp j
  have hQTQ : Qᵀ * Q = 1 := Matrix.ext fun d₁ d₂ ↦ by
    have horth := orthonormal_iff_ite.mp b.orthonormal d₁ d₂
    rw [Submodule.coe_inner, PiLp.inner_apply, ← Matrix.one_apply (α := ℝ)] at horth
    rw [← horth, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Q, mul_comm]
  have hAQ : A * Q = 0 := Matrix.ext fun m d ↦ by
    have hker : A *ᵥ (b d).1.ofLp = 0 := by
      simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_zero] using congrArg
        WithLp.ofLp (b d).2
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Pi.zero_apply,
      Matrix.zero_apply] using congrFun hker m
  refine isOrthonormalNullspaceBasis_of_orthog hQTQ hAQ fun θ hθ ↦ ?_
  let w : LinearMap.ker A.toEuclideanLin := ⟨WithLp.toLp 2 θ, by
    rw [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hθ, WithLp.toLp_zero]⟩
  refine ⟨fun d ↦ (b.repr w).ofLp d, ?_⟩
  have hsum := congrArg (Submodule.subtype _) (b.sum_repr w); rw [map_sum] at hsum; ext j
  have hj : (WithLp.ofLp (∑ d : Δ, (b.repr w).ofLp d • (b d).1)) j = θ j := congrFun (congrArg
    WithLp.ofLp hsum) j
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  simpa only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, mul_comm] using hj
section CanonicalNullspaceBasis
variable {M Θ : Type*} [Fintype Θ] [DecidableEq Θ] (A : Matrix M Θ ℝ)
/-- Euclidean dimension of the nullspace `{θ : Θ → ℝ | A *ᵥ θ = 0}` of `A : Matrix M Θ ℝ`. -/
noncomputable def nullspaceDim : ℕ := Module.finrank ℝ (LinearMap.ker A.toEuclideanLin)
/-- Constructive orthonormal nullspace basis matrix `Matrix Θ (Fin (nullspaceDim A)) ℝ`. -/
noncomputable def nullspaceBasisMatrix : Matrix Θ (Fin (nullspaceDim A)) ℝ := Matrix.of fun j d ↦
    (stdOrthonormalBasis ℝ (LinearMap.ker A.toEuclideanLin) d).1.ofLp j
@[simp, grind =] lemma nullspaceBasisMatrix_apply (j : Θ) (d : Fin (nullspaceDim A)) :
    nullspaceBasisMatrix A j d = (stdOrthonormalBasis ℝ (LinearMap.ker A.toEuclideanLin) d).1.ofLp
    j := rfl
/-- For every `A : Matrix M Θ ℝ`, `nullspaceBasisMatrix A` is an orthonormal nullspace basis. -/
theorem isOrthonormalNullspaceBasis_nullspaceBasisMatrix : IsOrthonormalNullspaceBasis A
    (nullspaceBasisMatrix A) := isOrthonormalNullspaceBasis_of_kerBasis A _
/-- Underlying `IsNullspaceBasis` property of `nullspaceBasisMatrix A`. -/
theorem isNullspaceBasis_nullspaceBasisMatrix : IsNullspaceBasis A (nullspaceBasisMatrix A) :=
    (isOrthonormalNullspaceBasis_nullspaceBasisMatrix A).1
end CanonicalNullspaceBasis
private lemma exists_nullspaceBasis_change {M Θ Δ : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Δ]
    [DecidableEq Δ] {A : Matrix M Θ ℝ} {Q : Matrix Θ Δ ℝ} (hQ : IsNullspaceBasis A Q) : ∃ (T :
    Matrix (Fin (nullspaceDim A)) Δ ℝ) (S : Matrix Δ (Fin (nullspaceDim A)) ℝ),
    nullspaceBasisMatrix A * T = Q ∧ Q * S = nullspaceBasisMatrix A ∧ T * S = 1 ∧ S * T = 1 := by
  let Q₀ := nullspaceBasisMatrix A; let T : Matrix (Fin (nullspaceDim A)) Δ ℝ := Q₀ᵀ * Q
  have hQ₀ := isOrthonormalNullspaceBasis_nullspaceBasisMatrix A
  have hQ₀T : Q₀ * T = Q := eq_of_mulVec_eq fun v ↦ by
    obtain ⟨u, hu⟩ := (hQ₀.1.2.2 _).mp (hQ.mulVec_mulVec_eq_zero v)
    rw [← mulVec_mulVec, show T *ᵥ v = u by rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hQ₀.2,
      one_mulVec], hu]
  have hcol : ∀ d, ∃ w : Δ → ℝ, Q *ᵥ w = fun j ↦ Q₀ j d := fun d ↦ (hQ.2.2 _).mp (funext fun m ↦ by
    change (A * Q₀) m d = 0; rw [hQ₀.1.2.1, Matrix.zero_apply])
  let S : Matrix Δ (Fin (nullspaceDim A)) ℝ := Matrix.of fun j d ↦ (hcol d).choose j
  have hQS : Q * S = Q₀ := Matrix.ext fun j d ↦ congrFun (hcol d).choose_spec j
  refine ⟨T, S, hQ₀T, hQS, by rw [Matrix.mul_assoc, hQS, hQ₀.2], eq_of_mulVec_eq fun v ↦ hQ.1 ?_⟩
  rw [mulVec_mulVec, ← Matrix.mul_assoc, hQS, hQ₀T, one_mulVec]
/-- Every `IsNullspaceBasis A Q` on `Δ` satisfies `Fintype.card Δ = nullspaceDim A`. -/
theorem card_eq_nullspaceDim_of_isNullspaceBasis {M Θ Δ : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype Δ] {A : Matrix M Θ ℝ} {Q : Matrix Θ Δ ℝ} (hQ : IsNullspaceBasis A Q) : Fintype.card Δ
    = nullspaceDim A := by
  classical
  obtain ⟨T, S, _, _, hTS, hST⟩ := exists_nullspaceBasis_change hQ; have htr := S.trace_mul_comm T
  rw [hST, hTS, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin] at htr; exact_mod_cast htr
/-- Identity `1 : Matrix κ κ ℝ` is an orthonormal nullspace basis of `0 : Matrix M κ ℝ`. -/
theorem isOrthonormalNullspaceBasis_zero {M κ : Type*} [Fintype κ] [DecidableEq κ] :
    IsOrthonormalNullspaceBasis (0 : Matrix M κ ℝ) (1 : Matrix κ κ ℝ) :=
  isOrthonormalNullspaceBasis_of_orthog (by simp) (Matrix.zero_mul _) fun θ _ ↦ ⟨θ, one_mulVec θ⟩
/-- Underlying `IsNullspaceBasis` of `1 : Matrix κ κ ℝ` for `0 : Matrix M κ ℝ`. -/
theorem isNullspaceBasis_zero {M κ : Type*} [Fintype κ] [DecidableEq κ] : IsNullspaceBasis (0 :
    Matrix M κ ℝ) (1 : Matrix κ κ ℝ) := isOrthonormalNullspaceBasis_zero.1
/-- Block-diagonal composition of nullspace bases via `fromBlocks`. -/
theorem IsNullspaceBasis.fromBlocks {M₁ M₂ Θ₁ Θ₂ Δ₁ Δ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] [Fintype
    Δ₁] [Fintype Δ₂] {A₁ : Matrix M₁ Θ₁ ℝ} {Q₁ : Matrix Θ₁ Δ₁ ℝ} {A₂ : Matrix M₂ Θ₂ ℝ} {Q₂ : Matrix
    Θ₂ Δ₂ ℝ} (hQ₁ : IsNullspaceBasis A₁ Q₁) (hQ₂ : IsNullspaceBasis A₂ Q₂) : IsNullspaceBasis
    (fromBlocks A₁ 0 0 A₂) (fromBlocks Q₁ 0 0 Q₂) := by
  refine ⟨fun u v huv ↦ ?_, by simp [fromBlocks_multiply, hQ₁.2.1, hQ₂.2.1],
    fun θ ↦ ⟨fun hθ ↦ ?_, fun ⟨u, h⟩ ↦ ?_⟩⟩
  · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at huv
    have h₁ := hQ₁.1 (funext fun j ↦ by simpa using congrFun huv (.inl j))
    have h₂ := hQ₂.1 (funext fun j ↦ by simpa using congrFun huv (.inr j))
    exact funext fun | .inl d => congrFun h₁ d | .inr d => congrFun h₂ d
  · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at hθ
    obtain ⟨u₁, hu₁⟩ := (hQ₁.2.2 _).mp (funext fun m ↦ by simpa using congrFun hθ (.inl m))
    obtain ⟨u₂, hu₂⟩ := (hQ₂.2.2 _).mp (funext fun m ↦ by simpa using congrFun hθ (.inr m))
    refine ⟨Sum.elim u₁ u₂, ?_⟩; rw [fromBlocks_mulVec]; ext (j | j) <;> simp [hu₁, hu₂]
  · rw [← h, mulVec_mulVec, fromBlocks_multiply]; simp [hQ₁.2.1, hQ₂.2.1]
/-- Block-diagonal additivity of `nullspaceDim` on `fromBlocks A₁ 0 0 A₂`. -/
theorem nullspaceDim_fromBlocks {M₁ M₂ Θ₁ Θ₂ : Type*} [Fintype Θ₁] [DecidableEq Θ₁] [Fintype Θ₂]
    [DecidableEq Θ₂] (A₁ : Matrix M₁ Θ₁ ℝ) (A₂ : Matrix M₂ Θ₂ ℝ) : nullspaceDim (fromBlocks A₁ 0 0
    A₂) = nullspaceDim A₁ + nullspaceDim A₂ := by
  simpa [Fintype.card_sum] using (card_eq_nullspaceDim_of_isNullspaceBasis
    ((isNullspaceBasis_nullspaceBasisMatrix A₁).fromBlocks (isNullspaceBasis_nullspaceBasisMatrix
    A₂))).symm
/-- Penalized regression objective $\mathcal{L}(y, X\theta) + \lambda \mathcal{P}(\theta)$. -/
def penalizedObjective {ι Θ : Type*} [Fintype Θ] (loss : (ι → ℝ) → (ι → ℝ) → ℝ) (X : Matrix ι Θ ℝ)
    (pen : (Θ → ℝ) → ℝ) (y : ι → ℝ) (lam : ℝ) (θ : Θ → ℝ) : ℝ := loss y (X *ᵥ θ) + lam * pen θ
lemma penalizedObjective_def {ι Θ : Type*} [Fintype Θ] (loss : (ι → ℝ) → (ι → ℝ) → ℝ) (X : Matrix ι
    Θ ℝ) (pen : (Θ → ℝ) → ℝ) (y : ι → ℝ) (lam : ℝ) : penalizedObjective loss X pen y lam = fun θ ↦
    loss y (X *ᵥ θ) + lam * pen θ := rfl
@[simp, grind =] lemma penalizedObjective_apply {ι Θ : Type*} [Fintype Θ] (loss : (ι → ℝ) → (ι → ℝ)
    → ℝ) (X : Matrix ι Θ ℝ) (pen : (Θ → ℝ) → ℝ) (y : ι → ℝ) (lam : ℝ) (θ : Θ → ℝ) :
    penalizedObjective loss X pen y lam θ = loss y (X *ᵥ θ) + lam * pen θ := rfl
/-- Reparametrized optimality equivalence for `penalizedObjective` on `{θ | A *ᵥ θ = 0}`. -/
theorem isMinOn_penalizedObjective_iff_reparam {ι M Θ Δ : Type*} [Fintype Θ] [Fintype Δ]
    {A : Matrix M Θ ℝ} {Q : Matrix Θ Δ ℝ} (hQ : IsNullspaceBasis A Q)
    (loss : (ι → ℝ) → (ι → ℝ) → ℝ) (X : Matrix ι Θ ℝ) (pen : (Θ → ℝ) → ℝ) (y : ι → ℝ) (lam : ℝ)
    (θ_Q : Δ → ℝ) : IsMinOn (penalizedObjective loss X pen y lam) {θ | A *ᵥ θ = 0} (Q *ᵥ θ_Q) ↔
      IsMinOn (fun u ↦ loss y ((X * Q) *ᵥ u) + lam * pen (Q *ᵥ u)) Set.univ θ_Q :=
  ⟨fun h u _ ↦ by simpa [mulVec_mulVec] using h (hQ.mulVec_mulVec_eq_zero u),
   fun h θ hθ ↦ by obtain ⟨u, rfl⟩ := (hQ.2.2 θ).mp hθ; simpa [mulVec_mulVec] using h (by simp)⟩
section ConstrainedOLS
variable {ι M Θ : Type*} [Fintype Θ]
/-- Linearly constrained identifiability: `X *ᵥ θ = 0` and `A *ᵥ θ = 0` jointly imply `θ = 0`. -/
def IsConstrainedIdentifiable (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) : Prop := ∀ θ : Θ → ℝ, X *ᵥ θ =
    0 → A *ᵥ θ = 0 → θ = 0
lemma isConstrainedIdentifiable_def (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) :
    IsConstrainedIdentifiable X A = (∀ θ : Θ → ℝ, X *ᵥ θ = 0 → A *ᵥ θ = 0 → θ = 0) := rfl
@[simp, grind =] lemma isConstrainedIdentifiable_iff (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ) :
    IsConstrainedIdentifiable X A ↔ ∀ θ : Θ → ℝ, X *ᵥ θ = 0 → A *ᵥ θ = 0 → θ = 0 := Iff.rfl
/-- For any `IsNullspaceBasis A Q`, `IsConstrainedIdentifiable X A` iff `IsUnit (gramMatrix _)`. -/
theorem isConstrainedIdentifiable_iff_isUnit_det {Δ : Type*} [Fintype ι] [Fintype Δ] [DecidableEq
    Δ] {X : Matrix ι Θ ℝ} {A : Matrix M Θ ℝ} {Q : Matrix Θ Δ ℝ} (hQ : IsNullspaceBasis A Q) :
    IsConstrainedIdentifiable X A ↔ IsUnit (gramMatrix (X * Q)).det := by
  rw [isUnit_det_gramMatrix_iff_injective]; refine ⟨fun hId u v huv ↦ sub_eq_zero.mp (hQ.1 ?_), ?_⟩
  · rw [mulVec_zero]; exact hId _
      (by rw [mulVec_mulVec, Matrix.mulVec_sub, huv, sub_self]) (hQ.mulVec_mulVec_eq_zero _)
  · intro hinj θ hXθ hAθ; obtain ⟨u, rfl⟩ := (hQ.2.2 θ).mp hAθ
    rw [show u = 0 from hinj (by rw [← mulVec_mulVec, hXθ, mulVec_zero]), mulVec_zero]
private lemma mulVec_multipleOlsEstimate_mul {Δ : Type*} [Fintype ι] [Fintype Δ] [DecidableEq Δ] (X
    : Matrix ι Θ ℝ) (B : Matrix Θ Δ ℝ) (y : ι → ℝ) : B *ᵥ multipleOlsEstimate (X * B) y = (B *
    (gramMatrix (X * B))⁻¹ * Bᵀ) *ᵥ (Xᵀ *ᵥ y) := by
  rw [multipleOlsEstimate_def, transpose_mul, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]
section CanonicalDefs
variable [Fintype ι] [DecidableEq Θ] (X : Matrix ι Θ ℝ) (A : Matrix M Θ ℝ)
/-- Canonical linearly constrained OLS estimator `Q_A *ᵥ multipleOlsEstimate (X * Q_A) y`. -/
noncomputable def constrainedOlsEstimate (y : ι → ℝ) : Θ → ℝ := nullspaceBasisMatrix A *ᵥ
    multipleOlsEstimate (X * nullspaceBasisMatrix A) y
lemma constrainedOlsEstimate_def (y : ι → ℝ) : constrainedOlsEstimate X A y = nullspaceBasisMatrix
    A *ᵥ multipleOlsEstimate (X * nullspaceBasisMatrix A) y := rfl
@[simp, grind =] lemma constrainedOlsEstimate_apply (y : ι → ℝ) (j : Θ) : constrainedOlsEstimate X
    A y j = (nullspaceBasisMatrix A *ᵥ multipleOlsEstimate (X * nullspaceBasisMatrix A) y) j := rfl
/-- Residual vector `y - X *ᵥ constrainedOlsEstimate X A y` of the constrained OLS estimator. -/
noncomputable def constrainedOlsResidual (y : ι → ℝ) : ι → ℝ := y - X *ᵥ constrainedOlsEstimate X A
    y
@[simp, grind =] lemma constrainedOlsResidual_apply (y : ι → ℝ) (i : ι) : constrainedOlsResidual X
    A y i = y i - (X *ᵥ constrainedOlsEstimate X A y) i := rfl
/-- `constrainedOlsResidual X A y` equals `multipleOlsResidual (X * nullspaceBasisMatrix A) y`. -/
theorem constrainedOlsResidual_eq_multipleOlsResidual (y : ι → ℝ) : constrainedOlsResidual X A y =
    multipleOlsResidual (X * nullspaceBasisMatrix A) y := by
  ext i; simp [constrainedOlsEstimate_def, mulVec_mulVec, multipleOlsResidual_apply]
/-- Unscaled covariance factor $Q_A ((X Q_A)^{\mathsf{T}} (X Q_A))^{-1} Q_A^{\mathsf{T}}$. -/
noncomputable def constrainedOlsCovFactor : Matrix Θ Θ ℝ := nullspaceBasisMatrix A * (gramMatrix (X
    * nullspaceBasisMatrix A))⁻¹ * (nullspaceBasisMatrix A)ᵀ
lemma constrainedOlsCovFactor_def : constrainedOlsCovFactor X A = nullspaceBasisMatrix A *
    (gramMatrix (X * nullspaceBasisMatrix A))⁻¹ * (nullspaceBasisMatrix A)ᵀ := rfl
@[simp, grind =] lemma constrainedOlsCovFactor_apply (j j' : Θ) : constrainedOlsCovFactor X A j j'
    = (nullspaceBasisMatrix A * (gramMatrix (X * nullspaceBasisMatrix A))⁻¹ * (nullspaceBasisMatrix
    A)ᵀ) j j' := rfl
/-- Symmetry of `constrainedOlsCovFactor X A`. -/
theorem constrainedOlsCovFactor_isSymm : (constrainedOlsCovFactor X A).IsSymm := by
  rw [Matrix.IsSymm, constrainedOlsCovFactor_def, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, gramMatrix_transpose, Matrix.mul_assoc]
/-- Constrained OLS standard error $\mathrm{SE}(\hat{\theta}_j) = \sqrt{S^2 C_{jj}}$. -/
noncomputable def constrainedOlsSE (S_sq : ℝ) (j : Θ) : ℝ := √(S_sq * constrainedOlsCovFactor X A j
    j)
@[simp, grind =] lemma constrainedOlsSE_apply (S_sq : ℝ) (j : Θ) : constrainedOlsSE X A S_sq j =
    √(S_sq * constrainedOlsCovFactor X A j j) := rfl
/-- Linear estimator matrix mapping `y` to `constrainedOlsEstimate X A y`. -/
noncomputable def constrainedOlsEstimatorMatrix : Matrix Θ ι ℝ := nullspaceBasisMatrix A *
    (gramMatrix (X * nullspaceBasisMatrix A))⁻¹ * (X * nullspaceBasisMatrix A)ᵀ
lemma constrainedOlsEstimatorMatrix_def : constrainedOlsEstimatorMatrix X A = nullspaceBasisMatrix
    A * (gramMatrix (X * nullspaceBasisMatrix A))⁻¹ * (X * nullspaceBasisMatrix A)ᵀ := rfl
/-- Constrained feasibility: `A *ᵥ constrainedOlsEstimate X A y = 0` unconditionally. -/
theorem mulVec_constrainedOlsEstimate_eq_zero (y : ι → ℝ) : A *ᵥ constrainedOlsEstimate X A y = 0
    := (isNullspaceBasis_nullspaceBasisMatrix A).mulVec_mulVec_eq_zero _
/-- Unconditional positive semidefiniteness of `constrainedOlsCovFactor X A`. -/
theorem constrainedOlsCovFactor_posSemidef : (constrainedOlsCovFactor X A).PosSemidef := by
  let Q₀ := nullspaceBasisMatrix A; let G₀ := gramMatrix (X * Q₀); rw [constrainedOlsCovFactor_def]
  by_cases hG₀ : IsUnit G₀.det
  · have hpsd : G₀⁻¹.PosSemidef := (Matrix.posDef_inv_iff.mpr
      (((gramMatrix_posSemidef (X * Q₀)).posDef_iff_det_ne_zero).mpr hG₀.ne_zero)).posSemidef
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.mul_mul_conjTranspose_same Q₀
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hG₀, Matrix.mul_zero, Matrix.zero_mul]; exact .zero
/-- Unconditional nonnegativity `0 ≤ constrainedOlsCovFactor X A j j` of diagonal entries. -/
theorem constrainedOlsCovFactor_diag_nonneg (j : Θ) : 0 ≤ constrainedOlsCovFactor X A j j :=
    (constrainedOlsCovFactor_posSemidef X A).diag_nonneg
/-- Linear-map representation of `constrainedOlsEstimate X A y`. -/
theorem constrainedOlsEstimate_eq_mulVec (y : ι → ℝ) : constrainedOlsEstimate X A y =
    constrainedOlsEstimatorMatrix X A *ᵥ y := by
  rw [constrainedOlsEstimate_def, multipleOlsEstimate_def, constrainedOlsEstimatorMatrix_def,
    Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
end CanonicalDefs
section IdentifiableProps
variable [Fintype ι] [DecidableEq Θ] {X : Matrix ι Θ ℝ} {A : Matrix M Θ ℝ}
/-- Basis invariance of `constrainedOlsCovFactor X A` across all injective nullspace bases `Q`. -/
theorem constrainedOlsCovFactor_eq_of_isNullspaceBasis {Δ : Type*} [Fintype Δ] [DecidableEq Δ] {Q :
    Matrix Θ Δ ℝ} (hQ : IsNullspaceBasis A Q) (hId : IsConstrainedIdentifiable X A) :
    constrainedOlsCovFactor X A = Q * (gramMatrix (X * Q))⁻¹ * Qᵀ := by
  obtain ⟨T, S, hQ₀T, hQS, hTS, hST⟩ := exists_nullspaceBasis_change hQ
  let Q₀ := nullspaceBasisMatrix A; let G₀ := gramMatrix (X * Q₀); let G := gramMatrix (X * Q)
  have hG₀ := (isConstrainedIdentifiable_iff_isUnit_det (isNullspaceBasis_nullspaceBasisMatrix
    A)).mp hId
  have hG := (isConstrainedIdentifiable_iff_isUnit_det hQ).mp hId
  have hG_eq : G = Tᵀ * G₀ * T := by
    rw [show G = (X * Q)ᵀ * (X * Q) from gramMatrix_def _, ← hQ₀T, ← Matrix.mul_assoc X Q₀ T,
      transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X * Q₀)ᵀ (X * Q₀) T, ← gramMatrix_def,
      Matrix.mul_assoc]
  have hright : G * (S * G₀⁻¹ * Sᵀ) = 1 := by
    calc G * (S * G₀⁻¹ * Sᵀ) = Tᵀ * G₀ * (T * S) * G₀⁻¹ * Sᵀ := by
          rw [hG_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTS, Matrix.mul_one, Matrix.mul_assoc Tᵀ G₀ G₀⁻¹,
          mul_nonsing_inv _ hG₀, Matrix.mul_one, ← transpose_mul S T, hST, transpose_one]
  have hG_inv : G⁻¹ = S * G₀⁻¹ * Sᵀ := by
    rw [← Matrix.mul_one G⁻¹, ← hright, ← Matrix.mul_assoc, nonsing_inv_mul _ hG, Matrix.one_mul]
  calc constrainedOlsCovFactor X A = (Q * S) * G₀⁻¹ * (Q * S)ᵀ := by
        rw [hQS, constrainedOlsCovFactor_def]
    _ = Q * G⁻¹ * Qᵀ := by rw [hG_inv, transpose_mul]; simp only [Matrix.mul_assoc]
/-- Basis invariance of `constrainedOlsEstimate X A y` across all injective nullspace bases `Q`. -/
theorem constrainedOlsEstimate_eq_of_isNullspaceBasis {Δ : Type*} [Fintype Δ] [DecidableEq Δ] {Q :
    Matrix Θ Δ ℝ} (hQ : IsNullspaceBasis A Q) (hId : IsConstrainedIdentifiable X A) (y : ι → ℝ) :
    constrainedOlsEstimate X A y = Q *ᵥ multipleOlsEstimate (X * Q) y := by
  rw [constrainedOlsEstimate_def, mulVec_multipleOlsEstimate_mul X (nullspaceBasisMatrix A) y,
    mulVec_multipleOlsEstimate_mul X Q y, ← constrainedOlsCovFactor_def,
    constrainedOlsCovFactor_eq_of_isNullspaceBasis hQ hId]
/-- Global optimality and uniqueness of `constrainedOlsEstimate` under identifiability. -/
theorem isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate (hId : IsConstrainedIdentifiable X
    A) (y : ι → ℝ) (θ : Θ → ℝ) : (A *ᵥ θ = 0 ∧ IsMinOn (olsObjective X y) {ϑ | A *ᵥ ϑ = 0} θ) ↔ θ =
    constrainedOlsEstimate X A y := by
  have hQ₀ := isNullspaceBasis_nullspaceBasisMatrix A
  have hG₀ := (isConstrainedIdentifiable_iff_isUnit_det hQ₀).mp hId
  have hpen : olsObjective X y = penalizedObjective (fun a b ↦ ∑ i, (a i - b i) ^ 2) X 0 y 0 :=
    funext fun _ ↦ by simp [olsObjective_apply]
  refine ⟨fun ⟨hA, hm⟩ ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := (hQ₀.2.2 θ).mp hA
    rw [hpen, isMinOn_penalizedObjective_iff_reparam hQ₀] at hm
    rw [(isMinOn_olsObjective_iff_eq_multipleOlsEstimate hG₀ y u).mp
      (fun v hv ↦ by simpa [olsObjective_def] using hm hv), constrainedOlsEstimate_def]
  · rintro rfl; refine ⟨mulVec_constrainedOlsEstimate_eq_zero X A y, ?_⟩
    rw [constrainedOlsEstimate_def, hpen, isMinOn_penalizedObjective_iff_reparam hQ₀]
    exact fun v hv ↦ by simpa [olsObjective_def] using
      (isMinOn_olsObjective_iff_eq_multipleOlsEstimate hG₀ y _).mpr rfl hv
/-- Homoskedastic error covariance identity under `IsConstrainedIdentifiable X A`. -/
theorem constrainedOlsEstimatorMatrix_homoskedastic_cov [DecidableEq ι]
    (hId : IsConstrainedIdentifiable X A) (σ : ℝ) : constrainedOlsEstimatorMatrix X A *
      (σ ^ 2 • (1 : Matrix ι ι ℝ)) * (constrainedOlsEstimatorMatrix X A)ᵀ =
      σ ^ 2 • constrainedOlsCovFactor X A := by
  have hG₀ := (isConstrainedIdentifiable_iff_isUnit_det
    (isNullspaceBasis_nullspaceBasisMatrix A)).mp hId
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, constrainedOlsEstimatorMatrix_def,
    constrainedOlsCovFactor_def]; congr 1
  set Q₀ := nullspaceBasisMatrix A; set W := X * Q₀
  simp only [transpose_mul, transpose_transpose, transpose_nonsing_inv, gramMatrix_transpose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᵀ W, ← gramMatrix_def, ← Matrix.mul_assoc (gramMatrix W)⁻¹,
    nonsing_inv_mul _ hG₀, Matrix.one_mul]
/-- On the constraint nullspace `A *ᵥ θ = 0`, `constrainedOlsEstimatorMatrix X A` recovers `θ`
from `X *ᵥ θ`. -/
theorem constrainedOlsEstimatorMatrix_mulVec_of_ker (hId : IsConstrainedIdentifiable X A)
    {θ : Θ → ℝ} (hA : A *ᵥ θ = 0) :
    constrainedOlsEstimatorMatrix X A *ᵥ (X *ᵥ θ) = θ := by
  have hQ₀ := isNullspaceBasis_nullspaceBasisMatrix A
  have hG₀ := (isConstrainedIdentifiable_iff_isUnit_det hQ₀).mp hId
  obtain ⟨u, rfl⟩ := (hQ₀.2.2 θ).mp hA
  rw [constrainedOlsEstimatorMatrix_def, mulVec_mulVec u X, mulVec_mulVec,
    Matrix.mul_assoc (nullspaceBasisMatrix A * _), ← gramMatrix_def,
    Matrix.mul_assoc (nullspaceBasisMatrix A), nonsing_inv_mul _ hG₀, Matrix.mul_one]
end IdentifiableProps
end ConstrainedOLS
section GaussianInference
open MeasureTheory
variable {Ω ι M Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype ι] [Fintype Θ] [DecidableEq Θ]
  {X : Matrix ι Θ ℝ} {A : Matrix M Θ ℝ} {θ : Θ → ℝ} {σ : ℝ}
  {U : Ω → EuclideanSpace ℝ ι} {Y : Ω → ι → ℝ}
/-- Finite-sample multivariate Gaussian distribution of `constrainedOlsEstimate` under
homoskedastic standard Gaussian errors. -/
theorem hasLaw_constrainedOlsEstimate_multivariateGaussian
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hId : IsConstrainedIdentifiable X A) (hA : A *ᵥ θ = 0)
    (hY : ∀ ω i, Y ω i = (X *ᵥ θ) i + σ * U ω i) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (constrainedOlsEstimate X A (Y ω)))
      (multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • constrainedOlsCovFactor X A)) P := by
  classical
  let L : Matrix Θ ι ℝ := σ • constrainedOlsEstimatorMatrix X A
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ Θ :=
    fun u ↦ L.toEuclideanLin u + WithLp.toLp 2 θ
  have hf_cont : Continuous f :=
    L.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const
  have hcov : L * (1 : Matrix ι ι ℝ) * Lᵀ = σ ^ 2 • constrainedOlsCovFactor X A := by
    rw [← constrainedOlsEstimatorMatrix_homoskedastic_cov hId σ]
    simp only [L, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul,
      smul_smul, sq]
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map f =
      multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • constrainedOlsCovFactor X A) := by
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L
        (WithLp.toLp 2 θ),
      map_zero, zero_add, hcov]
  have hf_law : HasLaw f
      (multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • constrainedOlsCovFactor X A))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have h := hasLaw_map (P := stdGaussian (EuclideanSpace ℝ ι)) hf_cont.measurable.aemeasurable
    rwa [hmap] at h
  have heq : (fun ω ↦ WithLp.toLp 2 (constrainedOlsEstimate X A (Y ω))) = f ∘ U := by
    ext ω j
    have hYω : Y ω = X *ᵥ θ + σ • WithLp.ofLp (U ω) := funext fun i ↦ hY ω i
    have hmul := constrainedOlsEstimatorMatrix_mulVec_of_ker hId hA
    simp only [f, L, Function.comp_apply, PiLp.add_apply, Matrix.toLpLin_apply,
      constrainedOlsEstimate_eq_mulVec, hYω, Matrix.mulVec_add, hmul, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm (θ j)]
  simpa only [heq] using hf_law.comp hU
/-- Exact finite-sample unbiasedness of `constrainedOlsEstimate` under zero-mean Gaussian errors. -/
theorem integral_constrainedOlsEstimate
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hId : IsConstrainedIdentifiable X A) (hA : A *ᵥ θ = 0)
    (hY : ∀ ω i, Y ω i = (X *ᵥ θ) i + σ * U ω i) (j : Θ) :
    ∫ ω, constrainedOlsEstimate X A (Y ω) j ∂P = θ j := by
  have hZ := hasLaw_constrainedOlsEstimate_multivariateGaussian hU hId hA hY
  have hint : ∫ ω, WithLp.toLp 2 (constrainedOlsEstimate X A (Y ω)) ∂P = WithLp.toLp 2 θ := by
    rw [hZ.integral_eq, integral_id_multivariateGaussian]
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
    (hZ.integrable IsGaussian.integrable_id)
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, hint] using hproj
/-- Exact finite-sample covariance matrix `σ² * constrainedOlsCovFactor X A` of
`constrainedOlsEstimate` under homoskedastic standard Gaussian errors. -/
theorem cov_constrainedOlsEstimate
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hId : IsConstrainedIdentifiable X A) (hA : A *ᵥ θ = 0)
    (hY : ∀ ω i, Y ω i = (X *ᵥ θ) i + σ * U ω i) (j k : Θ) :
    cov[fun ω ↦ constrainedOlsEstimate X A (Y ω) j,
        fun ω ↦ constrainedOlsEstimate X A (Y ω) k; P] =
      σ ^ 2 * constrainedOlsCovFactor X A j k := by
  have hZ := hasLaw_constrainedOlsEstimate_multivariateGaussian hU hId hA hY
  have hpsd : (σ ^ 2 • constrainedOlsCovFactor X A).PosSemidef :=
    (constrainedOlsCovFactor_posSemidef X A).smul (sq_nonneg σ)
  have hcov := hZ.covariance_fun_comp
    (f := fun x : EuclideanSpace ℝ Θ ↦ x j)
    (g := fun x : EuclideanSpace ℝ Θ ↦ x k) (by fun_prop) (by fun_prop)
  rw [covariance_eval_multivariateGaussian hpsd j k, Matrix.smul_apply, smul_eq_mul] at hcov
  exact hcov
end GaussianInference
private lemma fromCols_mul_fromBlocks_diag {ι Θ₁ Θ₂ Δ₁ Δ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] (X₁ :
    Matrix ι Θ₁ ℝ) (X₂ : Matrix ι Θ₂ ℝ) (Q₁ : Matrix Θ₁ Δ₁ ℝ) (Q₂ : Matrix Θ₂ Δ₂ ℝ) : fromCols X₁
    X₂ * fromBlocks Q₁ 0 0 Q₂ = fromCols (X₁ * Q₁) (X₂ * Q₂) := by
  ext i (d | d) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
private lemma toBlocks₁₁_fromBlocks_conj {Θ₁ Θ₂ Δ₁ Δ₂ : Type*} [Fintype Δ₁] [Fintype Δ₂] (Q₁ :
    Matrix Θ₁ Δ₁ ℝ) (Q₂ : Matrix Θ₂ Δ₂ ℝ) (B : Matrix (Δ₁ ⊕ Δ₂) (Δ₁ ⊕ Δ₂) ℝ) : (fromBlocks Q₁ 0 0
    Q₂ * B * (fromBlocks Q₁ 0 0 Q₂)ᵀ).toBlocks₁₁ = Q₁ * B.toBlocks₁₁ * Q₁ᵀ := by
  (conv_lhs => rw [← fromBlocks_toBlocks B]); simp [fromBlocks_transpose, fromBlocks_multiply]
/-- Two full-column-rank design matrices with equal column spaces have identical hat matrices. -/
theorem olsHatMatrix_eq_of_range_mulVec_eq {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁]
    [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] {W₁ : Matrix ι κ₁ ℝ} {W₂ : Matrix ι κ₂ ℝ}
    (hW₁ : IsUnit (gramMatrix W₁).det) (hW₂ : IsUnit (gramMatrix W₂).det)
    (hrange : Set.range W₁.mulVec = Set.range W₂.mulVec) :
    olsHatMatrix W₁ = olsHatMatrix W₂ := by
  refine eq_of_mulVec_eq fun y ↦ ?_; rw [olsHatMatrix_mulVec, olsHatMatrix_mulVec]
  let β₁ := multipleOlsEstimate W₁ y; let β₂ := multipleOlsEstimate W₂ y
  obtain ⟨b₂, hb₂⟩ : W₁ *ᵥ β₁ ∈ Set.range W₂.mulVec := hrange ▸ ⟨β₁, rfl⟩
  obtain ⟨b₁, hb₁⟩ : W₂ *ᵥ β₂ ∈ Set.range W₁.mulVec := hrange.symm ▸ ⟨β₂, rfl⟩
  have hle₁ : olsObjective W₁ y b₁ ≤ olsObjective W₁ y β₁ := by
    simpa only [olsObjective_def, hb₁, hb₂] using olsObjective_multipleOlsEstimate_le hW₂ y b₂
  have hexcess := olsObjective_eq_add_of_normalEq (gramMatrix_mulVec_multipleOlsEstimate hW₁ y) b₁
  have hdiff := (sum_sq_eq_zero_iff (W₁ *ᵥ (b₁ - β₁))).mp (le_antisymm (by linarith)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  rw [Matrix.mulVec_sub, sub_eq_zero] at hdiff; exact hdiff.symm.trans hb₁
/-- Two full-column-rank design matrices with equal column spaces have identical residual makers. -/
theorem residualMaker_eq_of_range_mulVec_eq {ι κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype
    κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] {W₁ : Matrix ι κ₁ ℝ} {W₂ : Matrix ι κ₂ ℝ}
    (hW₁ : IsUnit (gramMatrix W₁).det) (hW₂ : IsUnit (gramMatrix W₂).det) (hrange : Set.range
    W₁.mulVec = Set.range W₂.mulVec) : residualMaker W₁ = residualMaker W₂ := by
  rw [residualMaker_def, residualMaker_def, olsHatMatrix_eq_of_range_mulVec_eq hW₁ hW₂ hrange]
/-- Column space of `X₀ * Q₀` equals `X₀.mulVec '' {θ₀ | A₀ *ᵥ θ₀ = 0}` for `IsNullspaceBasis`. -/
theorem range_mul_nullspaceBasis_mulVec {ι M₀ Θ₀ Δ₀ : Type*} [Fintype Θ₀] [Fintype Δ₀] (X₀ : Matrix
    ι Θ₀ ℝ) {A₀ : Matrix M₀ Θ₀ ℝ} {Q₀ : Matrix Θ₀ Δ₀ ℝ} (hQ₀ : IsNullspaceBasis A₀ Q₀) : Set.range
    (X₀ * Q₀).mulVec = X₀.mulVec '' {θ₀ | A₀ *ᵥ θ₀ = 0} := by
  ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, hQ₀.2.2]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨Q₀ *ᵥ u, ⟨u, rfl⟩, (mulVec_mulVec u X₀ Q₀).trans hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩
    ↦ ⟨u, (mulVec_mulVec u X₀ Q₀).symm.trans hu⟩⟩
/-- Row-space bridge establishing constrained partial orthogonality for all `A₁ *ᵥ θ₁ = 0`. -/
theorem constrained_partialOrthog_of_range_eq_and_row_vecMul {ι κ_star M₀ Θ₀ M₁ Θ₁ κ_Z : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Θ₀] [DecidableEq Θ₀] [Fintype M₁] [Fintype Θ₁] [Fintype
    κ_Z] [DecidableEq κ_Z] {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι Θ₀ ℝ} {A₀ : Matrix M₀ Θ₀ ℝ}
    {X₁ : Matrix ι Θ₁ ℝ} {A₁ : Matrix M₁ Θ₁ ℝ} {Z : Matrix ι κ_Z ℝ} (hX₀ : IsUnit (gramMatrix (X₀ *
    nullspaceBasisMatrix A₀)).det) (hZ : IsUnit (gramMatrix Z).det) (hrange : X₀.mulVec '' {θ₀ | A₀
    *ᵥ θ₀ = 0} = Set.range Z.mulVec) (hrows : ∀ j : κ_star, ∃ c : M₁ → ℝ, (X_starᵀ * (residualMaker
    Z * X₁)) j = c ᵥ* A₁) : ∀ θ₁ : Θ₁ → ℝ, A₁ *ᵥ θ₁ = 0 → X_starᵀ *ᵥ (residualMaker (X₀ *
    nullspaceBasisMatrix A₀) *ᵥ (X₁ *ᵥ θ₁)) = 0 := by
  have hM := residualMaker_eq_of_range_mulVec_eq hX₀ hZ ((range_mul_nullspaceBasis_mulVec X₀
    (isNullspaceBasis_nullspaceBasisMatrix A₀)).trans hrange)
  intro θ₁ hθ₁; rw [hM, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]; ext j
  obtain ⟨c, hc⟩ := hrows j; change (X_starᵀ * (residualMaker Z * X₁)) j ⬝ᵥ θ₁ = 0
  rw [hc, ← Matrix.dotProduct_mulVec, hθ₁, dotProduct_zero]
/-- Left-submodel constrained identifiability from `(fromCols X_M X_I, fromBlocks A_M 0 0 A_I)`. -/
theorem isConstrainedIdentifiable_twoBlock_left {ι M_M Θ_M M_I Θ_I : Type*} [Fintype Θ_M]
    [Fintype Θ_I] {X_M : Matrix ι Θ_M ℝ} {A_M : Matrix M_M Θ_M ℝ} {X_I : Matrix ι Θ_I ℝ}
    {A_I : Matrix M_I Θ_I ℝ} (hId : IsConstrainedIdentifiable (fromCols X_M X_I)
      (fromBlocks A_M 0 0 A_I)) : IsConstrainedIdentifiable X_M A_M := fun θ_M hX hA ↦ by
  have h0 := hId (Sum.elim θ_M 0) (by rw [fromCols_mulVec_sumElim, hX, mulVec_zero, add_zero])
    (by rw [fromBlocks_mulVec]; ext (m | m) <;> simp [hA]); ext j; simpa using congrFun h0 (.inl j)
section TwoBlockInvariance
variable {ι M_M Θ_M M_I Θ_I : Type*} [Fintype ι] [Fintype Θ_M] [DecidableEq Θ_M] [Fintype Θ_I]
    [DecidableEq Θ_I] {X_M : Matrix ι Θ_M ℝ} {A_M : Matrix M_M Θ_M ℝ} {X_I : Matrix ι Θ_I ℝ} {A_I :
    Matrix M_I Θ_I ℝ}
private lemma twoBlock_basis : IsNullspaceBasis (fromBlocks A_M 0 0 A_I) (fromBlocks
    (nullspaceBasisMatrix A_M) 0 0 (nullspaceBasisMatrix A_I)) :=
    (isNullspaceBasis_nullspaceBasisMatrix A_M).fromBlocks (isNullspaceBasis_nullspaceBasisMatrix
    A_I)
private lemma twoBlock_gram_isUnit (hId : IsConstrainedIdentifiable (fromCols X_M X_I) (fromBlocks
    A_M 0 0 A_I)) : IsUnit (gramMatrix (fromCols (X_M * nullspaceBasisMatrix A_M) (X_I *
    nullspaceBasisMatrix A_I))).det := by
  rwa [← fromCols_mul_fromBlocks_diag, ← isConstrainedIdentifiable_iff_isUnit_det twoBlock_basis]
private lemma twoBlock_reparam_orthog (horth : ∀ θ_I, A_I *ᵥ θ_I = 0 → X_Mᵀ *ᵥ (X_I *ᵥ θ_I) = 0) :
    (X_M * nullspaceBasisMatrix A_M)ᵀ * (X_I * nullspaceBasisMatrix A_I) = 0 := by
  have hXI : X_Mᵀ * (X_I * nullspaceBasisMatrix A_I) = 0 := eq_of_mulVec_eq fun u ↦ by
    rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact horth _ ((isNullspaceBasis_nullspaceBasisMatrix A_I).mulVec_mulVec_eq_zero u)
  rw [transpose_mul, Matrix.mul_assoc, hXI, Matrix.mul_zero]
/-- Nested constrained residual sum-of-squares dominance for a two-block constrained model. -/
theorem sum_sq_constrainedOlsResidual_twoBlock_le (hId : IsConstrainedIdentifiable (fromCols X_M
    X_I) (fromBlocks A_M 0 0 A_I)) (y : ι → ℝ) : (∑ i : ι, constrainedOlsResidual (fromCols X_M
    X_I) (fromBlocks A_M 0 0 A_I) y i ^ 2) ≤ ∑ i : ι, constrainedOlsResidual X_M A_M y i ^ 2 := by
  have hres : constrainedOlsResidual (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I) y =
      multipleOlsResidual (fromCols (X_M * nullspaceBasisMatrix A_M)
        (X_I * nullspaceBasisMatrix A_I)) y := funext fun i ↦ by
    rw [constrainedOlsResidual_apply, constrainedOlsEstimate_eq_of_isNullspaceBasis twoBlock_basis
      hId y, mulVec_mulVec, fromCols_mul_fromBlocks_diag, multipleOlsResidual_apply]
  rw [hres, constrainedOlsResidual_eq_multipleOlsResidual]
  exact sum_sq_multipleOlsResidual_fromCols_le (twoBlock_gram_isUnit hId) y
/-- **Two-block constrained orthogonal estimator invariance** on `Θ_M`. -/
theorem constrainedOlsEstimate_twoBlock_orthog_inl (hId : IsConstrainedIdentifiable (fromCols X_M
    X_I) (fromBlocks A_M 0 0 A_I)) (horth : ∀ θ_I : Θ_I → ℝ, A_I *ᵥ θ_I = 0 → X_Mᵀ *ᵥ (X_I *ᵥ θ_I)
    = 0) (y : ι → ℝ) : constrainedOlsEstimate (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I) y ∘
    Sum.inl = constrainedOlsEstimate X_M A_M y := by
  rw [constrainedOlsEstimate_eq_of_isNullspaceBasis twoBlock_basis hId y,
    fromCols_mul_fromBlocks_diag, fromBlocks_mulVec]; ext j
  simp only [Function.comp_apply, Sum.elim_inl, zero_mulVec, add_zero,
    multipleOlsEstimate_fromCols_orthog_inl (twoBlock_gram_isUnit hId) (twoBlock_reparam_orthog
    horth) y, constrainedOlsEstimate_apply]
/-- **Two-block constrained orthogonal covariance-factor invariance** on the `Θ_M × Θ_M` block. -/
theorem constrainedOlsCovFactor_twoBlock_orthog_toBlocks₁₁ (hId : IsConstrainedIdentifiable
    (fromCols X_M X_I) (fromBlocks A_M 0 0 A_I)) (horth : ∀ θ_I : Θ_I → ℝ, A_I *ᵥ θ_I = 0 → X_Mᵀ *ᵥ
    (X_I *ᵥ θ_I) = 0) : (constrainedOlsCovFactor (fromCols X_M X_I) (fromBlocks A_M 0 0
    A_I)).toBlocks₁₁ = constrainedOlsCovFactor X_M A_M := by
  rw [constrainedOlsCovFactor_eq_of_isNullspaceBasis twoBlock_basis hId,
    fromCols_mul_fromBlocks_diag, toBlocks₁₁_fromBlocks_conj,
    gramMatrix_inv_fromCols_orthog_toBlocks₁₁ (twoBlock_gram_isUnit hId) (twoBlock_reparam_orthog
    horth), constrainedOlsCovFactor_def]
/-- **Two-block constrained orthogonal standard-error dominance** under `S_sq ≤ S_M_sq`. -/
theorem constrainedOlsSE_twoBlock_orthog_inl_le (hId : IsConstrainedIdentifiable (fromCols X_M X_I)
    (fromBlocks A_M 0 0 A_I)) (horth : ∀ θ_I : Θ_I → ℝ, A_I *ᵥ θ_I = 0 → X_Mᵀ *ᵥ (X_I *ᵥ θ_I) = 0)
    {S_sq S_M_sq : ℝ} (hS : S_sq ≤ S_M_sq) (j : Θ_M) : constrainedOlsSE (fromCols X_M X_I)
    (fromBlocks A_M 0 0 A_I) S_sq (Sum.inl j) ≤ constrainedOlsSE X_M A_M S_M_sq j := by
  rw [constrainedOlsSE_apply, constrainedOlsSE_apply, show constrainedOlsCovFactor _ _
      (Sum.inl j) (Sum.inl j) = constrainedOlsCovFactor X_M A_M j j by
    simpa [Matrix.toBlocks₁₁] using
      congrFun (congrFun (constrainedOlsCovFactor_twoBlock_orthog_toBlocks₁₁ hId horth) j) j]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS (constrainedOlsCovFactor_diag_nonneg _ _ _))
end TwoBlockInvariance
section ThreeBlockInvariance
variable {ι κ_star M_star M₀ Θ₀ M₁ Θ₁ : Type*} [Fintype ι] [Fintype Θ₀] [DecidableEq Θ₀] [Fintype
    Θ₁] {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι Θ₀ ℝ} {A₀ : Matrix M₀ Θ₀ ℝ} {X₁ : Matrix ι Θ₁
    ℝ} {A₁ : Matrix M₁ Θ₁ ℝ}
private lemma threeBlock_reparam_orthog [DecidableEq ι] [DecidableEq Θ₁]
    (horth : ∀ θ₁, A₁ *ᵥ θ₁ = 0 → X_starᵀ *ᵥ (residualMaker (X₀ * nullspaceBasisMatrix A₀) *ᵥ (X₁
      *ᵥ θ₁)) = 0) :
    X_starᵀ * (residualMaker (X₀ * nullspaceBasisMatrix A₀) * (X₁ * nullspaceBasisMatrix A₁)) =
      0 := eq_of_mulVec_eq fun u ↦ by
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact horth _ ((isNullspaceBasis_nullspaceBasisMatrix A₁).mulVec_mulVec_eq_zero u)
variable [Fintype κ_star]
private lemma threeBlock_basis_red [DecidableEq κ_star] : IsNullspaceBasis (fromBlocks (0 : Matrix
    M_star κ_star ℝ) 0 0 A₀) (fromBlocks (1 : Matrix κ_star κ_star ℝ) 0 0 (nullspaceBasisMatrix
    A₀)) := isNullspaceBasis_zero.fromBlocks (isNullspaceBasis_nullspaceBasisMatrix A₀)
private lemma threeBlock_basis_aug [DecidableEq κ_star] [DecidableEq Θ₁] : IsNullspaceBasis
    (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁)) (fromBlocks (1 : Matrix
    κ_star κ_star ℝ) 0 0 (fromBlocks (nullspaceBasisMatrix A₀) 0 0 (nullspaceBasisMatrix A₁))) :=
    isNullspaceBasis_zero.fromBlocks ((isNullspaceBasis_nullspaceBasisMatrix A₀).fromBlocks
    (isNullspaceBasis_nullspaceBasisMatrix A₁))
private lemma threeBlock_gram_aug [DecidableEq κ_star] [DecidableEq Θ₁] (hId :
    IsConstrainedIdentifiable (fromCols X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star
    κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁))) : IsUnit (gramMatrix (fromCols X_star (fromCols (X₀ *
    nullspaceBasisMatrix A₀) (X₁ * nullspaceBasisMatrix A₁)))).det := by
  simpa [fromCols_mul_fromBlocks_diag] using
    (isConstrainedIdentifiable_iff_isUnit_det threeBlock_basis_aug).mp hId
variable [DecidableEq ι]
/-- Reduced-model constrained identifiability from the three-block augmented model. -/
theorem isConstrainedIdentifiable_threeBlock_reduced (hId : IsConstrainedIdentifiable (fromCols
    X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁)))
    (horth : ∀ θ₁ : Θ₁ → ℝ, A₁ *ᵥ θ₁ = 0 → X_starᵀ *ᵥ (residualMaker (X₀ * nullspaceBasisMatrix A₀)
    *ᵥ (X₁ *ᵥ θ₁)) = 0) : IsConstrainedIdentifiable (fromCols X_star X₀) (fromBlocks (0 : Matrix
    M_star κ_star ℝ) 0 0 A₀) := by
  classical
  obtain ⟨hG₀₁, hM_full⟩ :=
    (isUnit_det_gramMatrix_fromCols_residualMaker_iff X_star _).mp (threeBlock_gram_aug hId)
  have hM_eq := residualMaker_fromCols_mul_eq_of_partialOrthog hG₀₁ (threeBlock_reparam_orthog
    horth)
  rw [isConstrainedIdentifiable_iff_isUnit_det threeBlock_basis_red, fromCols_mul_fromBlocks_diag,
    Matrix.mul_one]
  exact (isUnit_det_gramMatrix_fromCols_residualMaker_iff X_star (X₀ * nullspaceBasisMatrix A₀)).mpr
    ⟨isUnit_det_gramMatrix_fromCols_left hG₀₁, hM_eq ▸ hM_full⟩
variable [DecidableEq κ_star] [DecidableEq Θ₁]
/-- Schur-complement formula for the `κ_star × κ_star` top-left covariance-factor block. -/
theorem constrainedOlsCovFactor_twoBlock_unconstrained_toBlocks₁₁ (hId : IsConstrainedIdentifiable
    (fromCols X_star X₀) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀)) :
    (constrainedOlsCovFactor (fromCols X_star X₀) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0
    A₀)).toBlocks₁₁ = (gramMatrix (residualMaker (X₀ * nullspaceBasisMatrix A₀) * X_star))⁻¹ := by
  rw [constrainedOlsCovFactor_eq_of_isNullspaceBasis threeBlock_basis_red hId,
    fromCols_mul_fromBlocks_diag, Matrix.mul_one, toBlocks₁₁_fromBlocks_conj, Matrix.one_mul,
    transpose_one, Matrix.mul_one, gramMatrix_inv_fromCols_toBlocks₁₁ (by
      simpa [fromCols_mul_fromBlocks_diag] using
        (isConstrainedIdentifiable_iff_isUnit_det threeBlock_basis_red).mp hId)]
/-- **Three-block constrained partial-orthogonality estimator invariance** on `κ_star`. -/
theorem constrainedOlsEstimate_threeBlock_partialOrthog_inl (hId : IsConstrainedIdentifiable
    (fromCols X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀
    0 0 A₁))) (horth : ∀ θ₁ : Θ₁ → ℝ, A₁ *ᵥ θ₁ = 0 → X_starᵀ *ᵥ (residualMaker (X₀ *
    nullspaceBasisMatrix A₀) *ᵥ (X₁ *ᵥ θ₁)) = 0) (y : ι → ℝ) : constrainedOlsEstimate (fromCols
    X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁)) y
    ∘ Sum.inl = constrainedOlsEstimate (fromCols X_star X₀) (fromBlocks (0 : Matrix M_star κ_star
    ℝ) 0 0 A₀) y ∘ Sum.inl := by
  rw [constrainedOlsEstimate_eq_of_isNullspaceBasis threeBlock_basis_aug hId y,
    constrainedOlsEstimate_eq_of_isNullspaceBasis threeBlock_basis_red
      (isConstrainedIdentifiable_threeBlock_reduced hId horth) y]
  simp only [fromCols_mul_fromBlocks_diag, Matrix.mul_one]; ext j
  simpa only [Function.comp_apply, fromBlocks_mulVec, Sum.elim_inl, one_mulVec, zero_mulVec,
    add_zero] using congrFun (multipleOlsEstimate_fromCols_partialOrthog_inl (threeBlock_gram_aug
    hId) (threeBlock_reparam_orthog horth) y) j
/-- **Three-block constrained partial-orthogonality covariance-factor invariance** on `κ_star`. -/
theorem constrainedOlsCovFactor_threeBlock_partialOrthog_toBlocks₁₁ (hId :
    IsConstrainedIdentifiable (fromCols X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star
    κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁))) (horth : ∀ θ₁ : Θ₁ → ℝ, A₁ *ᵥ θ₁ = 0 → X_starᵀ *ᵥ
    (residualMaker (X₀ * nullspaceBasisMatrix A₀) *ᵥ (X₁ *ᵥ θ₁)) = 0) : (constrainedOlsCovFactor
    (fromCols X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀
    0 0 A₁))).toBlocks₁₁ = (constrainedOlsCovFactor (fromCols X_star X₀) (fromBlocks (0 : Matrix
    M_star κ_star ℝ) 0 0 A₀)).toBlocks₁₁ := by
  rw [constrainedOlsCovFactor_eq_of_isNullspaceBasis threeBlock_basis_aug hId,
    constrainedOlsCovFactor_eq_of_isNullspaceBasis threeBlock_basis_red
      (isConstrainedIdentifiable_threeBlock_reduced hId horth)]
  simpa only [fromCols_mul_fromBlocks_diag, Matrix.mul_one, toBlocks₁₁_fromBlocks_conj,
    Matrix.one_mul, transpose_one] using gramMatrix_inv_fromCols_partialOrthog_toBlocks₁₁
      (threeBlock_gram_aug hId) (threeBlock_reparam_orthog horth)
/-- **Three-block constrained partial-orthogonality SE dominance** under `S_sq ≤ S_M_sq`. -/
theorem constrainedOlsSE_threeBlock_partialOrthog_inl_le (hId : IsConstrainedIdentifiable (fromCols
    X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀ 0 0 A₁)))
    (horth : ∀ θ₁ : Θ₁ → ℝ, A₁ *ᵥ θ₁ = 0 → X_starᵀ *ᵥ (residualMaker (X₀ * nullspaceBasisMatrix A₀)
    *ᵥ (X₁ *ᵥ θ₁)) = 0) {S_sq S_M_sq : ℝ} (hS : S_sq ≤ S_M_sq) (j : κ_star) : constrainedOlsSE
    (fromCols X_star (fromCols X₀ X₁)) (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 (fromBlocks A₀
    0 0 A₁)) S_sq (Sum.inl j) ≤ constrainedOlsSE (fromCols X_star X₀) (fromBlocks (0 : Matrix
    M_star κ_star ℝ) 0 0 A₀) S_M_sq (Sum.inl j) := by
  rw [constrainedOlsSE_apply, constrainedOlsSE_apply, show constrainedOlsCovFactor _ _
      (Sum.inl j) (Sum.inl j) = constrainedOlsCovFactor (fromCols X_star X₀)
        (fromBlocks (0 : Matrix M_star κ_star ℝ) 0 0 A₀) (Sum.inl j) (Sum.inl j) by
    simpa [Matrix.toBlocks₁₁] using congrFun
      (congrFun (constrainedOlsCovFactor_threeBlock_partialOrthog_toBlocks₁₁ hId horth) j) j]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS (constrainedOlsCovFactor_diag_nonneg _ _ _))
end ThreeBlockInvariance
private lemma eq_sampleMean_of_forall_sum_sq_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι →
    ℝ) {α₀ : ℝ} (hmin : ∀ a : ℝ, (∑ i : ι, (r i - α₀) ^ 2) ≤ ∑ i : ι, (r i - a) ^ 2) : α₀ =
    sampleMean r := by
  have hdecomp : (∑ i : ι, (r i - α₀) ^ 2) =
      (∑ i : ι, (r i - sampleMean r) ^ 2) + (Fintype.card ι : ℝ) * (sampleMean r - α₀) ^ 2 := by
    have hpt : ∀ i, (r i - α₀) ^ 2 = centerVec r i ^ 2 + 2 * (sampleMean r - α₀) * centerVec r i +
        (sampleMean r - α₀) ^ 2 := fun i ↦ by rw [centerVec_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centerVec, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, centerVec_apply]
  have hle := hmin (sampleMean r); have hsq : (sampleMean r - α₀) ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith) (Nat.cast_pos.mpr Fintype.card_pos)) (sq_nonneg _)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
section VariationalIntercept
variable {ι J K : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Fintype K] [LinearOrder K] {L : K →
    Type*} [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
/-- Sample mean of `catModifiedReg α₀ α β 0 γCat (x i) (C i)` equals `α₀` under empirical ABCs. -/
theorem sampleMean_catModifiedReg_eq_intercept {x : ι → J → ℝ} {C : ι → ∀ k : K, L k} (hx : ∀ j :
    J, sampleMean (fun i ↦ x i j) = 0) {β : ∀ k : K, L k → ℝ} {γCat : ∀ k k' : K, L k → L k' → ℝ}
    (hβ : IsAbcMain (sampleJointProp C) β) (hγCat : IsAbcCatCat (sampleJointProp C) γCat) (α₀ : ℝ)
    (α : J → ℝ) : sampleMean (fun i ↦ catModifiedReg α₀ α β 0 γCat (x i) (C i)) = α₀ := by
  have hsplit (i) : catModifiedReg α₀ α β 0 γCat (x i) (C i) = (∑ j, x i j * α j) +
      catModifiedReg α₀ α β 0 γCat 0 (C i) := by simp [catModifiedReg_apply]; ring
  have hcts : (∑ i : ι, ∑ j : J, x i j * α j) / (Fintype.card ι : ℝ) = 0 := by
    rw [Finset.sum_comm, Finset.sum_div]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, mul_div_right_comm, ← sampleMean_apply, hx j, zero_mul]
  rw [sampleMean_apply]; simp_rw [hsplit, Finset.sum_add_distrib, add_div, hcts, zero_add,
    fiberwise_sum_sampleJointProp C, sample_abc_intercept_eq_expectation hβ hγCat α₀ α 0]
/-- Variational OLS intercept invariance under abundance-based constraints: for centered continuous
covariates and zero categorical-continuous interactions, any ABC-constrained least-squares minimizer
has intercept equal to `sampleMean y`. -/
theorem thm_intercept_variational {x : ι → J → ℝ} {C : ι → ∀ k : K, L k} (y : ι → ℝ) (hx : ∀ j : J,
    sampleMean (fun i ↦ x i j) = 0) (E : K → K → Prop) {αhat₀ : ℝ} {αhat : J → ℝ} {βhat : ∀ k : K,
    L k → ℝ} {γCatHat : ∀ k k' : K, L k → L k' → ℝ} (hβ : IsAbcMain (sampleJointProp C) βhat)
    (hγCat : IsAbcCatCat (sampleJointProp C) γCatHat) (hE : ∀ k k' : K, ¬ E k k' → γCatHat k k' =
    0) (hmin : ∀ (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ),
    IsAbcMain (sampleJointProp C) β → IsAbcCatCat (sampleJointProp C) γCat → (∀ k k' : K, ¬ E k k'
    → γCat k k' = 0) → (∑ i : ι, (y i - catModifiedReg αhat₀ αhat βhat 0 γCatHat (x i) (C i)) ^ 2)
    ≤ ∑ i : ι, (y i - catModifiedReg α₀ α β 0 γCat (x i) (C i)) ^ 2) : αhat₀ = sampleMean y := by
  let g : ι → ℝ := fun i ↦ catModifiedReg 0 αhat βhat 0 γCatHat (x i) (C i)
  have hmin_a : ∀ a : ℝ, (∑ i, ((y i - g i) - αhat₀) ^ 2) ≤ ∑ i, ((y i - g i) - a) ^ 2 := fun a ↦ by
    have hpt : ∀ b i, y i - catModifiedReg b αhat βhat 0 γCatHat (x i) (C i) = (y i - g i) - b :=
      fun b i ↦ by simp only [g, catModifiedReg_apply]; ring
    simpa only [hpt] using hmin a αhat βhat γCatHat hβ hγCat hE
  rw [eq_sampleMean_of_forall_sum_sq_sub_le (fun i ↦ y i - g i) hmin_a]
  have hg : sampleMean g = 0 := sampleMean_catModifiedReg_eq_intercept hx hβ hγCat 0 αhat
  rw [sampleMean_apply] at hg; simp [sampleMean_apply, Finset.sum_sub_distrib, sub_div, hg]
end VariationalIntercept
/-- Parameter coordinate type for `catModifiedReg` without continuous-categorical interactions. -/
abbrev NoCtsIntCoord (J K : Type*) [LT K] (L : K → Type*) (E : K → K → Prop) :=
  Fin 1 ⊕ J ⊕ ((Σ k : K, L k) ⊕ (Σ p : {p : K × K // p.1 < p.2 ∧ E p.1 p.2}, L p.1.1 × L p.1.2))
/-- Canonical `DecidableEq` instance on `NoCtsIntCoord J K L E`. -/
scoped instance instDecidableEqNoCtsIntCoord {J K : Type*} [DecidableEq J] [LinearOrder K]
    {L : K → Type*} [∀ k, DecidableEq (L k)] {E : K → K → Prop} :
    DecidableEq (NoCtsIntCoord J K L E) :=
  let _ : DecidableEq ((Σ k, L k) ⊕
      (Σ p : {p : K × K // p.1 < p.2 ∧ E p.1 p.2}, L p.1.1 × L p.1.2)) := inferInstance
  inferInstanceAs (DecidableEq (Fin 1 ⊕ J ⊕ _))
/-- Row index type for the empirical ABC constraint matrix on `NoCtsIntCoord J K L E`. -/
abbrev NoCtsIntRow (K : Type*) [LT K] (L : K → Type*) (E : K → K → Prop) :=
  K ⊕ (Σ p : {p : K × K // p.1 < p.2 ∧ E p.1 p.2}, L p.1.2 ⊕ L p.1.1)
/-- Categorical main-effect family extracted from `θ : NoCtsIntCoord J K L E → ℝ`. -/
def noCtsIntCatMain {J K : Type*} [LT K] {L : K → Type*} {E : K → K → Prop}
    (θ : NoCtsIntCoord J K L E → ℝ) (k : K) (ℓ : L k) : ℝ :=
  θ (.inr (.inr (.inl ⟨k, ℓ⟩)))
/-- Categorical-categorical interaction family extracted from `θ : NoCtsIntCoord J K L E → ℝ`. -/
def noCtsIntCatPair {J K : Type*} [LinearOrder K] {L : K → Type*} {E : K → K → Prop}
    [DecidableRel E] (θ : NoCtsIntCoord J K L E → ℝ) (k k' : K) (ℓ : L k) (ℓ' : L k') : ℝ :=
  if h : k < k' ∧ E k k' then θ (.inr (.inr (.inr ⟨⟨(k, k'), h⟩, (ℓ, ℓ')⟩))) else 0
private def noCtsIntVec {J K : Type*} [LT K] {L : K → Type*} (E : K → K → Prop) (α₀ : ℝ)
    (α : J → ℝ) (β : ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ) :
    NoCtsIntCoord J K L E → ℝ :=
  Sum.elim (fun _ ↦ α₀) (Sum.elim α (Sum.elim (fun s ↦ β s.1 s.2)
    (fun s ↦ γCat s.1.1.1 s.1.1.2 s.2.1 s.2.2)))
/-- Explicit design matrix of `catModifiedReg` without continuous-categorical interactions. -/
def noCtsIntDesignMatrix {ι J K : Type*} [LT K] {L : K → Type*} [∀ k, DecidableEq (L k)]
    (E : K → K → Prop) (x : ι → J → ℝ) (C : ι → ∀ k : K, L k) :
    Matrix ι (NoCtsIntCoord J K L E) ℝ :=
  Matrix.of fun i ↦ Sum.elim (fun _ ↦ 1) (Sum.elim (x i) (Sum.elim
    (fun s ↦ if C i s.1 = s.2 then 1 else 0)
    (fun s ↦ if C i s.1.1.1 = s.2.1 ∧ C i s.1.1.2 = s.2.2 then 1 else 0)))
/-- Explicit empirical ABC constraint matrix encoding `IsAbcMain` and `IsAbcCatCat`. -/
noncomputable def noCtsIntAbcMatrix {ι J K : Type*} [Fintype ι] [LinearOrder K] {L : K → Type*}
    [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)] (E : K → K → Prop)
    (C : ι → ∀ k : K, L k) : Matrix (NoCtsIntRow K L E) (NoCtsIntCoord J K L E) ℝ :=
  Matrix.of (Sum.elim
    (fun k ↦ Sum.elim 0 (Sum.elim 0 fun c ↦ ∑ ℓ : L k,
      if c = .inl ⟨k, ℓ⟩ then sampleMarginalProp C k ℓ else 0))
    (fun r ↦ Sum.elim
      (fun ℓ₂ ↦ Sum.elim 0 (Sum.elim 0 fun c ↦ ∑ ℓ₁ : L r.1.1.1,
        if c = .inr ⟨r.1, (ℓ₁, ℓ₂)⟩ then samplePairProp C r.1.1.1 r.1.1.2 ℓ₁ ℓ₂ else 0))
      (fun ℓ₁ ↦ Sum.elim 0 (Sum.elim 0 fun c ↦ ∑ ℓ₂ : L r.1.1.2,
        if c = .inr ⟨r.1, (ℓ₁, ℓ₂)⟩ then samplePairProp C r.1.1.1 r.1.1.2 ℓ₁ ℓ₂ else 0))
      r.2))
section MatrixIntercept
variable {ι J K : Type*} [Fintype J] [Fintype K] [LinearOrder K] {L : K → Type*} [∀ k, Fintype (L
    k)] [∀ k, DecidableEq (L k)]
/-- Multiplying `noCtsIntDesignMatrix E x C` by `θ` evaluates `catModifiedReg` with `γCts = 0`. -/
theorem noCtsIntDesignMatrix_mulVec {E : K → K → Prop} [DecidableRel E] (x : ι → J → ℝ)
    (C : ι → ∀ k : K, L k) (θ : NoCtsIntCoord J K L E → ℝ) (i : ι) :
    (noCtsIntDesignMatrix E x C *ᵥ θ) i = catModifiedReg (θ (.inl 0)) (fun j ↦ θ (.inr (.inl j)))
      (noCtsIntCatMain θ) 0 (noCtsIntCatPair θ) (x i) (C i) := by
  rw [Matrix.mulVec, dotProduct]; simp only [Fintype.sum_sum_type, Fintype.sum_unique,
    Fin.default_eq_zero, Fintype.sum_sigma, Fintype.sum_prod_type, noCtsIntDesignMatrix,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, one_mul]
  have hm : (∑ k, ∑ ℓ, (if C i k = ℓ then (1 : ℝ) else 0) * θ (.inr (.inr (.inl ⟨k, ℓ⟩)))) =
      ∑ k, noCtsIntCatMain θ k (C i k) := by simp [noCtsIntCatMain]
  have hp (p : {p : K × K // p.1 < p.2 ∧ E p.1 p.2}) :
      (∑ ℓ, ∑ ℓ', (if C i p.1.1 = ℓ ∧ C i p.1.2 = ℓ' then (1 : ℝ) else 0) *
        θ (.inr (.inr (.inr ⟨p, (ℓ, ℓ')⟩)))) =
      noCtsIntCatPair θ p.1.1 p.1.2 (C i p.1.1) (C i p.1.2) := by
    simp [ite_and, noCtsIntCatPair, p.2]
  have hsub : (∑ p : {p : K × K // p.1 < p.2 ∧ E p.1 p.2},
      noCtsIntCatPair θ p.1.1 p.1.2 (C i p.1.1) (C i p.1.2)) =
      ∑ q ∈ Finset.univ.filter (fun q : K × K ↦ q.1 < q.2),
        noCtsIntCatPair θ q.1 q.2 (C i q.1) (C i q.2) := by
    rw [(Finset.sum_subtype (Finset.univ.filter fun q : K × K ↦ q.1 < q.2 ∧ E q.1 q.2)
      (by simp) fun q : K × K ↦ noCtsIntCatPair θ q.1 q.2 (C i q.1) (C i q.2)).symm]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h1 : q.1 < q.2 <;> by_cases h2 : E q.1 q.2 <;> simp [h1, h2, noCtsIntCatPair]
  simp_rw [hm, hp, hsub, catModifiedReg_apply, Finset.sum_filter, Fintype.sum_prod_type,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero]; ring
private lemma sum_catCoord_indicator {E : K → K → Prop} [DecidableRel E] {α : Type*} [Fintype α]
    (f : α → (Σ k : K, L k) ⊕ (Σ p : {p : K × K // p.1 < p.2 ∧ E p.1 p.2}, L p.1.1 × L p.1.2))
    (w : α → ℝ) (θ : NoCtsIntCoord J K L E → ℝ) :
    (∑ coord : NoCtsIntCoord J K L E, Sum.elim (0 : Fin 1 → ℝ) (Sum.elim (0 : J → ℝ)
      (fun c ↦ ∑ a : α, if c = f a then w a else 0)) coord * θ coord) =
    ∑ a : α, w a * θ (.inr (.inr (f a))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.sum_mul, ite_mul]; rw [Finset.sum_comm]; simp
/-- The kernel `{θ | noCtsIntAbcMatrix E C *ᵥ θ = 0}` coincides with empirical ABCs. -/
theorem noCtsIntAbcMatrix_mulVec_eq_zero_iff [Fintype ι] {E : K → K → Prop} [DecidableRel E]
    (C : ι → ∀ k : K, L k) (θ : NoCtsIntCoord J K L E → ℝ) :
    noCtsIntAbcMatrix E C *ᵥ θ = 0 ↔
      IsAbcMain (sampleJointProp C) (noCtsIntCatMain θ) ∧
      IsAbcCatCat (sampleJointProp C) (noCtsIntCatPair θ) := by
  have hrow_main : ∀ k, (noCtsIntAbcMatrix E C *ᵥ θ) (.inl k) =
      ∑ ℓ, sampleMarginalProp C k ℓ * noCtsIntCatMain θ k ℓ := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, noCtsIntAbcMatrix, Matrix.of_apply, Sum.elim_inl]
    exact sum_catCoord_indicator (fun ℓ ↦ .inl ⟨k, ℓ⟩) (sampleMarginalProp C k) θ
  have hrow_p1 : ∀ p ℓ₂, (noCtsIntAbcMatrix E C *ᵥ θ) (.inr ⟨p, .inl ℓ₂⟩) = ∑ ℓ₁,
      samplePairProp C p.1.1 p.1.2 ℓ₁ ℓ₂ * noCtsIntCatPair θ p.1.1 p.1.2 ℓ₁ ℓ₂ := fun p ℓ₂ ↦ by
    simp only [Matrix.mulVec, dotProduct, noCtsIntAbcMatrix, Matrix.of_apply, Sum.elim_inr,
      Sum.elim_inl]
    exact (sum_catCoord_indicator (fun ℓ₁ ↦ .inr ⟨p, (ℓ₁, ℓ₂)⟩) (fun ℓ₁ ↦ samplePairProp C p.1.1
      p.1.2 ℓ₁ ℓ₂) θ).trans (Finset.sum_congr rfl fun _ _ ↦ by simp [noCtsIntCatPair, p.2])
  have hrow_p2 : ∀ p ℓ₁, (noCtsIntAbcMatrix E C *ᵥ θ) (.inr ⟨p, .inr ℓ₁⟩) = ∑ ℓ₂,
      samplePairProp C p.1.1 p.1.2 ℓ₁ ℓ₂ * noCtsIntCatPair θ p.1.1 p.1.2 ℓ₁ ℓ₂ := fun p ℓ₁ ↦ by
    simp only [Matrix.mulVec, dotProduct, noCtsIntAbcMatrix, Matrix.of_apply, Sum.elim_inr]
    exact (sum_catCoord_indicator (fun ℓ₂ ↦ .inr ⟨p, (ℓ₁, ℓ₂)⟩) (fun ℓ₂ ↦ samplePairProp C p.1.1
      p.1.2 ℓ₁ ℓ₂) θ).trans (Finset.sum_congr rfl fun _ _ ↦ by simp [noCtsIntCatPair, p.2])
  rw [funext_iff, isAbcMain_iff_marginal, isAbcCatCat_iff]
  simp_rw [marginalWeight_sampleJointProp, isAbcCatCatPair_iff_joint (pairWeight_nonneg
    (sampleJointProp_nonneg C) _ _), isAbcCatCatJoint_iff, pairWeight_sampleJointProp]
  refine ⟨fun h0 ↦ ⟨fun k ↦ by rw [← hrow_main k, h0 (.inl k), Pi.zero_apply], fun k k' hk ↦ ?_⟩,
    fun ⟨hmain, hpair⟩ ↦ fun
      | .inl k => (hrow_main k).trans (hmain k)
      | .inr ⟨⟨(k, k'), hk, hE⟩, .inl ℓ₂⟩ =>
          (hrow_p1 ⟨(k, k'), hk, hE⟩ ℓ₂).trans ((hpair k k' hk).1 ℓ₂)
      | .inr ⟨⟨(k, k'), hk, hE⟩, .inr ℓ₁⟩ =>
          (hrow_p2 ⟨(k, k'), hk, hE⟩ ℓ₁).trans ((hpair k k' hk).2 ℓ₁)⟩
  by_cases hE : E k k'
  · exact ⟨fun ℓ₂ ↦ (hrow_p1 ⟨(k, k'), hk, hE⟩ ℓ₂).symm.trans (h0 (.inr ⟨⟨(k, k'), hk, hE⟩,
      .inl ℓ₂⟩)), fun ℓ₁ ↦ (hrow_p2 ⟨(k, k'), hk, hE⟩ ℓ₁).symm.trans
      (h0 (.inr ⟨⟨(k, k'), hk, hE⟩, .inr ℓ₁⟩))⟩
  · exact ⟨fun ℓ₂ ↦ Finset.sum_eq_zero fun ℓ₁ _ ↦ by simp [noCtsIntCatPair, hE],
      fun ℓ₁ ↦ Finset.sum_eq_zero fun ℓ₂ _ ↦ by simp [noCtsIntCatPair, hE]⟩
/-- Constrained OLS intercept invariance under abundance-based constraints: when continuous
covariates are centered and categorical-continuous interactions are absent, the intercept coordinate
of `constrainedOlsEstimate` equals `sampleMean y`. -/
theorem thm_intercept_constrainedOls [Fintype ι] [Nonempty ι] [DecidableEq J] (E : K → K → Prop)
    [DecidableRel E] {x : ι → J → ℝ} {C : ι → ∀ k : K, L k} (y : ι → ℝ)
    (hx : ∀ j : J, sampleMean (fun i ↦ x i j) = 0)
    (hId : IsConstrainedIdentifiable (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C)) :
    constrainedOlsEstimate (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) y (.inl 0) =
      sampleMean y := by
  let θhat := constrainedOlsEstimate (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) y
  obtain ⟨hker, hmin_ker⟩ := (isMinOn_olsObjective_ker_iff_eq_constrainedOlsEstimate hId y
    θhat).mpr rfl
  obtain ⟨hβ, hγCat⟩ := (noCtsIntAbcMatrix_mulVec_eq_zero_iff C θhat).mp hker
  have hE (k k') (h : ¬ E k k') : noCtsIntCatPair θhat k k' = 0 := by ext; simp [noCtsIntCatPair, h]
  refine thm_intercept_variational (αhat := fun j ↦ θhat (.inr (.inl j))) y hx E hβ hγCat hE
    fun α₀ α β γCat hβ' hγ' hEγ ↦ ?_
  let θ := noCtsIntVec E α₀ α β γCat; have hcat_main : noCtsIntCatMain θ = β := rfl
  have hcat_pair_lt : ∀ k k', k < k' → noCtsIntCatPair θ k k' = γCat k k' := fun k k' hk ↦ by
    by_cases hkE : E k k'
    · ext; simp [θ, noCtsIntCatPair, noCtsIntVec, hk, hkE]
    · ext; simp [noCtsIntCatPair, hkE, hEγ k k' hkE]
  have hγ_θ : IsAbcCatCat (sampleJointProp C) (noCtsIntCatPair θ) := by
    rw [isAbcCatCat_iff] at hγ' ⊢; intro k k' hk; rw [hcat_pair_lt k k' hk]; exact hγ' k k' hk
  have hreg_eq : ∀ i, (noCtsIntDesignMatrix E x C *ᵥ θ) i =
      catModifiedReg α₀ α β 0 γCat (x i) (C i) := fun i ↦ by
    rw [noCtsIntDesignMatrix_mulVec, show θ (.inl 0) = α₀ from rfl,
      show (fun j ↦ θ (.inr (.inl j))) = α from rfl, hcat_main]; simp only [catModifiedReg_apply]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' hk' ↦
      by rw [hcat_pair_lt k k' (Finset.mem_filter.mp hk').2])
  have hle : olsObjective (noCtsIntDesignMatrix E x C) y θhat ≤
      olsObjective (noCtsIntDesignMatrix E x C) y θ :=
    hmin_ker ((noCtsIntAbcMatrix_mulVec_eq_zero_iff C θ).mpr ⟨hcat_main ▸ hβ', hγ_θ⟩)
  simpa only [olsObjective_def, noCtsIntDesignMatrix_mulVec x C θhat, θhat, hreg_eq] using hle
/-- Concrete unbalanced 5-observation witness for `IsQrConstraintDecomp` and
`thm_intercept_constrainedOls`, verifying joint satisfiability of centered continuous covariates,
empirical ABC constrained identifiability, non-constant outcomes, and `hat α₀ = sampleMean y`. -/
theorem thm_intercept_nonvacuity_witness :
    (∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (Q₁ Q_pi : Matrix (Fin 2) (Fin 1) ℝ)
        (R₁ : Matrix (Fin 1) (Fin 1) ℝ), IsQrConstraintDecomp A Q₁ Q_pi R₁) ∧
    let E : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
    ∃ (x : Fin 5 → Fin 1 → ℝ) (C : Fin 5 → ∀ _ : Fin 2, Fin 2) (y : Fin 5 → ℝ),
      (∀ j : Fin 1, sampleMean (fun i ↦ x i j) = 0) ∧
      IsConstrainedIdentifiable (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) ∧
      y 0 ≠ y 1 ∧
      constrainedOlsEstimate (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) y (.inl 0) =
        sampleMean y := by
  refine ⟨⟨Matrix.of fun _ j ↦ if j = 0 then 3 / 5 else 4 / 5,
      Matrix.of fun j _ ↦ if j = 0 then 3 / 5 else 4 / 5,
      Matrix.of fun j _ ↦ if j = 0 then -(4 / 5) else 3 / 5, 1, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, fun i j h ↦ by fin_cases i; fin_cases j; exact absurd h (lt_irrefl 0),
      by simp⟩
    · rw [fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, fromCols, Function.swap] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, fromCols, Function.swap] <;> norm_num
  · intro E
    let C : Fin 5 → ∀ _ : Fin 2, Fin 2 := ![![0, 0], ![0, 1], ![1, 0], ![1, 0], ![1, 1]]
    let x : Fin 5 → Fin 1 → ℝ := Matrix.of fun i _ ↦ (![1, -1, 2, -2, 0] : Fin 5 → ℝ) i
    let y : Fin 5 → ℝ := ![3, 1, 6, 2, 3]
    have hx : ∀ j : Fin 1, sampleMean (fun i ↦ x i j) = 0 := fun j ↦ by
      fin_cases j; simp only [sampleMean_apply, Fin.sum_univ_five, x]; norm_num
    have hfm00 : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 0) = {0, 1} := by decide
    have hfm01 : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 1) = {2, 3, 4} := by decide
    have hfm10 : (Finset.univ.filter fun i : Fin 5 ↦ C i 1 = 0) = {0, 2, 3} := by decide
    have hfm11 : (Finset.univ.filter fun i : Fin 5 ↦ C i 1 = 1) = {1, 4} := by decide
    have hfp00 : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 0 ∧ C i 1 = 0) = {0} := by decide
    have hfp01 : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 0 ∧ C i 1 = 1) = {1} := by decide
    have hfp10 : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 1 ∧ C i 1 = 0) = {2, 3} := by decide
    have hfp11 : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 1 ∧ C i 1 = 1) = {4} := by decide
    have hm00 : sampleMarginalProp C 0 0 = 2 / 5 := by
      simp only [sampleMarginalProp_apply, hfm00]; norm_num
    have hm01 : sampleMarginalProp C 0 1 = 3 / 5 := by
      simp only [sampleMarginalProp_apply, hfm01]; norm_num
    have hm10 : sampleMarginalProp C 1 0 = 3 / 5 := by
      simp only [sampleMarginalProp_apply, hfm10]; norm_num
    have hm11 : sampleMarginalProp C 1 1 = 2 / 5 := by
      simp only [sampleMarginalProp_apply, hfm11]; norm_num
    have hp00 : samplePairProp C 0 1 0 0 = 1 / 5 := by
      simp only [samplePairProp_apply, hfp00]; norm_num
    have hp01 : samplePairProp C 0 1 0 1 = 1 / 5 := by
      simp only [samplePairProp_apply, hfp01]; norm_num
    have hp10 : samplePairProp C 0 1 1 0 = 2 / 5 := by
      simp only [samplePairProp_apply, hfp10]; norm_num
    have hp11 : samplePairProp C 0 1 1 1 = 1 / 5 := by
      simp only [samplePairProp_apply, hfp11]; norm_num
    have hId : IsConstrainedIdentifiable (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) :=
      by
      intro θ hX hA
      obtain ⟨hβ, hγ⟩ := (noCtsIntAbcMatrix_mulVec_eq_zero_iff C θ).mp hA
      have hβ0 := (isAbcMain_iff_marginal _ _).mp hβ 0
      have hβ1 := (isAbcMain_iff_marginal _ _).mp hβ 1
      simp_rw [marginalWeight_sampleJointProp] at hβ0 hβ1
      rw [Fin.sum_univ_two, hm00, hm01] at hβ0
      rw [Fin.sum_univ_two, hm10, hm11] at hβ1
      obtain ⟨hγ1, hγ2⟩ := (isAbcCatCatPair_iff_joint (pairWeight_nonneg
        (sampleJointProp_nonneg C) 0 1) _).mp ((isAbcCatCat_iff _ _).mp hγ 0 1 (by decide))
      have ha0 := hγ1 0; have ha1 := hγ1 1; have hb0 := hγ2 0; have hb1 := hγ2 1
      simp_rw [pairWeight_sampleJointProp, Fin.sum_univ_two] at ha0 ha1 hb0 hb1
      rw [hp00, hp10] at ha0; rw [hp01, hp11] at ha1
      rw [hp00, hp01] at hb0; rw [hp10, hp11] at hb1
      have h01 : (0 : Fin 2) < 1 ∧ E 0 1 := ⟨by decide, trivial⟩
      have hf01 : (Finset.univ.filter ((0 : Fin 2) < ·)) = {1} := by decide
      have hf11 : (Finset.univ.filter ((1 : Fin 2) < ·)) = ∅ := by decide
      have r0 := congrFun hX 0; have r1 := congrFun hX 1; have r2 := congrFun hX 2
      have r3 := congrFun hX 3; have r4 := congrFun hX 4
      rw [noCtsIntDesignMatrix_mulVec] at r0 r1 r2 r3 r4
      simp only [catModifiedReg_apply, Fintype.sum_unique, Fin.default_eq_zero, Fin.sum_univ_two,
        hf01, hf11, Finset.sum_singleton, Finset.sum_empty, add_zero, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, noCtsIntCatMain, noCtsIntCatPair, h01, C, x]
        at r0 r1 r2 r3 r4
      norm_num at r0 r1 r2 r3 r4
      simp [noCtsIntCatMain, noCtsIntCatPair, E] at hβ0 hβ1 ha0 ha1 hb0 hb1
      ext (i | j | (⟨k, ℓ⟩ | ⟨⟨⟨k, k'⟩, hk, _⟩, ⟨ℓ, ℓ'⟩⟩))
      · fin_cases i; simp only [Fin.zero_eta, Pi.zero_apply]; linarith
      · fin_cases j; simp only [Fin.zero_eta, Pi.zero_apply]; linarith
      · fin_cases k <;> fin_cases ℓ <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]; linarith)
      · fin_cases k <;> fin_cases k'
        · exact absurd hk (lt_irrefl 0)
        · fin_cases ℓ <;> fin_cases ℓ' <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]; linarith)
        · exact absurd hk (by decide)
        · exact absurd hk (lt_irrefl 1)
    refine ⟨x, C, y, hx, hId, by norm_num [y], thm_intercept_constrainedOls E y hx hId⟩
/-- Concrete 6-observation `K = Fin 3` witness for `thm_intercept_constrainedOls` with a
strictly partial interaction graph `E := fun a b ↦ a = 0 ∧ b = 1` (omitting `(0, 2)` and
`(1, 2)`). -/
theorem thm_intercept_partialE_witness :
    let E : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 0 ∧ b = 1
    ∃ (x : Fin 6 → Fin 1 → ℝ) (C : Fin 6 → ∀ _ : Fin 3, Fin 2) (y : Fin 6 → ℝ),
      (∀ j : Fin 1, sampleMean (fun i ↦ x i j) = 0) ∧
      IsConstrainedIdentifiable (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) ∧
      y 0 ≠ y 1 ∧
      constrainedOlsEstimate (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) y (.inl 0) =
        sampleMean y := by
  intro E
  let C : Fin 6 → ∀ _ : Fin 3, Fin 2 :=
    ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]
  let x : Fin 6 → Fin 1 → ℝ := Matrix.of fun i _ ↦ (![1, -1, 0, 0, 0, 0] : Fin 6 → ℝ) i
  let y : Fin 6 → ℝ := ![1, 3, 2, 4, 5, 3]
  have hx : ∀ j : Fin 1, sampleMean (fun i ↦ x i j) = 0 := fun j ↦ by
    fin_cases j; simp only [sampleMean_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, x]; norm_num
  have hfm00 : (Finset.univ.filter fun i : Fin 6 ↦ C i 0 = 0) = {0, 1, 2} := by decide
  have hfm01 : (Finset.univ.filter fun i : Fin 6 ↦ C i 0 = 1) = {3, 4, 5} := by decide
  have hfm10 : (Finset.univ.filter fun i : Fin 6 ↦ C i 1 = 0) = {0, 1, 3} := by decide
  have hfm11 : (Finset.univ.filter fun i : Fin 6 ↦ C i 1 = 1) = {2, 4, 5} := by decide
  have hfm20 : (Finset.univ.filter fun i : Fin 6 ↦ C i 2 = 0) = {0, 1, 2, 3, 4} := by decide
  have hfm21 : (Finset.univ.filter fun i : Fin 6 ↦ C i 2 = 1) = {5} := by decide
  have hfp00 : (Finset.univ.filter fun i : Fin 6 ↦ C i 0 = 0 ∧ C i 1 = 0) = {0, 1} := by decide
  have hfp01 : (Finset.univ.filter fun i : Fin 6 ↦ C i 0 = 0 ∧ C i 1 = 1) = {2} := by decide
  have hfp10 : (Finset.univ.filter fun i : Fin 6 ↦ C i 0 = 1 ∧ C i 1 = 0) = {3} := by decide
  have hfp11 : (Finset.univ.filter fun i : Fin 6 ↦ C i 0 = 1 ∧ C i 1 = 1) = {4, 5} := by decide
  have hm00 : sampleMarginalProp C 0 0 = 3 / 6 := by
    simp only [sampleMarginalProp_apply, hfm00]; norm_num
  have hm01 : sampleMarginalProp C 0 1 = 3 / 6 := by
    simp only [sampleMarginalProp_apply, hfm01]; norm_num
  have hm10 : sampleMarginalProp C 1 0 = 3 / 6 := by
    simp only [sampleMarginalProp_apply, hfm10]; norm_num
  have hm11 : sampleMarginalProp C 1 1 = 3 / 6 := by
    simp only [sampleMarginalProp_apply, hfm11]; norm_num
  have hm20 : sampleMarginalProp C 2 0 = 5 / 6 := by
    simp only [sampleMarginalProp_apply, hfm20]; norm_num
  have hm21 : sampleMarginalProp C 2 1 = 1 / 6 := by
    simp only [sampleMarginalProp_apply, hfm21]; norm_num
  have hp00 : samplePairProp C 0 1 0 0 = 2 / 6 := by
    simp only [samplePairProp_apply, hfp00]; norm_num
  have hp01 : samplePairProp C 0 1 0 1 = 1 / 6 := by
    simp only [samplePairProp_apply, hfp01]; norm_num
  have hp10 : samplePairProp C 0 1 1 0 = 1 / 6 := by
    simp only [samplePairProp_apply, hfp10]; norm_num
  have hp11 : samplePairProp C 0 1 1 1 = 2 / 6 := by
    simp only [samplePairProp_apply, hfp11]; norm_num
  have hId : IsConstrainedIdentifiable (noCtsIntDesignMatrix E x C) (noCtsIntAbcMatrix E C) := by
    intro θ hX hA
    obtain ⟨hβ, hγ⟩ := (noCtsIntAbcMatrix_mulVec_eq_zero_iff C θ).mp hA
    have hβ0 := (isAbcMain_iff_marginal _ _).mp hβ 0
    have hβ1 := (isAbcMain_iff_marginal _ _).mp hβ 1
    have hβ2 := (isAbcMain_iff_marginal _ _).mp hβ 2
    simp_rw [marginalWeight_sampleJointProp] at hβ0 hβ1 hβ2
    rw [Fin.sum_univ_two, hm00, hm01] at hβ0
    rw [Fin.sum_univ_two, hm10, hm11] at hβ1
    rw [Fin.sum_univ_two, hm20, hm21] at hβ2
    obtain ⟨hγ1, hγ2⟩ := (isAbcCatCatPair_iff_joint (pairWeight_nonneg
      (sampleJointProp_nonneg C) 0 1) _).mp ((isAbcCatCat_iff _ _).mp hγ 0 1 (by decide))
    have ha0 := hγ1 0; have ha1 := hγ1 1; have hb0 := hγ2 0; have hb1 := hγ2 1
    simp_rw [pairWeight_sampleJointProp, Fin.sum_univ_two] at ha0 ha1 hb0 hb1
    rw [hp00, hp10] at ha0; rw [hp01, hp11] at ha1
    rw [hp00, hp01] at hb0; rw [hp10, hp11] at hb1
    have h01 : (0 : Fin 3) < 1 ∧ E 0 1 := ⟨by decide, rfl, rfl⟩
    have hf0 : (Finset.univ.filter ((0 : Fin 3) < ·)) = {1, 2} := by decide
    have hf1 : (Finset.univ.filter ((1 : Fin 3) < ·)) = {2} := by decide
    have hf2 : (Finset.univ.filter ((2 : Fin 3) < ·)) = ∅ := by decide
    have r0 := congrFun hX 0; have r1 := congrFun hX 1; have r2 := congrFun hX 2
    have r3 := congrFun hX 3; have r4 := congrFun hX 4; have r5 := congrFun hX 5
    rw [noCtsIntDesignMatrix_mulVec] at r0 r1 r2 r3 r4 r5
    simp only [catModifiedReg_apply, Fintype.sum_unique, Fin.default_eq_zero, Fin.sum_univ_three,
      hf0, hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
      Finset.sum_empty, add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, noCtsIntCatMain,
      noCtsIntCatPair, h01, E, C, x] at r0 r1 r2 r3 r4 r5
    norm_num at r0 r1 r2 r3 r4 r5
    simp [noCtsIntCatMain, noCtsIntCatPair, E] at hβ0 hβ1 hβ2 ha0 ha1 hb0 hb1
    have hfin2 : ∀ (h : 2 < 3), (⟨2, h⟩ : Fin 3) = 2 := fun _ ↦ rfl
    ext (i | j | (⟨k, ℓ⟩ | ⟨⟨⟨k, k'⟩, hk, hE⟩, ⟨ℓ, ℓ'⟩⟩))
    · fin_cases i; simp only [Fin.zero_eta, Pi.zero_apply]; linarith
    · fin_cases j; simp only [Fin.zero_eta, Pi.zero_apply]; linarith
    · fin_cases k <;> fin_cases ℓ <;>
        (simp only [Fin.zero_eta, Fin.mk_one, hfin2, Pi.zero_apply]; linarith)
    · fin_cases k <;> fin_cases k' <;>
        first
        | exact absurd hE (by decide)
        | (fin_cases ℓ <;> fin_cases ℓ' <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]; linarith))
  refine ⟨x, C, y, hx, hId, by norm_num [y], thm_intercept_constrainedOls E y hx hId⟩
end MatrixIntercept
end Papers.arxiv_2408_00618
