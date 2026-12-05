module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Dmitry Zheltkov,
   Alexander Osinsky, "Accelerated alternating minimization algorithm for low-rank
   approximations in the Chebyshev norm", arXiv:2410.05247 (v1),
   https://arxiv.org/abs/2410.05247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2410_05247.Equioscillation
public import Papers.arxiv_2410_05247.InterchangeSign

/-!
# Accelerated Uniform Approximation Algorithm for `arXiv:2410.05247`

Formalization of `accelerated_alg.tex` from
Morozov–Zheltkov–Osinsky, *Accelerated alternating minimization algorithm for low-rank
approximations in the Chebyshev norm*, under standard Lean axioms:

* `SmallQR`, `exists_smallQR_of_isChebyshev`: full QR decomposition `Vhat = Q * R` of an
  `(r + 1) × r` Chebyshev matrix with orthogonal `[Q  q']` and nonsingular upper-triangular `R`.
* `smallProblemCoeff`, `smallProblemResidual`, `smallProblemSol`, `smallProblemSol_residual_eq`,
  `isBestUniformApprox_smallProblemSol`, `smallProblemSol_eq_bestUniformApprox`: `O(r^2)` solver
  for `(r + 1) × r` best uniform approximation (`alg:small_problem_optimized`).
* `replacementY`, `replacementNullVec`, `replacementNullVec_eq_block_expr`,
  `transpose_updateRow_mulVec_replacementNullVec`, `replacementNullVec_ne_zero`,
  `uniformApproxError_updateRow_eq_replacementNullVec`: fast `O(r)` rank-1 null-vector update and
  subproblem error evaluation (`accelerated_alg.tex:62-179`).
* `replacementCandidateError`, `bestReplacementIndex`, `bestReplacementIndex_spec`,
  `isBestUniformApprox_of_submatrix_norm_eq`, `exists_updateRow_uniformApproxError_gt`,
  `bestReplacementIndex_strict_increase`: optimal row replacement (`alg:replacement_optimized`)
  and strict error increase (`accelerated_alg.tex:52-56, 181-202, 225-228`).
* `exists_smallQR_updateRow`, `acceleratedUniformApprox`, `acceleratedUniformApprox_spec`: rank-1
  QR update and finite convergence of the accelerated best uniform approximation algorithm
  (`alg:final_accelerated_alg`) to the global minimizer and a characteristic set.
-/

public section

namespace Papers.arxiv_2410_05247

open scoped Matrix

/-! ### Full QR decomposition for `(r + 1) × r` matrices and `alg:small_problem_optimized` -/

/-- Full QR factorization `(Qhat, R)` of an `(r + 1) × r` matrix (`accelerated_alg.tex:11-14,
218-223`), consisting of an orthogonal matrix `Qhat = [Q  q'] ∈ ℝ^{(r + 1) × (r + 1)}` and a
nonsingular upper-triangular matrix `R ∈ ℝ^{r × r}`. -/
structure SmallQR (r : ℕ) where
  /-- Full `(r + 1) × (r + 1)` orthogonal factor `[Q  q']`. -/
  Qhat : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ
  /-- Nonsingular `r × r` upper-triangular factor. -/
  R : Matrix (Fin r) (Fin r) ℝ
  /-- Orthogonality `Qhatᵀ * Qhat = 1`. -/
  Qhat_orth : Qhatᵀ * Qhat = 1
  /-- Upper triangularity of `R`. -/
  R_upper : R.IsUpperTriangular
  /-- Nonsingularity `det R ≠ 0`. -/
  R_det_ne_zero : R.det ≠ 0

/-- First `r` orthonormal columns `Q = Qhat(:, 1:r)` of a `SmallQR` factorization. -/
def SmallQR.Q {r : ℕ} (qr : SmallQR r) : Matrix (Fin (r + 1)) (Fin r) ℝ :=
  qr.Qhat.submatrix id Fin.castSucc

/-- Definitional unfolding of `SmallQR.Q`. -/
theorem SmallQR.Q_def {r : ℕ} (qr : SmallQR r) :
    qr.Q = qr.Qhat.submatrix id Fin.castSucc := by
  rfl

/-- Entrywise evaluation of `SmallQR.Q`. -/
@[simp]
theorem SmallQR.Q_apply {r : ℕ} (qr : SmallQR r) (i : Fin (r + 1)) (j : Fin r) :
    qr.Q i j = qr.Qhat i j.castSucc := by
  rfl

/-- Last column `q' = Qhat(:, r + 1)` (orthogonal complement vector) of a `SmallQR`
factorization. -/
def SmallQR.q' {r : ℕ} (qr : SmallQR r) : Fin (r + 1) → ℝ :=
  fun i ↦ qr.Qhat i (Fin.last r)

/-- Definitional unfolding of `SmallQR.q'`. -/
theorem SmallQR.q'_def {r : ℕ} (qr : SmallQR r) :
    qr.q' = fun i ↦ qr.Qhat i (Fin.last r) := by
  rfl

/-- Coordinatewise evaluation of `SmallQR.q'`. -/
@[simp]
theorem SmallQR.q'_apply {r : ℕ} (qr : SmallQR r) (i : Fin (r + 1)) :
    qr.q' i = qr.Qhat i (Fin.last r) := by
  rfl

/-- Right-orthogonality `Qhat * Qhatᵀ = 1` from `Qhatᵀ * Qhat = 1`. -/
theorem SmallQR.Qhat_mul_transpose {r : ℕ} (qr : SmallQR r) :
    qr.Qhat * qr.Qhatᵀ = 1 :=
  mul_eq_one_comm.mp qr.Qhat_orth

/-- Orthonormality of the columns of `Q`: `Qᵀ * Q = 1`. -/
theorem SmallQR.Q_transpose_mul_Q {r : ℕ} (qr : SmallQR r) :
    qr.Qᵀ * qr.Q = 1 := by
  ext i j
  have h := congr_fun (congr_fun qr.Qhat_orth i.castSucc) j.castSucc
  simpa [SmallQR.Q, Matrix.mul_apply, Matrix.one_apply] using h

/-- Orthogonality between `Q` and `q'`: `Qᵀ *ᵥ q' = 0`. -/
theorem SmallQR.Q_transpose_mulVec_q' {r : ℕ} (qr : SmallQR r) :
    qr.Qᵀ *ᵥ qr.q' = 0 := by
  ext j
  have h := congr_fun (congr_fun qr.Qhat_orth j.castSucc) (Fin.last r)
  have hne : j.castSucc ≠ Fin.last r := Fin.castSucc_ne_last j
  simpa [SmallQR.Q, SmallQR.q', Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.one_apply, hne] using h

/-- Unit Euclidean norm `q' ⬝ᵥ q' = 1` of the orthogonal complement column `q'`. -/
theorem SmallQR.q'_dotProduct_self {r : ℕ} (qr : SmallQR r) :
    qr.q' ⬝ᵥ qr.q' = 1 := by
  have h := congr_fun (congr_fun qr.Qhat_orth (Fin.last r)) (Fin.last r)
  simpa [SmallQR.q', dotProduct, Matrix.mul_apply] using h

/-- The orthogonal complement column `q'` is nonzero. -/
theorem SmallQR.q'_ne_zero {r : ℕ} (qr : SmallQR r) :
    qr.q' ≠ 0 := by
  intro h0
  have h1 := qr.q'_dotProduct_self
  rw [h0, zero_dotProduct] at h1
  norm_num at h1

/-- `q'` lies in the left nullspace `ker(Vhatᵀ)` whenever `Vhat = qr.Q * qr.R`. -/
theorem SmallQR.transpose_mulVec_q' {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R) :
    Vhatᵀ *ᵥ qr.q' = 0 := by
  rw [hVhat, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, qr.Q_transpose_mulVec_q',
    Matrix.mulVec_zero]

/-- Resolution of the identity `Q * Qᵀ + q' (q')ᵀ = I` (`accelerated_alg.tex:171`). -/
theorem SmallQR.Q_mul_Q_transpose_add_vecMulVec {r : ℕ} (qr : SmallQR r) :
    qr.Q * qr.Qᵀ + Matrix.vecMulVec qr.q' qr.q' = 1 := by
  ext i j
  have h := congr_fun (congr_fun qr.Qhat_mul_transpose i) j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h
  simpa [SmallQR.Q, SmallQR.q', Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply] using h

/-- When `Vhat = qr.Q * qr.R` is Chebyshev, every coordinate of `qr.q'` is nonzero
(`accelerated_alg.tex:20`, `lemma:orthog_complement`). -/
theorem SmallQR.q'_apply_ne_zero {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    (hV : Vhat.IsChebyshev) (k : Fin (r + 1)) :
    qr.q' k ≠ 0 :=
  hV.apply_ne_zero_of_transpose_mulVec_eq_zero (qr.transpose_mulVec_q' hVhat) qr.q'_ne_zero k

/-- Every `(r + 1) × r` Chebyshev matrix `Vhat` admits a full QR factorization `qr : SmallQR r`
with `Vhat = qr.Q * qr.R` (`accelerated_alg.tex:11-14, 218-223`). -/
theorem exists_smallQR_of_isChebyshev {r : ℕ} {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ}
    (hV : Vhat.IsChebyshev) :
    ∃ qr : SmallQR r, Vhat = qr.Q * qr.R := by
  obtain ⟨Qhat, hQhat_unit, Rfull, hRfull_trap, -, hVhat_eq⟩ :=
    Matrix.exists_qr_factorization Vhat
  have hQhat_orth : Qhatᵀ * Qhat = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQhat_unit
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have htrap := Matrix.isUpperTrapezoidal_iff.mp hRfull_trap
  let R : Matrix (Fin r) (Fin r) ℝ := Rfull.submatrix Fin.castSucc id
  have hR_upper : R.IsUpperTriangular := fun i j hji ↦
    htrap i.castSucc j (by simpa using hji)
  have hmul_eq : Vhat = Qhat.submatrix id Fin.castSucc * R := by
    rw [hVhat_eq]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : Rfull (Fin.last r) j = 0 := htrap (Fin.last r) j j.isLt
    simp [R, hlast]
  have hR_inj : Function.Injective R.mulVec := by
    intro u v huv
    apply hV.mulVec_injective
    rw [hmul_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  have hR_det : R.det ≠ 0 := by
    have hunit : IsUnit R := Matrix.mulVec_injective_iff_isUnit.mp hR_inj
    exact ((Matrix.isUnit_iff_isUnit_det R).mp hunit).ne_zero
  exact ⟨⟨Qhat, R, hQhat_orth, hR_upper, hR_det⟩, hmul_eq⟩

/-! ### Algorithm 1: `O(r^2)` solver for `(r + 1) × r` problems (`alg:small_problem_optimized`) -/

private lemma real_sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma abs_real_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

/-- Signed residual amplitude `ĉ = (ahat ⬝ᵥ q') / ∑ k, |q'_k|` in Algorithm 1
(`alg:small_problem_optimized`, `accelerated_alg.tex:30, 42`). -/
noncomputable def smallProblemCoeff {r : ℕ} (q' ahat : Fin (r + 1) → ℝ) : ℝ :=
  (ahat ⬝ᵥ q') / ∑ k : Fin (r + 1), |q' k|

/-- Definitional unfolding of `smallProblemCoeff`. -/
theorem smallProblemCoeff_def {r : ℕ} (q' ahat : Fin (r + 1) → ℝ) :
    smallProblemCoeff q' ahat = (ahat ⬝ᵥ q') / ∑ k : Fin (r + 1), |q' k| := by
  rfl

/-- Optimal residual vector `ŵ_k = ĉ * sign(q'_k)` in Algorithm 1
(`alg:small_problem_optimized`, `accelerated_alg.tex:20, 43`). -/
noncomputable def smallProblemResidual {r : ℕ} (q' ahat : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  fun k ↦ smallProblemCoeff q' ahat * Real.sign (q' k)

/-- Definitional unfolding of `smallProblemResidual`. -/
theorem smallProblemResidual_def {r : ℕ} (q' ahat : Fin (r + 1) → ℝ) :
    smallProblemResidual q' ahat = fun k ↦ smallProblemCoeff q' ahat * Real.sign (q' k) := by
  rfl

/-- Coordinatewise evaluation of `smallProblemResidual`. -/
@[simp]
theorem smallProblemResidual_apply {r : ℕ} (q' ahat : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    smallProblemResidual q' ahat k = smallProblemCoeff q' ahat * Real.sign (q' k) := by
  rfl

/-- Solution vector `û = R⁻¹ *ᵥ (Qᵀ *ᵥ (ahat - ŵ))` computed by Algorithm 1
(`alg:small_problem_optimized`, `accelerated_alg.tex:30, 44`). -/
noncomputable def smallProblemSol {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (ahat : Fin (r + 1) → ℝ) :
    Fin r → ℝ :=
  R⁻¹ *ᵥ (Qᵀ *ᵥ (ahat - smallProblemResidual q' ahat))

/-- Definitional unfolding of `smallProblemSol`. -/
theorem smallProblemSol_def {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (ahat : Fin (r + 1) → ℝ) :
    smallProblemSol Q q' R ahat = R⁻¹ *ᵥ (Qᵀ *ᵥ (ahat - smallProblemResidual q' ahat)) := by
  rfl

private lemma sum_abs_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < ∑ k : Fin n, |v k| := by
  have hex : ∃ k : Fin n, v k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨k₀, hk₀⟩ := hex
  exact lt_of_lt_of_le (abs_pos.mpr hk₀)
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ k₀))

/-- Exact residual identity
`ahat - Vhat *ᵥ smallProblemSol Q q' R ahat = smallProblemResidual q' ahat` for Algorithm 1
(`accelerated_alg.tex:21-30`). -/
theorem smallProblemSol_residual_eq {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    (ahat : Fin (r + 1) → ℝ) :
    ahat - Vhat *ᵥ smallProblemSol qr.Q qr.q' qr.R ahat =
      smallProblemResidual qr.q' ahat := by
  have hsum_pos : 0 < ∑ k : Fin (r + 1), |qr.q' k| := sum_abs_pos_of_ne_zero qr.q'_ne_zero
  have hdot_what : smallProblemResidual qr.q' ahat ⬝ᵥ qr.q' = ahat ⬝ᵥ qr.q' := by
    calc smallProblemResidual qr.q' ahat ⬝ᵥ qr.q'
        = ∑ k : Fin (r + 1), smallProblemCoeff qr.q' ahat * (Real.sign (qr.q' k) * qr.q' k) := by
          simp only [dotProduct, smallProblemResidual_apply, mul_assoc]
      _ = smallProblemCoeff qr.q' ahat * ∑ k : Fin (r + 1), |qr.q' k| := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ real_sign_mul_self_eq_abs _
      _ = ahat ⬝ᵥ qr.q' := by
          rw [smallProblemCoeff_def, div_mul_cancel₀ _ hsum_pos.ne']
  let d : Fin (r + 1) → ℝ := ahat - smallProblemResidual qr.q' ahat
  have horth : qr.q' ⬝ᵥ d = 0 := by
    change qr.q' ⬝ᵥ (ahat - smallProblemResidual qr.q' ahat) = 0
    rw [dotProduct_comm, sub_dotProduct, hdot_what, sub_self]
  have hproj : qr.Q *ᵥ (qr.Qᵀ *ᵥ d) = d := by
    have hid := congr_arg (· *ᵥ d) qr.Q_mul_Q_transpose_add_vecMulVec
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, horth,
      MulOpposite.op_zero, zero_smul, add_zero, ← Matrix.mulVec_mulVec] at hid
    exact hid
  have hR_unit : IsUnit qr.R.det := isUnit_iff_ne_zero.mpr qr.R_det_ne_zero
  have hVu : Vhat *ᵥ smallProblemSol qr.Q qr.q' qr.R ahat = d := by
    change Vhat *ᵥ (qr.R⁻¹ *ᵥ (qr.Qᵀ *ᵥ d)) = d
    rw [hVhat, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR_unit,
      Matrix.mul_one, hproj]
  rw [hVu]
  ext k
  simp [d]

/-- Optimality of Algorithm 1 (`alg:small_problem_optimized`, `accelerated_alg.tex:15-31`): when
`Vhat = qr.Q * qr.R` is Chebyshev, `smallProblemSol qr.Q qr.q' qr.R ahat` is a best uniform
approximant to `ahat` in the column space of `Vhat`. -/
theorem isBestUniformApprox_smallProblemSol {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    (hV : Vhat.IsChebyshev) (ahat : Fin (r + 1) → ℝ) :
    Vhat.IsBestUniformApprox ahat (smallProblemSol qr.Q qr.q' qr.R ahat) := by
  rw [Matrix.isBestUniformApprox_iff_norm_eq, smallProblemSol_residual_eq hVhat ahat,
    hV.uniformApproxError_eq_div_sum_abs_of_transpose_mulVec_eq_zero ahat
      (qr.transpose_mulVec_q' hVhat) qr.q'_ne_zero]
  let c : ℝ := smallProblemCoeff qr.q' ahat
  have hc_abs : |c| = |qr.q' ⬝ᵥ ahat| / ∑ k : Fin (r + 1), |qr.q' k| := by
    have hsum_pos : 0 < ∑ k : Fin (r + 1), |qr.q' k| := sum_abs_pos_of_ne_zero qr.q'_ne_zero
    change |smallProblemCoeff qr.q' ahat| = _
    rw [smallProblemCoeff_def, abs_div, abs_of_pos hsum_pos, dotProduct_comm]
  have hcoord : ∀ k : Fin (r + 1), ‖smallProblemResidual qr.q' ahat k‖ = |c| := fun k ↦ by
    rw [Real.norm_eq_abs, smallProblemResidual_apply, abs_mul,
      abs_real_sign_of_ne_zero (qr.q'_apply_ne_zero hVhat hV k), mul_one]
  rw [← hc_abs]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg c)]
    intro k
    exact (hcoord k).le
  · calc |c| = ‖smallProblemResidual qr.q' ahat 0‖ := (hcoord 0).symm
      _ ≤ ‖smallProblemResidual qr.q' ahat‖ := norm_le_pi_norm _ 0

/-- Uniqueness corollary for Algorithm 1: `smallProblemSol qr.Q qr.q' qr.R ahat` equals
`Vhat.bestUniformApprox ahat`. -/
theorem smallProblemSol_eq_bestUniformApprox {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    (hV : Vhat.IsChebyshev) (ahat : Fin (r + 1) → ℝ) :
    smallProblemSol qr.Q qr.q' qr.R ahat = Vhat.bestUniformApprox ahat :=
  (hV.bestUniformApprox_eq (isBestUniformApprox_smallProblemSol hVhat hV ahat)).symm

/-! ### Section 5.2: Fast null-vector update and `alg:replacement_optimized` -/

/-- Precomputed vector `y = Q *ᵥ (Rᵀ⁻¹ *ᵥ h)` shared across all `r + 1` candidate row replacements
(`accelerated_alg.tex:162, 188`). -/
noncomputable def replacementY {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Q *ᵥ (Rᵀ⁻¹ *ᵥ h)

/-- Definitional unfolding of `replacementY`. -/
theorem replacementY_def {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ) :
    replacementY Q R h = Q *ᵥ (Rᵀ⁻¹ *ᵥ h) := by
  rfl

/-- Fast `O(r)` rank-1 updated null vector `q̃' = q'_k (e_k - y) + y_k q'` for replacing row `k` of
`Vhat` by `h` (`accelerated_alg.tex:176-178, 194`). -/
noncomputable def replacementNullVec {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ)
    (k : Fin (r + 1)) : Fin (r + 1) → ℝ :=
  q' k • (Pi.single k (1 : ℝ) - replacementY Q R h) + replacementY Q R h k • q'

/-- Definitional unfolding of `replacementNullVec`. -/
theorem replacementNullVec_def {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (h : Fin r → ℝ)
    (k : Fin (r + 1)) :
    replacementNullVec Q q' R h k =
      q' k • (Pi.single k (1 : ℝ) - replacementY Q R h) + replacementY Q R h k • q' := by
  rfl

/-- Equivalence between the `O(r)` formula `replacementNullVec` and the block-orthogonal expression
`Q *ᵥ (-q'_k (Rᵀ⁻¹ *ᵥ h - q^k)) + (1 + (Rᵀ⁻¹ *ᵥ h - q^k) ⬝ᵥ q^k) • q'`
(`accelerated_alg.tex:149-178`). -/
theorem replacementNullVec_eq_block_expr {r : ℕ} (qr : SmallQR r) (h : Fin r → ℝ)
    (k : Fin (r + 1)) :
    replacementNullVec qr.Q qr.q' qr.R h k =
      qr.Q *ᵥ (-qr.q' k • (qr.Rᵀ⁻¹ *ᵥ h - qr.Q k)) +
        (1 + (qr.Rᵀ⁻¹ *ᵥ h - qr.Q k) ⬝ᵥ qr.Q k) • qr.q' := by
  let g : Fin r → ℝ := qr.Rᵀ⁻¹ *ᵥ h
  have hQqk : qr.Q *ᵥ qr.Q k = Pi.single k (1 : ℝ) - qr.q' k • qr.q' := by
    have hid := congr_arg (· *ᵥ Pi.single k (1 : ℝ)) qr.Q_mul_Q_transpose_add_vecMulVec
    have hQTek : qr.Qᵀ *ᵥ Pi.single k (1 : ℝ) = qr.Q k := by
      ext j
      simp [Matrix.mulVec_single]
    have hdot_ek : qr.q' ⬝ᵥ Pi.single k (1 : ℝ) = qr.q' k := by
      simp
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hQTek,
      Matrix.vecMulVec_mulVec, hdot_ek] at hid
    ext i
    have hi := congr_fun hid i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hi ⊢
    linarith
  have hqk_norm : qr.Q k ⬝ᵥ qr.Q k = 1 - qr.q' k * qr.q' k := by
    have h := congr_fun hQqk k
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  have hgk : g ⬝ᵥ qr.Q k = replacementY qr.Q qr.R h k := by
    rw [replacementY_def, dotProduct_comm]
    rfl
  change replacementNullVec qr.Q qr.q' qr.R h k =
    qr.Q *ᵥ (-qr.q' k • (g - qr.Q k)) + (1 + (g - qr.Q k) ⬝ᵥ qr.Q k) • qr.q'
  rw [replacementNullVec_def, replacementY_def]
  change qr.q' k • (Pi.single k 1 - qr.Q *ᵥ g) + replacementY qr.Q qr.R h k • qr.q' = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hQqk, sub_dotProduct, hgk, hqk_norm]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Left-nullspace property `(Vhat.updateRow k h)ᵀ *ᵥ replacementNullVec Q q' R h k = 0`
(`accelerated_alg.tex:92-157`). -/
theorem transpose_updateRow_mulVec_replacementNullVec {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    (h : Fin r → ℝ) (k : Fin (r + 1)) :
    (Vhat.updateRow k h)ᵀ *ᵥ replacementNullVec qr.Q qr.q' qr.R h k = 0 := by
  let qtilde : Fin (r + 1) → ℝ := replacementNullVec qr.Q qr.q' qr.R h k
  let g : Fin r → ℝ := qr.Rᵀ⁻¹ *ᵥ h
  let z : Fin r → ℝ := g - qr.Q k
  have hblock : qtilde = qr.Q *ᵥ (-qr.q' k • z) + (1 + z ⬝ᵥ qr.Q k) • qr.q' :=
    replacementNullVec_eq_block_expr qr h k
  have hQ_qtilde : qr.Qᵀ *ᵥ qtilde = -qr.q' k • z := by
    rw [hblock, Matrix.mulVec_add, Matrix.mulVec_mulVec, qr.Q_transpose_mul_Q, Matrix.one_mulVec,
      Matrix.mulVec_smul, qr.Q_transpose_mulVec_q', smul_zero, add_zero]
  have hRT_unit : IsUnit qr.Rᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr qr.R_det_ne_zero
  have hRT_g : qr.Rᵀ *ᵥ g = h := by
    dsimp only [g]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRT_unit, Matrix.one_mulVec]
  have hRT_qk : qr.Rᵀ *ᵥ qr.Q k = Vhat k := by
    ext j
    simp only [hVhat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hRT_z : qr.Rᵀ *ᵥ z = h - Vhat k := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, hRT_g, hRT_qk]
  have hVhatT_qtilde : Vhatᵀ *ᵥ qtilde = -qr.q' k • (h - Vhat k) := by
    calc Vhatᵀ *ᵥ qtilde
        = (qr.Q * qr.R)ᵀ *ᵥ qtilde := by rw [hVhat]
      _ = qr.Rᵀ *ᵥ (qr.Qᵀ *ᵥ qtilde) := by rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
      _ = qr.Rᵀ *ᵥ (-qr.q' k • z) := by rw [hQ_qtilde]
      _ = -qr.q' k • (qr.Rᵀ *ᵥ z) := Matrix.mulVec_smul _ _ _
      _ = -qr.q' k • (h - Vhat k) := by rw [hRT_z]
  have hqtilde_k : qtilde k = qr.q' k := by
    dsimp only [qtilde]
    rw [replacementNullVec_def]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hupd : Vhat.updateRow k h = Vhat + Matrix.vecMulVec (Pi.single k (1 : ℝ)) (h - Vhat k) := by
    ext i j
    by_cases hik : i = k
    · subst hik
      simp [Matrix.vecMulVec_apply]
    · simp [Matrix.vecMulVec_apply, hik]
  have hvecT : (Matrix.vecMulVec (Pi.single k (1 : ℝ)) (h - Vhat k))ᵀ *ᵥ qtilde =
      qtilde k • (h - Vhat k) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro i _ hik
      simp [Pi.single_eq_of_ne hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hupd, Matrix.transpose_add, Matrix.add_mulVec, hVhatT_qtilde, hvecT, hqtilde_k,
    neg_smul, neg_add_cancel]

/-- For any Chebyshev `Vhat = qr.Q * qr.R` and any row `h`, `replacementNullVec qr.Q qr.q' qr.R h k`
is nonzero (`accelerated_alg.tex:157`). -/
theorem replacementNullVec_ne_zero {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    (hV : Vhat.IsChebyshev) (h : Fin r → ℝ) (k : Fin (r + 1)) :
    replacementNullVec qr.Q qr.q' qr.R h k ≠ 0 := by
  intro hzero
  let z : Fin r → ℝ := qr.Rᵀ⁻¹ *ᵥ h - qr.Q k
  have hblock : replacementNullVec qr.Q qr.q' qr.R h k =
      qr.Q *ᵥ (-qr.q' k • z) + (1 + z ⬝ᵥ qr.Q k) • qr.q' :=
    replacementNullVec_eq_block_expr qr h k
  have hQT : qr.Qᵀ *ᵥ replacementNullVec qr.Q qr.q' qr.R h k = -qr.q' k • z := by
    rw [hblock, Matrix.mulVec_add, Matrix.mulVec_mulVec, qr.Q_transpose_mul_Q, Matrix.one_mulVec,
      Matrix.mulVec_smul, qr.Q_transpose_mulVec_q', smul_zero, add_zero]
  rw [hzero, Matrix.mulVec_zero] at hQT
  have hqk_ne : qr.q' k ≠ 0 := qr.q'_apply_ne_zero hVhat hV k
  have hz0 : z = 0 := by
    have hsmul : (-qr.q' k) • z = 0 := hQT.symm
    exact (smul_eq_zero.mp hsmul).resolve_left (neg_ne_zero.mpr hqk_ne)
  have hdot : qr.q' ⬝ᵥ replacementNullVec qr.Q qr.q' qr.R h k = 1 + z ⬝ᵥ qr.Q k := by
    have hqQ : qr.q' ⬝ᵥ (qr.Q *ᵥ (-qr.q' k • z)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, qr.Q_transpose_mulVec_q',
        zero_dotProduct]
    rw [hblock, dotProduct_add, hqQ, zero_add, dotProduct_smul, qr.q'_dotProduct_self,
      smul_eq_mul, mul_one]
  rw [hzero, dotProduct_zero, hz0, zero_dotProduct, add_zero] at hdot
  norm_num at hdot

/-- Fast subproblem error identity (`accelerated_alg.tex:158-160, 195`): when `Vhat = qr.Q * qr.R`
is Chebyshev and `Vhat.updateRow k h` is also Chebyshev, the uniform approximation error after
replacing row `k` by `(h, ξ)` is given directly by `replacementNullVec`. -/
theorem uniformApproxError_updateRow_eq_replacementNullVec {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    (hV : Vhat.IsChebyshev) {h : Fin r → ℝ} {k : Fin (r + 1)}
    (hVupd : (Vhat.updateRow k h).IsChebyshev) (ahat : Fin (r + 1) → ℝ) (ξ : ℝ) :
    (Vhat.updateRow k h).uniformApproxError (Function.update ahat k ξ) =
      |replacementNullVec qr.Q qr.q' qr.R h k ⬝ᵥ Function.update ahat k ξ| /
        ∑ i : Fin (r + 1), |replacementNullVec qr.Q qr.q' qr.R h k i| :=
  hVupd.uniformApproxError_eq_div_sum_abs_of_transpose_mulVec_eq_zero
    (Function.update ahat k ξ)
    (transpose_updateRow_mulVec_replacementNullVec hVhat h k)
    (replacementNullVec_ne_zero hVhat hV h k)

/-- Candidate uniform approximation error `μ_k = |(q̃')ᵀ ã| / ‖q̃'‖₁` evaluated at loop index `k` of
Algorithm 2 (`alg:replacement_optimized`, `accelerated_alg.tex:191-195`). -/
noncomputable def replacementCandidateError {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (ahat : Fin (r + 1) → ℝ)
    (h : Fin r → ℝ) (ξ : ℝ) (k : Fin (r + 1)) : ℝ :=
  |replacementNullVec Q q' R h k ⬝ᵥ Function.update ahat k ξ| /
    ∑ i : Fin (r + 1), |replacementNullVec Q q' R h k i|

/-- Definitional unfolding of `replacementCandidateError`. -/
theorem replacementCandidateError_def {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (ahat : Fin (r + 1) → ℝ)
    (h : Fin r → ℝ) (ξ : ℝ) (k : Fin (r + 1)) :
    replacementCandidateError Q q' R ahat h ξ k =
      |replacementNullVec Q q' R h k ⬝ᵥ Function.update ahat k ξ| /
        ∑ i : Fin (r + 1), |replacementNullVec Q q' R h k i| := by
  rfl

/-- Optimal row-replacement index `k̂ ∈ Fin (r + 1)` maximizing `replacementCandidateError` in
Algorithm 2 (`alg:replacement_optimized`, `accelerated_alg.tex:181-202`). -/
noncomputable def bestReplacementIndex {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (ahat : Fin (r + 1) → ℝ)
    (h : Fin r → ℝ) (ξ : ℝ) : Fin (r + 1) :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (replacementCandidateError Q q' R ahat h ξ)
      Finset.univ_nonempty)

/-- Maximality specification of `bestReplacementIndex` (`alg:replacement_optimized`). -/
theorem bestReplacementIndex_spec {r : ℕ} (Q : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (q' : Fin (r + 1) → ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (ahat : Fin (r + 1) → ℝ)
    (h : Fin r → ℝ) (ξ : ℝ) (k : Fin (r + 1)) :
    replacementCandidateError Q q' R ahat h ξ k ≤
      replacementCandidateError Q q' R ahat h ξ (bestReplacementIndex Q q' R ahat h ξ) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (replacementCandidateError Q q' R ahat h ξ)
      Finset.univ_nonempty)).2 k (Finset.mem_univ k)

/-! ### Stopping criterion and strict error increase (`accelerated_alg.tex:52-56, 225-228`) -/

/-- Stopping optimality criterion (`accelerated_alg.tex:52, 225`): if `uhat` solves the subproblem
`(V.submatrix J id, a ∘ J)` and the global residual `w = a - V *ᵥ uhat` satisfies
`‖w ∘ J‖ = ‖w‖`, then `uhat` is a best uniform approximant to `a` on the full matrix `V`. -/
theorem isBestUniformApprox_of_submatrix_norm_eq {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ)
    (a : Fin n → ℝ) (J : Fin (r + 1) → Fin n) {uhat : Fin r → ℝ}
    (huhat : (V.submatrix J id).IsBestUniformApprox (a ∘ J) uhat)
    (hnorm : ‖(a - V *ᵥ uhat) ∘ J‖ = ‖a - V *ᵥ uhat‖) :
    V.IsBestUniformApprox a uhat := by
  rw [Matrix.isBestUniformApprox_iff]
  intro v
  have hresJ : (a - V *ᵥ uhat) ∘ J = a ∘ J - V.submatrix J id *ᵥ uhat := rfl
  have hle_sub : ‖a ∘ J - V.submatrix J id *ᵥ uhat‖ ≤ ‖a ∘ J - V.submatrix J id *ᵥ v‖ :=
    Matrix.isBestUniformApprox_iff.mp huhat v
  have hle_full : ‖a ∘ J - V.submatrix J id *ᵥ v‖ ≤ ‖a - V *ᵥ v‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    exact norm_le_pi_norm (a - V *ᵥ v) (J k)
  calc ‖a - V *ᵥ uhat‖ = ‖(a - V *ᵥ uhat) ∘ J‖ := hnorm.symm
    _ = ‖a ∘ J - V.submatrix J id *ᵥ uhat‖ := by rw [hresJ]
    _ ≤ ‖a ∘ J - V.submatrix J id *ᵥ v‖ := hle_sub
    _ ≤ ‖a - V *ᵥ v‖ := hle_full

/-- **Strict error increase theorem** (`accelerated_alg.tex:52-56, 225-228`, following
Zamarashkin–Morozov–Tyrtyshnikov Theorem 12 via `interchange_sign_alternate`): if `V` is Chebyshev,
`J : Fin (r + 1) → Fin n` is injective, `uhat = (V.submatrix J id).bestUniformApprox (a ∘ J)`, and
`jhat : Fin n` satisfies `‖(a - V *ᵥ uhat) ∘ J‖ < |(a - V *ᵥ uhat) jhat|`, then replacing some
coordinate `k` of `J` by `jhat` strictly increases the submatrix uniform approximation error. -/
theorem exists_updateRow_uniformApproxError_gt {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsChebyshev) (a : Fin n → ℝ) {J : Fin (r + 1) → Fin n} (hJ : Function.Injective J)
    {jhat : Fin n}
    (hjhat : ‖(a - V *ᵥ (V.submatrix J id).bestUniformApprox (a ∘ J)) ∘ J‖ <
      |(a - V *ᵥ (V.submatrix J id).bestUniformApprox (a ∘ J)) jhat|) :
    ∃ k : Fin (r + 1),
      (V.submatrix J id).uniformApproxError (a ∘ J) <
        (V.submatrix (Function.update J k jhat) id).uniformApproxError
          (a ∘ Function.update J k jhat) := by
  let Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ := V.submatrix J id
  let ahat : Fin (r + 1) → ℝ := a ∘ J
  let uhat : Fin r → ℝ := Vhat.bestUniformApprox ahat
  let w : Fin n → ℝ := a - V *ᵥ uhat
  have hjhat_not_mem : jhat ∉ Set.range J := by
    rintro ⟨k, rfl⟩
    have hle : |w (J k)| ≤ ‖w ∘ J‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (w ∘ J) k
    exact not_lt_of_ge hle hjhat
  let g : Fin (r + 2) → Fin n := Fin.snoc J jhat
  have hg_inj : Function.Injective g := by
    intro x y
    refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y <;>
      intro hxy
    · rfl
    · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hxy
      exact absurd ⟨y', hxy.symm⟩ hjhat_not_mem
    · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hxy
      exact absurd ⟨x', hxy⟩ hjhat_not_mem
    · simp only [g, Fin.snoc_castSucc] at hxy
      exact congr_arg Fin.castSucc (hJ hxy)
  have hsnoc_eq : snocRow Vhat (V jhat) = V.submatrix (⟨g, hg_inj⟩ : Fin (r + 2) ↪ Fin n) id := by
    ext x c
    refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> simp [g, Vhat]
  have hsnoc_cheb : (snocRow Vhat (V jhat)).IsChebyshev := by
    rw [hsnoc_eq]
    exact hV.submatrix_rows ⟨g, hg_inj⟩ ⟨Fin.castLEEmb (by omega)⟩
  have hVhat_cheb : Vhat.IsChebyshev := isChebyshev_of_snocRow hsnoc_cheb
  have hupd_eq : ∀ k : Fin (r + 1),
      V.submatrix (Function.update J k jhat) id = Vhat.updateRow k (V jhat) := by
    intro k
    ext i c
    by_cases hik : i = k
    · subst hik; simp [Vhat]
    · simp [Vhat, hik]
  have haupd_eq : ∀ k : Fin (r + 1),
      a ∘ Function.update J k jhat = Function.update ahat k (a jhat) := by
    intro k
    ext i
    by_cases hik : i = k
    · subst hik; simp [ahat]
    · simp [ahat, hik]
  have hnorm_what : ‖w ∘ J‖ = Vhat.uniformApproxError ahat := by
    have hres : w ∘ J = ahat - Vhat *ᵥ uhat := rfl
    rw [hres, Matrix.norm_sub_mulVec_bestUniformApprox]
  have hw_jhat_pos : 0 < |w jhat| := lt_of_le_of_lt (norm_nonneg _) hjhat
  have hw_jhat_ne : w jhat ≠ 0 := abs_pos.mp hw_jhat_pos
  by_cases hμ0 : Vhat.uniformApproxError ahat = 0
  · refine ⟨0, ?_⟩
    rw [hμ0, hupd_eq 0, haupd_eq 0, Matrix.uniformApproxError_pos_iff]
    rintro ⟨v, hv⟩
    have homit : ∀ i : Fin r,
        (Vhat.omitRow 0 *ᵥ v) i = (Vhat.omitRow 0 *ᵥ uhat) i := by
      intro i
      have hi_ne : (0 : Fin (r + 1)).succAbove i ≠ 0 := Fin.succAbove_ne 0 i
      have hv_i := congr_fun hv ((0 : Fin (r + 1)).succAbove i)
      have hv_i' : (Vhat *ᵥ v) ((0 : Fin (r + 1)).succAbove i) =
          ahat ((0 : Fin (r + 1)).succAbove i) := by
        simpa [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi_ne,
          Function.update_of_ne hi_ne] using hv_i
      have hu_zero : ‖ahat - Vhat *ᵥ uhat‖ = 0 := by
        rw [Matrix.norm_sub_mulVec_bestUniformApprox, hμ0]
      have hu_i := congr_fun (sub_eq_zero.mp (norm_eq_zero.mp hu_zero))
        ((0 : Fin (r + 1)).succAbove i)
      simp only [Matrix.omitRow_apply, Matrix.mulVec, dotProduct] at hv_i' hu_i ⊢
      linarith
    have hv_eq_uhat : v = uhat := by
      have hdet : IsUnit (Vhat.omitRow 0).det :=
        isUnit_iff_ne_zero.mpr (hVhat_cheb.det_omitRow_ne_zero 0)
      have hmul : Vhat.omitRow 0 *ᵥ v = Vhat.omitRow 0 *ᵥ uhat := funext homit
      have hinv := congr_arg ((Vhat.omitRow 0)⁻¹ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    have hv0 := congr_fun hv 0
    have hmul0 : (Vhat.updateRow 0 (V jhat) *ᵥ uhat) 0 = (V *ᵥ uhat) jhat := by
      simp [Matrix.mulVec, dotProduct]
    rw [hv_eq_uhat, hmul0, Function.update_self] at hv0
    exact hw_jhat_ne (sub_eq_zero.mpr hv0.symm)
  · have hμ_pos : 0 < Vhat.uniformApproxError ahat :=
      lt_of_le_of_ne (Matrix.uniformApproxError_nonneg _ _) (Ne.symm hμ0)
    have hahat_not_mem : ahat ∉ Set.range Vhat.mulVec :=
      Matrix.uniformApproxError_pos_iff.mp hμ_pos
    have huhat_best : Vhat.IsBestUniformApprox ahat uhat :=
      Matrix.isBestUniformApprox_bestUniformApprox Vhat ahat
    obtain ⟨habs_what, halt_what⟩ :=
      (isBestUniformApprox_iff_residual_alternating_signs_succ hVhat_cheb hahat_not_mem).mp
        huhat_best
    have hwhat_eq : ahat - Vhat *ᵥ uhat = w ∘ J := rfl
    rw [hwhat_eq, hnorm_what] at habs_what
    have hwhat_ne : ∀ j : Fin (r + 1), (w ∘ J) j ≠ 0 := fun j hj0 ↦ by
      have h1 := habs_what j
      rw [hj0, abs_zero] at h1
      linarith
    obtain ⟨k, hk_alt⟩ :=
      interchange_sign_alternate hsnoc_cheb hwhat_ne hw_jhat_ne halt_what
    refine ⟨k, ?_⟩
    rw [hupd_eq k, haupd_eq k]
    let Vtilde : Matrix (Fin (r + 1)) (Fin r) ℝ := Vhat.updateRow k (V jhat)
    let atilde : Fin (r + 1) → ℝ := Function.update ahat k (a jhat)
    let wtilde : Fin (r + 1) → ℝ := Function.update (w ∘ J) k (w jhat)
    have hVtilde_cheb : Vtilde.IsChebyshev := isChebyshev_updateRow_of_snocRow hsnoc_cheb k
    have hwtilde_eq : atilde - Vtilde *ᵥ uhat = wtilde := by
      ext i
      by_cases hik : i = k
      · subst hik
        simp [atilde, Vtilde, wtilde, w, Matrix.mulVec, dotProduct]
      · simp [atilde, Vtilde, wtilde, ahat, Vhat, w, hik, Matrix.mulVec, dotProduct]
    obtain ⟨σ, hσ, hsign⟩ := (alternatingSigns_def _).mp hk_alt
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hterm_eq : ∀ i : Fin (r + 1),
        (-1 : ℝ) ^ (i : ℕ) * Vtilde.omitRowDet i * wtilde i =
          σ * (|Vtilde.omitRowDet i| * |wtilde i|) := by
      intro i
      have hsi : Real.sign (wtilde i * Vtilde.omitRowDet i) = σ * (-1 : ℝ) ^ (i : ℕ) := hsign i
      have hself : wtilde i * Vtilde.omitRowDet i =
          Real.sign (wtilde i * Vtilde.omitRowDet i) * |wtilde i * Vtilde.omitRowDet i| := by
        have h := real_sign_mul_self_eq_abs (wtilde i * Vtilde.omitRowDet i)
        have hsq : Real.sign (wtilde i * Vtilde.omitRowDet i) *
            Real.sign (wtilde i * Vtilde.omitRowDet i) = 1 := by
          rw [hsi]
          have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
          calc (σ * (-1 : ℝ) ^ (i : ℕ)) * (σ * (-1 : ℝ) ^ (i : ℕ))
              = (σ * σ) * ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) := by ring
            _ = 1 := by
                rw [hσ2, one_mul, ← pow_add, ← two_mul, pow_mul]
                norm_num
        calc wtilde i * Vtilde.omitRowDet i
            = (Real.sign (wtilde i * Vtilde.omitRowDet i) *
                Real.sign (wtilde i * Vtilde.omitRowDet i)) *
                (wtilde i * Vtilde.omitRowDet i) := by rw [hsq, one_mul]
          _ = Real.sign (wtilde i * Vtilde.omitRowDet i) *
                (Real.sign (wtilde i * Vtilde.omitRowDet i) *
                  (wtilde i * Vtilde.omitRowDet i)) := by ring
          _ = Real.sign (wtilde i * Vtilde.omitRowDet i) *
                |wtilde i * Vtilde.omitRowDet i| := by rw [h]
      have hpow_sq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℝ) ^ (i : ℕ) * Vtilde.omitRowDet i * wtilde i
          = (-1 : ℝ) ^ (i : ℕ) * (wtilde i * Vtilde.omitRowDet i) := by ring
        _ = (-1 : ℝ) ^ (i : ℕ) * ((σ * (-1 : ℝ) ^ (i : ℕ)) *
              (|wtilde i| * |Vtilde.omitRowDet i|)) := by
              rw [hself, hsi, abs_mul]
        _ = σ * (((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) *
              (|Vtilde.omitRowDet i| * |wtilde i|)) := by ring
        _ = σ * (|Vtilde.omitRowDet i| * |wtilde i|) := by rw [hpow_sq, one_mul]
    have hdot_eq :
        ∑ i : Fin (r + 1), (-1 : ℝ) ^ (i : ℕ) * Vtilde.omitRowDet i * atilde i =
          ∑ i : Fin (r + 1), (-1 : ℝ) ^ (i : ℕ) * Vtilde.omitRowDet i * wtilde i := by
      have h := Matrix.dotProduct_signedOmitRowDet_sub_mulVec Vtilde atilde uhat
      rw [hwtilde_eq] at h
      simpa only [dotProduct, Matrix.signedOmitRowDet_apply] using h.symm
    have hsum_abs :
        |∑ i : Fin (r + 1), (-1 : ℝ) ^ (i : ℕ) * Vtilde.omitRowDet i * wtilde i| =
          ∑ i : Fin (r + 1), |Vtilde.omitRowDet i| * |wtilde i| := by
      have h1 : ∑ i : Fin (r + 1), (-1 : ℝ) ^ (i : ℕ) * Vtilde.omitRowDet i * wtilde i =
          σ * ∑ i : Fin (r + 1), |Vtilde.omitRowDet i| * |wtilde i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ hterm_eq i
      have hnonneg : 0 ≤ ∑ i : Fin (r + 1), |Vtilde.omitRowDet i| * |wtilde i| :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [h1, abs_mul, hσ_abs, one_mul, abs_of_nonneg hnonneg]
    have hstrict_sum :
        Vhat.uniformApproxError ahat * (∑ i : Fin (r + 1), |Vtilde.omitRowDet i|) <
          ∑ i : Fin (r + 1), |Vtilde.omitRowDet i| * |wtilde i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
      · rw [mul_comm (Vhat.uniformApproxError ahat)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        by_cases hik : i = k
        · subst hik
          simp only [wtilde, Function.update_self]
          exact (hnorm_what ▸ hjhat).le
        · simp only [wtilde, Function.update_of_ne hik, habs_what i, le_rfl]
      · rw [mul_comm (Vhat.uniformApproxError ahat)]
        refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr (hVtilde_cheb.omitRowDet_ne_zero k))
        simp only [wtilde, Function.update_self]
        rwa [← hnorm_what]
    rw [hVtilde_cheb.uniformApproxError_eq_dzyadyk atilde, hdot_eq, hsum_abs,
      lt_div_iff₀ hVtilde_cheb.sum_abs_omitRowDet_pos]
    exact hstrict_sum

/-- Strict error increase for Algorithm 2 (`alg:replacement_optimized`,
`accelerated_alg.tex:181-202, 225-228`): under the hypotheses of
`exists_updateRow_uniformApproxError_gt` and a `SmallQR` factorization of `V.submatrix J id`,
replacing index `khat = bestReplacementIndex qr.Q qr.q' qr.R (a ∘ J) (V jhat) (a jhat)` by `jhat`
strictly increases the submatrix uniform approximation error. -/
theorem bestReplacementIndex_strict_increase {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsChebyshev) (a : Fin n → ℝ) {J : Fin (r + 1) → Fin n} (hJ : Function.Injective J)
    {qr : SmallQR r} (hqr : V.submatrix J id = qr.Q * qr.R) {jhat : Fin n}
    (hjhat : ‖(a - V *ᵥ (V.submatrix J id).bestUniformApprox (a ∘ J)) ∘ J‖ <
      |(a - V *ᵥ (V.submatrix J id).bestUniformApprox (a ∘ J)) jhat|) :
    let khat := bestReplacementIndex qr.Q qr.q' qr.R (a ∘ J) (V jhat) (a jhat)
    (V.submatrix J id).uniformApproxError (a ∘ J) <
      (V.submatrix (Function.update J khat jhat) id).uniformApproxError
        (a ∘ Function.update J khat jhat) := by
  intro khat
  let Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ := V.submatrix J id
  let ahat : Fin (r + 1) → ℝ := a ∘ J
  let uhat : Fin r → ℝ := Vhat.bestUniformApprox ahat
  let w : Fin n → ℝ := a - V *ᵥ uhat
  have hjhat_not_mem : jhat ∉ Set.range J := by
    rintro ⟨k, rfl⟩
    have hle : |w (J k)| ≤ ‖w ∘ J‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (w ∘ J) k
    exact not_lt_of_ge hle hjhat
  let g : Fin (r + 2) → Fin n := Fin.snoc J jhat
  have hg_inj : Function.Injective g := by
    intro x y
    refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y <;>
      intro hxy
    · rfl
    · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hxy
      exact absurd ⟨y', hxy.symm⟩ hjhat_not_mem
    · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hxy
      exact absurd ⟨x', hxy⟩ hjhat_not_mem
    · simp only [g, Fin.snoc_castSucc] at hxy
      exact congr_arg Fin.castSucc (hJ hxy)
  have hsnoc_eq : snocRow Vhat (V jhat) = V.submatrix (⟨g, hg_inj⟩ : Fin (r + 2) ↪ Fin n) id := by
    ext x c
    refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> simp [g, Vhat]
  have hsnoc_cheb : (snocRow Vhat (V jhat)).IsChebyshev := by
    rw [hsnoc_eq]
    exact hV.submatrix_rows ⟨g, hg_inj⟩ ⟨Fin.castLEEmb (by omega)⟩
  have hVhat_cheb : Vhat.IsChebyshev := isChebyshev_of_snocRow hsnoc_cheb
  have herr_eq : ∀ k : Fin (r + 1),
      (V.submatrix (Function.update J k jhat) id).uniformApproxError
          (a ∘ Function.update J k jhat) =
        replacementCandidateError qr.Q qr.q' qr.R ahat (V jhat) (a jhat) k := by
    intro k
    have hupd_V : V.submatrix (Function.update J k jhat) id = Vhat.updateRow k (V jhat) := by
      ext i c
      by_cases hik : i = k
      · subst hik; simp [Vhat]
      · simp [Vhat, hik]
    have hupd_a : a ∘ Function.update J k jhat = Function.update ahat k (a jhat) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [ahat]
      · simp [ahat, hik]
    rw [hupd_V, hupd_a,
      uniformApproxError_updateRow_eq_replacementNullVec hqr hVhat_cheb
        (isChebyshev_updateRow_of_snocRow hsnoc_cheb k) ahat (a jhat),
      replacementCandidateError_def]
  obtain ⟨k₀, hk₀⟩ := exists_updateRow_uniformApproxError_gt hV a hJ hjhat
  calc Vhat.uniformApproxError ahat
      < (V.submatrix (Function.update J k₀ jhat) id).uniformApproxError
          (a ∘ Function.update J k₀ jhat) := hk₀
    _ = replacementCandidateError qr.Q qr.q' qr.R ahat (V jhat) (a jhat) k₀ := herr_eq k₀
    _ ≤ replacementCandidateError qr.Q qr.q' qr.R ahat (V jhat) (a jhat) khat :=
        bestReplacementIndex_spec qr.Q qr.q' qr.R ahat (V jhat) (a jhat) k₀
    _ = (V.submatrix (Function.update J khat jhat) id).uniformApproxError
          (a ∘ Function.update J khat jhat) := (herr_eq khat).symm

/-! ### Rank-1 QR update and Algorithm 3 (`alg:final_accelerated_alg`) -/

/-- Rank-1 row-replacement identity `Vhat.updateRow k h = Vhat + e_k (h - v^k)ᵀ`
(`accelerated_alg.tex:208`). -/
theorem updateRow_eq_add_vecMulVec {r : ℕ} (Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (k : Fin (r + 1)) (h : Fin r → ℝ) :
    Vhat.updateRow k h = Vhat + Matrix.vecMulVec (Pi.single k (1 : ℝ)) (h - Vhat k) := by
  ext i j
  by_cases hik : i = k
  · subst hik
    simp [Matrix.vecMulVec_apply]
  · simp [Matrix.vecMulVec_apply, hik]

/-- Rank-1 QR update existence (`accelerated_alg.tex:204-213`): after replacing row `k` of a
factorized `(r + 1) × r` matrix `Vhat = qr.Q * qr.R` by `h`, if `Vhat.updateRow k h` remains
Chebyshev then it admits a full QR factorization `qr' : SmallQR r` realizing the rank-1 update
`qr'.Q * qr'.R = qr.Q * qr.R + e_k (h - v^k)ᵀ`. -/
theorem exists_smallQR_updateRow {r : ℕ} {qr : SmallQR r}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} (hVhat : Vhat = qr.Q * qr.R)
    {k : Fin (r + 1)} {h : Fin r → ℝ} (hVupd : (Vhat.updateRow k h).IsChebyshev) :
    ∃ qr' : SmallQR r,
      Vhat.updateRow k h = qr'.Q * qr'.R ∧
        qr'.Q * qr'.R = qr.Q * qr.R + Matrix.vecMulVec (Pi.single k (1 : ℝ)) (h - Vhat k) := by
  obtain ⟨qr', hqr'⟩ := exists_smallQR_of_isChebyshev hVupd
  refine ⟨qr', hqr', ?_⟩
  rw [← hqr', updateRow_eq_add_vecMulVec, hVhat]

private lemma uniformApproxError_submatrix_eq_subUniformApproxError {n r : ℕ}
    (V : Matrix (Fin n) (Fin r) ℝ) (a : Fin n → ℝ) (J : Fin (r + 1) → Fin n) :
    (V.submatrix J id).uniformApproxError (a ∘ J) =
      V.subUniformApproxError a (Finset.univ.image J) := by
  have hnorm_eq : ∀ u : Fin r → ℝ,
      ‖a ∘ J - V.submatrix J id *ᵥ u‖ =
        ‖(fun i : Finset.univ.image J ↦ a i.1) -
          V.submatrix (Subtype.val : Finset.univ.image J → Fin n) id *ᵥ u‖ := by
    intro u
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      let j : Finset.univ.image J := ⟨J k, Finset.mem_image_of_mem J (Finset.mem_univ k)⟩
      simpa [j, Matrix.mulVec, dotProduct] using
        norm_le_pi_norm ((fun i : Finset.univ.image J ↦ a i.1) -
          V.submatrix (Subtype.val : Finset.univ.image J → Fin n) id *ᵥ u) j
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp j.2
      have hle := norm_le_pi_norm (a ∘ J - V.submatrix J id *ᵥ u) k
      simpa [hk, Matrix.mulVec, dotProduct] using hle
  rw [Matrix.uniformApproxError_def, Matrix.subUniformApproxError_def,
    Matrix.uniformApproxError_def]
  congr 1
  ext y
  simp only [Set.mem_range, hnorm_eq]

/-- Stopping predicate for a state `(J, qr)` of Algorithm 3 (`alg:final_accelerated_alg`,
`accelerated_alg.tex:249`): the global residual `w = a - V *ᵥ uhat` achieves its maximum norm on
the current index tuple `J`, i.e., `¬ (‖w ∘ J‖ < ‖w‖)`. -/
def acceleratedStopped {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) (a : Fin n → ℝ)
    (st : (Fin (r + 1) → Fin n) × SmallQR r) : Prop :=
  let uhat := smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)
  ¬ ‖(a - V *ᵥ uhat) ∘ st.1‖ < ‖a - V *ᵥ uhat‖

/-- Definitional unfolding of `acceleratedStopped`. -/
theorem acceleratedStopped_def {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) (a : Fin n → ℝ)
    (st : (Fin (r + 1) → Fin n) × SmallQR r) :
    acceleratedStopped V a st ↔
      ¬ ‖(a - V *ᵥ smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)) ∘ st.1‖ <
        ‖a - V *ᵥ smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)‖ := by
  rfl

/-- One while-loop iteration of Algorithm 3 (`alg:final_accelerated_alg`,
`accelerated_alg.tex:249-258`). When `‖w ∘ J‖ < ‖w‖` for `w = a - V *ᵥ uhat`, pick a maximizing
residual index `jhat`, replace index `khat = bestReplacementIndex ...` in `J` with `jhat`, and
update the `SmallQR` factorization; otherwise leave the state unchanged. -/
noncomputable def acceleratedStep {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) (a : Fin n → ℝ)
    (st : (Fin (r + 1) → Fin n) × SmallQR r) : (Fin (r + 1) → Fin n) × SmallQR r :=
  let J := st.1
  let qr := st.2
  let uhat := smallProblemSol qr.Q qr.q' qr.R (a ∘ J)
  let w := a - V *ᵥ uhat
  if _ : ‖w ∘ J‖ < ‖w‖ then
    let jhat : Fin n :=
      Classical.choose
        (Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j ↦ |w j|)
          ⟨J 0, Finset.mem_univ _⟩)
    let khat : Fin (r + 1) :=
      bestReplacementIndex qr.Q qr.q' qr.R (a ∘ J) (V jhat) (a jhat)
    let J' : Fin (r + 1) → Fin n := Function.update J khat jhat
    let qr' : SmallQR r :=
      @dite _ ((V.submatrix J' id).IsChebyshev) (Classical.propDecidable _)
        (fun hcheb ↦ Classical.choose (exists_smallQR_of_isChebyshev hcheb))
        (fun _ ↦ qr)
    (J', qr')
  else
    st

/-- Initial state `(J₀, qr₀)` of Algorithm 3 (`alg:final_accelerated_alg`,
`accelerated_alg.tex:238-246`), pairing an injective initial tuple `J₀ : Fin (r + 1) → Fin n` with
a full QR factorization of `V.submatrix J₀ id`. -/
noncomputable def acceleratedInit {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    (J₀ : Fin (r + 1) → Fin n) (hJ₀ : Function.Injective J₀) :
    (Fin (r + 1) → Fin n) × SmallQR r :=
  have hV₀ : (V.submatrix J₀ id).IsChebyshev :=
    hV.submatrix_rows ⟨J₀, hJ₀⟩ ⟨Fin.castLEEmb (by omega)⟩
  (J₀, Classical.choose (exists_smallQR_of_isChebyshev hV₀))

/-- `t`-th iterate of Algorithm 3 (`alg:final_accelerated_alg`, `accelerated_alg.tex:231-260`)
starting from an injective tuple `J₀ : Fin (r + 1) → Fin n`. -/
noncomputable def acceleratedIter {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    (a : Fin n → ℝ) (J₀ : Fin (r + 1) → Fin n) (hJ₀ : Function.Injective J₀) (t : ℕ) :
    (Fin (r + 1) → Fin n) × SmallQR r :=
  (acceleratedStep V a)^[t] (acceleratedInit hV J₀ hJ₀)

/-- Definitional unfolding of `acceleratedIter`. -/
theorem acceleratedIter_def {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    (a : Fin n → ℝ) (J₀ : Fin (r + 1) → Fin n) (hJ₀ : Function.Injective J₀) (t : ℕ) :
    acceleratedIter hV a J₀ hJ₀ t = (acceleratedStep V a)^[t] (acceleratedInit hV J₀ hJ₀) := by
  rfl

private lemma acceleratedStep_inv {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    (a : Fin n → ℝ) {st : (Fin (r + 1) → Fin n) × SmallQR r}
    (hJ : Function.Injective st.1) (hqr : V.submatrix st.1 id = st.2.Q * st.2.R) :
    Function.Injective (acceleratedStep V a st).1 ∧
      V.submatrix (acceleratedStep V a st).1 id =
        (acceleratedStep V a st).2.Q * (acceleratedStep V a st).2.R := by
  unfold acceleratedStep
  dsimp only
  set uhat := smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)
  set w := a - V *ᵥ uhat
  by_cases hlt : ‖w ∘ st.1‖ < ‖w‖
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    set hex := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j ↦ |w j|)
      ⟨st.1 0, Finset.mem_univ _⟩
    set jhat := Classical.choose hex
    have hjhat_max : ∀ j : Fin n, |w j| ≤ |w jhat| := fun j ↦
      (Classical.choose_spec hex).2 j (Finset.mem_univ j)
    have hw_eq : |w jhat| = ‖w‖ := by
      apply le_antisymm
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm w jhat
      · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro j
        simpa [Real.norm_eq_abs] using hjhat_max j
    have hjhat_not_mem : jhat ∉ Set.range st.1 := by
      rintro ⟨k, hk⟩
      have hle : |w (st.1 k)| ≤ ‖w ∘ st.1‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (w ∘ st.1) k
      rw [hk, hw_eq] at hle
      exact not_lt_of_ge hle hlt
    set khat := bestReplacementIndex st.2.Q st.2.q' st.2.R (a ∘ st.1) (V jhat) (a jhat)
    set J' := Function.update st.1 khat jhat
    have hJ'_inj : Function.Injective J' := by
      intro x y hxy
      by_cases hx : x = khat <;> by_cases hy : y = khat
      · rw [hx, hy]
      · simp only [J', hx, Function.update_self, Function.update_of_ne hy] at hxy
        exact absurd ⟨y, hxy.symm⟩ hjhat_not_mem
      · simp only [J', hy, Function.update_self, Function.update_of_ne hx] at hxy
        exact absurd ⟨x, hxy⟩ hjhat_not_mem
      · simp only [J', Function.update_of_ne hx, Function.update_of_ne hy] at hxy
        exact hJ hxy
    have hV'_cheb : (V.submatrix J' id).IsChebyshev :=
      hV.submatrix_rows ⟨J', hJ'_inj⟩ ⟨Fin.castLEEmb (by omega)⟩
    refine ⟨hJ'_inj, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hV'_cheb)]
    exact Classical.choose_spec (exists_smallQR_of_isChebyshev hV'_cheb)
  · rw [dite_eq_right_of_eq_false (eq_false hlt)]
    exact ⟨hJ, hqr⟩

/-- Every iterate of Algorithm 3 (`alg:final_accelerated_alg`) preserves injectivity of the row
index tuple `J` and the full QR factorization invariant `V.submatrix J id = qr.Q * qr.R`. -/
theorem acceleratedIter_inv {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    (a : Fin n → ℝ) {J₀ : Fin (r + 1) → Fin n} (hJ₀ : Function.Injective J₀) (t : ℕ) :
    Function.Injective (acceleratedIter hV a J₀ hJ₀ t).1 ∧
      V.submatrix (acceleratedIter hV a J₀ hJ₀ t).1 id =
        (acceleratedIter hV a J₀ hJ₀ t).2.Q * (acceleratedIter hV a J₀ hJ₀ t).2.R := by
  induction t with
  | zero =>
    have hV₀ : (V.submatrix J₀ id).IsChebyshev :=
      hV.submatrix_rows ⟨J₀, hJ₀⟩ ⟨Fin.castLEEmb (by omega)⟩
    exact ⟨hJ₀, Classical.choose_spec (exists_smallQR_of_isChebyshev hV₀)⟩
  | succ t ih =>
    rw [acceleratedIter_def, Function.iterate_succ_apply']
    exact acceleratedStep_inv hV a ih.1 ih.2

/-- Strict monotonicity of the subproblem error along Algorithm 3 prior to termination
(`accelerated_alg.tex:225-229`). -/
theorem acceleratedIter_strict_increase_of_not_stopped {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsChebyshev) (a : Fin n → ℝ) {J₀ : Fin (r + 1) → Fin n} (hJ₀ : Function.Injective J₀)
    {t : ℕ} (hnot : ¬ acceleratedStopped V a (acceleratedIter hV a J₀ hJ₀ t)) :
    V.subUniformApproxError a (Finset.univ.image (acceleratedIter hV a J₀ hJ₀ t).1) <
      V.subUniformApproxError a (Finset.univ.image (acceleratedIter hV a J₀ hJ₀ (t + 1)).1) := by
  set st := acceleratedIter hV a J₀ hJ₀ t
  obtain ⟨hJ, hqr⟩ := acceleratedIter_inv hV a hJ₀ t
  have hVhat_cheb : (V.submatrix st.1 id).IsChebyshev :=
    hV.submatrix_rows ⟨st.1, hJ⟩ ⟨Fin.castLEEmb (by omega)⟩
  have hlt : ‖(a - V *ᵥ smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)) ∘ st.1‖ <
      ‖a - V *ᵥ smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)‖ := by
    rwa [acceleratedStopped_def, not_not] at hnot
  have hnext : (acceleratedIter hV a J₀ hJ₀ (t + 1)).1 =
      (acceleratedStep V a st).1 := by
    rw [acceleratedIter_def, Function.iterate_succ_apply']
    rfl
  rw [hnext]
  unfold acceleratedStep
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  set uhat := smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)
  set w := a - V *ᵥ uhat
  set hex := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun j ↦ |w j|)
    ⟨st.1 0, Finset.mem_univ _⟩
  set jhat := Classical.choose hex
  have hjhat_max : ∀ j : Fin n, |w j| ≤ |w jhat| := fun j ↦
    (Classical.choose_spec hex).2 j (Finset.mem_univ j)
  have hw_eq : |w jhat| = ‖w‖ := by
    apply le_antisymm
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm w jhat
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro j
      simpa [Real.norm_eq_abs] using hjhat_max j
  have huhat_eq : uhat = (V.submatrix st.1 id).bestUniformApprox (a ∘ st.1) :=
    smallProblemSol_eq_bestUniformApprox hqr hVhat_cheb (a ∘ st.1)
  have hjhat_lt :
      ‖(a - V *ᵥ (V.submatrix st.1 id).bestUniformApprox (a ∘ st.1)) ∘ st.1‖ <
        |(a - V *ᵥ (V.submatrix st.1 id).bestUniformApprox (a ∘ st.1)) jhat| := by
    rw [← huhat_eq]
    simpa only [w, hw_eq] using hlt
  rw [← uniformApproxError_submatrix_eq_subUniformApproxError,
    ← uniformApproxError_submatrix_eq_subUniformApproxError]
  exact bestReplacementIndex_strict_increase hV a hJ hqr hjhat_lt

/-- Finite-step termination of Algorithm 3 (`alg:final_accelerated_alg`,
`accelerated_alg.tex:229`): because the subproblem error strictly increases on every non-terminal
step and there are only finitely many subsets of `Fin n`, there exists `T : ℕ` at which the loop
terminates. -/
theorem exists_acceleratedIter_stopped {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsChebyshev) (a : Fin n → ℝ) {J₀ : Fin (r + 1) → Fin n}
    (hJ₀ : Function.Injective J₀) :
    ∃ T : ℕ, acceleratedStopped V a (acceleratedIter hV a J₀ hJ₀ T) := by
  by_contra hno
  push Not at hno
  have hstrict : StrictMono
      (fun t : ℕ ↦
        V.subUniformApproxError a (Finset.univ.image (acceleratedIter hV a J₀ hJ₀ t).1)) :=
    strictMono_nat_of_lt_succ fun t ↦
      acceleratedIter_strict_increase_of_not_stopped hV a hJ₀ (hno t)
  obtain ⟨s, t, hne, hst⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun t : ℕ ↦ Finset.univ.image (acceleratedIter hV a J₀ hJ₀ t).1)
  apply hne
  apply hstrict.injective
  dsimp only
  rw [hst]

/-- Output `(uhat, J)` of Algorithm 3 (`alg:final_accelerated_alg`, `accelerated_alg.tex:231-260`)
evaluated at the first terminating iterate from initial injective index tuple `J₀`. -/
noncomputable def acceleratedUniformApprox {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsChebyshev) (a : Fin n → ℝ) (J₀ : Fin (r + 1) → Fin n)
    (hJ₀ : Function.Injective J₀) : (Fin r → ℝ) × (Fin (r + 1) → Fin n) :=
  let T := @Nat.find _ (Classical.decPred _) (exists_acceleratedIter_stopped hV a hJ₀)
  let st := acceleratedIter hV a J₀ hJ₀ T
  (smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1), st.1)

/-- Correctness and finite convergence of Algorithm 3 (`alg:final_accelerated_alg`,
`accelerated_alg.tex:216-260`): starting from any injective `J₀ : Fin (r + 1) → Fin n`,
`acceleratedUniformApprox hV a J₀ hJ₀` returns `(uhat, J)` where `uhat` is the best uniform
approximant to `a` on `V`, `J` is injective, `Finset.univ.image J` achieves the global uniform
approximation error, and when `a ∉ Set.range V.mulVec`, `Finset.univ.image J` is a characteristic
set of `(V, a)`. -/
theorem acceleratedUniformApprox_spec {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsChebyshev) (a : Fin n → ℝ) {J₀ : Fin (r + 1) → Fin n}
    (hJ₀ : Function.Injective J₀) :
    let res := acceleratedUniformApprox hV a J₀ hJ₀
    V.IsBestUniformApprox a res.1 ∧
      Function.Injective res.2 ∧
      V.subUniformApproxError a (Finset.univ.image res.2) = V.uniformApproxError a ∧
      (a ∉ Set.range V.mulVec → V.IsCharacteristicSet a (Finset.univ.image res.2)) := by
  classical
  dsimp only [acceleratedUniformApprox]
  set T := Nat.find (exists_acceleratedIter_stopped hV a hJ₀)
  set st := acceleratedIter hV a J₀ hJ₀ T
  have hstop : acceleratedStopped V a st := Nat.find_spec (exists_acceleratedIter_stopped hV a hJ₀)
  obtain ⟨hJ, hqr⟩ := acceleratedIter_inv hV a hJ₀ T
  have hVhat_cheb : (V.submatrix st.1 id).IsChebyshev :=
    hV.submatrix_rows ⟨st.1, hJ⟩ ⟨Fin.castLEEmb (by omega)⟩
  set uhat := smallProblemSol st.2.Q st.2.q' st.2.R (a ∘ st.1)
  have huhat_sub : (V.submatrix st.1 id).IsBestUniformApprox (a ∘ st.1) uhat :=
    isBestUniformApprox_smallProblemSol hqr hVhat_cheb (a ∘ st.1)
  have hnorm_le : ‖(a - V *ᵥ uhat) ∘ st.1‖ ≤ ‖a - V *ᵥ uhat‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    exact norm_le_pi_norm (a - V *ᵥ uhat) (st.1 k)
  have hnorm_eq : ‖(a - V *ᵥ uhat) ∘ st.1‖ = ‖a - V *ᵥ uhat‖ :=
    le_antisymm hnorm_le (not_lt.mp hstop)
  have huhat_best : V.IsBestUniformApprox a uhat :=
    isBestUniformApprox_of_submatrix_norm_eq V a st.1 huhat_sub hnorm_eq
  have herr_eq :
      V.subUniformApproxError a (Finset.univ.image st.1) = V.uniformApproxError a := by
    rw [← uniformApproxError_submatrix_eq_subUniformApproxError,
      ← Matrix.isBestUniformApprox_iff_norm_eq.mp huhat_sub,
      ← Matrix.isBestUniformApprox_iff_norm_eq.mp huhat_best]
    exact hnorm_eq
  refine ⟨huhat_best, hJ, herr_eq, fun ha ↦ ?_⟩
  rw [Matrix.isCharacteristicSet_iff]
  refine ⟨herr_eq, fun J'' hJ'' ↦ ?_⟩
  have hcard_lt : J''.card < (Finset.univ.image st.1).card := Finset.card_lt_card hJ''
  have hcard_img : (Finset.univ.image st.1).card = r + 1 := by
    rw [Finset.card_image_of_injective _ hJ, Finset.card_fin]
  have hcard_le : J''.card ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨u₀, hu₀⟩ := hV.exists_mulVec_eq_on J'' hcard_le (fun i ↦ a i.1)
  have hsub_zero : V.subUniformApproxError a J'' ≤ 0 := by
    rw [Matrix.subUniformApproxError_def]
    calc (V.submatrix (Subtype.val : J'' → Fin n) id).uniformApproxError (fun i : J'' ↦ a i.1)
        ≤ ‖(fun i : J'' ↦ a i.1) -
            V.submatrix (Subtype.val : J'' → Fin n) id *ᵥ u₀‖ :=
          Matrix.uniformApproxError_le _ _ u₀
      _ = 0 := by
          rw [norm_eq_zero]
          ext i
          simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
          exact (hu₀ i).symm
  exact lt_of_le_of_lt hsub_zero (Matrix.uniformApproxError_pos_iff.mpr ha)

end Papers.arxiv_2410_05247
