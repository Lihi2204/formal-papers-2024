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

public import Papers.arxiv_2405_18363.HouseholderQRFL
public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.AugmentedSaddle

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Floating-Point Householder QR Solvers (Higham Theorems 20.3 & 20.4)

Concrete floating-point implementations and backward stability theorems for:

1. **Householder-QR least-squares solver (`flHouseholderLSSolve`,
   `flHouseholderLSSolve_backward_error`)**: solves $\min_x \|b - A x\|_2$ via `flHouseholderQR`,
   `flHouseholderApplyQT`, and `FloatingPoint.flBackSub`, proving backward stability
   $\hat{x} = \arg\min_x \|(b + \Delta b) - (A + \Delta A) x\|_2$ with
   $\|\Delta A\|_F \le \tilde{\gamma}_{mn}(304, u) \|A\|_F$ and
   $\|\Delta b\|_2 \le \tilde{\gamma}_{mn}(304, u) \|b\|_2$ (Higham Theorem 20.3).
2. **Björck's 4-step QR augmented system solver (`flAugmentedQRSolve`,
   `flAugmentedQRSolve_backward_error`)**: solves the $(m+n) \times (m+n)$ augmented saddle-point
   system via `flHouseholderQR`, `flForwardSub`, `flHouseholderApplyQT`, `flVecSub`, `flBackSub`,
   and `flHouseholderApplyQ`, proving the two-sided saddle perturbation
   `twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim δr_hat δx_hat =`
   `Sum.elim (f_hat + Δf) (g_hat + Δg)`
   with explicit bounds in `(m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * gammaTilde 1800 m u`
   (Higham Theorem 20.4).
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

section Helpers

private lemma exists_thin_qr_of_mulVec_injective {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ IsUnit R ∧ A = Q * R := by
  obtain ⟨Q, R, hQ, hR, -, hA_qr, hrank⟩ := Matrix.exists_thin_qr_factorization hnm A
  have hA_lin : Function.Injective A.mulVecLin := fun x y hxy ↦ hA hxy
  have hArank : A.rank = n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hA_lin, Module.finrank_pi, Fintype.card_fin]
  have hpos := hrank hArank
  have hR_unit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr <| Ne.isUnit <| by
    rw [Matrix.det_of_isUpperTriangular hR]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  exact ⟨Q, R, hQ, hR, hR_unit, hA_qr⟩

private lemma frobenius_sq_unitaryCols_mul {m n : ℕ} {Q₁ : Matrix (Fin m) (Fin n) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, ((Q₁ * M) i j) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  have hQtQ : Q₁ᵀ * Q₁ = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ₁
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let v : Fin n → ℝ := fun i ↦ M i j
  have hv : ∀ i : Fin m, (Q₁ * M) i j = (Q₁ *ᵥ v) i := fun i ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
  calc ∑ i : Fin m, ((Q₁ * M) i j) ^ 2
      = ∑ i : Fin m, (Q₁ *ᵥ v) i * (Q₁ *ᵥ v) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hv i, sq]
    _ = ∑ k : Fin n, ((Q₁ᵀ * Q₁) *ᵥ v) k * v k := by
        simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, (M i j) ^ 2 := by simp [hQtQ, sq, v]

private lemma norm_unitary_mulVec_fl {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ
  have hsq : ∑ i : Fin m, ((Q *ᵥ v) i) ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
    calc ∑ i : Fin m, ((Q *ᵥ v) i) ^ 2
        = ∑ i : Fin m, (Q *ᵥ v) i * (Q *ᵥ v) i := by simp only [sq]
      _ = ∑ k : Fin m, ((Qᵀ * Q) *ᵥ v) k * v k := by
          simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.mul_apply,
            Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m, (v i) ^ 2 := by simp [hQtQ, sq]
  have hsq' : ‖(WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
    rw [norm_toLp_sq_fin, norm_toLp_sq_fin, hsq]
  nlinarith only [norm_nonneg (WithLp.toLp 2 (Q *ᵥ v) : EuclideanSpace ℝ (Fin m)),
    norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)), hsq']

private lemma norm_unitary_transpose_mulVec_fl {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (Qᵀ *ᵥ v) : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  have hQt : Qᵀ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff] at hQ
    rw [Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  exact norm_unitary_mulVec_fl hQt v

private lemma l2_opNorm_transpose_eq_fl {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma frobenius_add_le {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ((X + Y) i j) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (X i j) ^ 2) +
        Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (Y i j) ^ 2) := by
  let xE : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 (fun p ↦ X p.1 p.2)
  let yE : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 (fun p ↦ Y p.1 p.2)
  have hx : ‖xE‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (X i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [xE, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  have hy : ‖yE‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (Y i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [yE, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  have hxy : ‖xE + yE‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ((X + Y) i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [PiLp.add_apply, xE, yE, Real.norm_eq_abs, sq_abs, Matrix.add_apply,
      Fintype.sum_prod_type]
  rw [← hx, ← hy, ← hxy]
  exact norm_add_le xE yE

private lemma isUpperTriangular_diag_ne_zero_of_isUnit {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_ut : R.IsUpperTriangular) (hR : IsUnit R) (i : Fin n) : R i i ≠ 0 := by
  have hdet : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero
  rw [Matrix.det_of_isUpperTriangular hR_ut] at hdet
  exact Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)

private lemma mulVec_submatrix_castLE_eq {m n : ℕ} (hnm : n ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) ℝ) (c : Fin m → ℝ) :
    (Q.submatrix id (Fin.castLE hnm))ᵀ *ᵥ (Q *ᵥ c) = fun i ↦ c (Fin.castLE hnm i) := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ
  ext i
  have hsum : ∀ k : Fin m,
      ((Q.submatrix id (Fin.castLE hnm))ᵀ * Q) i k =
        (Qᵀ * Q) (Fin.castLE hnm i) k := fun k ↦ by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin m, (Q.submatrix id (Fin.castLE hnm))ᵀ i j * (Q *ᵥ c) j
      = ∑ k : Fin m, ((Q.submatrix id (Fin.castLE hnm))ᵀ * Q) i k * c k := by
          simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.mul_apply,
            Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ k : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) (Fin.castLE hnm i) k * c k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hsum k, hQtQ]
    _ = c (Fin.castLE hnm i) := by simp [Matrix.one_apply]

private lemma qr_submatrix_eq_mul_padRows {m n : ℕ} (hnm : n ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℝ} {R_full : Matrix (Fin m) (Fin n) ℝ}
    (htrap : R_full.IsUpperTrapezoidal) :
    Q * R_full = Q * Matrix.padRows m (R_full.submatrix (Fin.castLE hnm) id) := by
  congr 1; ext i j
  by_cases hi : i.val < n
  · simp [Matrix.padRows_apply, hi]
  · have hlt : (j : ℕ) < (i : ℕ) := lt_of_lt_of_le j.isLt (Nat.not_lt.mp hi)
    simp [Matrix.padRows_apply, hi, (Matrix.isUpperTrapezoidal_iff.mp htrap) i j hlt]

private lemma submatrix_castLE_eq_mul_padRows_one {m n : ℕ} (hnm : n ≤ m)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    Q.submatrix id (Fin.castLE hnm) = Q * Matrix.padRows m (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.castLE hnm j)]
  · simp [Matrix.padRows_apply, Matrix.one_apply]
  · intro k _ hk
    have hpad : Matrix.padRows m (1 : Matrix (Fin n) (Fin n) ℝ) k j = 0 := by
      by_cases hk_lt : (k : ℕ) < n
      · simp only [Matrix.padRows_apply, hk_lt, ↓reduceDIte, Matrix.one_apply]
        split_ifs with heq
        · exfalso; exact hk (Fin.ext (congrArg (fun x : Fin n ↦ (x : ℕ)) heq))
        · rfl
      · simp [Matrix.padRows_apply, hk_lt]
    rw [hpad, mul_zero]
  · simp

private lemma padRows_mul_eq_vecJoin_zero {m n : ℕ} (hnm : n ≤ m)
    (v : Fin n → ℝ) :
    Matrix.padRows m (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = Matrix.vecJoin hnm v 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin n)]
    · simp [Matrix.padRows_apply, hi, Matrix.vecJoin_apply]
    · intro j _ hj
      simp only [Matrix.padRows_apply, hi, ↓reduceDIte, Matrix.one_apply]
      split_ifs with heq
      · exfalso; apply hj; ext; exact (congrArg Fin.val heq).symm
      · simp
    · simp
  · simp [Matrix.padRows_apply, hi, Matrix.vecJoin_apply]

end Helpers

/-! ### 1. Floating-point Householder-QR least-squares solver (Higham Theorem 20.3) -/

section HouseholderLSSolve

/-- Rounding-error schedule for `flHouseholderLSSolve` on `m × n`. -/
structure HouseholderLSSolveRound (m n : ℕ) where
  /-- Householder QR factorization rounding schedule. -/
  qr : HouseholderQRRound m n
  /-- Forward orthogonal application `Qᵀ b` rounding schedule. -/
  applyQT : HouseholderApplyQRound m n
  /-- Multiplicative perturbations for upper-triangular back substitution. -/
  δBack : Fin n → Fin n → ℝ
  /-- Additive perturbations for upper-triangular back substitution. -/
  ηBack : Fin n → Fin n → ℝ
  /-- Diagonal division perturbations for upper-triangular back substitution. -/
  ζBack : Fin n → ℝ

/-- Uniform unit-roundoff bound `|δ| ≤ u` on every perturbation in `HouseholderLSSolveRound`. -/
@[expose] def HouseholderLSSolveRound.BoundedBy {m n : ℕ} (ρ : HouseholderLSSolveRound m n)
    (u : ℝ) : Prop :=
  ρ.qr.BoundedBy u ∧ ρ.applyQT.BoundedBy u ∧
    (∀ i j, |ρ.δBack i j| ≤ u) ∧ (∀ i j, |ρ.ηBack i j| ≤ u) ∧ (∀ i, |ρ.ζBack i| ≤ u)

/-- Concrete floating-point Householder-QR least-squares solver for `min_x ‖b - A x‖₂`: computes
`(F, R_hat) = flHouseholderQR A ρ.qr`, `c_hat = flHouseholderApplyQT F b ρ.applyQT`, and solves
`R₁ x = c₁` via `FloatingPoint.flBackSub`. -/
@[expose] noncomputable def flHouseholderLSSolve {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : HouseholderLSSolveRound m n) :
    Fin n → ℝ :=
  let qrRes := flHouseholderQR A ρ.qr
  let R₁ : Matrix (Fin n) (Fin n) ℝ := qrRes.2.submatrix (Fin.castLE hnm) id
  let c_hat := flHouseholderApplyQT qrRes.1 b ρ.applyQT
  let c₁ : Fin n → ℝ := fun i ↦ c_hat (Fin.castLE hnm i)
  FloatingPoint.flBackSub R₁ c₁ ρ.δBack ρ.ηBack ρ.ζBack

/-- **Higham Theorem 20.3 (Householder-QR least-squares backward stability)**: under
`Function.Injective A.mulVec`, `0 ≤ u`, `(m + 4) * u ≤ 1 / 8`, `304 * (m * n) * u < 1`, and
`√n * gammaTilde 304 (m * n) u * rectCondNumber A < 1`, there exist `ΔA` and `Δb` with
`‖ΔA‖_F ≤ gammaTilde 304 (m * n) u * ‖A‖_F`, `‖Δb‖₂ ≤ gammaTilde 304 (m * n) u * ‖b‖₂`,
`Function.Injective (A + ΔA).mulVec`, such that `x_hat = flHouseholderLSSolve hnm A b ρ` is the
unique least-squares solution `(A + ΔA).pinv (b + Δb)`. -/
theorem flHouseholderLSSolve_backward_error {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b : Fin m → ℝ) (ρ : HouseholderLSSolveRound m n) {u : ℝ} (hu : 0 ≤ u)
    (hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8) (hmn : 304 * ((m * n : ℕ) : ℝ) * u < 1)
    (hα : Real.sqrt n * FloatingPoint.gammaTilde 304 (m * n) u * rectCondNumber A < 1)
    (hρ : ρ.BoundedBy u) :
    let x_hat := flHouseholderLSSolve hnm A b ρ
    ∃ (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δb : Fin m → ℝ),
      Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2) ≤
        FloatingPoint.gammaTilde 304 (m * n) u *
          Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) ∧
      ‖(WithLp.toLp 2 Δb : EuclideanSpace ℝ (Fin m))‖ ≤
        FloatingPoint.gammaTilde 304 (m * n) u *
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖ ∧
      Function.Injective (A + ΔA).mulVec ∧
      (A + ΔA).IsLeastSquaresSol (WithLp.toLp 2 (b + Δb)) (WithLp.toLp 2 x_hat) ∧
      WithLp.toLp 2 x_hat = (A + ΔA).pinv.toEuclideanLin (WithLp.toLp 2 (b + Δb)) := by
  intro x_hat
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, by simp, by simp, by simpa using hA, ?_, ?_⟩
    · intro y
      have hy0 : y = 0 := Subsingleton.elim y 0
      have hx0 : (WithLp.toLp 2 x_hat : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
      simp [hy0, hx0]
    · exact Subsingleton.elim _ _
  · rcases hρ with ⟨hqr_ρ, hqt_ρ, hδb, hηb, hζb⟩
    have hm_ge1 : 1 ≤ m := Nat.lt_of_lt_of_le hn hnm
    have hmn_pos : 0 < m * n := Nat.mul_pos hm_ge1 hn
    have hn_le_mn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg n) (Nat.one_le_cast.mpr hm_ge1)
    have hmn_150 : 150 * ((m * n : ℕ) : ℝ) * u < 1 := by
      have : 0 ≤ ((m * n : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
      linarith
    have hnu : (n : ℝ) * u < 1 := by
      have : (n : ℝ) * u ≤ ((m * n : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_right hn_le_mn hu
      have : 0 ≤ ((m * n : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
      linarith
    have hγ150_nn : 0 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
      FloatingPoint.gammaTilde_nonneg (by norm_num) hu hmn_150
    have hγ304_nn : 0 ≤ FloatingPoint.gammaTilde 304 (m * n) u :=
      FloatingPoint.gammaTilde_nonneg (by norm_num) hu hmn
    have hγ150_le_304 : FloatingPoint.gammaTilde 150 (m * n) u ≤
        FloatingPoint.gammaTilde 304 (m * n) u :=
      FloatingPoint.gammaTilde_mono_left (by norm_num) hu hmn
    set res := flHouseholderQR A ρ.qr
    set Q := res.1.toOrthogonalMatrix
    set Q₁ : Matrix (Fin m) (Fin n) ℝ := Q.submatrix id (Fin.castLE hnm)
    set R₁ : Matrix (Fin n) (Fin n) ℝ := res.2.submatrix (Fin.castLE hnm) id
    set E₀ : Matrix (Fin m) (Fin n) ℝ := Q₁ * R₁ - A
    obtain ⟨hval, hQ₁, hR₁_ut, hAE₀, hE₀_frob⟩ :=
      flHouseholderQR_thin_backward_error hnm A ρ.qr hu hm4 hmn_150 hqr_ρ
    obtain ⟨_, htrap_full, hQ_mem, _, _, _⟩ :=
      flHouseholderQR_backward_error A ρ.qr hu hm4 hmn_150 hqr_ρ
    obtain ⟨Q_ex, R_ex, hQ_ex, _, hR_ex, hA_ex⟩ := exists_thin_qr_of_mulVec_injective hnm hA
    have hα_150 : Real.sqrt ↑(Fintype.card (Fin n)) * FloatingPoint.gammaTilde 150 (m * n) u *
        rectCondNumber A < 1 := by
      have h1 : Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * rectCondNumber A ≤
          Real.sqrt n * FloatingPoint.gammaTilde 304 (m * n) u * rectCondNumber A :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hγ150_le_304 (Real.sqrt_nonneg _)) (rectCondNumber_nonneg A)
      simpa only [Fintype.card_fin] using h1.trans_lt hα
    obtain ⟨hR₁_unit, _⟩ := Matrix.isUnit_and_l2_opNorm_inv_le_of_perturbed_qr
      hQ_ex hR_ex hA_ex hQ₁ hAE₀ hγ150_nn hE₀_frob hα_150
    have hR₁_diag : ∀ i, R₁ i i ≠ 0 :=
      isUpperTriangular_diag_ne_zero_of_isUnit hR₁_ut hR₁_unit
    set c_hat := flHouseholderApplyQT res.1 b ρ.applyQT
    set c₁ : Fin n → ℝ := fun i ↦ c_hat (Fin.castLE hnm i)
    set Δb := Q *ᵥ c_hat - b
    obtain ⟨hchat_eq, -, hΔb_norm⟩ :=
      flHouseholderApplyQT_backward_error res.1 b ρ.applyQT hu hm4 hmn_150 hval hqt_ρ
    obtain ⟨ΔR, -, -, hback_eq, hΔR_frob, -⟩ :=
      FloatingPoint.exists_backwardError_flBackSub hR₁_ut hR₁_diag c₁
        ρ.δBack ρ.ηBack ρ.ζBack hu hnu hδb hηb hζb
    change (R₁ + ΔR) *ᵥ x_hat = c₁ at hback_eq
    set ΔA : Matrix (Fin m) (Fin n) ℝ := E₀ + Q₁ * ΔR
    have hn_u_le : (n : ℝ) * u ≤ ((m * n : ℕ) : ℝ) * u :=
      mul_le_mul_of_nonneg_right hn_le_mn hu
    have hconst_le : FloatingPoint.gammaTilde 150 (m * n) u +
        FloatingPoint.triGammaConst n u * (1 + FloatingPoint.gammaTilde 150 (m * n) u) ≤
        FloatingPoint.gammaTilde 304 (m * n) u := by
      set t : ℝ := ((m * n : ℕ) : ℝ) * u
      have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hu
      have ht_304 : 304 * t < 1 := by simpa only [t, mul_assoc] using hmn
      have ht_150 : 150 * t ≤ 1 / 2 := by linarith only [ht_304, ht_nn]
      have htri_le : FloatingPoint.triGammaConst n u ≤ t / (1 - t) := by
        rw [FloatingPoint.triGammaConst_eq_div]
        rw [div_le_div_iff₀ (sub_pos.mpr hnu) (by linarith only [ht_304, ht_nn])]
        nlinarith only [hn_u_le, ht_nn]
      rw [FloatingPoint.gammaTilde_def, FloatingPoint.gammaTilde_def]
      have h150_pos : 0 < 1 - 150 * t := by linarith only [ht_150]
      have h1_pos : 0 < 1 - t := by linarith only [ht_304, ht_nn]
      have h304_pos : 0 < 1 - 304 * t := by linarith only [ht_304]
      have h1p : 1 + 150 * t / (1 - 150 * t) = 1 / (1 - 150 * t) := by field_simp; ring
      have hdiv2 : 1 / (1 - 150 * t) ≤ 2 := by
        rw [div_le_iff₀ h150_pos]; linarith only [ht_150]
      have htri_nn : 0 ≤ FloatingPoint.triGammaConst n u :=
        FloatingPoint.triGammaConst_nonneg hu hnu
      have hstep1 : 150 * t / (1 - 150 * t) +
          FloatingPoint.triGammaConst n u * (1 + 150 * t / (1 - 150 * t)) ≤
          150 * t / (1 - 304 * t) + 2 * (t / (1 - 304 * t)) := by
        have ha : 150 * t / (1 - 150 * t) ≤ 150 * t / (1 - 304 * t) :=
          div_le_div_of_nonneg_left (by positivity) h304_pos (by linarith only [ht_nn])
        have hb1 : FloatingPoint.triGammaConst n u * (1 + 150 * t / (1 - 150 * t)) ≤
            (t / (1 - t)) * 2 := mul_le_mul htri_le (h1p ▸ hdiv2) (by positivity) (by positivity)
        have hb2 : (t / (1 - t)) * 2 ≤ 2 * (t / (1 - 304 * t)) := by
          rw [mul_comm _ 2]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left ht_nn h304_pos (by linarith only [ht_nn])) (by norm_num)
        linarith only [ha, hb1, hb2]
      have hstep2 : 150 * t / (1 - 304 * t) + 2 * (t / (1 - 304 * t)) ≤
          304 * t / (1 - 304 * t) := by
        rw [← mul_div_assoc (2 : ℝ) t (1 - 304 * t), ← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [ht_nn]) h304_pos.le
      calc 150 * ((m * n : ℕ) : ℝ) * u / (1 - 150 * ((m * n : ℕ) : ℝ) * u) +
            FloatingPoint.triGammaConst n u *
              (1 + 150 * ((m * n : ℕ) : ℝ) * u / (1 - 150 * ((m * n : ℕ) : ℝ) * u))
          = 150 * t / (1 - 150 * t) +
              FloatingPoint.triGammaConst n u * (1 + 150 * t / (1 - 150 * t)) := by
            dsimp only [t]; ring
        _ ≤ 304 * t / (1 - 304 * t) := hstep1.trans hstep2
        _ = 304 * ((m * n : ℕ) : ℝ) * u / (1 - 304 * ((m * n : ℕ) : ℝ) * u) := by
            dsimp only [t]; ring
    have hR₁_frob : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (R₁ i j) ^ 2) ≤
        (1 + FloatingPoint.gammaTilde 150 (m * n) u) *
          Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
      have hQ₁R₁ : ∑ i : Fin n, ∑ j : Fin n, (R₁ i j) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin n, ((Q₁ * R₁) i j) ^ 2 :=
        (frobenius_sq_unitaryCols_mul hQ₁ R₁).symm
      rw [hQ₁R₁, ← hAE₀]
      calc Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ((A + E₀) i j) ^ 2)
          ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) +
              Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E₀ i j) ^ 2) := frobenius_add_le A E₀
        _ ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) +
              FloatingPoint.gammaTilde 150 (m * n) u *
                Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := add_le_add le_rfl hE₀_frob
        _ = (1 + FloatingPoint.gammaTilde 150 (m * n) u) *
              Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by ring
    have hQ₁ΔR_frob : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ((Q₁ * ΔR) i j) ^ 2) ≤
        FloatingPoint.triGammaConst n u * (1 + FloatingPoint.gammaTilde 150 (m * n) u) *
          Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
      rw [frobenius_sq_unitaryCols_mul hQ₁ ΔR]
      refine hΔR_frob.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hR₁_frob (FloatingPoint.triGammaConst_nonneg hu hnu)
    have hΔA_frob : Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2) ≤
        FloatingPoint.gammaTilde 304 (m * n) u *
          Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
      calc Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (ΔA i j) ^ 2)
          ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (E₀ i j) ^ 2) +
              Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ((Q₁ * ΔR) i j) ^ 2) :=
            frobenius_add_le E₀ (Q₁ * ΔR)
        _ ≤ (FloatingPoint.gammaTilde 150 (m * n) u +
              FloatingPoint.triGammaConst n u * (1 + FloatingPoint.gammaTilde 150 (m * n) u)) *
              Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
            linarith only [hE₀_frob, hQ₁ΔR_frob]
        _ ≤ FloatingPoint.gammaTilde 304 (m * n) u *
              Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) :=
            mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _)
    have hΔb_bound : ‖(WithLp.toLp 2 Δb : EuclideanSpace ℝ (Fin m))‖ ≤
        FloatingPoint.gammaTilde 304 (m * n) u *
          ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin m))‖ :=
      hΔb_norm.trans (mul_le_mul_of_nonneg_right hγ150_le_304 (norm_nonneg _))
    have hΔA_op : ‖ΔA‖ ≤ Real.sqrt n * FloatingPoint.gammaTilde 304 (m * n) u * ‖A‖ := by
      simpa only [Fintype.card_fin] using
        Matrix.l2_opNorm_le_sqrt_card_mul_of_frobenius_le hγ304_nn hΔA_frob
    have hpinv_ΔA : ‖A.pinv‖ * ‖ΔA‖ < 1 := by
      have h1 : ‖A.pinv‖ * ‖ΔA‖ ≤
          Real.sqrt n * FloatingPoint.gammaTilde 304 (m * n) u * rectCondNumber A := by
        calc ‖A.pinv‖ * ‖ΔA‖
            ≤ ‖A.pinv‖ * (Real.sqrt n * FloatingPoint.gammaTilde 304 (m * n) u * ‖A‖) :=
              mul_le_mul_of_nonneg_left hΔA_op (norm_nonneg _)
          _ = Real.sqrt n * FloatingPoint.gammaTilde 304 (m * n) u * rectCondNumber A := by
              rw [rectCondNumber_def]; ring
      exact h1.trans_lt hα
    obtain ⟨hsol_pinv, huniq⟩ := Matrix.existsUnique_isLeastSquaresSol_add_of_opNorm_mul_lt_one
      hA hpinv_ΔA (WithLp.toLp 2 b) (WithLp.toLp 2 Δb)
    obtain ⟨hinj_add, -⟩ := Matrix.mulVec_injective_add_and_l2_opNorm_pinv_le hA hpinv_ΔA
    have hnormal : ((A + ΔA)ᵀ * (A + ΔA)).toEuclideanLin (WithLp.toLp 2 x_hat) =
        (A + ΔA)ᵀ.toEuclideanLin (WithLp.toLp 2 (b + Δb)) := by
      apply WithLp.ofLp_injective 2
      change ((A + ΔA)ᵀ * (A + ΔA)) *ᵥ x_hat = (A + ΔA)ᵀ *ᵥ (b + Δb)
      have hA_fac : A + ΔA = Q₁ * (R₁ + ΔR) := by
        calc A + ΔA = (A + E₀) + Q₁ * ΔR := by simp only [ΔA, add_assoc]
          _ = Q₁ * R₁ + Q₁ * ΔR := by rw [hAE₀]
          _ = Q₁ * (R₁ + ΔR) := by rw [Matrix.mul_add]
      have hmul : (A + ΔA) *ᵥ x_hat = Q₁ *ᵥ c₁ := by
        rw [hA_fac, ← Matrix.mulVec_mulVec, hback_eq]
      have hb_eq : b + Δb = Q *ᵥ c_hat := by simp [Δb]
      rw [← Matrix.mulVec_mulVec, hmul, hb_eq, hA_fac, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, mulVec_submatrix_castLE_eq hnm hQ_mem c_hat]
      have hQ₁T : Q₁ᵀ *ᵥ (Q₁ *ᵥ c₁) = c₁ := by
        have hQ₁T_mat : Q₁ᵀ * Q₁ = 1 := by
          dsimp only [Q₁]
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ₁
        rw [Matrix.mulVec_mulVec, hQ₁T_mat, Matrix.one_mulVec]
      change (R₁ᵀ + ΔRᵀ) *ᵥ (Q₁ᵀ *ᵥ (Q₁ *ᵥ c₁)) = (R₁ᵀ + ΔRᵀ) *ᵥ c₁
      rw [hQ₁T]
    have hls : (A + ΔA).IsLeastSquaresSol (WithLp.toLp 2 (b + Δb)) (WithLp.toLp 2 x_hat) := by
      have hadd_lp : (WithLp.toLp 2 (b + Δb) : EuclideanSpace ℝ (Fin m)) =
          WithLp.toLp 2 b + WithLp.toLp 2 Δb := rfl
      rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq,
        ← Matrix.normal_eq_iff_toEuclideanLin_eq]
      exact hnormal
    have hx_eq_pinv :
        WithLp.toLp 2 x_hat = (A + ΔA).pinv.toEuclideanLin (WithLp.toLp 2 (b + Δb)) :=
      huniq (WithLp.toLp 2 x_hat) hls
    exact ⟨ΔA, Δb, hΔA_frob, hΔb_bound, hinj_add, hls, hx_eq_pinv⟩

end HouseholderLSSolve

/-! ### 2. Floating-point 4-step QR augmented system solver (Higham Theorem 20.4) -/

section AugmentedQRSolveFL

/-- Rounding-error schedule for `flAugmentedQRSolve` on `m × n`. -/
structure AugmentedQRSolveRound (m n : ℕ) where
  /-- Householder QR factorization rounding schedule. -/
  qr : HouseholderQRRound m n
  /-- Multiplicative perturbations for lower-triangular forward substitution. -/
  δFwd : Fin n → Fin n → ℝ
  /-- Additive perturbations for lower-triangular forward substitution. -/
  ηFwd : Fin n → Fin n → ℝ
  /-- Diagonal division perturbations for lower-triangular forward substitution. -/
  ζFwd : Fin n → ℝ
  /-- Forward orthogonal application `Qᵀ f_hat` rounding schedule. -/
  applyQT : HouseholderApplyQRound m n
  /-- Subtraction perturbations for `k₁ - h_hat`. -/
  δSub : Fin n → ℝ
  /-- Multiplicative perturbations for upper-triangular back substitution. -/
  δBack : Fin n → Fin n → ℝ
  /-- Additive perturbations for upper-triangular back substitution. -/
  ηBack : Fin n → Fin n → ℝ
  /-- Diagonal division perturbations for upper-triangular back substitution. -/
  ζBack : Fin n → ℝ
  /-- Orthogonal application `Q [h_hat; k₂]` rounding schedule. -/
  applyQ : HouseholderApplyQRound m n

/-- Uniform unit-roundoff bound `|δ| ≤ u` on every perturbation in `AugmentedQRSolveRound`. -/
@[expose] def AugmentedQRSolveRound.BoundedBy {m n : ℕ} (ρ : AugmentedQRSolveRound m n) (u : ℝ) :
    Prop :=
  ρ.qr.BoundedBy u ∧
    (∀ i j, |ρ.δFwd i j| ≤ u) ∧ (∀ i j, |ρ.ηFwd i j| ≤ u) ∧ (∀ i, |ρ.ζFwd i| ≤ u) ∧
    ρ.applyQT.BoundedBy u ∧ (∀ i, |ρ.δSub i| ≤ u) ∧
    (∀ i j, |ρ.δBack i j| ≤ u) ∧ (∀ i j, |ρ.ηBack i j| ≤ u) ∧ (∀ i, |ρ.ζBack i| ≤ u) ∧
    ρ.applyQ.BoundedBy u

/-- Concrete floating-point implementation of Björck's 4-step QR solver for the augmented
saddle-point system `[[I, A], [Aᵀ, 0]] *ᵥ [δr, δx] = [f_hat, g_hat]`. -/
@[expose] noncomputable def flAugmentedQRSolve {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (f_hat : Fin m → ℝ) (g_hat : Fin n → ℝ)
    (ρ : AugmentedQRSolveRound m n) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let qrRes := flHouseholderQR A ρ.qr
  let R₁ : Matrix (Fin n) (Fin n) ℝ := qrRes.2.submatrix (Fin.castLE hnm) id
  let h_hat := FloatingPoint.flForwardSub R₁ᵀ g_hat ρ.δFwd ρ.ηFwd ρ.ζFwd
  let k_hat := flHouseholderApplyQT qrRes.1 f_hat ρ.applyQT
  let k₁ := Matrix.vecTop hnm k_hat
  let k₂ := Matrix.vecBot hnm k_hat
  let rhs := FloatingPoint.flVecSub k₁ h_hat ρ.δSub
  let δx_hat := FloatingPoint.flBackSub R₁ rhs ρ.δBack ρ.ηBack ρ.ζBack
  let δr_hat := flHouseholderApplyQ qrRes.1 (Matrix.vecJoin hnm h_hat k₂) ρ.applyQ
  (δr_hat, δx_hat)

/-- **Higham Theorem 20.4 (backward stability of Björck's 4-step QR solver)**:
given `f_hat` and `g_hat`, `flAugmentedQRSolve hnm A f_hat g_hat ρ` produces `(δr_hat, δx_hat)`
satisfying an exact two-sided saddle-point system
`twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim δr_hat δx_hat =`
`Sum.elim (f_hat + Δf) (g_hat + Δg)`
with `‖E₁‖, ‖E₂‖ ≤ m n^(3/2) γ̃_m(1800, u) ‖A‖`,
`‖Δf‖ ≤ m n^(3/2) γ̃_m(1800, u) (‖f_hat‖ + ‖δr_hat‖)`, and
`‖Δg‖ ≤ m n^(3/2) γ̃_m(1800, u) ‖A‖ ‖δr_hat‖`. -/
theorem flAugmentedQRSolve_backward_error {m n : ℕ} [NeZero n] (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (f_hat : Fin m → ℝ) (g_hat : Fin n → ℝ) (ρ : AugmentedQRSolveRound m n) {u : ℝ}
    (hu : 0 ≤ u) (hm_u : 1800 * (m : ℝ) * u < 1)
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) *
      rectCondNumber A < 1)
    (hρ : ρ.BoundedBy u) :
    let sol := flAugmentedQRSolve hnm A f_hat g_hat ρ
    let ε := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u
    ∃ (E₁ E₂ : Matrix (Fin m) (Fin n) ℝ) (Δf : Fin m → ℝ) (Δg : Fin n → ℝ),
      ‖E₁‖ ≤ ε * ‖A‖ ∧ ‖E₂‖ ≤ ε * ‖A‖ ∧
      ‖(WithLp.toLp 2 Δf : EuclideanSpace ℝ (Fin m))‖ ≤
        ε * (‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
          ‖(WithLp.toLp 2 sol.1 : EuclideanSpace ℝ (Fin m))‖) ∧
      ‖(WithLp.toLp 2 Δg : EuclideanSpace ℝ (Fin n))‖ ≤
        ε * ‖A‖ * ‖(WithLp.toLp 2 sol.1 : EuclideanSpace ℝ (Fin m))‖ ∧
      Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim sol.1 sol.2 =
        Sum.elim (f_hat + Δf) (g_hat + Δg) := by
  intro sol ε
  rcases hρ with ⟨hqr_ρ, hδf, hηf, hζf, hqt_ρ, hδsub, hδb, hηb, hζb, hq_ρ⟩
  have hn_pos : 0 < n := NeZero.pos n
  have hm_ge1 : 1 ≤ m := Nat.lt_of_lt_of_le hn_pos hnm
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  have hm_ge1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge1
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le one_pos hm_ge1_r
  have hA_ne : A ≠ 0 := by
    intro hA0
    have h0 : A.mulVec (Pi.single ⟨0, hn_pos⟩ 1) = A.mulVec 0 := by simp [hA0]
    have h1 := hA h0
    have h2 := congrFun h1 ⟨0, hn_pos⟩
    simp at h2
  have hκ_ge1 : 1 ≤ rectCondNumber A := one_le_rectCondNumber_of_ne_zero hA_ne
  have hγ1800_nn : 0 ≤ FloatingPoint.gammaTilde 1800 m u :=
    FloatingPoint.gammaTilde_nonneg (by norm_num) hu hm_u
  have hγ_def : FloatingPoint.gammaTilde 1800 m u =
      1800 * (m : ℝ) * u / (1 - 1800 * (m : ℝ) * u) :=
    FloatingPoint.gammaTilde_def 1800 m u
  have h1_sub_le : 1 - 1800 * (m : ℝ) * u ≤ 1 := by
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1800) hm_nn) hu]
  have hγ_ge_lin : 1800 * (m : ℝ) * u ≤ FloatingPoint.gammaTilde 1800 m u := by
    rw [hγ_def]
    exact le_div_self (by positivity) (sub_pos.mpr hm_u) h1_sub_le
  have hsqrt_n_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_ge1
  have hn_32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add (Nat.cast_pos.mpr hn_pos),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hn_le_32 : (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hn_32]; exact le_mul_of_one_le_right (Nat.cast_nonneg n) hsqrt_n_ge1
  have hsqrt2_gt : (2 : ℝ) < Real.sqrt 2 + 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hε_nn : 0 ≤ ε := mul_nonneg (mul_nonneg hm_nn (by positivity)) hγ1800_nn
  have hε_lt_half : ε < 1 / 2 := by
    have h2ε : 2 * ε ≤ (Real.sqrt 2 + 1) * ε * rectCondNumber A := calc
      2 * ε ≤ (Real.sqrt 2 + 1) * ε := mul_le_mul_of_nonneg_right hsqrt2_gt.le hε_nn
      _ ≤ (Real.sqrt 2 + 1) * ε * rectCondNumber A := le_mul_of_one_le_right (by positivity) hκ_ge1
    linarith
  have hmn_1800 : 1800 * ((m * n : ℕ) : ℝ) * u < 1 / 2 := by
    have h1 : 2 * (1800 * ((m * n : ℕ) : ℝ) * u) ≤
        (Real.sqrt 2 + 1) * ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) *
          FloatingPoint.gammaTilde 1800 m u) * rectCondNumber A := by
      rw [Nat.cast_mul]
      calc 2 * (1800 * ((m : ℝ) * (n : ℝ)) * u)
          = 2 * ((n : ℝ) * (1800 * (m : ℝ) * u)) := by ring
        _ ≤ (Real.sqrt 2 + 1) * ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) *
              FloatingPoint.gammaTilde 1800 m u) * rectCondNumber A := by
            have hleft : 2 * ((n : ℝ) * (1800 * (m : ℝ) * u)) ≤
                (Real.sqrt 2 + 1) * ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) *
                  FloatingPoint.gammaTilde 1800 m u) := by
              refine mul_le_mul hsqrt2_gt.le ?_ (by positivity) (by positivity)
              calc (n : ℝ) * (1800 * (m : ℝ) * u)
                  ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u :=
                    mul_le_mul hn_le_32 hγ_ge_lin (by positivity) (by positivity)
                _ ≤ (m : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) :=
                    le_mul_of_one_le_left (mul_nonneg (by positivity) hγ1800_nn) hm_ge1_r
                _ = (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u := by
                    ring
            exact hleft.trans (le_mul_of_one_le_right (by positivity) hκ_ge1)
    linarith
  have hmn_u_nn : 0 ≤ ((m * n : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have hmn_150 : 150 * ((m * n : ℕ) : ℝ) * u < 1 / 3 := by
    linarith only [hmn_1800, hmn_u_nn]
  have hm4 : ((m + 4 : ℕ) : ℝ) * u ≤ 1 / 8 := by
    have : ((m + 4 : ℕ) : ℝ) ≤ 5 * (m : ℝ) := by push_cast; linarith only [hm_ge1_r]
    have := mul_le_mul_of_nonneg_right this hu
    linarith only [this, hm_u]
  have hnu_le_mn : (n : ℝ) * u ≤ ((m * n : ℕ) : ℝ) * u := by
    have : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact le_mul_of_one_le_left (Nat.cast_nonneg n) hm_ge1_r
    exact mul_le_mul_of_nonneg_right this hu
  have hnu : (n : ℝ) * u < 1 := by linarith only [hnu_le_mn, hmn_150, hmn_u_nn]
  have hnu_half : (n : ℝ) * u ≤ 1 / 2 := by linarith only [hnu_le_mn, hmn_150, hmn_u_nn]
  have hγ150_lt_1 : 150 * ((m * n : ℕ) : ℝ) * u < 1 := by linarith only [hmn_150]
  have hγ150_nn : 0 ≤ FloatingPoint.gammaTilde 150 (m * n) u :=
    FloatingPoint.gammaTilde_nonneg (by norm_num) hu hγ150_lt_1
  have hγ150_le_half : FloatingPoint.gammaTilde 150 (m * n) u ≤ 1 := by
    rw [FloatingPoint.gammaTilde_def, div_le_one (sub_pos.mpr hγ150_lt_1)]
    linarith only [hmn_150, hmn_u_nn]
  have hγ150_lin : FloatingPoint.gammaTilde 150 (m * n) u ≤ 300 * ((m * n : ℕ) : ℝ) * u :=
    (FloatingPoint.gammaTilde_le_two_mul (c := 150) (n := m * n) (by norm_num) hu
      (by linarith only [hmn_150])).trans_eq (by ring)
  have htri_lin : FloatingPoint.triGammaConst n u ≤ 2 * (n : ℝ) * u :=
    FloatingPoint.triGammaConst_le_two_mul hu hnu_half
  have htri_nn : 0 ≤ FloatingPoint.triGammaConst n u :=
    FloatingPoint.triGammaConst_nonneg hu hnu
  set res := flHouseholderQR A ρ.qr
  set Q := res.1.toOrthogonalMatrix
  set Q₁ : Matrix (Fin m) (Fin n) ℝ := Q.submatrix id (Fin.castLE hnm)
  set R₁ : Matrix (Fin n) (Fin n) ℝ := res.2.submatrix (Fin.castLE hnm) id
  set E₀ : Matrix (Fin m) (Fin n) ℝ := Q₁ * R₁ - A
  obtain ⟨hval, hQ₁, hR₁_ut, hAE₀, hE₀_frob⟩ :=
    flHouseholderQR_thin_backward_error hnm A ρ.qr hu hm4 hγ150_lt_1 hqr_ρ
  obtain ⟨-, htrap_full, hQ_mem, _, _, _⟩ :=
    flHouseholderQR_backward_error A ρ.qr hu hm4 hγ150_lt_1 hqr_ρ
  obtain ⟨Q_ex, R_ex, hQ_ex, _, hR_ex, hA_ex⟩ := exists_thin_qr_of_mulVec_injective hnm hA
  have hα_150 : Real.sqrt ↑(Fintype.card (Fin n)) * FloatingPoint.gammaTilde 150 (m * n) u *
      rectCondNumber A < 1 := by
    have h1 : Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u ≤
        (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u := by
      calc Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u
          ≤ Real.sqrt n * (300 * ((m * n : ℕ) : ℝ) * u) :=
            mul_le_mul_of_nonneg_left hγ150_lin (Real.sqrt_nonneg _)
        _ = 300 * (m : ℝ) * ((n : ℝ) * Real.sqrt n) * u := by
            rw [Nat.cast_mul]; ring
        _ = (n : ℝ) ^ ((3 : ℝ) / 2) * (300 * (m : ℝ) * u) := by
            rw [hn_32]; ring
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ (m : ℝ) * u := mul_nonneg hm_nn hu
            linarith only [hγ_ge_lin, this]
        _ ≤ (m : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) :=
            le_mul_of_one_le_left (mul_nonneg (by positivity) hγ1800_nn) hm_ge1_r
        _ = (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u := by ring
    have h2 := mul_le_mul_of_nonneg_right h1 (rectCondNumber_nonneg A)
    have h3 : ε * rectCondNumber A < 1 := by
      have : ε * rectCondNumber A ≤ (Real.sqrt 2 + 1) * ε * rectCondNumber A := by
        nlinarith only [hsqrt2_gt, mul_nonneg hε_nn (rectCondNumber_nonneg A)]
      linarith only [this, hβ]
    simpa only [Fintype.card_fin] using h2.trans_lt h3
  obtain ⟨hR₁_unit, _⟩ := Matrix.isUnit_and_l2_opNorm_inv_le_of_perturbed_qr
    hQ_ex hR_ex hA_ex hQ₁ hAE₀ hγ150_nn hE₀_frob hα_150
  have hR₁_diag : ∀ i, R₁ i i ≠ 0 :=
    isUpperTriangular_diag_ne_zero_of_isUnit hR₁_ut hR₁_unit
  set h_hat := FloatingPoint.flForwardSub R₁ᵀ g_hat ρ.δFwd ρ.ηFwd ρ.ζFwd
  set k_hat := flHouseholderApplyQT res.1 f_hat ρ.applyQT
  set k₁ := Matrix.vecTop hnm k_hat
  set k₂ := Matrix.vecBot hnm k_hat
  set rhs := FloatingPoint.flVecSub k₁ h_hat ρ.δSub
  set δx_hat := FloatingPoint.flBackSub R₁ rhs ρ.δBack ρ.ηBack ρ.ζBack
  set δr_hat := flHouseholderApplyQ res.1 (Matrix.vecJoin hnm h_hat k₂) ρ.applyQ
  obtain ⟨ΔR₁_t, -, -, hfwd_eq, -, hΔR₁_t_op⟩ :=
    FloatingPoint.exists_backwardError_flForwardSub_transpose hR₁_ut hR₁_diag g_hat
      ρ.δFwd ρ.ηFwd ρ.ζFwd hu hnu hδf hηf hζf
  set ΔR₁ : Matrix (Fin n) (Fin n) ℝ := ΔR₁_tᵀ
  have hΔR₁_op : ‖ΔR₁‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R₁‖ := by
    simpa only [ΔR₁, l2_opNorm_transpose_eq_fl] using hΔR₁_t_op
  obtain ⟨ΔR₂, -, -, hback_eq, -, hΔR₂_op⟩ :=
    FloatingPoint.exists_backwardError_flBackSub hR₁_ut hR₁_diag rhs
      ρ.δBack ρ.ηBack ρ.ζBack hu hnu hδb hηb hζb
  set Δf_QT := Q *ᵥ k_hat - f_hat
  obtain ⟨hQT_eq, -, hΔf_QT_norm⟩ :=
    flHouseholderApplyQT_backward_error res.1 f_hat ρ.applyQT hu hm4 hγ150_lt_1 hval hqt_ρ
  set y_join := Matrix.vecJoin hnm h_hat k₂
  set e_Q := δr_hat - Q *ᵥ y_join
  have he_Q_raw := flHouseholderApplyQ_forward_error res.1 y_join ρ.applyQ hu hm4 hγ150_lt_1
    hval hq_ρ
  have hQ₁_op : ‖Q₁‖ ≤ 1 := Matrix.IsUnitaryCols.l2_opNorm_le_one hQ₁
  have hQ_op : ‖Q‖ ≤ 1 := Matrix.IsUnitaryCols.l2_opNorm_le_one
    (Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ_mem)
  have hE₀_op : ‖E₀‖ ≤ Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * ‖A‖ := by
    simpa only [Fintype.card_fin] using
      Matrix.l2_opNorm_le_sqrt_card_mul_of_frobenius_le hγ150_nn hE₀_frob
  have hn_32_γ150 : Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u ≤
      300 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by
    calc Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u
        ≤ Real.sqrt n * (300 * ((m * n : ℕ) : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hγ150_lin (Real.sqrt_nonneg _)
      _ = 300 * (m : ℝ) * ((n : ℝ) * Real.sqrt n) * u := by rw [Nat.cast_mul]; ring
      _ = 300 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by rw [hn_32]
  have hsqrt_γ_half : Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u ≤ 1 / 2 := by
    have h1 : 300 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u ≤ ε / 6 := by
      calc 300 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u
          = (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * u) / 6 := by ring
        _ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) / 6 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by norm_num)
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hm_ge1_r) hu
        _ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u / 6 := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_ge_lin (by positivity))
              (by norm_num)
        _ = ε / 6 := rfl
    linarith only [hn_32_γ150, h1, hε_lt_half]
  have hR₁_op : ‖R₁‖ ≤ 2 * ‖A‖ := by
    calc ‖R₁‖ = ‖A + E₀‖ := by
          exact (Matrix.IsUnitaryCols.l2_opNorm_eq_of_eq_mul hQ₁ hAE₀).symm
      _ ≤ ‖A‖ + ‖E₀‖ := norm_add_le A E₀
      _ ≤ ‖A‖ + (Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u) * ‖A‖ :=
          add_le_add le_rfl hE₀_op
      _ ≤ ‖A‖ + (1 / 2) * ‖A‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hsqrt_γ_half
          (norm_nonneg A))
      _ ≤ 2 * ‖A‖ := by linarith only [norm_nonneg A]
  have hε_lin_tri : Real.sqrt n * FloatingPoint.triGammaConst n u * 2 ≤
      4 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by
    calc Real.sqrt n * FloatingPoint.triGammaConst n u * 2
        ≤ Real.sqrt n * (2 * (n : ℝ) * u) * 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri_lin (Real.sqrt_nonneg _))
            (by norm_num)
      _ = 4 * ((n : ℝ) * Real.sqrt n) * u := by ring
      _ = 4 * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by rw [hn_32]
      _ ≤ 4 * ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u) := by
          have h1 : (n : ℝ) ^ ((3 : ℝ) / 2) * u ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by
            have hnn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * u := by positivity
            calc (n : ℝ) ^ ((3 : ℝ) / 2) * u
                = 1 * ((n : ℝ) ^ ((3 : ℝ) / 2) * u) := (one_mul _).symm
              _ ≤ (m : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 2) * u) :=
                  mul_le_mul_of_nonneg_right hm_ge1_r hnn
              _ = (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by ring
          linarith only [h1]
      _ = 4 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by ring
  have hE_bound_fn : ∀ (ΔR : Matrix (Fin n) (Fin n) ℝ),
      ‖ΔR‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * ‖R₁‖ →
      ‖E₀ + Q₁ * ΔR‖ ≤ ε * ‖A‖ := by
    intro ΔR hΔR
    have h1 : ‖Q₁ * ΔR‖ ≤ ‖ΔR‖ :=
      (Matrix.l2_opNorm_mul Q₁ ΔR).trans (by
        have := mul_le_mul_of_nonneg_right hQ₁_op (norm_nonneg ΔR)
        simpa using this)
    have h2 : ‖ΔR‖ ≤ Real.sqrt n * FloatingPoint.triGammaConst n u * (2 * ‖A‖) :=
      hΔR.trans (mul_le_mul_of_nonneg_left hR₁_op (mul_nonneg (Real.sqrt_nonneg _) htri_nn))
    have h3 : ‖E₀ + Q₁ * ΔR‖ ≤
        (304 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u) * ‖A‖ := by
      calc ‖E₀ + Q₁ * ΔR‖ ≤ ‖E₀‖ + ‖Q₁ * ΔR‖ := norm_add_le _ _
        _ ≤ Real.sqrt n * FloatingPoint.gammaTilde 150 (m * n) u * ‖A‖ +
              Real.sqrt n * FloatingPoint.triGammaConst n u * (2 * ‖A‖) :=
            add_le_add hE₀_op (h1.trans h2)
        _ ≤ (300 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u) * ‖A‖ +
              (4 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u) * ‖A‖ := by
            have ha := mul_le_mul_of_nonneg_right hn_32_γ150 (norm_nonneg A)
            have hb : Real.sqrt n * FloatingPoint.triGammaConst n u * (2 * ‖A‖) =
                (Real.sqrt n * FloatingPoint.triGammaConst n u * 2) * ‖A‖ := by ring
            rw [hb]
            exact add_le_add ha (mul_le_mul_of_nonneg_right hε_lin_tri (norm_nonneg A))
        _ = (304 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u) * ‖A‖ := by ring
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg A))
    calc 304 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u
        ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) := by
          have h304 : 304 * u ≤ 1800 * (m : ℝ) * u := by nlinarith only [hm_ge1_r, hu]
          have hmn32_nn : 0 ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
          calc 304 * (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * u
              = ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) * (304 * u) := by ring
            _ ≤ ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) * (1800 * (m : ℝ) * u) :=
                mul_le_mul_of_nonneg_left h304 hmn32_nn
      _ ≤ ε := mul_le_mul_of_nonneg_left hγ_ge_lin (by positivity)
  set E₁ := E₀ + Q₁ * ΔR₂
  set E₂ := E₀ + Q₁ * ΔR₁
  have hE₁_bound : ‖E₁‖ ≤ ε * ‖A‖ := hE_bound_fn ΔR₂ hΔR₂_op
  have hE₂_bound : ‖E₂‖ ≤ ε * ‖A‖ := hE_bound_fn ΔR₁ hΔR₁_op
  have hy_norm : ‖(WithLp.toLp 2 y_join : EuclideanSpace ℝ (Fin m))‖ =
      ‖(WithLp.toLp 2 (Q *ᵥ y_join) : EuclideanSpace ℝ (Fin m))‖ :=
    (norm_unitary_mulVec_fl hQ_mem y_join).symm
  have he_Q_γ150 : ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ ≤
      2 * FloatingPoint.gammaTilde 150 (m * n) u *
        ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := by
    have hsp : (WithLp.toLp 2 (Q *ᵥ y_join) : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 δr_hat - WithLp.toLp 2 e_Q := by
      ext i; simp [e_Q]
    have hy_le : ‖(WithLp.toLp 2 y_join : EuclideanSpace ℝ (Fin m))‖ ≤
        ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ +
          ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ := by
      rw [hy_norm, hsp]; exact norm_sub_le _ _
    have he1 : ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ ≤
        FloatingPoint.gammaTilde 150 (m * n) u *
          (‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ +
            ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖) :=
      he_Q_raw.trans (mul_le_mul_of_nonneg_left hy_le hγ150_nn)
    have hγ150_half : FloatingPoint.gammaTilde 150 (m * n) u ≤ 1 / 2 := by
      rw [FloatingPoint.gammaTilde_def, div_le_iff₀ (sub_pos.mpr hγ150_lt_1)]
      linarith only [hmn_150, hmn_u_nn]
    have he1' : ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ ≤
        FloatingPoint.gammaTilde 150 (m * n) u *
            ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ +
          FloatingPoint.gammaTilde 150 (m * n) u *
            ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ :=
      he1.trans_eq (mul_add _ _ _)
    have he2 : FloatingPoint.gammaTilde 150 (m * n) u *
          ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ ≤
        (1 / 2 : ℝ) * ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ :=
      mul_le_mul_of_nonneg_right hγ150_half (norm_nonneg _)
    linarith only [he1', he2]
  have hy_join_le : ‖(WithLp.toLp 2 y_join : EuclideanSpace ℝ (Fin m))‖ ≤
      2 * ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := by
    have hsp : (WithLp.toLp 2 (Q *ᵥ y_join) : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 δr_hat - WithLp.toLp 2 e_Q := by
      ext i; simp [e_Q]
    calc ‖(WithLp.toLp 2 y_join : EuclideanSpace ℝ (Fin m))‖
        = ‖WithLp.toLp 2 δr_hat - WithLp.toLp 2 e_Q‖ := by rw [hy_norm, hsp]
      _ ≤ ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ +
            ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ := norm_sub_le _ _
      _ ≤ ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ +
            2 * FloatingPoint.gammaTilde 150 (m * n) u *
              ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := add_le_add le_rfl he_Q_γ150
      _ ≤ 2 * ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := by
          have h2g : 2 * FloatingPoint.gammaTilde 150 (m * n) u ≤ 1 := by
            rw [FloatingPoint.gammaTilde_def, mul_div_assoc', div_le_iff₀ (sub_pos.mpr hγ150_lt_1)]
            linarith only [hmn_150, hmn_u_nn]
          have hmul : 2 * FloatingPoint.gammaTilde 150 (m * n) u *
              ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ ≤
              1 * ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ :=
            mul_le_mul_of_nonneg_right h2g (norm_nonneg _)
          linarith only [hmul]
  have hk_norm : ‖(WithLp.toLp 2 k_hat : EuclideanSpace ℝ (Fin m))‖ ≤
      2 * ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ := by
    have hk_eq : ‖(WithLp.toLp 2 k_hat : EuclideanSpace ℝ (Fin m))‖ =
        ‖(WithLp.toLp 2 (f_hat + Δf_QT) : EuclideanSpace ℝ (Fin m))‖ := by
      change k_hat = _ at hQT_eq
      rw [hQT_eq]; exact norm_unitary_transpose_mulVec_fl hQ_mem _
    have hsp : (WithLp.toLp 2 (f_hat + Δf_QT) : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 f_hat + WithLp.toLp 2 Δf_QT := rfl
    calc ‖(WithLp.toLp 2 k_hat : EuclideanSpace ℝ (Fin m))‖
        ≤ ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
            ‖(WithLp.toLp 2 Δf_QT : EuclideanSpace ℝ (Fin m))‖ := by
          rw [hk_eq, hsp]; exact norm_add_le _ _
      _ ≤ ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
            FloatingPoint.gammaTilde 150 (m * n) u *
              ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ := add_le_add le_rfl hΔf_QT_norm
      _ ≤ 2 * ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ := by
          have hmul : FloatingPoint.gammaTilde 150 (m * n) u *
              ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ ≤
              1 * ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ :=
            mul_le_mul_of_nonneg_right hγ150_le_half (norm_nonneg _)
          linarith only [hmul]
  have hk₁_le : ‖(WithLp.toLp 2 k₁ : EuclideanSpace ℝ (Fin n))‖ ≤
      2 * ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ := by
    have h1 : ‖(WithLp.toLp 2 k₁ : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 k_hat : EuclideanSpace ℝ (Fin m))‖ := by
      have hsq : ‖(WithLp.toLp 2 k₁ : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
          ‖(WithLp.toLp 2 k_hat : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
        have hk_join : Matrix.vecJoin hnm k₁ k₂ = k_hat := Matrix.vecJoin_vecTop_vecBot hnm k_hat
        rw [← hk_join, Matrix.norm_toLp_vecJoin_sq hnm k₁ k₂]
        linarith only [sq_nonneg ‖(WithLp.toLp 2 k₂ : EuclideanSpace ℝ (Fin (m - n)))‖]
      nlinarith only [norm_nonneg (WithLp.toLp 2 k₁ : EuclideanSpace ℝ (Fin n)),
        norm_nonneg (WithLp.toLp 2 k_hat : EuclideanSpace ℝ (Fin m)), hsq]
    exact h1.trans hk_norm
  have hh_hat_le : ‖(WithLp.toLp 2 h_hat : EuclideanSpace ℝ (Fin n))‖ ≤
      2 * ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := by
    have h1 : ‖(WithLp.toLp 2 h_hat : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 y_join : EuclideanSpace ℝ (Fin m))‖ := by
      have hsq : ‖(WithLp.toLp 2 h_hat : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
          ‖(WithLp.toLp 2 y_join : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
        rw [Matrix.norm_toLp_vecJoin_sq hnm h_hat k₂]
        linarith only [sq_nonneg ‖(WithLp.toLp 2 k₂ : EuclideanSpace ℝ (Fin (m - n)))‖]
      nlinarith only [norm_nonneg (WithLp.toLp 2 h_hat : EuclideanSpace ℝ (Fin n)),
        norm_nonneg (WithLp.toLp 2 y_join : EuclideanSpace ℝ (Fin m)), hsq]
    exact h1.trans hy_join_le
  set e_sub := rhs - (k₁ - h_hat)
  have he_sub_norm : ‖(WithLp.toLp 2 e_sub : EuclideanSpace ℝ (Fin n))‖ ≤
      u * (2 * ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
        2 * ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖) := by
    have hraw := FloatingPoint.norm_flVecSub_sub_le k₁ h_hat ρ.δSub hu hδsub
    have hsub_lp : (WithLp.toLp 2 e_sub : EuclideanSpace ℝ (Fin n)) =
        WithLp.toLp 2 rhs - (WithLp.toLp 2 k₁ - WithLp.toLp 2 h_hat) := rfl
    have h1 : ‖(WithLp.toLp 2 e_sub : EuclideanSpace ℝ (Fin n))‖ ≤
        u * ‖WithLp.toLp 2 k₁ - WithLp.toLp 2 h_hat‖ := by
      rw [hsub_lp]; exact hraw
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hu)
    exact (norm_sub_le _ _).trans (add_le_add hk₁_le hh_hat_le)
  set Δf : Fin m → ℝ := Δf_QT + Q *ᵥ (Matrix.vecJoin hnm e_sub 0) + e_Q
  set Δg : Fin n → ℝ := (A + E₂)ᵀ *ᵥ e_Q
  have hΔf_bound : ‖(WithLp.toLp 2 Δf : EuclideanSpace ℝ (Fin m))‖ ≤
      ε * (‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
        ‖(WithLp.toLp 2 sol.1 : EuclideanSpace ℝ (Fin m))‖) := by
    have hsp : (WithLp.toLp 2 Δf : EuclideanSpace ℝ (Fin m)) =
        WithLp.toLp 2 Δf_QT + WithLp.toLp 2 (Q *ᵥ Matrix.vecJoin hnm e_sub 0) +
          WithLp.toLp 2 e_Q := rfl
    have hQjoin : ‖(WithLp.toLp 2 (Q *ᵥ Matrix.vecJoin hnm e_sub 0) : EuclideanSpace ℝ (Fin m))‖ =
        ‖(WithLp.toLp 2 e_sub : EuclideanSpace ℝ (Fin n))‖ := by
      have hsq : ‖(WithLp.toLp 2 (Q *ᵥ Matrix.vecJoin hnm e_sub 0) :
          EuclideanSpace ℝ (Fin m))‖ ^ 2 =
          ‖(WithLp.toLp 2 e_sub : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        rw [norm_unitary_mulVec_fl hQ_mem, Matrix.norm_toLp_vecJoin_sq hnm e_sub 0]
        simp
      nlinarith only [norm_nonneg (WithLp.toLp 2 (Q *ᵥ Matrix.vecJoin hnm e_sub 0) :
          EuclideanSpace ℝ (Fin m)),
        norm_nonneg (WithLp.toLp 2 e_sub : EuclideanSpace ℝ (Fin n)), hsq]
    have hnf_nn : 0 ≤ ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ := norm_nonneg _
    have hnr_nn : 0 ≤ ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := norm_nonneg _
    have hlin_c : 3 * FloatingPoint.gammaTilde 150 (m * n) u + 2 * u ≤ ε := by
      calc 3 * FloatingPoint.gammaTilde 150 (m * n) u + 2 * u
          ≤ 3 * (300 * ((m * n : ℕ) : ℝ) * u) + 2 * u :=
            add_le_add (mul_le_mul_of_nonneg_left hγ150_lin (by norm_num)) le_rfl
        _ ≤ 902 * ((m * n : ℕ) : ℝ) * u := by
            have h1 : u ≤ ((m * n : ℕ) : ℝ) * u :=
              le_mul_of_one_le_left hu (Nat.one_le_cast.mpr (Nat.mul_pos hm_ge1 hn_pos))
            linarith only [h1]
        _ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) := by
            rw [Nat.cast_mul]
            have h1 : (m : ℝ) * (n : ℝ) * u ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by
              have hmn_le : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) :=
                mul_le_mul (le_self_pow₀ hm_ge1_r (by norm_num)) hn_le_32 (by positivity)
                  (by positivity)
              exact mul_le_mul_of_nonneg_right hmn_le hu
            have h1' : 902 * ((m : ℝ) * (n : ℝ)) * u ≤
                902 * ((m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u) :=
              (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 902)).trans_eq' (by ring)
            have h2' : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by positivity
            have h3' : 902 * ((m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u) ≤
                (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) := by
              have : (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) =
                  1800 * ((m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u) := by ring
              linarith only [h2', this]
            exact h1'.trans h3'
        _ ≤ ε := mul_le_mul_of_nonneg_left hγ_ge_lin (by positivity)
    calc ‖(WithLp.toLp 2 Δf : EuclideanSpace ℝ (Fin m))‖
        ≤ ‖(WithLp.toLp 2 Δf_QT : EuclideanSpace ℝ (Fin m))‖ +
            ‖(WithLp.toLp 2 (Q *ᵥ Matrix.vecJoin hnm e_sub 0) : EuclideanSpace ℝ (Fin m))‖ +
            ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ := by
          rw [hsp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ FloatingPoint.gammaTilde 150 (m * n) u *
            ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
            u * (2 * ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
              2 * ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖) +
            2 * FloatingPoint.gammaTilde 150 (m * n) u *
              ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := by
          rw [hQjoin]
          exact add_le_add (add_le_add hΔf_QT_norm he_sub_norm) he_Q_γ150
      _ = FloatingPoint.gammaTilde 150 (m * n) u *
            ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
            (2 * u) * (‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
              ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖) +
            (2 * FloatingPoint.gammaTilde 150 (m * n) u) *
              ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := by ring
      _ ≤ (3 * FloatingPoint.gammaTilde 150 (m * n) u + 2 * u) *
            (‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
              ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖) := by
          have h_f : FloatingPoint.gammaTilde 150 (m * n) u *
              ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ ≤
              (3 * FloatingPoint.gammaTilde 150 (m * n) u) *
                ‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hγ150_nn]) hnf_nn
          have h_r : (2 * FloatingPoint.gammaTilde 150 (m * n) u) *
              ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ ≤
              (3 * FloatingPoint.gammaTilde 150 (m * n) u) *
                ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hγ150_nn]) hnr_nn
          have hsum := add_le_add h_f h_r
          linarith only [hsum]
      _ ≤ ε * (‖(WithLp.toLp 2 f_hat : EuclideanSpace ℝ (Fin m))‖ +
            ‖(WithLp.toLp 2 sol.1 : EuclideanSpace ℝ (Fin m))‖) :=
          mul_le_mul_of_nonneg_right hlin_c (add_nonneg hnf_nn hnr_nn)
  have hΔg_bound : ‖(WithLp.toLp 2 Δg : EuclideanSpace ℝ (Fin n))‖ ≤
      ε * ‖A‖ * ‖(WithLp.toLp 2 sol.1 : EuclideanSpace ℝ (Fin m))‖ := by
    have hAE₂_op : ‖(A + E₂)ᵀ‖ ≤ 2 * ‖A‖ := by
      rw [l2_opNorm_transpose_eq_fl]
      calc ‖A + E₂‖ ≤ ‖A‖ + ‖E₂‖ := norm_add_le A E₂
        _ ≤ ‖A‖ + ε * ‖A‖ := add_le_add le_rfl hE₂_bound
        _ ≤ ‖A‖ + (1 / 2) * ‖A‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hε_lt_half.le (norm_nonneg A))
        _ ≤ 2 * ‖A‖ := by linarith only [norm_nonneg A]
    have hnorm_apply : ‖(WithLp.toLp 2 Δg : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(A + E₂)ᵀ‖ * ‖(WithLp.toLp 2 e_Q : EuclideanSpace ℝ (Fin m))‖ := by
      exact (A + E₂)ᵀ.l2_opNorm_mulVec (WithLp.toLp 2 e_Q)
    have hlin_c : 4 * FloatingPoint.gammaTilde 150 (m * n) u ≤ ε := by
      calc 4 * FloatingPoint.gammaTilde 150 (m * n) u
          ≤ 4 * (300 * ((m * n : ℕ) : ℝ) * u) :=
            mul_le_mul_of_nonneg_left hγ150_lin (by norm_num)
        _ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) := by
            rw [Nat.cast_mul]
            have h1 : (m : ℝ) * (n : ℝ) * u ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by
              have hmn_le : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) :=
                mul_le_mul (le_self_pow₀ hm_ge1_r (by norm_num)) hn_le_32 (by positivity)
                  (by positivity)
              exact mul_le_mul_of_nonneg_right hmn_le hu
            have h1' : 4 * (300 * ((m : ℝ) * (n : ℝ)) * u) ≤
                1200 * ((m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u) :=
              (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1200)).trans_eq' (by ring)
            have h2' : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u := by positivity
            have h3' : 1200 * ((m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u) ≤
                (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) := by
              have : (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1800 * (m : ℝ) * u) =
                  1800 * ((m : ℝ) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * u) := by ring
              linarith only [h2', this]
            exact h1'.trans h3'
        _ ≤ ε := mul_le_mul_of_nonneg_left hγ_ge_lin (by positivity)
    calc ‖(WithLp.toLp 2 Δg : EuclideanSpace ℝ (Fin n))‖
        ≤ (2 * ‖A‖) * (2 * FloatingPoint.gammaTilde 150 (m * n) u *
            ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖) :=
          hnorm_apply.trans (mul_le_mul hAE₂_op he_Q_γ150 (norm_nonneg _) (by positivity))
      _ = (4 * FloatingPoint.gammaTilde 150 (m * n) u) * ‖A‖ *
            ‖(WithLp.toLp 2 δr_hat : EuclideanSpace ℝ (Fin m))‖ := by ring
      _ ≤ ε * ‖A‖ * ‖(WithLp.toLp 2 sol.1 : EuclideanSpace ℝ (Fin m))‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin_c (norm_nonneg A))
            (norm_nonneg _)
  have hsaddle : Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim sol.1 sol.2 =
      Sum.elim (f_hat + Δf) (g_hat + Δg) := by
    have hA₁_fac : A + E₁ = Q * Matrix.padRows m (R₁ + ΔR₂) := by
      calc A + E₁ = (A + E₀) + Q₁ * ΔR₂ := by simp only [E₁, add_assoc]
        _ = Q₁ * R₁ + Q₁ * ΔR₂ := by rw [hAE₀]
        _ = Q₁ * (R₁ + ΔR₂) := by rw [Matrix.mul_add]
        _ = Q * Matrix.padRows m (R₁ + ΔR₂) := by
            dsimp only [Q₁]
            rw [submatrix_castLE_eq_mul_padRows_one hnm Q, Matrix.mul_assoc]
            congr 1; ext i j
            by_cases hi : (i : ℕ) < n
            · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin n)]
              · simp [Matrix.padRows_apply, hi]
              · intro k _ hk
                simp only [Matrix.padRows_apply, hi, ↓reduceDIte, Matrix.one_apply]
                split_ifs with heq
                · exfalso; apply hk; ext; exact (congrArg Fin.val heq).symm
                · simp
              · simp
            · simp [Matrix.mul_apply, Matrix.padRows_apply, hi]
    have hA₂_fac : A + E₂ = Q₁ * (R₁ + ΔR₁) := by
      calc A + E₂ = (A + E₀) + Q₁ * ΔR₁ := by simp only [E₂, add_assoc]
        _ = Q₁ * R₁ + Q₁ * ΔR₁ := by rw [hAE₀]
        _ = Q₁ * (R₁ + ΔR₁) := by rw [Matrix.mul_add]
    have hsol1 : sol.1 = Q *ᵥ y_join + e_Q := by
      have hδ : sol.1 = δr_hat := rfl
      rw [hδ]; simp only [e_Q]; abel
    rw [Matrix.twoSidedSaddleMatrix_mulVec_sumElim]
    congr 1
    · ext i
      have htop : sol.1 + (A + E₁) *ᵥ sol.2 = f_hat + Δf := by
        have h1 : (A + E₁) *ᵥ δx_hat = Q *ᵥ Matrix.vecJoin hnm rhs 0 := by
          rw [hA₁_fac, ← Matrix.mulVec_mulVec]
          have hpad : Matrix.padRows m (R₁ + ΔR₂) *ᵥ δx_hat =
              Matrix.vecJoin hnm ((R₁ + ΔR₂) *ᵥ δx_hat) 0 := by
            ext r; by_cases hr : (r : ℕ) < n <;> simp [Matrix.mulVec, dotProduct,
              Matrix.padRows_apply, hr, Matrix.vecJoin_apply]
          change (R₁ + ΔR₂) *ᵥ δx_hat = rhs at hback_eq
          rw [hpad, hback_eq]
        have hk_join : Matrix.vecJoin hnm k₁ k₂ = k_hat := Matrix.vecJoin_vecTop_vecBot hnm k_hat
        have hrhs : rhs = k₁ - h_hat + e_sub := by simp [e_sub]
        have hsol2 : sol.2 = δx_hat := rfl
        calc sol.1 + (A + E₁) *ᵥ sol.2
            = (Q *ᵥ y_join + e_Q) + Q *ᵥ Matrix.vecJoin hnm rhs 0 := by rw [hsol1, hsol2, h1]
          _ = Q *ᵥ (y_join + Matrix.vecJoin hnm (k₁ - h_hat + e_sub) 0) + e_Q := by
              rw [hrhs, add_right_comm (Q *ᵥ y_join) e_Q, ← Matrix.mulVec_add]
          _ = Q *ᵥ (k_hat + Matrix.vecJoin hnm e_sub 0) + e_Q := by
              congr 2; ext r; by_cases hr : r.val < n <;>
                simp [y_join, Matrix.vecJoin_apply, hr, ← hk_join]; ring
          _ = f_hat + Δf := by
              rw [Matrix.mulVec_add, show Q *ᵥ k_hat = f_hat + Δf_QT by simp [Δf_QT]]
              simp only [Δf]; abel
      exact congrFun htop i
    · ext j
      have hbot : (A + E₂)ᵀ *ᵥ sol.1 = g_hat + Δg := by
        have h2 : (A + E₂)ᵀ *ᵥ (Q *ᵥ y_join) = (R₁ᵀ + ΔR₁_t) *ᵥ h_hat := by
          rw [hA₂_fac, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
            mulVec_submatrix_castLE_eq hnm hQ_mem y_join]
          have htop_y : (fun i ↦ y_join (Fin.castLE hnm i)) = h_hat := by
            ext i; simp [y_join, Matrix.vecJoin_apply, i.isLt]
          rw [htop_y, Matrix.transpose_add]
          simp only [ΔR₁, Matrix.transpose_transpose]
        change (R₁ᵀ + ΔR₁_t) *ᵥ h_hat = g_hat at hfwd_eq
        calc (A + E₂)ᵀ *ᵥ sol.1
            = (A + E₂)ᵀ *ᵥ (Q *ᵥ y_join) + (A + E₂)ᵀ *ᵥ e_Q := by
              rw [hsol1, Matrix.mulVec_add]
          _ = g_hat + Δg := by rw [h2, hfwd_eq]
      exact congrFun hbot j
  exact ⟨E₁, E₂, Δf, Δg, hE₁_bound, hE₂_bound, hΔf_bound, hΔg_bound, hsaddle⟩

end AugmentedQRSolveFL

end Papers.arxiv_2405_18363
