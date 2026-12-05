module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines", arXiv:2409.00123 (v1), https://arxiv.org/abs/2409.00123v1. Original
paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2409_00123/README.md. -/

public import PaperLib.Optimization.Control.RecursiveLeastSquares
public import Papers.arxiv_2409_00123.RecursiveLeastSquares
import Papers.arxiv_2409_00123.RlsConvergence

/-!
# Bridge Between Recursive Least Squares Updates and Regularized Least-Squares Cost

This module bridges the Kalman-form / Joseph-form Recursive Least Squares (RLS) algorithm in
`Papers.arxiv_2409_00123.RecursiveLeastSquares` (`rlsGainMatrix`, `rlsStep`, `rlsRun`) to the
canonical regularized least-squares cost and information-form recursions in
`PaperLib.Optimization.Control.RecursiveLeastSquares` (`Matrix.rlsCost`, `Matrix.rlsCovSeq`,
`Matrix.rlsThetaSeq`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

For positive-definite prior covariance $P_0 \succ 0$ and measurement noise covariance $R \succ 0$,
running `rlsRun` sequentially over the observations $(z_0, H_0), \dots, (z_{k-1}, H_{k-1})$ yields
the exact parameter estimate `Matrix.rlsThetaSeq P₀ x₀ H (fun _ ↦ R⁻¹) z k` and covariance
`Matrix.rlsCovSeq P₀ H (fun _ ↦ R⁻¹) k`, and therefore produces the unique global minimizer of the
weighted regularized least-squares objective `Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k`.

## Main results

- `Papers.arxiv_2409_00123.rlsGainMatrix_eq_cov_mul_transpose_mul_inv`: posterior-covariance gain
  identity $K = P^+ H^T R^{-1}$ when $P \succ 0$ and $R \succ 0$.
- `Papers.arxiv_2409_00123.rlsRun_ofFn_covariance_posDef_and_inv`: positive-definiteness and
  exact information-matrix accumulation $P_k^{-1} = P_0^{-1} + \sum_{i < k} H_i^T R^{-1} H_i$
  along `rlsRun`.
- `Papers.arxiv_2409_00123.rlsRun_eq_rlsThetaSeq_and_rlsCovSeq`: exact equivalence between
  `rlsRun` and `(Matrix.rlsThetaSeq, Matrix.rlsCovSeq)` with constant precision weight $W = R^{-1}$.
- `Papers.arxiv_2409_00123.isMinOn_rlsCost_of_rlsRun`: global optimality of the `rlsRun`
  estimate for `Matrix.rlsCost`.
- `Papers.arxiv_2409_00123.eq_rlsRun_estimate_of_isMinOn_rlsCost`: uniqueness of the `rlsRun`
  estimate as the global minimizer of `Matrix.rlsCost`.

## References

- Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
  Study of Mechanical Drivelines", `arXiv:2409.00123v1` (2024).
-/

public section

namespace Papers.arxiv_2409_00123

open Matrix

/-! ### Gain Matrix Identity in Terms of Posterior Covariance -/

section GainBridge

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Multiplying the optimal RLS gain $K = P H^T (H P H^T + R)^{-1}$ on the right by $R$ equals
$(rlsStep \langle x, P \rangle z H R).\mathrm{covariance} \cdot H^T$ whenever $P \succ 0$ and
$R \succ 0$. -/
theorem rlsGainMatrix_mul_eq_cov_mul_transpose
    {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (x : n → ℝ) (z : m → ℝ) (H : Matrix m n ℝ) :
    rlsGainMatrix P H R * R = (rlsStep ⟨x, P⟩ z H R).covariance * Hᵀ := by
  have hS_inv : IsUnit (rlsInnovationCov P H R).det :=
    isUnit_det_rlsInnovationCov_of_posDef hP.posSemidef hR H
  have hOpt : IsOptimalRlsGain P H R (rlsGainMatrix P H R) :=
    isOptimalRlsGain_rlsGainMatrix P H R hS_inv
  have hOptMul :
      rlsGainMatrix P H R * (H * P * Hᵀ) + rlsGainMatrix P H R * R = P * Hᵀ := by
    have hEq : rlsGainMatrix P H R * (H * P * Hᵀ + R) = P * Hᵀ := hOpt
    rwa [Matrix.mul_add] at hEq
  have hKR :
      rlsGainMatrix P H R * R = P * Hᵀ - rlsGainMatrix P H R * (H * P * Hᵀ) :=
    eq_sub_of_add_eq' hOptMul
  have hCov :
      (rlsStep ⟨x, P⟩ z H R).covariance = (1 - rlsGainMatrix P H R * H) * P := by
    rw [rlsStep_covariance]
    exact rlsCovarianceUpdate_rlsGainMatrix_eq_sub P H R hS_inv
  rw [hKR, hCov]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- Posterior-covariance expression for the RLS gain matrix: when $P \succ 0$ and $R \succ 0$,
$$K = P^+ H^T R^{-1},$$
where $P^+ = (rlsStep \langle x, P \rangle z H R).\mathrm{covariance}$. -/
theorem rlsGainMatrix_eq_cov_mul_transpose_mul_inv
    {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (x : n → ℝ) (z : m → ℝ) (H : Matrix m n ℝ) :
    rlsGainMatrix P H R = (rlsStep ⟨x, P⟩ z H R).covariance * Hᵀ * R⁻¹ := by
  have hR_inv : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  calc
    rlsGainMatrix P H R = rlsGainMatrix P H R * (R * R⁻¹) := by
      rw [Matrix.mul_nonsing_inv R hR_inv, Matrix.mul_one]
    _ = (rlsGainMatrix P H R * R) * R⁻¹ := (Matrix.mul_assoc _ R R⁻¹).symm
    _ = ((rlsStep ⟨x, P⟩ z H R).covariance * Hᵀ) * R⁻¹ := by
      rw [rlsGainMatrix_mul_eq_cov_mul_transpose hP hR x z H]

/-- State-based posterior-covariance expression for the RLS gain matrix: when
`s.covariance.PosDef` and `R.PosDef`,
`rlsGainMatrix s.covariance H R = (rlsStep s z H R).covariance * Hᵀ * R⁻¹`. -/
theorem rlsGainMatrix_state_eq_cov_mul_transpose_mul_inv
    {s : RlsState n} {R : Matrix m m ℝ}
    (hP : s.covariance.PosDef) (hR : R.PosDef) (z : m → ℝ) (H : Matrix m n ℝ) :
    rlsGainMatrix s.covariance H R = (rlsStep s z H R).covariance * Hᵀ * R⁻¹ := by
  rcases s with ⟨x, P⟩
  exact rlsGainMatrix_eq_cov_mul_transpose_mul_inv hP hR x z H

/-- Rewriting the RLS innovation correction $K(z - H x)$ using the posterior covariance $P^+$ and
precision $R^{-1}$ as $-P^+ H^T R^{-1} (H x - z)$. -/
theorem rlsGainMatrix_mulVec_sub_eq
    {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (x : n → ℝ) (z : m → ℝ) (H : Matrix m n ℝ) :
    (rlsGainMatrix P H R).mulVec (z - H.mulVec x) =
      -((rlsStep ⟨x, P⟩ z H R).covariance.mulVec
        (Hᵀ.mulVec (R⁻¹.mulVec (H.mulVec x - z)))) := by
  rw [rlsGainMatrix_eq_cov_mul_transpose_mul_inv hP hR x z H, ← neg_sub (H.mulVec x) z,
    mulVec_neg, ← mulVec_mulVec, ← mulVec_mulVec]

end GainBridge

/-! ### Equivalence Between `rlsRun` and `(Matrix.rlsThetaSeq, Matrix.rlsCovSeq)` -/

section SequenceBridge

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Splitting the final step off a finite-prefix `rlsRun` generated by `List.ofFn`. -/
theorem rlsRun_ofFn_succ
    (s₀ : RlsState n) (R : Matrix m m ℝ)
    (z : ℕ → m → ℝ) (H : ℕ → Matrix m n ℝ) (k : ℕ) :
    rlsRun s₀ R (List.ofFn (fun i : Fin (k + 1) ↦ (z i, H i))) =
      rlsStep (rlsRun s₀ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))) (z k) (H k) R := by
  rw [List.ofFn_succ', List.concat_eq_append, rlsRun_append, rlsRun_cons, rlsRun_nil]
  rfl

/-- Positive-definiteness and exact information-matrix accumulation along `rlsRun`: when
$P_0 \succ 0$ and $R \succ 0$, the state covariance after $k$ steps of `rlsRun` remains positive
definite and satisfies $P_k^{-1} = P_0^{-1} + \sum_{i < k} H_i^T R^{-1} H_i$. -/
theorem rlsRun_ofFn_covariance_posDef_and_inv
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) :
    let s := rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))
    s.covariance.PosDef ∧
      s.covariance⁻¹ = P₀⁻¹ + ∑ i ∈ Finset.range k, (H i)ᵀ * R⁻¹ * H i := by
  induction k with
  | zero =>
    change P₀.PosDef ∧ P₀⁻¹ = P₀⁻¹ + ∑ i ∈ Finset.range 0, (H i)ᵀ * R⁻¹ * H i
    exact ⟨hP₀, by simp only [Finset.range_zero, Finset.sum_empty, add_zero]⟩
  | succ k ih =>
    rcases ih with ⟨hPk_pd, hPk_inv⟩
    change (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin (k + 1) ↦ (z i, H i)))).covariance.PosDef ∧
      (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin (k + 1) ↦ (z i, H i)))).covariance⁻¹ =
        P₀⁻¹ + ∑ i ∈ Finset.range (k + 1), (H i)ᵀ * R⁻¹ * H i
    rw [rlsRun_ofFn_succ]
    have hStep := rlsStep_covariance_posDef_and_inv hPk_pd hR (z k) (H k)
    refine ⟨hStep.1, ?_⟩
    rw [hStep.2, hPk_inv, Finset.sum_range_succ, add_assoc]

/-- Exact equivalence between the multi-step `rlsRun` recursion and the canonical sequences
`Matrix.rlsThetaSeq` and `Matrix.rlsCovSeq` with constant weight $W_i = R^{-1}$: for every
$k \in \mathbb{N}$,
$$s_k.\mathrm{estimate} = \mathrm{rlsThetaSeq}\; P_0\; x_0\; H\; (\lambda \_.\, R^{-1})\; z\; k$$
and
$$s_k.\mathrm{covariance} = \mathrm{rlsCovSeq}\; P_0\; H\; (\lambda \_.\, R^{-1})\; k.$$ -/
theorem rlsRun_eq_rlsThetaSeq_and_rlsCovSeq
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) :
    let s := rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))
    s.estimate = Matrix.rlsThetaSeq P₀ x₀ H (fun _ ↦ R⁻¹) z k ∧
      s.covariance = Matrix.rlsCovSeq P₀ H (fun _ ↦ R⁻¹) k := by
  have hCovAll : ∀ j : ℕ,
      (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin j ↦ (z i, H i)))).covariance =
        Matrix.rlsCovSeq P₀ H (fun _ ↦ R⁻¹) j := by
    intro j
    have hInfo := rlsRun_ofFn_covariance_posDef_and_inv hP₀ hR x₀ H z j
    have hSeqInv := Matrix.rlsCovSeq_inv_eq hP₀ (fun _ ↦ hR.inv) (H := H) j
    have hUnit : IsUnit
        (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin j ↦ (z i, H i)))).covariance.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hInfo.1.isUnit
    exact Matrix.inv_inj (hInfo.2.trans hSeqInv.symm) hUnit
  induction k with
  | zero =>
    refine ⟨?_, hCovAll 0⟩
    rw [Matrix.rlsThetaSeq_zero]
    rfl
  | succ k ih =>
    refine ⟨?_, hCovAll (k + 1)⟩
    let sk := rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))
    have hSk_pd : sk.covariance.PosDef :=
      (rlsRun_ofFn_covariance_posDef_and_inv hP₀ hR x₀ H z k).1
    change (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin (k + 1) ↦ (z i, H i)))).estimate =
      Matrix.rlsThetaSeq P₀ x₀ H (fun _ ↦ R⁻¹) z (k + 1)
    have hStepEst :
        (rlsStep sk (z k) (H k) R).estimate =
          sk.estimate +
            (rlsGainMatrix sk.covariance (H k) R).mulVec (z k - (H k).mulVec sk.estimate) :=
      rfl
    rw [rlsRun_ofFn_succ, hStepEst,
      rlsGainMatrix_state_eq_cov_mul_transpose_mul_inv hSk_pd hR (z k) (H k)]
    have hStepCov :
        (rlsStep sk (z k) (H k) R).covariance =
          Matrix.rlsCovSeq P₀ H (fun _ ↦ R⁻¹) (k + 1) := by
      rw [← rlsRun_ofFn_succ ⟨x₀, P₀⟩ R z H k]
      exact hCovAll (k + 1)
    rw [hStepCov, ih.1, Matrix.rlsThetaSeq_succ]
    dsimp only
    rw [← neg_sub ((H k).mulVec (Matrix.rlsThetaSeq P₀ x₀ H (fun _ ↦ R⁻¹) z k)) (z k),
      mulVec_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_add_neg]

/-- Estimate projection of `rlsRun_eq_rlsThetaSeq_and_rlsCovSeq`. -/
theorem rlsRun_estimate_eq_rlsThetaSeq
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) :
    (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).estimate =
      Matrix.rlsThetaSeq P₀ x₀ H (fun _ ↦ R⁻¹) z k :=
  (rlsRun_eq_rlsThetaSeq_and_rlsCovSeq hP₀ hR x₀ H z k).1

/-- Covariance projection of `rlsRun_eq_rlsThetaSeq_and_rlsCovSeq`. -/
theorem rlsRun_covariance_eq_rlsCovSeq
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) :
    (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).covariance =
      Matrix.rlsCovSeq P₀ H (fun _ ↦ R⁻¹) k :=
  (rlsRun_eq_rlsThetaSeq_and_rlsCovSeq hP₀ hR x₀ H z k).2

/-- Dual formulation starting from a positive-definite information weight matrix `W` with noise
covariance `R = W⁻¹`. -/
theorem rlsRun_inv_eq_rlsThetaSeq_and_rlsCovSeq
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {W : Matrix m m ℝ} (hW : W.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) :
    let s := rlsRun ⟨x₀, P₀⟩ W⁻¹ (List.ofFn (fun i : Fin k ↦ (z i, H i)))
    s.estimate = Matrix.rlsThetaSeq P₀ x₀ H (fun _ ↦ W) z k ∧
      s.covariance = Matrix.rlsCovSeq P₀ H (fun _ ↦ W) k := by
  have hW_inv : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hW_inv_inv : W⁻¹⁻¹ = W := Matrix.nonsing_inv_nonsing_inv W hW_inv
  have h := rlsRun_eq_rlsThetaSeq_and_rlsCovSeq hP₀ hW.inv x₀ H z k
  rwa [hW_inv_inv] at h

end SequenceBridge

/-! ### Global Optimality and Uniqueness for the Regularized Least-Squares Cost -/

section CostBridge

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private theorem rlsCost_rlsThetaSeq_le
    {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) (θ : n → ℝ) :
    Matrix.rlsCost P₀ θ₀ H W y k (Matrix.rlsThetaSeq P₀ θ₀ H W y k) ≤
      Matrix.rlsCost P₀ θ₀ H W y k θ := by
  rw [Matrix.rlsCost_eq_quad_add_min θ₀ y hP₀ hW k θ]
  have hQuad : 0 ≤ (θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k) ⬝ᵥ
      ((Matrix.rlsCovSeq P₀ H W k)⁻¹ *ᵥ (θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k)) := by
    simpa [star_trivial] using
      (Matrix.rlsCovSeq_posDef hP₀ hW k).inv.posSemidef.dotProduct_mulVec_nonneg
        (θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k)
  exact le_add_of_nonneg_right hQuad

private theorem rlsCost_eq_min_iff
    {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) (θ : n → ℝ) :
    Matrix.rlsCost P₀ θ₀ H W y k θ =
        Matrix.rlsCost P₀ θ₀ H W y k (Matrix.rlsThetaSeq P₀ θ₀ H W y k) ↔
      θ = Matrix.rlsThetaSeq P₀ θ₀ H W y k := by
  constructor
  · intro hEq
    rw [Matrix.rlsCost_eq_quad_add_min θ₀ y hP₀ hW k θ] at hEq
    have hQuadZero : (θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k) ⬝ᵥ
        ((Matrix.rlsCovSeq P₀ H W k)⁻¹ *ᵥ (θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k)) = 0 :=
      add_eq_left.mp hEq
    by_contra hNe
    have hSubNe : θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k ≠ 0 := sub_ne_zero.mpr hNe
    have hPos : 0 < (θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k) ⬝ᵥ
        ((Matrix.rlsCovSeq P₀ H W k)⁻¹ *ᵥ (θ - Matrix.rlsThetaSeq P₀ θ₀ H W y k)) := by
      simpa [star_trivial] using
        (Matrix.rlsCovSeq_posDef hP₀ hW k).inv.dotProduct_mulVec_pos hSubNe
    exact hPos.ne' hQuadZero
  · rintro rfl
    rfl

private theorem isMinOn_rlsCost_iff
    {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) (θ : n → ℝ) :
    IsMinOn (Matrix.rlsCost P₀ θ₀ H W y k) Set.univ θ ↔
      θ = Matrix.rlsThetaSeq P₀ θ₀ H W y k := by
  constructor
  · intro hMin
    have hLe₁ : Matrix.rlsCost P₀ θ₀ H W y k θ ≤
        Matrix.rlsCost P₀ θ₀ H W y k (Matrix.rlsThetaSeq P₀ θ₀ H W y k) :=
      (isMinOn_iff.mp hMin) _ (Set.mem_univ _)
    have hLe₂ : Matrix.rlsCost P₀ θ₀ H W y k (Matrix.rlsThetaSeq P₀ θ₀ H W y k) ≤
        Matrix.rlsCost P₀ θ₀ H W y k θ :=
      rlsCost_rlsThetaSeq_le θ₀ y hP₀ hW k θ
    exact (rlsCost_eq_min_iff θ₀ y hP₀ hW k θ).mp (le_antisymm hLe₁ hLe₂)
  · rintro rfl
    exact isMinOn_iff.mpr fun θ' _ ↦ rlsCost_rlsThetaSeq_le θ₀ y hP₀ hW k θ'

/-- Global minimality of the `rlsRun` estimate for the canonical regularized least-squares cost
`Matrix.rlsCost` with prior weight $P_0^{-1}$ and measurement weight $R^{-1}$. -/
theorem isMinOn_rlsCost_of_rlsRun
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) :
    IsMinOn (Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k) Set.univ
      (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).estimate := by
  rw [rlsRun_estimate_eq_rlsThetaSeq hP₀ hR x₀ H z k]
  exact (isMinOn_rlsCost_iff x₀ z hP₀ (fun _ ↦ hR.inv) k _).mpr rfl

/-- Pointwise cost lower bound: for every parameter vector $\theta \in \mathbb{R}^n$, the
`rlsRun` estimate achieves cost no larger than $\theta$. -/
theorem rlsCost_rlsRun_estimate_le
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) (θ : n → ℝ) :
    Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k
        (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).estimate ≤
      Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k θ := by
  rw [rlsRun_estimate_eq_rlsThetaSeq hP₀ hR x₀ H z k]
  exact rlsCost_rlsThetaSeq_le x₀ z hP₀ (fun _ ↦ hR.inv) k θ

/-- Uniqueness of the global minimizer of `Matrix.rlsCost`: any global minimizer $\theta$ of
`Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k` on `Set.univ` must equal the `rlsRun` estimate. -/
theorem eq_rlsRun_estimate_of_isMinOn_rlsCost
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) {θ : n → ℝ}
    (hMin : IsMinOn (Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k) Set.univ θ) :
    θ = (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).estimate := by
  rw [rlsRun_estimate_eq_rlsThetaSeq hP₀ hR x₀ H z k]
  exact (isMinOn_rlsCost_iff x₀ z hP₀ (fun _ ↦ hR.inv) k θ).mp hMin

/-- Characterization of global minimizers of `Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k` as
precisely the `rlsRun` estimate. -/
theorem isMinOn_rlsCost_iff_eq_rlsRun_estimate
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) (θ : n → ℝ) :
    IsMinOn (Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k) Set.univ θ ↔
      θ = (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).estimate := by
  rw [rlsRun_estimate_eq_rlsThetaSeq hP₀ hR x₀ H z k]
  exact isMinOn_rlsCost_iff x₀ z hP₀ (fun _ ↦ hR.inv) k θ

/-- Equivalence between achieving minimal regularized least-squares cost and equaling the
`rlsRun` estimate. -/
theorem rlsCost_eq_rlsRun_estimate_iff
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H : ℕ → Matrix m n ℝ) (z : ℕ → m → ℝ) (k : ℕ) (θ : n → ℝ) :
    Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k θ =
        Matrix.rlsCost P₀ x₀ H (fun _ ↦ R⁻¹) z k
          (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).estimate ↔
      θ = (rlsRun ⟨x₀, P₀⟩ R (List.ofFn (fun i : Fin k ↦ (z i, H i)))).estimate := by
  rw [rlsRun_estimate_eq_rlsThetaSeq hP₀ hR x₀ H z k]
  exact rlsCost_eq_min_iff x₀ z hP₀ (fun _ ↦ hR.inv) k θ

/-- Single-step specialization: `(rlsStep ⟨x₀, P₀⟩ z₀ H₀ R).estimate` is the unique global
minimizer of the one-observation regularized least-squares cost
$(\theta - x_0)^T P_0^{-1} (\theta - x_0) + (H_0 \theta - z_0)^T R^{-1} (H_0 \theta - z_0)$. -/
theorem isMinOn_rlsCost_one_of_rlsStep
    {P₀ : Matrix n n ℝ} (hP₀ : P₀.PosDef) {R : Matrix m m ℝ} (hR : R.PosDef)
    (x₀ : n → ℝ) (H₀ : Matrix m n ℝ) (z₀ : m → ℝ) :
    IsMinOn (Matrix.rlsCost P₀ x₀ (fun _ ↦ H₀) (fun _ ↦ R⁻¹) (fun _ ↦ z₀) 1) Set.univ
      (rlsStep ⟨x₀, P₀⟩ z₀ H₀ R).estimate := by
  have hRun := rlsRun_ofFn_succ ⟨x₀, P₀⟩ R (fun _ ↦ z₀) (fun _ ↦ H₀) 0
  rw [List.ofFn_zero, rlsRun_nil] at hRun
  have hMin := isMinOn_rlsCost_of_rlsRun hP₀ hR x₀ (fun _ ↦ H₀) (fun _ ↦ z₀) (0 + 1)
  rwa [hRun] at hMin

end CostBridge

end Papers.arxiv_2409_00123
