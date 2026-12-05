module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04656.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Controllability Gramians and the Nonuniform Kalman Property

This module analyzes the Section 2 equivalence between the controllability Gramians $W$ and $K$
and the nonuniform Kalman property for nonautonomous linear control systems in `arXiv:2410.04656v1`.

It establishes:
1. Unconditionally for arbitrary horizon thresholds $\sigma_0(t) > 0$, the nonuniform Kalman
   property combined with either the $W$-Gramian or the $K$-Gramian estimates implies the other.
2. An explicit $C^\infty$ scalar ($1 \times 1$) counterexample showing that nonuniform complete
   controllability (`IsNUCC`) with unbounded threshold $\sigma_0(t) = t + 1$ does not imply the
   nonuniform Kalman property, refuting the literal converse when $\sigma_0(t)$ is not uniformly
   bounded.
3. Under a uniform horizon threshold $\bar{\sigma} > 0$ (`IsUniformSigmaNUCC`), the nonuniform
   Kalman property follows unconditionally, yielding the full three-way equivalence relating the
   $W$-estimates, $K$-estimates, and nonuniform Kalman property.

## Main declarations

* `Papers.arxiv_2410_04656.hasControllabilityGramianKAt_of_WAt_and_kalman`,
  `Papers.arxiv_2410_04656.hasControllabilityGramianWAt_of_KAt_and_kalman`: unconditional
  transfer between $W$ and $K$ Gramian estimates preserving arbitrary $\sigma_0(t)$.
* `Papers.arxiv_2410_04656.isNUCC_iff_hasControllabilityGramianW_of_kalman`,
  `Papers.arxiv_2410_04656.isNUCC_iff_hasControllabilityGramianK_of_kalman`: equivalence of
  `IsNUCC` with either Gramian estimate alone under `HasNonuniformKalmanProperty`.
* `Papers.arxiv_2410_04656.exists_isNUCC_not_hasNonuniformKalmanProperty` and
  `exists_hasControllabilityGramianW_and_K_not_hasNonuniformKalmanProperty`:
  smooth $1 \times 1$ counterexamples for unbounded $\sigma_0(t)$.
* `Papers.arxiv_2410_04656.HasControllabilityGramianWAt.mono_threshold`,
  `Papers.arxiv_2410_04656.HasControllabilityGramianKAt.mono_threshold`,
  `Papers.arxiv_2410_04656.isUniformSigmaNUCC_iff_exists_WAt_and_exists_KAt`:
  threshold monotonicity and normalization to a common uniform $\bar{\sigma} > 0$.
* `Papers.arxiv_2410_04656.hasNonuniformKalmanProperty_of_uniformSigmaNUCC`,
  `Papers.arxiv_2410_04656.isUniformSigmaNUCC_iff_exists_WAt_and_kalman`,
  `Papers.arxiv_2410_04656.isUniformSigmaNUCC_iff_exists_KAt_and_kalman`,
  `Papers.arxiv_2410_04656.theorem_p2l3_uniform_sigma`: repaired Section 2 characterization and
  three-way equivalence under uniform $\bar{\sigma} > 0$.

## Source correspondence

* Section 2 (Eqs. (2.2), (2.3), (2.4), Lemma 2.1, Theorem 2.1 in `arXiv:2410.04656v1`):
  relationship between NUCC Gramian bounds and the nonuniform Kalman property.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2410_04656

section Helpers

private lemma norm_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    v ⬝ᵥ v = ‖(EuclideanSpace.equiv n ℝ).symm v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self, EuclideanSpace.equiv,
    PiLp.coe_symm_continuousLinearEquiv]

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_eq_norm_sq]; positivity

private lemma l2_opNorm_le_of_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v : n → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ R ^ 2 * (v ⬝ᵥ v)) : ‖M‖ ≤ R := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp ?_
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 = (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [dotProduct_self_eq_norm_sq]; rfl
  have h2 : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by rw [dotProduct_self_eq_norm_sq]; rfl
  rw [mul_pow, h1, h2]; exact h x.ofLp

private lemma dotProduct_conj_mul_self_mulVec {n : Type*} [Fintype n] (P Q : Matrix n n ℝ)
    (v : n → ℝ) : v ⬝ᵥ ((P * Q * Pᵀ) *ᵥ v) = (Pᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ (Pᵀ *ᵥ v)) := by
  calc v ⬝ᵥ ((P * Q * Pᵀ) *ᵥ v)
    _ = v ⬝ᵥ (P *ᵥ (Q *ᵥ (Pᵀ *ᵥ v))) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (v ᵥ* P) ⬝ᵥ (Q *ᵥ (Pᵀ *ᵥ v)) := Matrix.dotProduct_mulVec v P _
    _ = (Pᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ (Pᵀ *ᵥ v)) := by rw [← Matrix.mulVec_transpose]

private lemma dotProduct_pushedControllabilityGramian_mulVec {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) (t σ : ℝ)
    (v : n → ℝ) :
    v ⬝ᵥ (pushedControllabilityGramian A B t σ *ᵥ v) =
      ((transitionMatrix A (t + σ) t)ᵀ *ᵥ v) ⬝ᵥ
        (controllabilityGramian A B t (t + σ) *ᵥ ((transitionMatrix A (t + σ) t)ᵀ *ᵥ v)) := by
  rw [pushedControllabilityGramian_def]
  exact dotProduct_conj_mul_self_mulVec _ _ v

private lemma dotProduct_controllabilityGramian_eq_pushed {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) (t σ : ℝ)
    (u : n → ℝ) :
    u ⬝ᵥ (controllabilityGramian A B t (t + σ) *ᵥ u) =
      ((transitionMatrix A t (t + σ))ᵀ *ᵥ u) ⬝ᵥ
        (pushedControllabilityGramian A B t σ *ᵥ ((transitionMatrix A t (t + σ))ᵀ *ᵥ u)) := by
  have hcancel : (transitionMatrix A (t + σ) t)ᵀ *ᵥ ((transitionMatrix A t (t + σ))ᵀ *ᵥ u) =
      u := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, transitionMatrix_mul_symm,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [dotProduct_pushedControllabilityGramian_mulVec, hcancel]

private lemma dotProduct_transpose_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) : (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  rw [dotProduct_self_eq_norm_sq, dotProduct_self_eq_norm_sq, ← mul_pow, ← norm_transpose M]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec Mᵀ ((EuclideanSpace.equiv n ℝ).symm v)) 2

private lemma quad_transfer_lower {n : Type*} [Fintype n] [DecidableEq n]
    (P R Q : Matrix n n ℝ) (hPR : P * R = 1) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (hR : ‖R‖ ≤ K)
    (hQ : ∀ w : n → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w)) (v : n → ℝ) :
    c / K ^ 2 * (v ⬝ᵥ v) ≤ (Pᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ (Pᵀ *ᵥ v)) := by
  set w := Pᵀ *ᵥ v
  have hcancel : Rᵀ *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPR, Matrix.transpose_one, Matrix.one_mulVec]
  have hv_le : v ⬝ᵥ v ≤ K ^ 2 * (w ⬝ᵥ w) := by
    have h1 : v ⬝ᵥ v ≤ ‖R‖ ^ 2 * (w ⬝ᵥ w) := by
      conv_lhs => rw [← hcancel]
      exact dotProduct_transpose_mulVec_le R w
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hR 2) (dotProduct_self_nonneg w))
  have hw_ge : v ⬝ᵥ v / K ^ 2 ≤ w ⬝ᵥ w := (div_le_iff₀ (pow_pos hK 2)).mpr (by linarith)
  calc c / K ^ 2 * (v ⬝ᵥ v)
    _ = c * (v ⬝ᵥ v / K ^ 2) := by ring
    _ ≤ c * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left hw_ge hc
    _ ≤ w ⬝ᵥ (Q *ᵥ w) := hQ w

private lemma quad_transfer_upper {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℝ) {C L : ℝ} (hC : 0 ≤ C) (hP : ‖P‖ ≤ L)
    (hQ : ∀ w : n → ℝ, w ⬝ᵥ (Q *ᵥ w) ≤ C * (w ⬝ᵥ w)) (v : n → ℝ) :
    (Pᵀ *ᵥ v) ⬝ᵥ (Q *ᵥ (Pᵀ *ᵥ v)) ≤ C * L ^ 2 * (v ⬝ᵥ v) := by
  have hw_le : (Pᵀ *ᵥ v) ⬝ᵥ (Pᵀ *ᵥ v) ≤ L ^ 2 * (v ⬝ᵥ v) :=
    (dotProduct_transpose_mulVec_le P v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hP 2) (dotProduct_self_nonneg v))
  exact (hQ _).trans ((mul_le_mul_of_nonneg_left hw_le hC).trans_eq (by ring))

private lemma l2_opNorm_sandwich {n : Type*} [Fintype n] [DecidableEq n]
    (M W K : Matrix n n ℝ) {a b c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hquad : ∀ v : n → ℝ, (Mᵀ *ᵥ v) ⬝ᵥ (W *ᵥ (Mᵀ *ᵥ v)) = v ⬝ᵥ (K *ᵥ v))
    (hW : ∀ v : n → ℝ, Real.exp (-2 * a) * c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (W *ᵥ v))
    (hK : ∀ v : n → ℝ, v ⬝ᵥ (K *ᵥ v) ≤ Real.exp (2 * b) * d * (v ⬝ᵥ v)) :
    ‖M‖ ≤ Real.exp (a + b) * Real.sqrt (d / c) := by
  rw [← norm_transpose M]
  have ha_pos : 0 < Real.exp (-2 * a) * c := mul_pos (Real.exp_pos _) hc
  have hb_nn : 0 ≤ Real.exp (2 * b) * d := mul_nonneg (Real.exp_pos _).le hd
  have hnorm : ‖Mᵀ‖ ≤ Real.sqrt ((Real.exp (2 * b) * d) / (Real.exp (-2 * a) * c)) := by
    refine l2_opNorm_le_of_dotProduct_mulVec Mᵀ (Real.sqrt_nonneg _) fun v ↦ ?_
    rw [Real.sq_sqrt (div_nonneg hb_nn ha_pos.le)]
    have hchain := (hW (Mᵀ *ᵥ v)).trans ((hquad v).symm ▸ hK v)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos, mul_comm]; exact hchain
  have hsqrt : Real.sqrt ((Real.exp (2 * b) * d) / (Real.exp (-2 * a) * c)) =
      Real.exp (a + b) * Real.sqrt (d / c) := by
    have hdiv : (Real.exp (2 * b) * d) / (Real.exp (-2 * a) * c) =
        (Real.exp (a + b)) ^ 2 * (d / c) := by
      rw [← Real.exp_nat_mul]
      have hexp : Real.exp (2 * b) / Real.exp (-2 * a) = Real.exp (↑(2 : ℕ) * (a + b)) := by
        rw [← Real.exp_sub]; congr 1; push_cast; ring
      rw [← hexp]; ring
    rw [hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  exact hnorm.trans_eq hsqrt

private lemma smul_one_le_smul_one {n : Type*} [Finite n] [DecidableEq n] {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) : c₁ • (1 : Matrix n n ℝ) ≤ c₂ • (1 : Matrix n n ℝ) := by
  let _ := Fintype.ofFinite n
  rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc)

end Helpers

section UnconditionalDirections
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

private lemma kalman_fwd_bwd_norms {A : ℝ → Matrix n n ℝ} (hKal : HasNonuniformKalmanProperty A) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ α' : ℝ → ℝ, (∀ s : ℝ, 1 ≤ α' s) ∧
      ∀ t σ : ℝ, 0 ≤ t → 0 < σ →
        ‖transitionMatrix A (t + σ) t‖ ≤ Real.exp (ν * t) * α' σ ∧
          ‖transitionMatrix A t (t + σ)‖ ≤ Real.exp (ν * t) * (Real.exp (ν * σ) * α' σ) := by
  obtain ⟨ν, hν, α, _, hαbnd⟩ := (hasNonuniformKalmanProperty_iff A).mp hKal
  let α' : ℝ → ℝ := fun s ↦ max (α s) 1
  refine ⟨ν, hν, α', fun s ↦ le_max_right _ _, fun t σ ht hσ ↦ ⟨?_, ?_⟩⟩
  · have h1 := hαbnd (t + σ) (by linarith) t ht
    rw [show |(t + σ) - t| = σ by simp [abs_of_pos hσ]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 := hαbnd t ht (t + σ) (by linarith)
    rw [show |t - (t + σ)| = σ by rw [show t - (t + σ) = -σ by ring, abs_neg, abs_of_pos hσ],
      show Real.exp (ν * (t + σ)) = Real.exp (ν * t) * Real.exp (ν * σ) by
        rw [mul_add, Real.exp_add]] at h1
    exact h1.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le) (Real.exp_pos _).le)

/-- Assuming `HasNonuniformKalmanProperty A`, the nonuniform $W$-Gramian estimates with threshold
$\sigma_0$ imply the nonuniform $K$-Gramian estimates with the same threshold $\sigma_0$. -/
theorem hasControllabilityGramianKAt_of_WAt_and_kalman {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {σ₀ : ℝ → ℝ} (hW : HasControllabilityGramianWAt A B σ₀)
    (hKal : HasNonuniformKalmanProperty A) : HasControllabilityGramianKAt A B σ₀ := by
  obtain ⟨hσ₀, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hWbnd⟩ :=
    (hasControllabilityGramianWAt_iff A B σ₀).mp hW
  obtain ⟨ν, hν, α', hα'1, hnorms⟩ := kalman_fwd_bwd_norms hKal
  have hα'pos : ∀ s : ℝ, 0 < α' s := fun s ↦ zero_lt_one.trans_le (hα'1 s)
  refine (hasControllabilityGramianKAt_iff A B σ₀).mpr ⟨hσ₀, μ₀ + ν, μ₁ + ν, by linarith,
    by linarith, fun s ↦ α₀ s / (Real.exp (ν * s) * α' s) ^ 2, fun s ↦ α₁ s * (α' s) ^ 2,
    fun s hs ↦ div_pos (hα₀ s hs) (pow_pos (mul_pos (Real.exp_pos _) (hα'pos s)) 2),
    fun s hs ↦ mul_pos (hα₁ s hs) (pow_pos (hα'pos s) 2), fun t ht σ hσ ↦ ?_⟩
  have hσpos : 0 < σ := (hσ₀ t ht).trans_le hσ
  obtain ⟨hΦfwd, hΦbwd⟩ := hnorms t σ ht hσpos
  obtain ⟨hWlo, hWhi⟩ := hWbnd t ht σ hσ
  rw [smul_one_le_controllabilityGramian_iff] at hWlo
  rw [controllabilityGramian_le_smul_one_iff] at hWhi
  refine ⟨(smul_one_le_pushedControllabilityGramian_iff A B t σ _).mpr fun v ↦ ?_,
    (pushedControllabilityGramian_le_smul_one_iff A B t σ _).mpr fun v ↦ ?_⟩
  · rw [dotProduct_pushedControllabilityGramian_mulVec]
    have hlow := quad_transfer_lower (transitionMatrix A (t + σ) t)
      (transitionMatrix A t (t + σ)) (controllabilityGramian A B t (t + σ))
      (transitionMatrix_mul_symm A (t + σ) t)
      (mul_nonneg (Real.exp_pos _).le (hα₀ σ hσpos.le).le)
      (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (hα'pos σ))) hΦbwd hWlo v
    refine hlow.trans_eq' ?_
    have hexp : Real.exp (-2 * (μ₀ + ν) * t) = Real.exp (-2 * μ₀ * t) / (Real.exp (ν * t)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
    rw [hexp]; ring
  · rw [dotProduct_pushedControllabilityGramian_mulVec]
    have hup := quad_transfer_upper (transitionMatrix A (t + σ) t)
      (controllabilityGramian A B t (t + σ))
      (mul_nonneg (Real.exp_pos _).le (hα₁ σ hσpos.le).le) hΦfwd hWhi v
    refine hup.trans_eq ?_
    have hexp : Real.exp (2 * (μ₁ + ν) * t) = Real.exp (2 * μ₁ * t) * (Real.exp (ν * t)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring

/-- Assuming `HasNonuniformKalmanProperty A`, the nonuniform $K$-Gramian estimates with threshold
$\sigma_0$ imply the nonuniform $W$-Gramian estimates with the same threshold $\sigma_0$. -/
theorem hasControllabilityGramianWAt_of_KAt_and_kalman {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {σ₀ : ℝ → ℝ} (hK : HasControllabilityGramianKAt A B σ₀)
    (hKal : HasNonuniformKalmanProperty A) : HasControllabilityGramianWAt A B σ₀ := by
  obtain ⟨hσ₀, μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁, hKbnd⟩ :=
    (hasControllabilityGramianKAt_iff A B σ₀).mp hK
  obtain ⟨ν, hν, α', hα'1, hnorms⟩ := kalman_fwd_bwd_norms hKal
  have hα'pos : ∀ s : ℝ, 0 < α' s := fun s ↦ zero_lt_one.trans_le (hα'1 s)
  refine (hasControllabilityGramianWAt_iff A B σ₀).mpr ⟨hσ₀, μ₀' + ν, μ₁' + ν, by linarith,
    by linarith, fun s ↦ β₀ s / (α' s) ^ 2, fun s ↦ β₁ s * (Real.exp (ν * s) * α' s) ^ 2,
    fun s hs ↦ div_pos (hβ₀ s hs) (pow_pos (hα'pos s) 2),
    fun s hs ↦ mul_pos (hβ₁ s hs) (pow_pos (mul_pos (Real.exp_pos _) (hα'pos s)) 2),
    fun t ht σ hσ ↦ ?_⟩
  have hσpos : 0 < σ := (hσ₀ t ht).trans_le hσ
  obtain ⟨hΦfwd, hΦbwd⟩ := hnorms t σ ht hσpos
  obtain ⟨hKlo, hKhi⟩ := hKbnd t ht σ hσ
  rw [smul_one_le_pushedControllabilityGramian_iff] at hKlo
  rw [pushedControllabilityGramian_le_smul_one_iff] at hKhi
  refine ⟨(smul_one_le_controllabilityGramian_iff A B t (t + σ) _).mpr fun u ↦ ?_,
    (controllabilityGramian_le_smul_one_iff A B t (t + σ) _).mpr fun u ↦ ?_⟩
  · rw [dotProduct_controllabilityGramian_eq_pushed]
    have hlow := quad_transfer_lower (transitionMatrix A t (t + σ))
      (transitionMatrix A (t + σ) t) (pushedControllabilityGramian A B t σ)
      (transitionMatrix_mul_symm A t (t + σ))
      (mul_nonneg (Real.exp_pos _).le (hβ₀ σ hσpos.le).le)
      (mul_pos (Real.exp_pos _) (hα'pos σ)) hΦfwd hKlo u
    refine hlow.trans_eq' ?_
    have hexp : Real.exp (-2 * (μ₀' + ν) * t) = Real.exp (-2 * μ₀' * t) / (Real.exp (ν * t)) ^ 2 :=
      by rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
    rw [hexp]; ring
  · rw [dotProduct_controllabilityGramian_eq_pushed]
    have hup := quad_transfer_upper (transitionMatrix A t (t + σ))
      (pushedControllabilityGramian A B t σ)
      (mul_nonneg (Real.exp_pos _).le (hβ₁ σ hσpos.le).le) hΦbwd hKhi u
    refine hup.trans_eq ?_
    have hexp : Real.exp (2 * (μ₁' + ν) * t) = Real.exp (2 * μ₁' * t) * (Real.exp (ν * t)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring

/-- Under `HasNonuniformKalmanProperty A`, `IsNUCC A B` is equivalent to
`HasControllabilityGramianW A B`. -/
theorem isNUCC_iff_hasControllabilityGramianW_of_kalman {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hKal : HasNonuniformKalmanProperty A) :
    IsNUCC A B ↔ HasControllabilityGramianW A B := by
  rw [isNUCC_iff_hasControllabilityGramianW_and_K]
  refine ⟨And.left, fun hW ↦ ⟨hW, ?_⟩⟩
  obtain ⟨σ₀, hWAt⟩ := (hasControllabilityGramianW_iff A B).mp hW
  exact (hasControllabilityGramianK_iff A B).mpr
    ⟨σ₀, hasControllabilityGramianKAt_of_WAt_and_kalman hWAt hKal⟩

/-- Under `HasNonuniformKalmanProperty A`, `IsNUCC A B` is equivalent to
`HasControllabilityGramianK A B`. -/
theorem isNUCC_iff_hasControllabilityGramianK_of_kalman {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hKal : HasNonuniformKalmanProperty A) :
    IsNUCC A B ↔ HasControllabilityGramianK A B := by
  rw [isNUCC_iff_hasControllabilityGramianW_and_K]
  refine ⟨And.right, fun hK ↦ ⟨?_, hK⟩⟩
  obtain ⟨σ₀, hKAt⟩ := (hasControllabilityGramianK_iff A B).mp hK
  exact (hasControllabilityGramianW_iff A B).mpr
    ⟨σ₀, hasControllabilityGramianWAt_of_KAt_and_kalman hKAt hKal⟩

end UnconditionalDirections

section Counterexample

private noncomputable def exPsi (t : ℝ) : ℝ := -(t ^ 2 * (Real.cos (Real.pi * t)) ^ 2)

private noncomputable def exPsiDeriv (t : ℝ) : ℝ :=
  -(2 * t * (Real.cos (Real.pi * t)) ^ 2 -
    2 * Real.pi * t ^ 2 * Real.cos (Real.pi * t) * Real.sin (Real.pi * t))

private noncomputable def exA (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := exPsiDeriv t • 1

private noncomputable def exB (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Real.exp (exPsi t) • 1

private lemma hasDerivAt_exPsi (t : ℝ) : HasDerivAt exPsi (exPsiDeriv t) t := by
  have h1 := (hasDerivAt_id t).mul (hasDerivAt_id t)
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
      (-Real.sin (Real.pi * t) * (Real.pi * 1)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
  have h2 := hcos.mul hcos
  refine ((h1.mul h2).neg.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [exPsi, sq]
  · simp only [exPsiDeriv, Pi.mul_apply, id_eq, sq]; ring

private lemma continuous_exA : Continuous exA := by
  have hc : Continuous exPsiDeriv := by unfold exPsiDeriv; fun_prop
  exact hc.smul continuous_const

private lemma continuous_exB : Continuous exB := by
  have hc : Continuous (fun t ↦ Real.exp (exPsi t)) :=
    Real.continuous_exp.comp (by unfold exPsi; fun_prop)
  exact hc.smul continuous_const

private lemma transitionMatrix_exA {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    transitionMatrix exA t s = Real.exp (exPsi t - exPsi s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hderiv : ∀ r : ℝ, HasDerivAt exB (exA r * exB r) r := fun r ↦ by
    have hd := ((Real.hasDerivAt_exp (exPsi r)).comp r (hasDerivAt_exPsi r)).smul_const
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
    refine hd.congr_deriv ?_
    dsimp only [exA, exB]; rw [smul_mul_smul_comm, mul_one, mul_comm]
  have hsol : ∀ r ∈ Set.Icc (0 : ℝ) (max t s), exB r = exB s + ∫ τ in s..r, exA τ * exB τ :=
    fun r _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
        ((continuous_exA.mul continuous_exB).intervalIntegrable s r), add_sub_cancel]
  have huniq := eq_transitionMatrix_mul_of_integral
    (IsLocBoundedMeasurable.of_continuous continuous_exA) le_rfl (ht.trans (le_max_left t s))
    ⟨hs, le_max_right t s⟩ continuous_exB.continuousOn hsol t ⟨ht, le_max_left t s⟩
  calc transitionMatrix exA t s
    _ = transitionMatrix exA t s * ((Real.exp (exPsi s) * Real.exp (-exPsi s)) • (1 * 1)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, mul_one, mul_one]
    _ = (transitionMatrix exA t s * exB s) * (Real.exp (-exPsi s) • 1) := by
        dsimp only [exB]; rw [← smul_mul_smul_comm, Matrix.mul_assoc]
    _ = exB t * (Real.exp (-exPsi s) • 1) := by rw [← huniq]
    _ = Real.exp (exPsi t - exPsi s) • 1 := by
        dsimp only [exB]; rw [smul_mul_smul_comm, mul_one, ← Real.exp_add, sub_eq_add_neg]

private lemma controllabilityGramian_ex {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) :
    controllabilityGramian exA exB t (t + σ) =
      (σ * Real.exp (2 * exPsi t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [controllabilityGramian_def]
  have hcongr : EqOn
      (fun s ↦ transitionMatrix exA t s * exB s * (exB s)ᵀ * (transitionMatrix exA t s)ᵀ)
      (fun _ ↦ Real.exp (2 * exPsi t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Set.uIcc t (t + σ)) := by
    intro s hs
    have hs0 : 0 ≤ s :=
      ht.trans (Set.uIcc_subset_Icc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hs).1
    dsimp only; rw [transitionMatrix_exA ht hs0]
    dsimp only [exB]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, mul_one]
    congr 1; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_smul]

private lemma pushedControllabilityGramian_ex {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) :
    pushedControllabilityGramian exA exB t σ =
      (σ * Real.exp (2 * exPsi (t + σ))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [pushedControllabilityGramian_def, transitionMatrix_exA (by linarith) ht,
    controllabilityGramian_ex ht hσ]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, mul_one]
  congr 1
  rw [mul_left_comm _ σ, mul_assoc σ, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- There exists a smooth $1 \times 1$ control pair $(A, B)$ that is `IsNUCC` (with zero Gramian
nonuniformities and threshold $\sigma_0(t) = t + 1$) yet fails `HasNonuniformKalmanProperty`. -/
theorem exists_isNUCC_not_hasNonuniformKalmanProperty :
    ∃ A : ℝ → Matrix (Fin 1) (Fin 1) ℝ, ∃ B : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsLocBoundedMeasurable A ∧ IsLocBoundedMeasurable B ∧
        IsNUCC A B ∧ ¬ HasNonuniformKalmanProperty A := by
  refine ⟨exA, exB, IsLocBoundedMeasurable.of_continuous continuous_exA,
    IsLocBoundedMeasurable.of_continuous continuous_exB, ?_, ?_⟩
  · have hpsi_bnd : ∀ u : ℝ, -(u ^ 2) ≤ exPsi u ∧ exPsi u ≤ 0 := fun u ↦ by
      have hsq0 : 0 ≤ (Real.cos (Real.pi * u)) ^ 2 := sq_nonneg _
      have hsq1 : (Real.cos (Real.pi * u)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      dsimp only [exPsi]; exact ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    refine (isNUCC_iff exA exB).mpr ⟨fun t ↦ t + 1,
      (hasControllabilityGramianWAt_iff exA exB _).mpr ⟨fun t ht ↦ by linarith, 0, 0, le_rfl,
        le_rfl, fun s ↦ Real.exp (-2 * s ^ 2), fun s ↦ s + 1,
        fun _ _ ↦ Real.exp_pos _, fun s hs ↦ by linarith, fun t ht σ hσ ↦ ?_⟩,
      (hasControllabilityGramianKAt_iff exA exB _).mpr ⟨fun t ht ↦ by linarith, 0, 0, le_rfl,
        le_rfl, fun s ↦ Real.exp (-8 * s ^ 2), fun s ↦ s + 1,
        fun _ _ ↦ Real.exp_pos _, fun s hs ↦ by linarith, fun t ht σ hσ ↦ ?_⟩⟩
    · have hσ1 : 1 ≤ σ := by linarith
      have htσ : t ≤ σ := by linarith
      rw [controllabilityGramian_ex ht (by positivity)]
      refine ⟨smul_one_le_smul_one ?_, smul_one_le_smul_one ?_⟩
      · have hexp : Real.exp (-2 * σ ^ 2) ≤ Real.exp (2 * exPsi t) :=
          Real.exp_le_exp.mpr (by have hlo := (hpsi_bnd t).1; nlinarith)
        simpa using mul_le_mul hσ1 hexp (Real.exp_pos _).le (by positivity)
      · have hexp : Real.exp (2 * exPsi t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [(hpsi_bnd t).2])
        have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ σ)
        simpa using hmul.trans (by linarith)
    · have hσ1 : 1 ≤ σ := by linarith
      have htσ : t ≤ σ := by linarith
      rw [pushedControllabilityGramian_ex ht (by positivity)]
      refine ⟨smul_one_le_smul_one ?_, smul_one_le_smul_one ?_⟩
      · have hexp : Real.exp (-8 * σ ^ 2) ≤ Real.exp (2 * exPsi (t + σ)) :=
          Real.exp_le_exp.mpr (by have hlo := (hpsi_bnd (t + σ)).1; nlinarith)
        simpa using mul_le_mul hσ1 hexp (Real.exp_pos _).le (by positivity)
      · have hexp : Real.exp (2 * exPsi (t + σ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [(hpsi_bnd (t + σ)).2])
        have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ σ)
        simpa using hmul.trans (by linarith)
  · intro hKal
    obtain ⟨ν, hν, α, _, hαbnd⟩ := (hasNonuniformKalmanProperty_iff exA).mp hKal
    let M : ℝ := max (α (1 / 2)) 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨k, hk⟩ := exists_nat_ge (ν + M + 1)
    have hcos_half : Real.cos (Real.pi * ((k : ℝ) + 1 / 2)) = 0 := by
      have harg : Real.pi * ((k : ℝ) + 1 / 2) = (k : ℝ) * Real.pi + Real.pi / 2 := by ring
      rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    have hcos_int : (Real.cos (Real.pi * (k : ℝ))) ^ 2 = 1 := by
      rw [mul_comm, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hpsi_half : exPsi ((k : ℝ) + 1 / 2) = 0 := by
      dsimp only [exPsi]; rw [hcos_half]; norm_num
    have hpsi_int : exPsi (k : ℝ) = -((k : ℝ) ^ 2) := by
      dsimp only [exPsi]; rw [hcos_int, mul_one]
    have htrans := transitionMatrix_exA (t := (k : ℝ) + 1 / 2) (s := (k : ℝ))
      (by positivity) (by positivity)
    rw [hpsi_half, hpsi_int, zero_sub, neg_neg] at htrans
    have hnorm_eq : ‖transitionMatrix exA ((k : ℝ) + 1 / 2) (k : ℝ)‖ =
        Real.exp ((k : ℝ) ^ 2) := by
      rw [htrans, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle := hαbnd ((k : ℝ) + 1 / 2) (by positivity) (k : ℝ) (by positivity)
    rw [hnorm_eq, show |((k : ℝ) + 1 / 2) - (k : ℝ)| = 1 / 2 by norm_num] at hle
    have hexp_M : α (1 / 2) ≤ Real.exp M :=
      (le_max_left _ _).trans ((by linarith : M ≤ M + 1).trans (Real.add_one_le_exp M))
    have hcontra : Real.exp ((k : ℝ) ^ 2) ≤ Real.exp (ν * (k : ℝ) + M) := by
      rw [Real.exp_add]
      exact hle.trans (mul_le_mul_of_nonneg_left hexp_M (Real.exp_pos _).le)
    rw [Real.exp_le_exp] at hcontra; nlinarith

/-- Corollary of `exists_isNUCC_not_hasNonuniformKalmanProperty` phrased via
`HasControllabilityGramianW` and `HasControllabilityGramianK`. -/
theorem exists_hasControllabilityGramianW_and_K_not_hasNonuniformKalmanProperty :
    ∃ A : ℝ → Matrix (Fin 1) (Fin 1) ℝ, ∃ B : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsLocBoundedMeasurable A ∧ IsLocBoundedMeasurable B ∧
        HasControllabilityGramianW A B ∧ HasControllabilityGramianK A B ∧
          ¬ HasNonuniformKalmanProperty A := by
  obtain ⟨A, B, hA, hB, hNUCC, hnot⟩ := exists_isNUCC_not_hasNonuniformKalmanProperty
  obtain ⟨hW, hK⟩ := (isNUCC_iff_hasControllabilityGramianW_and_K A B).mp hNUCC
  exact ⟨A, B, hA, hB, hW, hK, hnot⟩

end Counterexample

section UniformSigmaRepair
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Increasing the horizon threshold preserves `HasControllabilityGramianWAt`. -/
theorem HasControllabilityGramianWAt.mono_threshold {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {σ₁ σ₂ : ℝ → ℝ} (hW : HasControllabilityGramianWAt A B σ₁)
    (hσ : ∀ t : ℝ, 0 ≤ t → σ₁ t ≤ σ₂ t) : HasControllabilityGramianWAt A B σ₂ := by
  obtain ⟨hσ₁, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hbnd⟩ :=
    (hasControllabilityGramianWAt_iff A B σ₁).mp hW
  exact (hasControllabilityGramianWAt_iff A B σ₂).mpr
    ⟨fun t ht ↦ (hσ₁ t ht).trans_le (hσ t ht), μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁,
      fun t ht σ hle ↦ hbnd t ht σ ((hσ t ht).trans hle)⟩

/-- Increasing the horizon threshold preserves `HasControllabilityGramianKAt`. -/
theorem HasControllabilityGramianKAt.mono_threshold {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {σ₁ σ₂ : ℝ → ℝ} (hK : HasControllabilityGramianKAt A B σ₁)
    (hσ : ∀ t : ℝ, 0 ≤ t → σ₁ t ≤ σ₂ t) : HasControllabilityGramianKAt A B σ₂ := by
  obtain ⟨hσ₁, μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁, hbnd⟩ :=
    (hasControllabilityGramianKAt_iff A B σ₁).mp hK
  exact (hasControllabilityGramianKAt_iff A B σ₂).mpr
    ⟨fun t ht ↦ (hσ₁ t ht).trans_le (hσ t ht), μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁,
      fun t ht σ hle ↦ hbnd t ht σ ((hσ t ht).trans hle)⟩

/-- `IsUniformSigmaNUCC` holds if and only if both `HasControllabilityGramianWAt` and
`HasControllabilityGramianKAt` hold at some (possibly distinct) uniform thresholds. -/
theorem isUniformSigmaNUCC_iff_exists_WAt_and_exists_KAt (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n p ℝ) :
    IsUniformSigmaNUCC A B ↔
      (∃ σ : ℝ, 0 < σ ∧ HasControllabilityGramianWAt A B (fun _ ↦ σ)) ∧
        (∃ σ : ℝ, 0 < σ ∧ HasControllabilityGramianKAt A B (fun _ ↦ σ)) := by
  rw [isUniformSigmaNUCC_iff]
  constructor
  · rintro ⟨σ, hσ, hW, hK⟩; exact ⟨⟨σ, hσ, hW⟩, ⟨σ, hσ, hK⟩⟩
  · rintro ⟨⟨σW, hσW, hW⟩, ⟨σK, hσK, hK⟩⟩
    exact ⟨max σW σK, lt_of_lt_of_le hσW (le_max_left _ _),
      hW.mono_threshold (fun _ _ ↦ le_max_left _ _),
      hK.mono_threshold (fun _ _ ↦ le_max_right _ _)⟩

private lemma transitionMatrix_step_norm_bounds {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n p ℝ}
    {σ μ₀ μ₁ μ₀' μ₁' : ℝ} {α₀ α₁ β₀ β₁ : ℝ → ℝ} (hσ : 0 < σ)
    (hα₀ : ∀ s : ℝ, 0 ≤ s → 0 < α₀ s) (hα₁ : ∀ s : ℝ, 0 ≤ s → 0 < α₁ s)
    (hβ₀ : ∀ s : ℝ, 0 ≤ s → 0 < β₀ s) (hβ₁ : ∀ s : ℝ, 0 ≤ s → 0 < β₁ s)
    (hWbnd : ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, σ ≤ δ →
      (Real.exp (-2 * μ₀ * t) * α₀ δ) • (1 : Matrix n n ℝ) ≤ controllabilityGramian A B t (t + δ) ∧
        controllabilityGramian A B t (t + δ) ≤ (Real.exp (2 * μ₁ * t) * α₁ δ) • 1)
    (hKbnd : ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, σ ≤ δ →
      (Real.exp (-2 * μ₀' * t) * β₀ δ) • (1 : Matrix n n ℝ) ≤ pushedControllabilityGramian A B t δ ∧
        pushedControllabilityGramian A B t δ ≤ (Real.exp (2 * μ₁' * t) * β₁ δ) • 1) :
    (∀ u δ : ℝ, 0 ≤ u → σ ≤ δ →
      ‖transitionMatrix A (u + δ) u‖ ≤ Real.exp ((μ₀ + μ₁') * u) * Real.sqrt (β₁ δ / α₀ δ)) ∧
    (∀ u δ : ℝ, 0 ≤ u → σ ≤ δ →
      ‖transitionMatrix A u (u + δ)‖ ≤ Real.exp ((μ₀' + μ₁) * u) * Real.sqrt (α₁ δ / β₀ δ)) := by
  refine ⟨fun u δ hu hδ ↦ ?_, fun u δ hu hδ ↦ ?_⟩
  · obtain ⟨hWlo, _⟩ := hWbnd u hu δ hδ; obtain ⟨_, hKhi⟩ := hKbnd u hu δ hδ
    rw [smul_one_le_controllabilityGramian_iff] at hWlo
    rw [pushedControllabilityGramian_le_smul_one_iff] at hKhi
    refine (l2_opNorm_sandwich (transitionMatrix A (u + δ) u) (controllabilityGramian A B u (u + δ))
      (pushedControllabilityGramian A B u δ) (hα₀ δ (hσ.le.trans hδ))
      (hβ₁ δ (hσ.le.trans hδ)).le
      (fun v ↦ (dotProduct_pushedControllabilityGramian_mulVec A B u δ v).symm)
      (fun v ↦ by rw [show -2 * (μ₀ * u) = -2 * μ₀ * u by ring]; exact hWlo v)
      (fun v ↦ by rw [show 2 * (μ₁' * u) = 2 * μ₁' * u by ring]; exact hKhi v)).trans_eq ?_
    rw [show μ₀ * u + μ₁' * u = (μ₀ + μ₁') * u by ring]
  · obtain ⟨_, hWhi⟩ := hWbnd u hu δ hδ; obtain ⟨hKlo, _⟩ := hKbnd u hu δ hδ
    rw [controllabilityGramian_le_smul_one_iff] at hWhi
    rw [smul_one_le_pushedControllabilityGramian_iff] at hKlo
    refine (l2_opNorm_sandwich (transitionMatrix A u (u + δ)) (pushedControllabilityGramian A B u δ)
      (controllabilityGramian A B u (u + δ)) (hβ₀ δ (hσ.le.trans hδ))
      (hα₁ δ (hσ.le.trans hδ)).le
      (fun v ↦ (dotProduct_controllabilityGramian_eq_pushed A B u δ v).symm)
      (fun v ↦ by rw [show -2 * (μ₀' * u) = -2 * μ₀' * u by ring]; exact hKlo v)
      (fun v ↦ by rw [show 2 * (μ₁ * u) = 2 * μ₁ * u by ring]; exact hWhi v)).trans_eq ?_
    rw [show μ₀' * u + μ₁ * u = (μ₀' + μ₁) * u by ring]

/-- Uniform-horizon `IsUniformSigmaNUCC` implies the nonuniform Kalman property
`HasNonuniformKalmanProperty`. -/
theorem hasNonuniformKalmanProperty_of_uniformSigmaNUCC [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    (hU : IsUniformSigmaNUCC A B) : HasNonuniformKalmanProperty A := by
  obtain ⟨σ, hσ, hW, hK⟩ := (isUniformSigmaNUCC_iff A B).mp hU
  obtain ⟨_, μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, hWbnd⟩ :=
    (hasControllabilityGramianWAt_iff A B _).mp hW
  obtain ⟨_, μ₀', μ₁', hμ₀', hμ₁', β₀, β₁, hβ₀, hβ₁, hKbnd⟩ :=
    (hasControllabilityGramianKAt_iff A B _).mp hK
  obtain ⟨hF_fwd_step, hF_bwd_step⟩ :=
    transitionMatrix_step_norm_bounds hσ hα₀ hα₁ hβ₀ hβ₁ hWbnd hKbnd
  have h2σ : σ ≤ 2 * σ := by linarith
  let C_back : ℝ := Real.exp (μ₀' * σ) * Real.sqrt (α₁ (2 * σ) / β₀ σ)
  have hC_back_nn : 0 ≤ C_back := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hBwd_band : ∀ u δ : ℝ, 0 ≤ u → σ ≤ δ → δ ≤ 2 * σ →
      ‖transitionMatrix A u (u + δ)‖ ≤ Real.exp ((μ₀' + μ₁) * u) * C_back := by
    intro u δ hu hδ1 hδ2
    have hKanti := pushedControllabilityGramian_sub_anti_left hA hB hu (t₂ := u + δ - σ)
      (T := u + δ) (by linarith) (by linarith)
    rw [show u + δ - (u + δ - σ) = σ by ring, show u + δ - u = δ by ring] at hKanti
    obtain ⟨hKlo, _⟩ := hKbnd (u + δ - σ) (by linarith) σ le_rfl
    have hexp_lo := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith : -2 * μ₀' * (u + σ) ≤ -2 * μ₀' * (u + δ - σ)))
      (hβ₀ σ hσ.le).le
    have hKlo' := (smul_one_le_smul_one hexp_lo).trans (hKlo.trans hKanti)
    have hWhi' := (controllabilityGramian_mono_right hA hB hu (t₁ := u + δ) (t₂ := u + 2 * σ)
      (by linarith) (by linarith)).trans (hWbnd u hu (2 * σ) h2σ).2
    rw [smul_one_le_pushedControllabilityGramian_iff] at hKlo'
    rw [controllabilityGramian_le_smul_one_iff] at hWhi'
    refine (l2_opNorm_sandwich (transitionMatrix A u (u + δ)) (pushedControllabilityGramian A B u δ)
      (controllabilityGramian A B u (u + δ)) (hβ₀ σ hσ.le) (hα₁ (2 * σ) (by linarith)).le
      (fun v ↦ (dotProduct_controllabilityGramian_eq_pushed A B u δ v).symm)
      (fun v ↦ by rw [show -2 * (μ₀' * (u + σ)) = -2 * μ₀' * (u + σ) by ring]; exact hKlo' v)
      (fun v ↦ by rw [show 2 * (μ₁ * u) = 2 * μ₁ * u by ring]; exact hWhi' v)).trans_eq ?_
    rw [show μ₀' * (u + σ) + μ₁ * u = (μ₀' + μ₁) * u + μ₀' * σ by ring, Real.exp_add]
    dsimp only [C_back]; ring
  let C_2σ : ℝ := Real.sqrt (β₁ (2 * σ) / α₀ (2 * σ))
  let C_fwd : ℝ := Real.exp ((μ₀' + μ₁) * σ) * C_back * C_2σ
  let μ : ℝ := μ₀ + μ₁ + μ₀' + μ₁'
  have hμ_nn : 0 ≤ μ := by dsimp only [μ]; linarith
  have hC_fwd_nn : 0 ≤ C_fwd :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hC_back_nn) (Real.sqrt_nonneg _)
  have hFwd_le : ∀ u r : ℝ, 0 ≤ u → 0 ≤ r → r ≤ σ →
      ‖transitionMatrix A (u + r) u‖ ≤ Real.exp (μ * u) * C_fwd := by
    intro u r hu hr1 hr2
    have h1 : ‖transitionMatrix A (u + r) (u + 2 * σ)‖ ≤
        Real.exp ((μ₀' + μ₁) * u) * (Real.exp ((μ₀' + μ₁) * σ) * C_back) := by
      rw [show u + 2 * σ = (u + r) + (2 * σ - r) by ring]
      have hexp : Real.exp ((μ₀' + μ₁) * (u + r)) ≤
          Real.exp ((μ₀' + μ₁) * u) * Real.exp ((μ₀' + μ₁) * σ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (hBwd_band (u + r) (2 * σ - r) (by linarith) (by linarith) (by linarith)).trans
        ((mul_le_mul_of_nonneg_right hexp hC_back_nn).trans_eq (by ring))
    have h2 := hF_fwd_step u (2 * σ) hu h2σ
    rw [(transitionMatrix_mul A (u + r) (u + 2 * σ) u).symm]
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_)
    have hexp : Real.exp ((μ₀' + μ₁) * u) * Real.exp ((μ₀ + μ₁') * u) = Real.exp (μ * u) := by
      rw [← Real.exp_add]; congr 1; dsimp only [μ]; ring
    dsimp only [C_fwd]; linear_combination C_back * C_2σ * Real.exp ((μ₀' + μ₁) * σ) * hexp
  let ν_bwd : ℝ := μ₀' + μ₁ + 2 * μ
  let C_bwd : ℝ := C_back * Real.exp (3 * μ * σ) * C_fwd ^ 2
  have hν_bwd_nn : 0 ≤ ν_bwd := by dsimp only [ν_bwd]; linarith
  have hBwd_le : ∀ u r : ℝ, 0 ≤ u → 0 ≤ r → r ≤ σ →
      ‖transitionMatrix A u (u + r)‖ ≤ Real.exp (ν_bwd * u) * C_bwd := by
    intro u r hu hr1 hr2
    have h1 := hBwd_band u (2 * σ) hu h2σ le_rfl
    have h2 : ‖transitionMatrix A (u + 2 * σ) (u + r + σ)‖ ≤
        Real.exp (μ * u) * (Real.exp (2 * μ * σ) * C_fwd) := by
      rw [show u + 2 * σ = (u + r + σ) + (σ - r) by ring]
      have hexp : Real.exp (μ * (u + r + σ)) ≤ Real.exp (μ * u) * Real.exp (2 * μ * σ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (hFwd_le (u + r + σ) (σ - r) (by linarith) (by linarith) (by linarith)).trans
        ((mul_le_mul_of_nonneg_right hexp hC_fwd_nn).trans_eq (by ring))
    have h3 : ‖transitionMatrix A (u + r + σ) (u + r)‖ ≤
        Real.exp (μ * u) * (Real.exp (μ * σ) * C_fwd) := by
      have hexp : Real.exp (μ * (u + r)) ≤ Real.exp (μ * u) * Real.exp (μ * σ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (hFwd_le (u + r) σ (by linarith) hσ.le le_rfl).trans
        ((mul_le_mul_of_nonneg_right hexp hC_fwd_nn).trans_eq (by ring))
    rw [show transitionMatrix A u (u + r) = transitionMatrix A u (u + 2 * σ) *
      (transitionMatrix A (u + 2 * σ) (u + r + σ) * transitionMatrix A (u + r + σ) (u + r)) by
      rw [transitionMatrix_mul, transitionMatrix_mul]]
    have h23 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h1 h23 (norm_nonneg _) (by positivity)).trans_eq ?_)
    have hexp_u : Real.exp ((μ₀' + μ₁) * u) * (Real.exp (μ * u) * Real.exp (μ * u)) =
        Real.exp (ν_bwd * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [ν_bwd]; ring
    have hexp_σ : Real.exp (2 * μ * σ) * Real.exp (μ * σ) = Real.exp (3 * μ * σ) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [C_bwd]
    calc Real.exp ((μ₀' + μ₁) * u) * C_back *
          (Real.exp (μ * u) * (Real.exp (2 * μ * σ) * C_fwd) *
            (Real.exp (μ * u) * (Real.exp (μ * σ) * C_fwd)))
      _ = (Real.exp ((μ₀' + μ₁) * u) * (Real.exp (μ * u) * Real.exp (μ * u))) *
            (C_back * (Real.exp (2 * μ * σ) * Real.exp (μ * σ)) * C_fwd ^ 2) := by ring
      _ = Real.exp (ν_bwd * u) * (C_back * Real.exp (3 * μ * σ) * C_fwd ^ 2) := by
          rw [hexp_u, hexp_σ]
  let C_comb : ℕ → ℝ := fun k ↦
    max (Real.exp (ν_bwd * ((k : ℝ) * σ)) * C_bwd * Real.sqrt (β₁ ((k : ℝ) * σ) / α₀ ((k : ℝ) * σ)))
      (Real.sqrt (α₁ ((k : ℝ) * σ) / β₀ ((k : ℝ) * σ)) * C_fwd)
  let α_out : ℝ → ℝ := fun s ↦ C_comb (max 1 (Nat.ceil (|s| / σ)))
  have hα_out : MapsBoundedToBounded α_out := by
    rw [mapsBoundedToBounded_iff]
    intro S hS
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ℝ)
    let K : ℕ := max 1 (Nat.ceil (max R 0 / σ))
    refine (Finset.finite_toSet ((Finset.range (K + 1)).image C_comb)).isCompact.isBounded.subset ?_
    rintro y ⟨s, hs, rfl⟩
    have hsR : |s| ≤ max R 0 := by
      have hm := hR hs
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact hm.trans (le_max_left _ _)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr
      (Nat.lt_succ_of_le
        (max_le_max_left 1 (Nat.ceil_mono (div_le_div_of_nonneg_right hsR hσ.le)))), rfl⟩)
  let ν : ℝ := ν_bwd + μ₀ + μ₁' + 1
  refine (hasNonuniformKalmanProperty_iff A).mpr ⟨ν, by dsimp only [ν]; linarith, α_out, hα_out,
    fun t ht τ hτ ↦ ?_⟩
  let s : ℝ := |t - τ|
  let k : ℕ := max 1 (Nat.ceil (s / σ))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 1 (Nat.ceil (s / σ))
  have hkσ : σ ≤ (k : ℝ) * σ := by nlinarith
  have hs_le : s ≤ (k : ℝ) * σ :=
    (div_le_iff₀ hσ).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (s / σ))))
  have hrem_le : (k : ℝ) * σ - s ≤ σ := by
    rcases eq_or_lt_of_le (abs_nonneg (t - τ)) with hs0 | hspos
    · have hk_eq : k = 1 := by dsimp only [k, s]; rw [← hs0, zero_div, Nat.ceil_zero]; decide
      dsimp only [s]; rw [← hs0, hk_eq]; norm_num
    · have hceil_lt : (k : ℝ) < s / σ + 1 := by
        rw [show k = Nat.ceil (s / σ) from max_eq_right (Nat.ceil_pos.mpr (div_pos hspos hσ))]
        exact Nat.ceil_lt_add_one (div_nonneg (abs_nonneg (t - τ)) hσ.le)
      have hmul := mul_lt_mul_of_pos_right hceil_lt hσ
      rw [add_mul, div_mul_cancel₀ _ hσ.ne', one_mul] at hmul; linarith
  have hα_eq : α_out |t - τ| = C_comb k := by dsimp only [α_out, k, s]; rw [abs_abs]
  rcases le_total τ t with hτt | htτ
  · have hs_eq : s = t - τ := abs_of_nonneg (sub_nonneg.mpr hτt)
    have h1 : ‖transitionMatrix A t (τ + (k : ℝ) * σ)‖ ≤
        Real.exp (ν_bwd * τ) * (Real.exp (ν_bwd * ((k : ℝ) * σ)) * C_bwd) := by
      rw [show τ + (k : ℝ) * σ = t + ((k : ℝ) * σ - s) by linarith]
      have hexp : Real.exp (ν_bwd * t) ≤
          Real.exp (ν_bwd * τ) * Real.exp (ν_bwd * ((k : ℝ) * σ)) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hν_bwd_nn)
      exact (hBwd_le t ((k : ℝ) * σ - s) ht (by linarith) hrem_le).trans
        ((mul_le_mul_of_nonneg_right hexp (by positivity)).trans_eq (by ring))
    have h2 := hF_fwd_step τ ((k : ℝ) * σ) hτ hkσ
    rw [(transitionMatrix_mul A t (τ + (k : ℝ) * σ) τ).symm]
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_)
    have hexp_τ : Real.exp (ν_bwd * τ) * Real.exp ((μ₀ + μ₁') * τ) ≤ Real.exp (ν * τ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [ν]; nlinarith)
    have hC_le : Real.exp (ν_bwd * ((k : ℝ) * σ)) * C_bwd *
        Real.sqrt (β₁ ((k : ℝ) * σ) / α₀ ((k : ℝ) * σ)) ≤ α_out |t - τ| := by
      rw [hα_eq]; exact le_max_left _ _
    exact (mul_le_mul hexp_τ hC_le (by positivity) (Real.exp_pos _).le).trans_eq' (by ring)
  · have hs_eq : s = τ - t := by
      dsimp only [s]; rw [abs_of_nonpos (sub_nonpos.mpr htτ), neg_sub]
    have h1 : ‖transitionMatrix A t (t + (k : ℝ) * σ)‖ ≤
        Real.exp ((μ₀' + μ₁) * τ) * Real.sqrt (α₁ ((k : ℝ) * σ) / β₀ ((k : ℝ) * σ)) :=
      (hF_bwd_step t ((k : ℝ) * σ) ht hkσ).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.sqrt_nonneg _))
    have h2 : ‖transitionMatrix A (t + (k : ℝ) * σ) τ‖ ≤ Real.exp (μ * τ) * C_fwd := by
      rw [show t + (k : ℝ) * σ = τ + ((k : ℝ) * σ - s) by linarith]
      exact hFwd_le τ ((k : ℝ) * σ - s) hτ (by linarith) hrem_le
    rw [(transitionMatrix_mul A t (t + (k : ℝ) * σ) τ).symm]
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_)
    have hexp_τ : Real.exp ((μ₀' + μ₁) * τ) * Real.exp (μ * τ) ≤ Real.exp (ν * τ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [ν, ν_bwd]; nlinarith)
    have hC_le : Real.sqrt (α₁ ((k : ℝ) * σ) / β₀ ((k : ℝ) * σ)) * C_fwd ≤ α_out |t - τ| := by
      rw [hα_eq]; exact le_max_right _ _
    exact (mul_le_mul hexp_τ hC_le (by positivity) (Real.exp_pos _).le).trans_eq' (by ring)

/-- Under locally bounded measurable coefficients, `IsUniformSigmaNUCC A B` is equivalent to
a uniform-threshold $W$-Gramian bound together with `HasNonuniformKalmanProperty A`. -/
theorem isUniformSigmaNUCC_iff_exists_WAt_and_kalman [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B) :
    IsUniformSigmaNUCC A B ↔
      (∃ σ : ℝ, 0 < σ ∧ HasControllabilityGramianWAt A B (fun _ ↦ σ)) ∧
        HasNonuniformKalmanProperty A := by
  constructor
  · intro hU
    obtain ⟨σ, hσ, hW, _⟩ := (isUniformSigmaNUCC_iff A B).mp hU
    exact ⟨⟨σ, hσ, hW⟩, hasNonuniformKalmanProperty_of_uniformSigmaNUCC hA hB hU⟩
  · rintro ⟨⟨σ, hσ, hW⟩, hKal⟩
    exact (isUniformSigmaNUCC_iff A B).mpr
      ⟨σ, hσ, hW, hasControllabilityGramianKAt_of_WAt_and_kalman hW hKal⟩

/-- Under locally bounded measurable coefficients, `IsUniformSigmaNUCC A B` is equivalent to
a uniform-threshold $K$-Gramian bound together with `HasNonuniformKalmanProperty A`. -/
theorem isUniformSigmaNUCC_iff_exists_KAt_and_kalman [DecidableEq p] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B) :
    IsUniformSigmaNUCC A B ↔
      (∃ σ : ℝ, 0 < σ ∧ HasControllabilityGramianKAt A B (fun _ ↦ σ)) ∧
        HasNonuniformKalmanProperty A := by
  constructor
  · intro hU
    obtain ⟨σ, hσ, _, hK⟩ := (isUniformSigmaNUCC_iff A B).mp hU
    exact ⟨⟨σ, hσ, hK⟩, hasNonuniformKalmanProperty_of_uniformSigmaNUCC hA hB hU⟩
  · rintro ⟨⟨σ, hσ, hK⟩, hKal⟩
    exact (isUniformSigmaNUCC_iff A B).mpr
      ⟨σ, hσ, hasControllabilityGramianWAt_of_KAt_and_kalman hK hKal, hK⟩

/-- Three-way equivalence at a fixed uniform horizon $\bar{\sigma} > 0$: any two of the
$W$-Gramian estimates at $\bar{\sigma}$, the $K$-Gramian estimates at $\bar{\sigma}$, and the
nonuniform Kalman property imply the third. -/
theorem theorem_p2l3_uniform_sigma [DecidableEq p] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n p ℝ}
    (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B) {σ : ℝ} (hσ : 0 < σ) :
    (HasControllabilityGramianWAt A B (fun _ ↦ σ) ∧
        HasControllabilityGramianKAt A B (fun _ ↦ σ) ↔
      HasControllabilityGramianWAt A B (fun _ ↦ σ) ∧ HasNonuniformKalmanProperty A) ∧
    (HasControllabilityGramianWAt A B (fun _ ↦ σ) ∧ HasNonuniformKalmanProperty A ↔
      HasControllabilityGramianKAt A B (fun _ ↦ σ) ∧ HasNonuniformKalmanProperty A) := by
  refine ⟨⟨fun ⟨hW, hK⟩ ↦ ⟨hW, hasNonuniformKalmanProperty_of_uniformSigmaNUCC hA hB
      ((isUniformSigmaNUCC_iff A B).mpr ⟨σ, hσ, hW, hK⟩)⟩,
    fun ⟨hW, hKal⟩ ↦ ⟨hW, hasControllabilityGramianKAt_of_WAt_and_kalman hW hKal⟩⟩,
    ⟨fun ⟨hW, hKal⟩ ↦ ⟨hasControllabilityGramianKAt_of_WAt_and_kalman hW hKal, hKal⟩,
    fun ⟨hK, hKal⟩ ↦ ⟨hasControllabilityGramianWAt_of_KAt_and_kalman hK hKal, hKal⟩⟩⟩

end UniformSigmaRepair

end Papers.arxiv_2410_04656
